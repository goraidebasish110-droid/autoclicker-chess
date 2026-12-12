package com.autobot.chesshelper;

import android.app.Activity;
import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.graphics.Bitmap;
import android.graphics.Color;
import android.graphics.PixelFormat;
import android.hardware.display.DisplayManager;
import android.hardware.display.VirtualDisplay;
import android.media.Image;
import android.media.ImageReader;
import android.media.projection.MediaProjection;
import android.media.projection.MediaProjectionManager;
import android.os.Build;
import android.os.Handler;
import android.os.IBinder;
import android.os.Looper;
import android.os.PowerManager;
import android.util.DisplayMetrics;
import android.view.Gravity;
import android.view.LayoutInflater;
import android.view.MotionEvent;
import android.view.View;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.TextView;

import com.github.bhlangonijr.chesslib.Board;
import com.github.bhlangonijr.chesslib.move.Move;

import java.nio.ByteBuffer;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

public class FloatingBotService extends Service {
    private static final String CHANNEL_ID = "ChessBotChannel";
    private static final String PREFS_NAME = "ChessBotTemplates";
    private static final long AD_CHECK_INTERVAL_MS = 120000L; // 2 minutes
    private static final long LOOP_INTERVAL_MS = 1200L;
    private static final long SYNC_TIMEOUT_MS = 3000L;
    private static final long REDIRECT_RECOVERY_COOLDOWN_MS = 4000L;

    private static final int TEMPLATE_DIM = 20;
    private static final int TEMPLATE_SIZE = TEMPLATE_DIM * TEMPLATE_DIM;
    private static final int[] PIECE_IDS = {1, 2, 3, 4, 5, 6, -1, -2, -3, -4, -5, -6};

    private static final int[][] STARTING_BOARD = {
            {-4, -2, -3, -5, -6, -3, -2, -4},
            {-1, -1, -1, -1, -1, -1, -1, -1},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {0, 0, 0, 0, 0, 0, 0, 0},
            {1, 1, 1, 1, 1, 1, 1, 1},
            {4, 2, 3, 5, 6, 3, 2, 4}
    };

    private WindowManager windowManager;
    private View floatView;
    private Button btnToggle;
    private Button btnSideToggle;
    private TextView tvState;

    private MediaProjection mediaProjection;
    private VirtualDisplay virtualDisplay;
    private ImageReader imageReader;
    private PowerManager.WakeLock wakeLock;

    private int screenW, screenH, screenDpi;
    private volatile boolean isBotRunning = false;
    private volatile boolean isProcessingFrame = false;
    private volatile boolean isDispatchingMove = false;
    private volatile boolean playAsWhite = true;
    private volatile boolean ponderCancelled = false;

    private boolean inAdMode = false;
    private boolean isWaitingForOpponent = false;
    private boolean bottomIsWhite = true;
    private boolean gameInitialized = false;
    private boolean templatesLearned = false;

    private long lastAdCloseCheckTime = 0L;
    private long ourMoveTimestamp = 0L;
    private long lastRedirectRecoveryTime = 0L;
    private String chessPackageName = null;

    private int[][] occupancyBeforeOurMove = null;
    private int[] lastAttemptedMove = null;
    private String failedMoveKey = null;
    private final Set<String> blacklistedMoves = new HashSet<>();
    private final ConcurrentHashMap<String, String> precomputedReplies = new ConcurrentHashMap<>();
    private int sameMoveRetryCount = 0;

    private Bitmap lastCapturedBmp = null;
    private final int[][] whiteTemplates = new int[7][TEMPLATE_SIZE];
    private final int[][] blackTemplates = new int[7][TEMPLATE_SIZE];

    private final Handler handler = new Handler(Looper.getMainLooper());
    private final ExecutorService botExecutor = Executors.newSingleThreadExecutor();
    private final ExecutorService ponderExecutor = Executors.newSingleThreadExecutor();
    private final ChessEngine chessEngine = new ChessEngine();

    @Override
    public void onCreate() {
        super.onCreate();
        createNotificationChannel();
        Notification.Builder nb = (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O)
                ? new Notification.Builder(this, CHANNEL_ID)
                : new Notification.Builder(this);
        Notification notification = nb
                .setContentTitle("Chess Auto Bot")
                .setContentText("Running 24/7 in background...")
                .setSmallIcon(android.R.drawable.ic_media_play)
                .build();
        startForeground(1, notification);

        PowerManager pm = (PowerManager) getSystemService(Context.POWER_SERVICE);
        if (pm != null) {
            wakeLock = pm.newWakeLock(PowerManager.PARTIAL_WAKE_LOCK, "ChessBot::WakeLock");
            wakeLock.acquire();
        }

        windowManager = (WindowManager) getSystemService(WINDOW_SERVICE);
        DisplayMetrics metrics = new DisplayMetrics();
        windowManager.getDefaultDisplay().getRealMetrics(metrics);
        screenW = metrics.widthPixels;
        screenH = metrics.heightPixels;
        screenDpi = metrics.densityDpi;

        loadTemplatesFromPrefs();
        setupFloatingOverlay();
        final Context appCtx = getApplicationContext();
        botExecutor.execute(new Runnable() {
            @Override
            public void run() {
                boolean sfOk = chessEngine.initStockfish(appCtx);
                if (!isBotRunning) {
                    setStateText(" IDLE|" + (sfOk ? "SF" : "AB") + " ");
                }
            }
        });
    }

    private void createNotificationChannel() {
        if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            NotificationChannel channel = new NotificationChannel(
                    CHANNEL_ID, "Chess Bot Service", NotificationManager.IMPORTANCE_LOW);
            NotificationManager manager = getSystemService(NotificationManager.class);
            if (manager != null) manager.createNotificationChannel(channel);
        }
    }

    private void setupFloatingOverlay() {
        floatView = LayoutInflater.from(this).inflate(R.layout.overlay_floating, null);
        int layoutFlag = (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O)
                ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                : WindowManager.LayoutParams.TYPE_PHONE;

        final WindowManager.LayoutParams params = new WindowManager.LayoutParams(
                WindowManager.LayoutParams.WRAP_CONTENT,
                WindowManager.LayoutParams.WRAP_CONTENT,
                layoutFlag,
                WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE,
                PixelFormat.TRANSLUCENT);
        params.gravity = Gravity.TOP | Gravity.START;
        params.x = 40;
        params.y = 180;
        windowManager.addView(floatView, params);

        btnToggle = floatView.findViewById(R.id.btn_toggle_bot);
        btnSideToggle = floatView.findViewById(R.id.btn_side_toggle);
        tvState = floatView.findViewById(R.id.tv_float_state);
        Button btnClose = floatView.findViewById(R.id.btn_close_float);
        updateSideButtonUI();
        setStateText(" IDLE ");

        btnToggle.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                isBotRunning = !isBotRunning;
                if (isBotRunning) {
                    btnToggle.setText("STOP");
                    btnToggle.setBackgroundColor(Color.parseColor("#E65100"));
                    setStateText(" RUN|" + getEngineTag() + " ");
                    resetBotTrackingState();
                    handler.post(botRunnable);
                } else {
                    btnToggle.setText("START");
                    btnToggle.setBackgroundColor(Color.parseColor("#4CAF50"));
                    setStateText(" PAUSED|" + getEngineTag() + " ");
                    cancelPondering();
                    handler.removeCallbacks(botRunnable);
                }
            }
        });

        btnSideToggle.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                playAsWhite = !playAsWhite;
                isWaitingForOpponent = false;
                occupancyBeforeOurMove = null;
                lastAttemptedMove = null;
                failedMoveKey = null;
                blacklistedMoves.clear();
                sameMoveRetryCount = 0;
                cancelPondering();
                updateSideButtonUI();
                String sideTag = playAsWhite ? "W" : "B";
                setStateText((isBotRunning ? " SIDE|" : " IDLE|") + sideTag + "|" + getEngineTag() + " ");
            }
        });

        btnClose.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                stopSelf();
            }
        });

        floatView.setOnTouchListener(new View.OnTouchListener() {
            private int initialX, initialY;
            private float initialTouchX, initialTouchY;

            @Override
            public boolean onTouch(View v, MotionEvent event) {
                switch (event.getAction()) {
                    case MotionEvent.ACTION_DOWN:
                        initialX = params.x;
                        initialY = params.y;
                        initialTouchX = event.getRawX();
                        initialTouchY = event.getRawY();
                        return true;
                    case MotionEvent.ACTION_MOVE:
                        params.x = initialX + (int) (event.getRawX() - initialTouchX);
                        params.y = initialY + (int) (event.getRawY() - initialTouchY);
                        windowManager.updateViewLayout(floatView, params);
                        return true;
                }
                return false;
            }
        });
    }

    private String getEngineTag() {
        return chessEngine.isStockfishReady() ? "SF" : "AB";
    }

    private void resetBotTrackingState() {
        cancelPondering();
        chessEngine.resetBoard();
        gameInitialized = false;
        isWaitingForOpponent = false;
        isDispatchingMove = false;
        occupancyBeforeOurMove = null;
        lastAttemptedMove = null;
        failedMoveKey = null;
        blacklistedMoves.clear();
        sameMoveRetryCount = 0;
    }

    private void cancelPondering() {
        ponderCancelled = true;
        precomputedReplies.clear();
    }

    private void setStateText(final String text) {
        if (tvState == null) return;
        if (Looper.myLooper() == Looper.getMainLooper()) {
            tvState.setText(text);
        } else {
            handler.post(new Runnable() {
                @Override
                public void run() {
                    if (tvState != null) tvState.setText(text);
                }
            });
        }
    }

    private void updateSideButtonUI() {
        if (btnSideToggle == null) return;
        if (playAsWhite) {
            btnSideToggle.setText("W");
            btnSideToggle.setBackgroundColor(Color.parseColor("#1976D2"));
        } else {
            btnSideToggle.setText("B");
            btnSideToggle.setBackgroundColor(Color.parseColor("#424242"));
        }
    }

    @Override
    public int onStartCommand(Intent intent, int flags, int startId) {
        if (intent != null && intent.hasExtra("data") && mediaProjection == null) {
            int resultCode = intent.getIntExtra("resultCode", Activity.RESULT_CANCELED);
            Intent data = intent.getParcelableExtra("data");
            MediaProjectionManager mpm =
                    (MediaProjectionManager) getSystemService(MEDIA_PROJECTION_SERVICE);
            if (mpm != null && data != null) {
                mediaProjection = mpm.getMediaProjection(resultCode, data);
                imageReader = ImageReader.newInstance(
                        screenW, screenH, PixelFormat.RGBA_8888, 2);
                virtualDisplay = mediaProjection.createVirtualDisplay(
                        "ChessCapture", screenW, screenH, screenDpi,
                        DisplayManager.VIRTUAL_DISPLAY_FLAG_AUTO_MIRROR,
                        imageReader.getSurface(), null, null);
            }
        }
        return START_STICKY;
    }

    private final Runnable botRunnable = new Runnable() {
        @Override
        public void run() {
            if (!isBotRunning) return;
            if (!isProcessingFrame && !isDispatchingMove) {
                isProcessingFrame = true;
                botExecutor.execute(new Runnable() {
                    @Override
                    public void run() {
                        try {
                            processScreenFrame();
                        } catch (Exception ignored) {
                        } finally {
                            isProcessingFrame = false;
                        }
                    }
                });
            }
            handler.postDelayed(this, LOOP_INTERVAL_MS);
        }
    };

    private Bitmap captureScreenBitmap() {
        if (imageReader != null) {
            Image image = imageReader.acquireLatestImage();
            if (image != null) {
                Image.Plane[] planes = image.getPlanes();
                ByteBuffer buffer = planes[0].getBuffer();
                int pixelStride = planes[0].getPixelStride();
                int rowStride = planes[0].getRowStride();
                int rowPadding = rowStride - pixelStride * screenW;
                Bitmap bitmap = Bitmap.createBitmap(
                        screenW + rowPadding / pixelStride, screenH, Bitmap.Config.ARGB_8888);
                bitmap.copyPixelsFromBuffer(buffer);
                image.close();
                Bitmap cropped = Bitmap.createBitmap(bitmap, 0, 0, screenW, screenH);
                if (cropped != bitmap) {
                    bitmap.recycle();
                }
                if (lastCapturedBmp != null && !lastCapturedBmp.isRecycled()) {
                    lastCapturedBmp.recycle();
                }
                lastCapturedBmp = cropped;
                return lastCapturedBmp.copy(Bitmap.Config.ARGB_8888, false);
            }
        }
        if (lastCapturedBmp != null && !lastCapturedBmp.isRecycled()) {
            return lastCapturedBmp.copy(Bitmap.Config.ARGB_8888, false);
        }
        return null;
    }

    private void processScreenFrame() {
        if (!AutoClickService.isConnected()) {
            setStateText("NO_ACC");
            return;
        }

        Bitmap bmp = captureScreenBitmap();
        if (bmp == null) return;

        if (isGameOverPopupVisible(bmp)) {
            inAdMode = false;
            resetBotTrackingState();
            setStateText(" POPUP ");
            handler.post(new Runnable() {
                @Override
                public void run() {
                    AutoClickService.tap(screenW * 0.58f, screenH * 0.625f);
                }
            });
            lastAdCloseCheckTime = System.currentTimeMillis();
            bmp.recycle();
            return;
        }

        if (isChessBoardVisible(bmp)) {
            inAdMode = false;
            recordChessPackageName();
            playBestChessMove(bmp);
            bmp.recycle();
            return;
        }

        if (!inAdMode) {
            inAdMode = true;
            lastAdCloseCheckTime = System.currentTimeMillis();
        }
        setStateText(" AD ");

        long now = System.currentTimeMillis();
        if (AutoClickService.isRedirectedExternally(chessPackageName)) {
            if (now - lastRedirectRecoveryTime >= REDIRECT_RECOVERY_COOLDOWN_MS) {
                lastRedirectRecoveryTime = now;
                setStateText(" RECOVER ");
                handler.post(new Runnable() {
                    @Override
                    public void run() {
                        AutoClickService.recoverFromExternalRedirect(chessPackageName, null);
                    }
                });
            }
            bmp.recycle();
            return;
        }

        if (now - lastAdCloseCheckTime >= AD_CHECK_INTERVAL_MS) {
            lastAdCloseCheckTime = now;
            setStateText(" AD_SKIP ");
            handler.post(new Runnable() {
                @Override
                public void run() {
                    AutoClickService.recoverFromExternalRedirect(chessPackageName, new Runnable() {
                        @Override
                        public void run() {
                            AutoClickService.dismissAdViaAccessibility(screenW, screenH);
                        }
                    });
                }
            });
        }
        bmp.recycle();
    }

    private void recordChessPackageName() {
        String fg = AutoClickService.getForegroundPackageName();
        if (fg == null || fg.isEmpty()) return;
        if (fg.equals(getPackageName()) || fg.equals("com.android.systemui")) return;
        if (fg.equals("com.android.vending") || fg.contains("browser") || fg.contains("chrome")) return;
        chessPackageName = fg;
    }

    private boolean isGameOverPopupVisible(Bitmap bmp) {
        int btnCenter = bmp.getPixel((int) (screenW * 0.58f), (int) (screenH * 0.625f));
        int btnEdge = bmp.getPixel((int) (screenW * 0.54f), (int) (screenH * 0.625f));
        int overlayBg = bmp.getPixel((int) (screenW * 0.50f), (int) (screenH * 0.44f));
        return isBright(btnCenter, 200) && isDark(btnEdge, 45) && isDark(overlayBg, 70);
    }

    private boolean isChessBoardVisible(Bitmap bmp) {
        if (isGameOverPopupVisible(bmp)) return false;
        int[] ys = {clampY((int) (screenH * 0.47f)), clampY((int) (screenH * 0.53f))};
        for (int y : ys) {
            if (isBoardRowVisible(bmp, y)) {
                return true;
            }
        }
        return false;
    }

    private boolean isBoardRowVisible(Bitmap bmp, int y) {
        int warmWoodCount = 0;
        boolean[] isLight = new boolean[8];
        boolean[] isDarkSq = new boolean[8];
        float[] lum = new float[8];

        for (int c = 0; c < 8; c++) {
            int x = clampX((int) (screenW * (0.08f + c * (0.84f / 7f))));
            int col = bmp.getPixel(x, y);
            int r = Color.red(col);
            int g = Color.green(col);
            int b = Color.blue(col);
            if (r > 55 && r > b + 15) {
                warmWoodCount++;
            }
            isLight[c] = r > 120;
            isDarkSq[c] = r < 110;
            lum[c] = 0.299f * r + 0.587f * g + 0.114f * b;
        }

        if (warmWoodCount < 6) return false;

        int alternations = 0;
        for (int c = 0; c < 7; c++) {
            boolean tanBrownPair = (isLight[c] && isDarkSq[c + 1]) || (isDarkSq[c] && isLight[c + 1]);
            boolean brightnessContrast = Math.abs(lum[c] - lum[c + 1]) >= 22f;
            if (tanBrownPair || brightnessContrast) {
                alternations++;
            }
        }
        return alternations >= 4;
    }

    private void playBestChessMove(Bitmap bmp) {
        if (isDispatchingMove) return;

        final float boardSize = screenW * 0.944f;
        final float boardLeft = screenW * 0.028f;
        final float boardTop = (screenH - boardSize) / 2f;
        final float cellSize = boardSize / 8f;

        // 1. Highlight-safe occupancy + RED last-move highlight detection
        final int[][] occScreen = new int[8][8];
        final boolean[][] redScreen = new boolean[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                occScreen[r][c] = detectSquareColorHighlightSafe(bmp, boardLeft, boardTop, cellSize, r, c);
                redScreen[r][c] = hasRedHighlight(bmp, boardLeft, boardTop, cellSize, r, c);
            }
        }

        boolean isStarting = isStartingBoardOccupancy(occScreen);
        if (isStarting || !gameInitialized) {
            bottomIsWhite = detectBottomIsWhite(occScreen);
        }

        int[][] occEngine = mapScreenToEngineOccupancy(occScreen, bottomIsWhite);
        boolean[][] redEngine = mapScreenToEngineRed(redScreen, bottomIsWhite);

        // 2. Starting board: learn 20x20 templates & reset authoritative chesslib Board
        if (isStarting) {
            learnTemplatesFromStartingBoard(bmp, boardLeft, boardTop, cellSize, bottomIsWhite);
            if (!isWaitingForOpponent) {
                cancelPondering();
                chessEngine.resetBoard();
                gameInitialized = true;
                occupancyBeforeOurMove = null;
                lastAttemptedMove = null;
                failedMoveKey = null;
                blacklistedMoves.clear();
                sameMoveRetryCount = 0;
            }
            if (!playAsWhite) {
                setStateText(" " + getEngineTag() + "|WAIT|WHT ");
                return;
            }
        } else if (!gameInitialized) {
            gameInitialized = repairBoardFromTemplates(bmp, boardLeft, boardTop, cellSize, occScreen);
        }

        String precomputedReplyUci = null;

        // 3. Movement & RED-highlight sync with hard 3000ms SYNCING timeout cap
        if (isWaitingForOpponent && occupancyBeforeOurMove != null && lastAttemptedMove != null) {
            boolean anyChanged = hasAnyOccupancyChanged(occupancyBeforeOurMove, occEngine);
            if (!anyChanged) {
                if (!chessEngine.matchesOccupancy(occEngine)) {
                    chessEngine.undoLastMove();
                }
                cancelPondering();
                isWaitingForOpponent = false;

                String attemptedKey = ChessEngine.coordsToKey(
                        lastAttemptedMove[0], lastAttemptedMove[1],
                        lastAttemptedMove[2], lastAttemptedMove[3]);
                if (attemptedKey.equals(failedMoveKey)) {
                    sameMoveRetryCount++;
                } else {
                    failedMoveKey = attemptedKey;
                    sameMoveRetryCount = 1;
                }

                if (sameMoveRetryCount >= 2) {
                    blacklistedMoves.add(attemptedKey);
                    tapNeutralEmptySquare(occScreen, boardLeft, boardTop, cellSize);
                    sameMoveRetryCount = 0;
                    failedMoveKey = null;
                    lastAttemptedMove = null;
                    occupancyBeforeOurMove = null;
                    setStateText(" " + getEngineTag() + " SKIP " + attemptedKey + " ");
                    return;
                }
            } else {
                sameMoveRetryCount = 0;
                failedMoveKey = null;
                blacklistedMoves.clear();

                if (!chessEngine.matchesOccupancy(occEngine)) {
                    String oppMoveUci = chessEngine.syncAndGetOpponentMove(
                            occEngine, redEngine, !playAsWhite, 0);
                    if (oppMoveUci != null) {
                        isWaitingForOpponent = false;
                        precomputedReplyUci = precomputedReplies.get(oppMoveUci);
                        cancelPondering();
                    } else {
                        long elapsed = System.currentTimeMillis() - ourMoveTimestamp;
                        if (elapsed < SYNC_TIMEOUT_MS) {
                            setStateText(" " + getEngineTag() + "|SYNC|" + (playAsWhite ? "BLK" : "WHT") + " ");
                            return;
                        }
                        String tolMoveUci = chessEngine.syncAndGetOpponentMove(
                                occEngine, redEngine, !playAsWhite, 1);
                        if (tolMoveUci != null) {
                            precomputedReplyUci = precomputedReplies.get(tolMoveUci);
                        }
                        cancelPondering();
                        isWaitingForOpponent = false;
                    }
                } else {
                    long elapsed = System.currentTimeMillis() - ourMoveTimestamp;
                    if (elapsed < SYNC_TIMEOUT_MS) {
                        setStateText(" " + getEngineTag() + "|WAIT|" + (playAsWhite ? "BLK" : "WHT") + " ");
                        return;
                    }
                    cancelPondering();
                    isWaitingForOpponent = false;
                }
            }
        } else if (!chessEngine.matchesOccupancy(occEngine)) {
            String oppMoveUci = chessEngine.syncAndGetOpponentMove(
                    occEngine, redEngine, !playAsWhite, 1);
            if (oppMoveUci != null) {
                precomputedReplyUci = precomputedReplies.get(oppMoveUci);
            }
            cancelPondering();
        }

        // 4. Instant pondered reply OR Depth-12 Stockfish (with AB Quiescence fallback)
        int[] chosenMove = null;
        boolean usedPrecomputed = false;
        if (precomputedReplyUci != null && chessEngine.isMoveLegal(precomputedReplyUci, blacklistedMoves)) {
            chosenMove = ChessEngine.uciToCoords(precomputedReplyUci);
            if (chosenMove != null) {
                usedPrecomputed = true;
            }
        }
        if (chosenMove == null) {
            chosenMove = chessEngine.getBestMove(playAsWhite, blacklistedMoves);
        }

        int expectedSign = playAsWhite ? 1 : -1;
        if (chosenMove != null && occEngine[chosenMove[0]][chosenMove[1]] != expectedSign) {
            repairBoardFromTemplates(bmp, boardLeft, boardTop, cellSize, occScreen);
            chosenMove = chessEngine.getBestMove(playAsWhite, blacklistedMoves);
            usedPrecomputed = false;
        }
        if (chosenMove == null) {
            setStateText(" " + getEngineTag() + "|NO_MOVE ");
            return;
        }

        final int[] move = chosenMove;
        final String moveKey = ChessEngine.coordsToKey(move[0], move[1], move[2], move[3]);
        final boolean useDragFallback = (sameMoveRetryCount == 1 && moveKey.equals(failedMoveKey));

        final int scrFr = bottomIsWhite ? move[0] : (7 - move[0]);
        final int scrFc = bottomIsWhite ? move[1] : (7 - move[1]);
        final int scrTr = bottomIsWhite ? move[2] : (7 - move[2]);
        final int scrTc = bottomIsWhite ? move[3] : (7 - move[3]);

        final float fromX = boardLeft + (scrFc + 0.5f) * cellSize;
        final float fromY = boardTop + (scrFr + 0.5f) * cellSize;
        final float toX = boardLeft + (scrTc + 0.5f) * cellSize;
        final float toY = boardTop + (scrTr + 0.5f) * cellSize;

        occupancyBeforeOurMove = copyGrid(occEngine);
        lastAttemptedMove = move;
        if (!useDragFallback) {
            failedMoveKey = moveKey;
        }
        isDispatchingMove = true;

        String modeTag = usedPrecomputed ? "FAST " : (useDragFallback ? "DRAG " : "MOVE ");
        setStateText(" " + getEngineTag() + " " + modeTag + scrFr + scrFc + "-" + scrTr + scrTc + " ");

        handler.post(new Runnable() {
            @Override
            public void run() {
                if (useDragFallback) {
                    tapNeutralEmptySquareDirect(occScreen, boardLeft, boardTop, cellSize);
                    handler.postDelayed(new Runnable() {
                        @Override
                        public void run() {
                            AutoClickService.drag(fromX, fromY, toX, toY);
                            onOurMoveDispatched(move);
                        }
                    }, 250);
                } else {
                    AutoClickService.tap(fromX, fromY);
                    // Wait 220ms and verify BLUE legal-move highlight on destination square
                    handler.postDelayed(new Runnable() {
                        @Override
                        public void run() {
                            Bitmap checkBmp = captureScreenBitmap();
                            if (checkBmp != null) {
                                boolean toBlue = hasBlueHighlight(
                                        checkBmp, boardLeft, boardTop, cellSize, scrTr, scrTc);
                                boolean otherBlue = hasAnyOtherBlueHighlight(
                                        checkBmp, boardLeft, boardTop, cellSize, scrTr, scrTc);
                                if (!toBlue && otherBlue) {
                                    // Out of sync: deselect, repair FEN from 12 learned templates + occupancy
                                    tapNeutralEmptySquareDirect(occScreen, boardLeft, boardTop, cellSize);
                                    cancelPondering();
                                    isWaitingForOpponent = false;
                                    lastAttemptedMove = null;
                                    occupancyBeforeOurMove = null;
                                    setStateText(" " + getEngineTag() + " RESYNC ");
                                    final Bitmap repairBmp = checkBmp;
                                    botExecutor.execute(new Runnable() {
                                        @Override
                                        public void run() {
                                            try {
                                                repairBoardFromFreshBitmap(
                                                        repairBmp, boardLeft, boardTop, cellSize);
                                            } finally {
                                                repairBmp.recycle();
                                                isDispatchingMove = false;
                                            }
                                        }
                                    });
                                    return;
                                }
                                checkBmp.recycle();
                            }

                            handler.postDelayed(new Runnable() {
                                @Override
                                public void run() {
                                    AutoClickService.tap(toX, toY);
                                    onOurMoveDispatched(move);
                                }
                            }, 230);
                        }
                    }, 220);
                }
            }
        });
    }

    private void onOurMoveDispatched(int[] move) {
        chessEngine.applyMove(move[0], move[1], move[2], move[3]);
        isWaitingForOpponent = true;
        ourMoveTimestamp = System.currentTimeMillis();
        isDispatchingMove = false;
        startPonderingReplies(chessEngine.getBoardClone(), playAsWhite);
    }

    private void startPonderingReplies(final Board postMoveBoard, final boolean ourSideWhite) {
        cancelPondering();
        ponderCancelled = false;
        ponderExecutor.execute(new Runnable() {
            @Override
            public void run() {
                List<Move> likelyOppMoves = chessEngine.getTopLikelyOpponentMoves(postMoveBoard, 8);
                for (Move oppMove : likelyOppMoves) {
                    if (ponderCancelled || !isBotRunning || !isWaitingForOpponent) {
                        return;
                    }
                    Board b = postMoveBoard.clone();
                    b.setEnableEvents(false);
                    if (!b.doMove(oppMove, false)) continue;
                    String replyUci = chessEngine.computeFastPonderReply(b, ourSideWhite);
                    if (replyUci != null && !ponderCancelled) {
                        precomputedReplies.put(
                                oppMove.toString().toLowerCase(Locale.US), replyUci);
                    }
                }
            }
        });
    }

    private boolean repairBoardFromFreshBitmap(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize) {
        int[][] freshOcc = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                freshOcc[r][c] = detectSquareColorHighlightSafe(bmp, boardLeft, boardTop, cellSize, r, c);
            }
        }
        return repairBoardFromTemplates(bmp, boardLeft, boardTop, cellSize, freshOcc);
    }

    private boolean repairBoardFromTemplates(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int[][] occScreen) {
        if (templatesLearned) {
            int[][] detectedPieces = new int[8][8];
            for (int sr = 0; sr < 8; sr++) {
                for (int sc = 0; sc < 8; sc++) {
                    int er = bottomIsWhite ? sr : (7 - sr);
                    int ec = bottomIsWhite ? sc : (7 - sc);
                    if (occScreen[sr][sc] == 0) {
                        detectedPieces[er][ec] = 0;
                    } else {
                        detectedPieces[er][ec] = classifyPieceFromTemplate(
                                bmp, boardLeft, boardTop, cellSize, sr, sc, occScreen[sr][sc]);
                    }
                }
            }
            return chessEngine.setBoardFromDetectedPieces(detectedPieces, playAsWhite);
        }
        int[][] occEngine = mapScreenToEngineOccupancy(occScreen, bottomIsWhite);
        return chessEngine.setBoardFromOccupancyFallback(occEngine, playAsWhite);
    }

    /**
     * Checks corners and edge of cell (r, c) for the game's RED last-move highlight.
     */
    private boolean hasRedHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c) {
        float[][] offsets = {
                {0.12f, 0.12f}, {0.88f, 0.12f}, {0.12f, 0.88f}, {0.88f, 0.88f}, {0.50f, 0.10f}
        };
        int hits = 0;
        for (float[] off : offsets) {
            int px = clampX((int) (boardLeft + (c + off[0]) * cellSize));
            int py = clampY((int) (boardTop + (r + off[1]) * cellSize));
            if (isRedHighlightPixel(bmp.getPixel(px, py))) {
                hits++;
            }
        }
        return hits >= 2;
    }

    /**
     * Checks center & corners of cell (r, c) for the game's BLUE legal-move highlight.
     */
    private boolean hasBlueHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c) {
        float[][] offsets = {
                {0.50f, 0.50f}, {0.50f, 0.36f}, {0.50f, 0.64f},
                {0.12f, 0.12f}, {0.88f, 0.12f}, {0.12f, 0.88f}, {0.88f, 0.88f}
        };
        int hits = 0;
        for (float[] off : offsets) {
            int px = clampX((int) (boardLeft + (c + off[0]) * cellSize));
            int py = clampY((int) (boardTop + (r + off[1]) * cellSize));
            if (isBlueHighlightPixel(bmp.getPixel(px, py))) {
                hits++;
            }
        }
        return hits >= 2;
    }

    private boolean hasAnyOtherBlueHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int skipR, int skipC) {
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (r == skipR && c == skipC) continue;
                if (hasBlueHighlight(bmp, boardLeft, boardTop, cellSize, r, c)) {
                    return true;
                }
            }
        }
        return false;
    }

    private boolean isRedHighlightPixel(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r > g + 35 && r > b + 35
                && (r > 2.0f * g || (r > 130 && (r - g) > 85 && (g - b) < 38));
    }

    private boolean isBlueHighlightPixel(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return b > r + 20 && b > g + 10;
    }

    /**
     * Samples a tight 3x3 cross in the inner 30% of cell (r, c), ignoring red/blue highlights.
     */
    private int detectSquareColorHighlightSafe(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c) {
        float cx = boardLeft + (c + 0.5f) * cellSize;
        float cy = boardTop + (r + 0.5f) * cellSize;
        float step = cellSize * 0.09f;

        int wp = 0;
        int bp = 0;
        for (int dy = -1; dy <= 1; dy++) {
            int py = clampY((int) (cy + dy * step));
            for (int dx = -1; dx <= 1; dx++) {
                int px = clampX((int) (cx + dx * step));
                int col = bmp.getPixel(px, py);
                int weight = (dx == 0 && dy == 0) ? 2 : 1;
                if (isWhitePiecePixel(col)) wp += weight;
                else if (isBlackPiecePixel(col)) bp += weight;
            }
        }
        if (wp >= 2 && wp > bp) return 1;
        if (bp >= 2 && bp > wp) return -1;
        return 0;
    }

    private void learnTemplatesFromStartingBoard(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, boolean isBottomWhite) {
        int[][] whiteSums = new int[7][TEMPLATE_SIZE];
        int[][] blackSums = new int[7][TEMPLATE_SIZE];
        int[] whiteCounts = new int[7];
        int[] blackCounts = new int[7];

        for (int sr = 0; sr < 8; sr++) {
            for (int sc = 0; sc < 8; sc++) {
                int er = isBottomWhite ? sr : (7 - sr);
                int ec = isBottomWhite ? sc : (7 - sc);
                int piece = STARTING_BOARD[er][ec];
                if (piece == 0) continue;
                int type = Math.abs(piece);
                int color = piece > 0 ? 1 : -1;
                int[] sil = extractPieceSilhouette(bmp, boardLeft, boardTop, cellSize, sr, sc, color);
                if (color > 0) {
                    whiteCounts[type]++;
                    for (int i = 0; i < TEMPLATE_SIZE; i++) whiteSums[type][i] += sil[i];
                } else {
                    blackCounts[type]++;
                    for (int i = 0; i < TEMPLATE_SIZE; i++) blackSums[type][i] += sil[i];
                }
            }
        }

        for (int type = 1; type <= 6; type++) {
            if (whiteCounts[type] > 0) {
                int thresh = (whiteCounts[type] + 1) / 2;
                for (int i = 0; i < TEMPLATE_SIZE; i++) {
                    whiteTemplates[type][i] = (whiteSums[type][i] >= thresh) ? 1 : 0;
                }
            }
            if (blackCounts[type] > 0) {
                int thresh = (blackCounts[type] + 1) / 2;
                for (int i = 0; i < TEMPLATE_SIZE; i++) {
                    blackTemplates[type][i] = (blackSums[type][i] >= thresh) ? 1 : 0;
                }
            }
        }
        templatesLearned = true;
        saveTemplatesToPrefs();
    }

    private int[] extractPieceSilhouette(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c, int color) {
        final int scanDim = 24;
        int[][] raw = new int[scanDim][scanDim];
        float x0 = boardLeft + (c + 0.10f) * cellSize;
        float y0 = boardTop + (r + 0.10f) * cellSize;
        float span = cellSize * 0.80f;

        int sumX = 0, sumY = 0, count = 0;
        for (int sy = 0; sy < scanDim; sy++) {
            int py = clampY((int) (y0 + (sy + 0.5f) * span / scanDim));
            for (int sx = 0; sx < scanDim; sx++) {
                int px = clampX((int) (x0 + (sx + 0.5f) * span / scanDim));
                int col = bmp.getPixel(px, py);
                boolean hit = (color > 0)
                        ? (isWhitePiecePixel(col) || isBlackPiecePixel(col))
                        : (isBlackPiecePixel(col) || isWhiteOutlinePixel(col));
                if (hit) {
                    raw[sy][sx] = 1;
                    sumX += sx;
                    sumY += sy;
                    count++;
                }
            }
        }

        int[] out = new int[TEMPLATE_SIZE];
        if (count == 0) return out;

        float cx = (float) sumX / count;
        float cy = (float) sumY / count;
        float scale = (float) scanDim / TEMPLATE_DIM;

        for (int ty = 0; ty < TEMPLATE_DIM; ty++) {
            int sy = Math.round(cy + (ty - (TEMPLATE_DIM - 1) / 2f) * scale);
            if (sy < 0 || sy >= scanDim) continue;
            for (int tx = 0; tx < TEMPLATE_DIM; tx++) {
                int sx = Math.round(cx + (tx - (TEMPLATE_DIM - 1) / 2f) * scale);
                if (sx >= 0 && sx < scanDim) {
                    out[ty * TEMPLATE_DIM + tx] = raw[sy][sx];
                }
            }
        }
        return out;
    }

    private int classifyPieceFromTemplate(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c, int color) {
        int[] sil = extractPieceSilhouette(bmp, boardLeft, boardTop, cellSize, r, c, color);
        int[][] templates = (color > 0) ? whiteTemplates : blackTemplates;

        int bestType = 1;
        float bestIoU = -1f;
        for (int type = 1; type <= 6; type++) {
            int intersection = 0;
            int union = 0;
            for (int i = 0; i < TEMPLATE_SIZE; i++) {
                int a = sil[i];
                int b = templates[type][i];
                if (a == 1 && b == 1) intersection++;
                if (a == 1 || b == 1) union++;
            }
            float iou = (union == 0) ? 0f : ((float) intersection / union);
            if (iou > bestIoU) {
                bestIoU = iou;
                bestType = type;
            }
        }
        return color * bestType;
    }

    private void saveTemplatesToPrefs() {
        SharedPreferences prefs = getSharedPreferences(PREFS_NAME, MODE_PRIVATE);
        SharedPreferences.Editor editor = prefs.edit();
        for (int id : PIECE_IDS) {
            int type = Math.abs(id);
            int[] tpl = (id > 0) ? whiteTemplates[type] : blackTemplates[type];
            StringBuilder sb = new StringBuilder(TEMPLATE_SIZE);
            for (int bit : tpl) sb.append(bit == 1 ? '1' : '0');
            editor.putString("tpl20_" + id, sb.toString());
        }
        editor.putBoolean("learned_v2", true);
        editor.apply();
    }

    private void loadTemplatesFromPrefs() {
        SharedPreferences prefs = getSharedPreferences(PREFS_NAME, MODE_PRIVATE);
        if (!prefs.getBoolean("learned_v2", false)) {
            templatesLearned = false;
            return;
        }
        for (int id : PIECE_IDS) {
            String s = prefs.getString("tpl20_" + id, null);
            if (s == null || s.length() != TEMPLATE_SIZE) {
                templatesLearned = false;
                return;
            }
            int type = Math.abs(id);
            int[] tpl = (id > 0) ? whiteTemplates[type] : blackTemplates[type];
            for (int i = 0; i < TEMPLATE_SIZE; i++) {
                tpl[i] = (s.charAt(i) == '1') ? 1 : 0;
            }
        }
        templatesLearned = true;
    }

    private void tapNeutralEmptySquare(
            int[][] occScreen, float boardLeft, float boardTop, float cellSize) {
        final float[] pt = findNeutralEmptySquareCoords(occScreen, boardLeft, boardTop, cellSize);
        handler.post(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(pt[0], pt[1]);
            }
        });
    }

    private void tapNeutralEmptySquareDirect(
            int[][] occScreen, float boardLeft, float boardTop, float cellSize) {
        float[] pt = findNeutralEmptySquareCoords(occScreen, boardLeft, boardTop, cellSize);
        AutoClickService.tap(pt[0], pt[1]);
    }

    private float[] findNeutralEmptySquareCoords(
            int[][] occScreen, float boardLeft, float boardTop, float cellSize) {
        int targetR = -1, targetC = -1;
        int[] prefRows = {3, 4, 2, 5, 1, 6, 0, 7};
        for (int r : prefRows) {
            for (int c = 0; c < 8; c++) {
                if (occScreen[r][c] == 0) {
                    targetR = r;
                    targetC = c;
                    break;
                }
            }
            if (targetR != -1) break;
        }
        if (targetR == -1) {
            targetR = 3;
            targetC = 3;
        }
        return new float[]{
                boardLeft + (targetC + 0.5f) * cellSize,
                boardTop + (targetR + 0.5f) * cellSize
        };
    }

    private boolean hasAnyOccupancyChanged(int[][] prevOcc, int[][] curOcc) {
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (prevOcc[r][c] != curOcc[r][c]) return true;
            }
        }
        return false;
    }

    private int[][] mapScreenToEngineOccupancy(int[][] occScreen, boolean isBottomWhite) {
        int[][] occEngine = new int[8][8];
        for (int sr = 0; sr < 8; sr++) {
            for (int sc = 0; sc < 8; sc++) {
                int er = isBottomWhite ? sr : (7 - sr);
                int ec = isBottomWhite ? sc : (7 - sc);
                occEngine[er][ec] = occScreen[sr][sc];
            }
        }
        return occEngine;
    }

    private boolean[][] mapScreenToEngineRed(boolean[][] redScreen, boolean isBottomWhite) {
        boolean[][] redEngine = new boolean[8][8];
        for (int sr = 0; sr < 8; sr++) {
            for (int sc = 0; sc < 8; sc++) {
                int er = isBottomWhite ? sr : (7 - sr);
                int ec = isBottomWhite ? sc : (7 - sc);
                redEngine[er][ec] = redScreen[sr][sc];
            }
        }
        return redEngine;
    }

    private int[][] copyGrid(int[][] src) {
        int[][] copy = new int[8][8];
        for (int r = 0; r < 8; r++) {
            System.arraycopy(src[r], 0, copy[r], 0, 8);
        }
        return copy;
    }

    private boolean detectBottomIsWhite(int[][] occ) {
        int botWhite = 0, botBlack = 0, topWhite = 0, topBlack = 0;
        for (int r = 0; r <= 1; r++) {
            for (int c = 0; c < 8; c++) {
                if (occ[r][c] > 0) topWhite++;
                else if (occ[r][c] < 0) topBlack++;
            }
        }
        for (int r = 6; r <= 7; r++) {
            for (int c = 0; c < 8; c++) {
                if (occ[r][c] > 0) botWhite++;
                else if (occ[r][c] < 0) botBlack++;
            }
        }
        if (botWhite > botBlack && botWhite >= 4) return true;
        if (botBlack > botWhite && botBlack >= 4) return false;
        if (topBlack > topWhite && topBlack >= 4) return true;
        if (topWhite > topBlack && topWhite >= 4) return false;
        return playAsWhite;
    }

    private boolean isStartingBoardOccupancy(int[][] occ) {
        int topBlack = 0, topWhite = 0, botBlack = 0, botWhite = 0, midNonZero = 0;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int v = occ[r][c];
                if (r <= 1) {
                    if (v < 0) topBlack++;
                    else if (v > 0) topWhite++;
                } else if (r >= 6) {
                    if (v > 0) botWhite++;
                    else if (v < 0) botBlack++;
                } else if (v != 0) {
                    midNonZero++;
                }
            }
        }
        if (midNonZero > 2) return false;
        return (topBlack >= 12 && botWhite >= 12) || (topWhite >= 12 && botBlack >= 12);
    }

    private boolean isWhitePiecePixel(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r > 180 && g > 170 && b > 150 && Math.abs(r - b) < 45;
    }

    private boolean isWhiteOutlinePixel(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r > 210 && g > 210 && b > 210 && Math.abs(r - b) <= 18;
    }

    private boolean isBlackPiecePixel(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r < 45 && g < 45 && b < 45 && Math.abs(r - b) <= 12;
    }

    private int clampX(int x) {
        return Math.max(0, Math.min(screenW - 1, x));
    }

    private int clampY(int y) {
        return Math.max(0, Math.min(screenH - 1, y));
    }

    private boolean isBright(int c, int t) {
        return Color.red(c) > t && Color.green(c) > t && Color.blue(c) > t;
    }

    private boolean isDark(int c, int t) {
        return Color.red(c) < t && Color.green(c) < t && Color.blue(c) < t;
    }

    @Override
    public void onDestroy() {
        super.onDestroy();
        isBotRunning = false;
        cancelPondering();
        handler.removeCallbacks(botRunnable);
        chessEngine.destroy();
        botExecutor.shutdownNow();
        ponderExecutor.shutdownNow();
        if (floatView != null && windowManager != null) windowManager.removeView(floatView);
        if (virtualDisplay != null) virtualDisplay.release();
        if (imageReader != null) imageReader.close();
        if (mediaProjection != null) mediaProjection.stop();
        if (lastCapturedBmp != null && !lastCapturedBmp.isRecycled()) {
            lastCapturedBmp.recycle();
            lastCapturedBmp = null;
        }
        if (wakeLock != null && wakeLock.isHeld()) wakeLock.release();
    }

    @Override
    public IBinder onBind(Intent intent) {
        return null;
    }
}
