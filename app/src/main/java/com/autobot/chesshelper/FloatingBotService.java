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
import java.nio.ByteBuffer;

public class FloatingBotService extends Service {
    private static final String CHANNEL_ID = "ChessBotChannel";
    private static final String PREFS_NAME = "ChessBotTemplates";
    private static final long AD_CHECK_INTERVAL_MS = 120000L; // 2 minutes
    private static final long LOOP_INTERVAL_MS = 1800L;
    private static final long OPPONENT_WAIT_TIMEOUT_MS = 4000L;

    private static final int TEMPLATE_DIM = 16;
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
    private TextView tvState;

    private MediaProjection mediaProjection;
    private VirtualDisplay virtualDisplay;
    private ImageReader imageReader;
    private PowerManager.WakeLock wakeLock;

    private int screenW, screenH, screenDpi;
    private boolean isBotRunning = false;
    private boolean inAdMode = false;
    private boolean isWaitingForOpponent = false;
    private boolean isDispatchingMove = false;
    private boolean templatesLearned = false;
    private long lastAdCloseCheckTime = 0L;
    private long ourMoveTimestamp = 0L;

    private int[][] lastBoardAfterOurMove = null;
    private Bitmap lastCapturedBmp = null;
    private final int[][] whiteTemplates = new int[7][TEMPLATE_SIZE];
    private final int[][] blackTemplates = new int[7][TEMPLATE_SIZE];

    private final Handler handler = new Handler(Looper.getMainLooper());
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
        tvState = floatView.findViewById(R.id.tv_float_state);
        Button btnClose = floatView.findViewById(R.id.btn_close_float);
        tvState.setText(templatesLearned ? " IDLE|LEARNED " : " IDLE ");

        btnToggle.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                isBotRunning = !isBotRunning;
                if (isBotRunning) {
                    btnToggle.setText("STOP");
                    btnToggle.setBackgroundColor(Color.parseColor("#E65100"));
                    tvState.setText(templatesLearned ? " RUN|LEARNED " : " RUN|NO_TPL ");
                    chessEngine.resetBoard();
                    isWaitingForOpponent = false;
                    isDispatchingMove = false;
                    lastBoardAfterOurMove = null;
                    handler.post(botRunnable);
                } else {
                    btnToggle.setText("START");
                    btnToggle.setBackgroundColor(Color.parseColor("#4CAF50"));
                    tvState.setText(templatesLearned ? " PAUSED|LEARNED " : " PAUSED ");
                    handler.removeCallbacks(botRunnable);
                }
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
            try {
                processScreenFrame();
            } catch (Exception ignored) {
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
            tvState.setText("NO_ACC");
            return;
        }

        Bitmap bmp = captureScreenBitmap();
        if (bmp == null) return;

        if (isGameOverPopupVisible(bmp)) {
            inAdMode = false;
            isWaitingForOpponent = false;
            isDispatchingMove = false;
            lastBoardAfterOurMove = null;
            tvState.setText(templatesLearned ? " POPUP|LEARNED " : " POPUP ");
            AutoClickService.tap(screenW * 0.58f, screenH * 0.625f);
            chessEngine.resetBoard();
            lastAdCloseCheckTime = System.currentTimeMillis();
            bmp.recycle();
            return;
        }

        if (isChessBoardVisible(bmp)) {
            inAdMode = false;
            float[] bounds = detectBoardBounds(bmp);
            playBestChessMove(bmp, bounds);
            bmp.recycle();
            return;
        }

        if (!inAdMode) {
            inAdMode = true;
            lastAdCloseCheckTime = System.currentTimeMillis();
        }
        tvState.setText(templatesLearned ? " AD|LEARNED " : " AD ");
        long now = System.currentTimeMillis();
        if (now - lastAdCloseCheckTime >= AD_CHECK_INTERVAL_MS) {
            lastAdCloseCheckTime = now;
            closeRewardAd();
        }
        bmp.recycle();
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

    private boolean isGameOverPopupVisible(Bitmap bmp) {
        int btnCenter = bmp.getPixel((int) (screenW * 0.58f), (int) (screenH * 0.625f));
        int btnEdge = bmp.getPixel((int) (screenW * 0.54f), (int) (screenH * 0.625f));
        int overlayBg = bmp.getPixel((int) (screenW * 0.50f), (int) (screenH * 0.44f));
        return isBright(btnCenter, 200) && isDark(btnEdge, 45) && isDark(overlayBg, 70);
    }

    /**
     * Scans vertical and horizontal strips for the wooden board edges and refines
     * the bounding box using alternating light/dark 8x8 square grid transitions.
     * Returns {boardLeft, boardTop, boardRight, boardBottom}, or null if no board is visible.
     */
    private float[] detectBoardBounds(Bitmap bmp) {
        int minY = (int) (screenH * 0.08f);
        int maxY = (int) (screenH * 0.94f);
        int[] sampleXs = {
                (int) (screenW * 0.14f), (int) (screenW * 0.26f),
                (int) (screenW * 0.38f), (int) (screenW * 0.50f),
                (int) (screenW * 0.62f), (int) (screenW * 0.74f),
                (int) (screenW * 0.86f)
        };

        int maxGapV = Math.max(16, (int) (screenW * 0.04f));
        int bestTop = -1, bestBottom = -1, bestVLen = 0;
        int curTop = -1, curLastWood = -1;

        for (int y = minY; y < maxY; y += 2) {
            boolean hasWood = false;
            for (int x : sampleXs) {
                if (isWoodColor(bmp.getPixel(x, y))) {
                    hasWood = true;
                    break;
                }
            }
            if (hasWood) {
                if (curTop == -1) curTop = y;
                curLastWood = y;
                int len = curLastWood - curTop;
                if (len > bestVLen) {
                    bestVLen = len;
                    bestTop = curTop;
                    bestBottom = curLastWood;
                }
            } else if (curTop != -1 && (y - curLastWood) > maxGapV) {
                curTop = -1;
            }
        }

        if (bestVLen < screenW * 0.65f) {
            return null;
        }

        int yMid = (bestTop + bestBottom) / 2;
        int dy = (int) (bestVLen * 0.14f);
        int[] sampleYs = {
                Math.max(0, yMid - dy),
                yMid,
                Math.min(screenH - 1, yMid + dy)
        };

        int maxGapH = Math.max(12, (int) (screenW * 0.03f));
        int bestLeft = -1, bestRight = -1, bestHLen = 0;
        int curLeft = -1, curLastWoodX = -1;

        for (int x = 0; x < screenW; x += 2) {
            boolean hasWood = false;
            for (int y : sampleYs) {
                if (isWoodColor(bmp.getPixel(x, y))) {
                    hasWood = true;
                    break;
                }
            }
            if (hasWood) {
                if (curLeft == -1) curLeft = x;
                curLastWoodX = x;
                int len = curLastWoodX - curLeft;
                if (len > bestHLen) {
                    bestHLen = len;
                    bestLeft = curLeft;
                    bestRight = curLastWoodX;
                }
            } else if (curLeft != -1 && (x - curLastWoodX) > maxGapH) {
                curLeft = -1;
            }
        }

        if (bestHLen < screenW * 0.65f) {
            return null;
        }

        // Refine to the exact 8x8 square grid using alternating square luminance contrast
        float bestScore = Float.NEGATIVE_INFINITY;
        float refinedLeft = bestLeft;
        float refinedTop = (bestTop + bestBottom - bestHLen) / 2f;
        float refinedSize = bestHLen;

        float centerTopBase = (bestTop + bestBottom - bestHLen) / 2f;
        float maxInset = bestHLen * 0.05f;
        float maxShiftY = Math.max(bestVLen * 0.05f, Math.abs(bestVLen - bestHLen) * 0.55f);

        for (int i = 0; i <= 6; i++) {
            float inset = (maxInset * i) / 6f;
            float candLeft = bestLeft + inset;
            float candSize = bestHLen - 2f * inset;
            if (candSize < screenW * 0.65f) continue;

            for (int j = -4; j <= 4; j++) {
                float candTop = centerTopBase + (maxShiftY * j) / 4f;
                if (candTop < 0 || candTop + candSize >= screenH) continue;

                float score = scoreGridAlternation(bmp, candLeft, candTop, candSize);
                if (score > bestScore) {
                    bestScore = score;
                    refinedLeft = candLeft;
                    refinedTop = candTop;
                    refinedSize = candSize;
                }
            }
        }

        if (bestScore < 12f) {
            // Confirm this is not an unrelated screen if grid alternation is absent
            return null;
        }

        return new float[]{
                refinedLeft,
                refinedTop,
                refinedLeft + refinedSize,
                refinedTop + refinedSize
        };
    }

    private float scoreGridAlternation(Bitmap bmp, float left, float top, float size) {
        float cell = size / 8f;
        float evenSum = 0f, oddSum = 0f;
        int evenCount = 0, oddCount = 0;

        for (int r = 2; r <= 5; r++) {
            for (int c = 0; c < 8; c++) {
                int cx = clampX((int) (left + (c + 0.5f) * cell));
                int cy = clampY((int) (top + (r + 0.5f) * cell));
                int px = clampX((int) (left + (c + 0.25f) * cell));
                int py = clampY((int) (top + (r + 0.25f) * cell));
                int col = isWhitePiecePixel(bmp.getPixel(cx, cy)) || isBlackPiecePixel(bmp.getPixel(cx, cy))
                        ? bmp.getPixel(px, py)
                        : bmp.getPixel(cx, cy);
                float lum = 0.299f * Color.red(col) + 0.587f * Color.green(col) + 0.114f * Color.blue(col);
                if (((r + c) & 1) == 0) {
                    evenSum += lum;
                    evenCount++;
                } else {
                    oddSum += lum;
                    oddCount++;
                }
            }
        }
        if (evenCount == 0 || oddCount == 0) return 0f;
        return (evenSum / evenCount) - (oddSum / oddCount);
    }

    private float[] getFallbackBoardBounds() {
        float boardSize = screenW * 0.945f;
        float boardLeft = (screenW - boardSize) / 2f;
        float boardTop = (screenH - boardSize) / 2f;
        return new float[]{boardLeft, boardTop, boardLeft + boardSize, boardTop + boardSize};
    }

    private boolean isWoodColor(int col) {
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r > 55 && (r > g + 10) && (r > b + 15);
    }

    private void closeRewardAd() {
        AutoClickService.tap(screenW * 0.93f, screenH * 0.06f);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(screenW * 0.07f, screenH * 0.06f);
            }
        }, 700);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(screenW * 0.92f, screenH * 0.10f);
            }
        }, 1400);
    }

    private void playBestChessMove(Bitmap bmp, float[] bounds) {
        if (isDispatchingMove) return;
        if (bounds == null) bounds = getFallbackBoardBounds();

        float boardLeft = bounds[0];
        float boardTop = bounds[1];
        float cellSize = (bounds[2] - bounds[0]) / 8f;

        // 1. Detect color occupancy (1 = White, -1 = Black, 0 = Empty)
        int[][] occupancy = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                occupancy[r][c] = detectSquareColor(bmp, boardLeft, boardTop, cellSize, r, c);
            }
        }

        // 2. If starting board detected, learn 16x16 piece silhouette templates
        if (isStartingBoardOccupancy(occupancy)) {
            learnTemplatesFromStartingBoard(bmp, boardLeft, boardTop, cellSize);
            chessEngine.resetBoard();
            isWaitingForOpponent = false;
            lastBoardAfterOurMove = null;
        }

        if (!templatesLearned) {
            tvState.setText(" PLAY|NO_TPL ");
            return;
        }

        // 3. Classify all 64 squares using the learned 16x16 templates
        int[][] detectedBoard = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (occupancy[r][c] == 0) {
                    detectedBoard[r][c] = 0;
                } else {
                    detectedBoard[r][c] = classifyPieceFromTemplate(
                            bmp, boardLeft, boardTop, cellSize, r, c, occupancy[r][c]);
                }
            }
        }

        // 4. Wait until opponent AI moves (or 4-second timeout fallback) to prevent double-moves
        if (isWaitingForOpponent && lastBoardAfterOurMove != null) {
            boolean opponentMoved = hasOpponentMoved(lastBoardAfterOurMove, detectedBoard);
            boolean timedOut = (System.currentTimeMillis() - ourMoveTimestamp) >= OPPONENT_WAIT_TIMEOUT_MS;
            if (!opponentMoved && !timedOut) {
                tvState.setText(" LEARNED|BLK ");
                return;
            }
            isWaitingForOpponent = false;
        }

        tvState.setText(" LEARNED|WHT ");
        chessEngine.setBoard(detectedBoard);
        final int[] move = chessEngine.getBestMoveForWhite(3);
        if (move == null) return;

        final float fromX = boardLeft + (move[1] + 0.5f) * cellSize;
        final float fromY = boardTop + (move[0] + 0.5f) * cellSize;
        final float toX = boardLeft + (move[3] + 0.5f) * cellSize;
        final float toY = boardTop + (move[2] + 0.5f) * cellSize;

        isDispatchingMove = true;
        tvState.setText(" MOVE " + move[0] + move[1] + "-" + move[2] + move[3] + " ");
        AutoClickService.tap(fromX, fromY);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(toX, toY);
                chessEngine.applyMove(move[0], move[1], move[2], move[3]);
                lastBoardAfterOurMove = chessEngine.getBoardCopy();
                isWaitingForOpponent = true;
                ourMoveTimestamp = System.currentTimeMillis();
                isDispatchingMove = false;
            }
        }, 380);
    }

    private boolean hasOpponentMoved(int[][] expectedAfterOurMove, int[][] currentDetected) {
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                boolean wasBlack = expectedAfterOurMove[r][c] < 0;
                boolean isBlack = currentDetected[r][c] < 0;
                if (wasBlack != isBlack) {
                    return true;
                }
            }
        }
        return false;
    }

    private int detectSquareColor(Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c) {
        int whitePixels = 0;
        int blackPixels = 0;
        float x0 = boardLeft + (c + 0.14f) * cellSize;
        float y0 = boardTop + (r + 0.14f) * cellSize;
        float span = cellSize * 0.72f;

        for (int sy = 0; sy < 8; sy++) {
            int py = clampY((int) (y0 + (sy + 0.5f) * span / 8f));
            for (int sx = 0; sx < 8; sx++) {
                int px = clampX((int) (x0 + (sx + 0.5f) * span / 8f));
                int col = bmp.getPixel(px, py);
                if (isWhitePiecePixel(col)) whitePixels++;
                else if (isBlackPiecePixel(col)) blackPixels++;
            }
        }
        if (whitePixels >= 5 && whitePixels > blackPixels) return 1;
        if (blackPixels >= 5 && blackPixels > whitePixels) return -1;
        return 0;
    }

    private boolean isStartingBoardOccupancy(int[][] occ) {
        for (int r = 0; r < 8; r++) {
            int expectedColor = (r <= 1) ? -1 : (r >= 6 ? 1 : 0);
            for (int c = 0; c < 8; c++) {
                if (occ[r][c] != expectedColor) return false;
            }
        }
        return true;
    }

    private void learnTemplatesFromStartingBoard(Bitmap bmp, float boardLeft, float boardTop, float cellSize) {
        int[][] whiteSums = new int[7][TEMPLATE_SIZE];
        int[][] blackSums = new int[7][TEMPLATE_SIZE];
        int[] whiteCounts = new int[7];
        int[] blackCounts = new int[7];

        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int piece = STARTING_BOARD[r][c];
                if (piece == 0) continue;
                int type = Math.abs(piece);
                int color = piece > 0 ? 1 : -1;
                int[] sil = extractPieceSilhouette(bmp, boardLeft, boardTop, cellSize, r, c, color);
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

    /**
     * Extracts a centroid-centered 16x16 normalized binary silhouette for a piece inside square (r, c).
     */
    private int[] extractPieceSilhouette(
            Bitmap bmp, float boardLeft, float boardTop, float cellSize, int r, int c, int color) {
        final int scanDim = 20;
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
                boolean hit = (color > 0) ? isWhitePiecePixel(col) : isBlackPiecePixel(col);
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

        // Center the silhouette at (8, 8) inside the 16x16 grid while preserving relative piece scale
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
            editor.putString("tpl_" + id, sb.toString());
        }
        editor.putBoolean("learned", true);
        editor.apply();
    }

    private void loadTemplatesFromPrefs() {
        SharedPreferences prefs = getSharedPreferences(PREFS_NAME, MODE_PRIVATE);
        if (!prefs.getBoolean("learned", false)) {
            templatesLearned = false;
            return;
        }
        for (int id : PIECE_IDS) {
            String s = prefs.getString("tpl_" + id, null);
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

    private boolean isWhitePiecePixel(int col) {
        return Color.red(col) > 185 && Color.green(col) > 175 && Color.blue(col) > 155;
    }

    private boolean isBlackPiecePixel(int col) {
        return Color.red(col) < 55 && Color.green(col) < 55 && Color.blue(col) < 55;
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
        handler.removeCallbacks(botRunnable);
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
