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
import android.graphics.Canvas;
import android.graphics.Color;
import android.graphics.Paint;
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
import android.os.SystemClock;
import android.util.DisplayMetrics;
import android.util.Log;
import android.view.Gravity;
import android.view.LayoutInflater;
import android.view.MotionEvent;
import android.view.View;
import android.view.WindowManager;
import android.widget.Button;
import android.widget.LinearLayout;
import android.widget.TextView;

import com.github.bhlangonijr.chesslib.Board;
import com.github.bhlangonijr.chesslib.move.Move;

import java.nio.ByteBuffer;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Locale;
import java.util.Set;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.ExecutorService;
import java.util.concurrent.Executors;

public class FloatingBotService extends Service {
    private static final String TAG = "ChessAutoBot";
    private static final String CHANNEL_ID = "ChessBotChannel";
    private static final String PREFS_NAME = "ChessBotTemplatesV2";
    private static final String CALIB_PREFS = "ChessBotCalib";

    private static final long AD_CHECK_INTERVAL_MS = 120000L; // 2 minutes
    private static final long LOOP_INTERVAL_MS = 800L;
    private static final long SYNC_TIMEOUT_MS = 3000L;
    private static final long REDIRECT_RECOVERY_COOLDOWN_MS = 4000L;
    private static final long CAL_DOTS_DURATION_MS = 5000L;

    // Exact orthographic CanvasBoard -> Board (Mesh[471], 15 deg X tilt) ratios from com.winrgames.chess
    private static final float BOARD_WIDTH_RATIO = 0.95520f;      // 72.0 * 14.328 / 1080.0
    private static final float BOARD_TILT_COS15 = 0.965926f;      // cos(15 deg) vertical foreshortening
    private static final float BOARD_CENTER_Y_SHIFT = -0.00228f;  // -2.463 / 1080.0 (surface z1=-6.4607)
    private static final long TAP_HIGHLIGHT_CHECK_DELAY_MS = 220L;
    private static final long POST_MOVE_SETTLE_MS = 550L;         // 250ms MovePieceRoutine + 500ms SetTurnDelayCR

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
    private DotOverlayView dotOverlayView;
    private Button btnToggle;
    private Button btnSideToggle;
    private Button btnCalToggle;
    private LinearLayout layoutCalControls;
    private TextView tvState;
    private TextView tvCalInfo;

    private MediaProjection mediaProjection;
    private VirtualDisplay virtualDisplay;
    private ImageReader imageReader;
    private PowerManager.WakeLock wakeLock;

    private int screenW, screenH, screenDpi;
    private volatile boolean isBotRunning = false;
    private volatile boolean isProcessingFrame = false;
    private volatile boolean moveInProgress = false;
    private volatile boolean playAsWhite = true;
    private volatile boolean ponderCancelled = false;
    private final StrictTapDelayGate tapDelayGate = new StrictTapDelayGate();

    private boolean inAdMode = false;
    private boolean isWaitingForOpponent = false;
    private boolean bottomIsWhite = true;
    private boolean gameInitialized = false;
    private boolean templatesLearned = false;
    private boolean hasAutoCalibrated = false;

    // Calibrated 8x8 base bounds + saved user adjustments
    private float calBaseLeft, calBaseTop, calBaseWidth, calBaseHeight;
    private float yOffsetPx = 0f;
    private float sizeAdjustPx = 0f;

    private long lastAdCloseCheckTime = 0L;
    private long ourMoveTimestamp = 0L;
    private long lastRedirectRecoveryTime = 0L;
    private String chessPackageName = null;

    private int[][] occupancyBeforeOurMove = null;
    private int[] lastAttemptedMove = null;
    private String failedMoveKey = null;
    private final Set<String> blacklistedMoves = Collections.synchronizedSet(new HashSet<String>());
    private final ConcurrentHashMap<String, String> precomputedReplies = new ConcurrentHashMap<>();
    private int sameMoveRetryCount = 0;

    private Bitmap lastCapturedBmp = null;
    private final int[][] whiteTemplates = new int[7][TEMPLATE_SIZE];
    private final int[][] blackTemplates = new int[7][TEMPLATE_SIZE];

    private final Handler handler = new Handler(Looper.getMainLooper());
    private final ExecutorService botExecutor = Executors.newSingleThreadExecutor();
    private final ExecutorService ponderExecutor = Executors.newSingleThreadExecutor();
    private final ChessEngine chessEngine = new ChessEngine();

    private final Runnable hideDotsRunnable = new Runnable() {
        @Override
        public void run() {
            removeDotOverlay();
        }
    };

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

        calBaseWidth = screenW * BOARD_WIDTH_RATIO;
        calBaseHeight = calBaseWidth * BOARD_TILT_COS15;
        calBaseLeft = (screenW - calBaseWidth) * 0.5f;
        calBaseTop = (screenH * 0.5f + screenW * BOARD_CENTER_Y_SHIFT) - calBaseHeight * 0.5f;

        loadCalibFromPrefs();
        loadTemplatesFromPrefs();
        setupFloatingOverlay();

        final Context appCtx = getApplicationContext();
        botExecutor.execute(new Runnable() {
            @Override
            public void run() {
                boolean sfOk = chessEngine.initStockfish(appCtx);
                if (!sfOk) {
                    Log.w(TAG, "Stockfish init failed: " + chessEngine.getLastStockfishError());
                }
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
        params.x = 30;
        params.y = 140;
        windowManager.addView(floatView, params);

        btnToggle = floatView.findViewById(R.id.btn_toggle_bot);
        btnSideToggle = floatView.findViewById(R.id.btn_side_toggle);
        btnCalToggle = floatView.findViewById(R.id.btn_cal_toggle);
        layoutCalControls = floatView.findViewById(R.id.layout_cal_controls);
        tvState = floatView.findViewById(R.id.tv_float_state);
        tvCalInfo = floatView.findViewById(R.id.tv_cal_info);
        Button btnClose = floatView.findViewById(R.id.btn_close_float);
        Button btnCalUp = floatView.findViewById(R.id.btn_cal_up);
        Button btnCalDown = floatView.findViewById(R.id.btn_cal_down);
        Button btnCalShrink = floatView.findViewById(R.id.btn_cal_shrink);
        Button btnCalGrow = floatView.findViewById(R.id.btn_cal_grow);

        updateSideButtonUI();
        updateCalInfoText();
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

        btnCalToggle.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                boolean show = (layoutCalControls.getVisibility() != View.VISIBLE);
                layoutCalControls.setVisibility(show ? View.VISIBLE : View.GONE);
                btnCalToggle.setBackgroundColor(Color.parseColor(show ? "#00897B" : "#546E7A"));
                if (show) {
                    botExecutor.execute(new Runnable() {
                        @Override
                        public void run() {
                            Bitmap bmp = captureScreenBitmap();
                            if (bmp != null) {
                                if (isChessBoardVisible(bmp)) {
                                    calibrateBoardFromBitmap(bmp);
                                }
                                bmp.recycle();
                            }
                            handler.post(new Runnable() {
                                @Override
                                public void run() {
                                    updateCalInfoText();
                                    showCalibrationDotsFor5Seconds();
                                }
                            });
                        }
                    });
                } else {
                    handler.removeCallbacks(hideDotsRunnable);
                    removeDotOverlay();
                }
            }
        });

        btnCalUp.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                yOffsetPx -= 5f;
                saveCalibToPrefs();
                updateCalInfoText();
                showCalibrationDotsFor5Seconds();
            }
        });

        btnCalDown.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                yOffsetPx += 5f;
                saveCalibToPrefs();
                updateCalInfoText();
                showCalibrationDotsFor5Seconds();
            }
        });

        btnCalShrink.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                sizeAdjustPx -= 4f;
                saveCalibToPrefs();
                updateCalInfoText();
                showCalibrationDotsFor5Seconds();
            }
        });

        btnCalGrow.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                sizeAdjustPx += 4f;
                saveCalibToPrefs();
                updateCalInfoText();
                showCalibrationDotsFor5Seconds();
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

    private void showCalibrationDotsFor5Seconds() {
        if (windowManager == null) return;
        float[] g = getEffectiveBoardGrid();
        Log.i(TAG, String.format(Locale.US,
                "Calibrated grid: left=%.1f top=%.1f cellW=%.1f cellH=%.1f yOff=%.0f szAdj=%.0f",
                g[0], g[1], g[2], g[3], yOffsetPx, sizeAdjustPx));

        if (dotOverlayView == null) {
            dotOverlayView = new DotOverlayView(this);
            int layoutFlag = (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O)
                    ? WindowManager.LayoutParams.TYPE_APPLICATION_OVERLAY
                    : WindowManager.LayoutParams.TYPE_PHONE;
            WindowManager.LayoutParams dotParams = new WindowManager.LayoutParams(
                    WindowManager.LayoutParams.MATCH_PARENT,
                    WindowManager.LayoutParams.MATCH_PARENT,
                    layoutFlag,
                    WindowManager.LayoutParams.FLAG_NOT_FOCUSABLE
                            | WindowManager.LayoutParams.FLAG_NOT_TOUCHABLE
                            | WindowManager.LayoutParams.FLAG_LAYOUT_IN_SCREEN,
                    PixelFormat.TRANSLUCENT);
            windowManager.addView(dotOverlayView, dotParams);
        }
        dotOverlayView.setGrid(g[0], g[1], g[2], g[3]);
        handler.removeCallbacks(hideDotsRunnable);
        handler.postDelayed(hideDotsRunnable, CAL_DOTS_DURATION_MS);
    }

    private void removeDotOverlay() {
        if (dotOverlayView != null && windowManager != null) {
            try {
                windowManager.removeView(dotOverlayView);
            } catch (Exception ignored) {
            }
            dotOverlayView = null;
        }
    }

    private void updateCalInfoText() {
        if (tvCalInfo != null) {
            tvCalInfo.setText(String.format(Locale.US, " y:%.0f s:%.0f ", yOffsetPx, sizeAdjustPx));
        }
    }

    private String getEngineTag() {
        return chessEngine.isStockfishReady() ? "SF" : "AB";
    }

    private void resetBotTrackingState() {
        cancelPondering();
        chessEngine.resetBoard();
        gameInitialized = false;
        isWaitingForOpponent = false;
        moveInProgress = false;
        tapDelayGate.reset();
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
            if (!isProcessingFrame && !moveInProgress) {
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
            final float sf = screenH / 2560f;
            final float replayX = screenW * 0.5f + 120f * sf;
            final float replayY = screenH * 0.625f;
            final int minDelayMs = getConfiguredDelaySettings()[0];
            moveInProgress = true;
            dispatchGatedTap(replayX, replayY, 90, minDelayMs, new Runnable() {
                @Override
                public void run() {
                    handler.postDelayed(new Runnable() {
                        @Override
                        public void run() {
                            moveInProgress = false;
                        }
                    }, Math.max(POST_MOVE_SETTLE_MS, minDelayMs));
                }
            });
            lastAdCloseCheckTime = System.currentTimeMillis();
            bmp.recycle();
            return;
        }

        if (isChessBoardVisible(bmp)) {
            inAdMode = false;
            recordChessPackageName();
            if (!hasAutoCalibrated) {
                calibrateBoardFromBitmap(bmp);
            }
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
        // UIGameCanvas: CanvasScaler 1440x2560 matchHeight=1.0 -> sf = screenH / 2560f
        float sf = screenH / 2560f;
        float replayX = screenW * 0.5f + 120f * sf;
        float replayY = screenH * 0.625f;

        // PopUpBackground (RGB 4,4,4) spans GameOverVariant (1000x1100 centered)
        int leftMargin = bmp.getPixel(clampX((int) (screenW * 0.5f - 420f * sf)), clampY((int) (screenH * 0.5f)));
        int rightMargin = bmp.getPixel(clampX((int) (screenW * 0.5f + 420f * sf)), clampY((int) (screenH * 0.5f)));
        int btnBgEdge = bmp.getPixel(clampX((int) (replayX - 62f * sf)), clampY((int) replayY));
        if (!isDark(leftMargin, 45) || !isDark(rightMargin, 45) || !isDark(btnBgEdge, 45)) {
            return false;
        }

        // ButtonReplay circular Icon (RGB 255,255,255): check center & ring offsets
        int iconOff = Math.max(2, (int) (18f * sf));
        int[][] iconChecks = {
                {0, 0}, {iconOff, 0}, {-iconOff, 0}, {0, -iconOff}, {0, iconOff}
        };
        for (int[] d : iconChecks) {
            int p = bmp.getPixel(clampX((int) replayX + d[0]), clampY((int) replayY + d[1]));
            if (isBright(p, 200)) {
                return true;
            }
        }
        return false;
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

    /**
     * Refines boardLeft and boardTop around the exact 15-deg tilted orthographic geometry
     * by matching the 7 interior row/column lines within +-0.45*cellH / +-0.30*cellW max,
     * so piece sprites or wooden trays can never shift the grid by a whole square.
     */
    private void calibrateBoardFromBitmap(Bitmap bmp) {
        float approxWidth = screenW * BOARD_WIDTH_RATIO;
        float approxHeight = approxWidth * BOARD_TILT_COS15;
        float approxLeft = (screenW - approxWidth) * 0.5f;
        float approxTop = (screenH * 0.5f + screenW * BOARD_CENTER_Y_SHIFT) - approxHeight * 0.5f;
        float approxCellW = approxWidth / 8f;
        float approxCellH = approxHeight / 8f;

        int yMin = clampY((int) (approxTop - screenH * 0.05f));
        int yMax = clampY((int) (approxTop + approxHeight + screenH * 0.05f));

        int x2 = clampX((int) (approxLeft + 2.18f * approxCellW));
        int x3 = clampX((int) (approxLeft + 3.18f * approxCellW));
        int x4 = clampX((int) (approxLeft + 4.18f * approxCellW));
        int x5 = clampX((int) (approxLeft + 5.18f * approxCellW));

        List<Integer> rowTransitions = new ArrayList<>();
        int prevSign = 0;
        for (int y = yMin; y <= yMax; y++) {
            float d = ((lum(bmp.getPixel(x2, y)) - lum(bmp.getPixel(x3, y)))
                     + (lum(bmp.getPixel(x4, y)) - lum(bmp.getPixel(x5, y)))) * 0.5f;
            int sign = Math.abs(d) > 25f ? (d > 0 ? 1 : -1) : 0;
            if (sign != 0) {
                if (prevSign != 0 && sign != prevSign) {
                    rowTransitions.add(y);
                }
                prevSign = sign;
            }
        }

        int maxDy = Math.max(8, Math.round(approxCellH * 0.45f));
        int bestDy = 0;
        int bestRowHits = 0;
        float bestRowErrSum = Float.MAX_VALUE;
        for (int dy = -maxDy; dy <= maxDy; dy++) {
            int hits = 0;
            float errSum = 0f;
            for (int k = 1; k <= 7; k++) {
                float expected = approxTop + k * approxCellH + dy;
                float minDist = Float.MAX_VALUE;
                for (int ty : rowTransitions) {
                    float dist = Math.abs(ty - expected);
                    if (dist < minDist) minDist = dist;
                }
                if (minDist <= 5.5f) {
                    hits++;
                    errSum += minDist;
                }
            }
            if (hits > bestRowHits || (hits == bestRowHits && hits > 0
                    && (errSum < bestRowErrSum - 0.5f
                    || (Math.abs(errSum - bestRowErrSum) <= 0.5f && Math.abs(dy) < Math.abs(bestDy))))) {
                bestRowHits = hits;
                bestDy = dy;
                bestRowErrSum = errSum;
            }
        }

        float boardTop = (bestRowHits >= 4) ? (approxTop + bestDy) : approxTop;

        // Horizontal alignment across empty center rows (r = 3, 4) bounded to +-0.30*cellW
        int yR3 = clampY((int) (boardTop + 3.18f * approxCellH));
        int yR4 = clampY((int) (boardTop + 4.18f * approxCellH));
        List<Integer> colTransitions = new ArrayList<>();
        prevSign = 0;
        for (int x = 0; x < screenW; x++) {
            float d = lum(bmp.getPixel(x, yR3)) - lum(bmp.getPixel(x, yR4));
            int sign = Math.abs(d) > 25f ? (d > 0 ? 1 : -1) : 0;
            if (sign != 0) {
                if (prevSign != 0 && sign != prevSign) {
                    colTransitions.add(x);
                }
                prevSign = sign;
            }
        }

        int maxDx = Math.max(6, Math.round(approxCellW * 0.30f));
        int bestDx = 0;
        int bestColHits = 0;
        float bestColErrSum = Float.MAX_VALUE;
        for (int dx = -maxDx; dx <= maxDx; dx++) {
            int hits = 0;
            float errSum = 0f;
            for (int k = 1; k <= 7; k++) {
                float expected = approxLeft + k * approxCellW + dx;
                float minDist = Float.MAX_VALUE;
                for (int tx : colTransitions) {
                    float dist = Math.abs(tx - expected);
                    if (dist < minDist) minDist = dist;
                }
                if (minDist <= 5.5f) {
                    hits++;
                    errSum += minDist;
                }
            }
            if (hits > bestColHits || (hits == bestColHits && hits > 0
                    && (errSum < bestColErrSum - 0.5f
                    || (Math.abs(errSum - bestColErrSum) <= 0.5f && Math.abs(dx) < Math.abs(bestDx))))) {
                bestColHits = hits;
                bestDx = dx;
                bestColErrSum = errSum;
            }
        }

        float boardLeft = (bestColHits >= 4) ? (approxLeft + bestDx) : approxLeft;

        calBaseLeft = boardLeft;
        calBaseTop = boardTop;
        calBaseWidth = approxWidth;
        calBaseHeight = approxHeight;
        hasAutoCalibrated = true;

        Log.i(TAG, String.format(Locale.US,
                "Auto-calibrated 8x8 board (rHits=%d cHits=%d): left=%.1f top=%.1f w=%.1f h=%.1f",
                bestRowHits, bestColHits, calBaseLeft, calBaseTop, calBaseWidth, calBaseHeight));
    }

    /**
     * Returns {finalLeft, finalTop, cellW, cellH} combining auto-calibration and saved offsets
     * while preserving the 15-deg foreshortening aspect ratio.
     */
    private float[] getEffectiveBoardGrid() {
        float aspect = calBaseWidth > 0f ? (calBaseHeight / calBaseWidth) : BOARD_TILT_COS15;
        float finalWidth = Math.max(screenW * 0.65f, calBaseWidth + sizeAdjustPx);
        float finalHeight = finalWidth * aspect;
        float finalLeft = calBaseLeft - (finalWidth - calBaseWidth) * 0.5f;
        float finalTop = calBaseTop + yOffsetPx - (finalHeight - calBaseHeight) * 0.5f;
        return new float[]{finalLeft, finalTop, finalWidth / 8f, finalHeight / 8f};
    }

    private float lum(int col) {
        return 0.299f * Color.red(col) + 0.587f * Color.green(col) + 0.114f * Color.blue(col);
    }

    private void playBestChessMove(Bitmap bmp) {
        if (moveInProgress) return;

        float[] grid = getEffectiveBoardGrid();
        final float boardLeft = grid[0];
        final float boardTop = grid[1];
        final float cellW = grid[2];
        final float cellH = grid[3];

        // 1. Highlight-safe occupancy + RED last-move highlight detection
        final int[][] occScreen = new int[8][8];
        final boolean[][] redScreen = new boolean[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                occScreen[r][c] = detectSquareColorHighlightSafe(bmp, boardLeft, boardTop, cellW, cellH, r, c);
                redScreen[r][c] = hasRedHighlight(bmp, boardLeft, boardTop, cellW, cellH, r, c);
            }
        }

        boolean isStarting = isStartingBoardOccupancy(occScreen);
        if (isStarting || !gameInitialized) {
            bottomIsWhite = detectBottomIsWhite(occScreen);
        }

        int[][] occEngine = mapScreenToEngineOccupancy(occScreen, bottomIsWhite);
        boolean[][] redEngine = mapScreenToEngineRed(redScreen, bottomIsWhite);

        // 2. Starting board: re-calibrate cleanly, learn 20x20 templates & reset chesslib Board
        if (isStarting) {
            calibrateBoardFromBitmap(bmp);
            grid = getEffectiveBoardGrid();
            learnTemplatesFromStartingBoard(bmp, grid[0], grid[1], grid[2], grid[3], bottomIsWhite);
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
                setStateText(" " + getEngineTag() + " WAIT ");
                return;
            }
        } else if (!gameInitialized) {
            gameInitialized = repairBoardFromTemplates(bmp, boardLeft, boardTop, cellW, cellH, occScreen);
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
                    final int[] delayCfg = getConfiguredDelaySettings();
                    final float[] neutralPt = findNeutralEmptySquareCoords(
                            occScreen, boardLeft, boardTop, cellW, cellH);
                    moveInProgress = true;
                    sameMoveRetryCount = 0;
                    failedMoveKey = null;
                    lastAttemptedMove = null;
                    occupancyBeforeOurMove = null;
                    setStateText(" " + getEngineTag() + " SKIP " + attemptedKey + " ");
                    dispatchGatedTap(neutralPt[0], neutralPt[1], 90, delayCfg[0], new Runnable() {
                        @Override
                        public void run() {
                            handler.postDelayed(new Runnable() {
                                @Override
                                public void run() {
                                    moveInProgress = false;
                                }
                            }, delayCfg[0]);
                        }
                    });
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
                            setStateText(" " + getEngineTag() + " SYNC ");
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
                        setStateText(" " + getEngineTag() + " WAIT ");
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

        // 3b. STRICT 64-square Board-to-Screen FEN Sync Gate before querying Stockfish!
        // Never send an out-of-sync FEN to Stockfish (prevents blind moves & missed mate threats).
        if (!chessEngine.matchesOccupancy(occEngine)) {
            String exactOpp = chessEngine.syncAndGetOpponentMove(
                    occEngine, redEngine, !playAsWhite, 0);
            if (exactOpp != null) {
                precomputedReplyUci = precomputedReplies.get(exactOpp);
            } else if (!chessEngine.reconcileTwoPlyOnly(occEngine, playAsWhite)) {
                calibrateBoardFromBitmap(bmp);
                grid = getEffectiveBoardGrid();
                repairBoardFromTemplates(bmp, grid[0], grid[1], grid[2], grid[3], occScreen);
                if (!chessEngine.matchesOccupancy(occEngine)) {
                    chessEngine.setBoardFromOccupancyFallback(occEngine, playAsWhite);
                }
                precomputedReplyUci = null;
            }
            cancelPondering();
        }
        if (!chessEngine.matchesOccupancy(occEngine)) {
            Log.w(TAG, "Board occupancy still mismatches screen after repair; skipping frame");
            setStateText(" " + getEngineTag() + " SYNC_FIX ");
            return;
        }
        chessEngine.ensureSideToMove(playAsWhite);

        // 4. Instant pondered reply OR Stockfish #1 Grandmaster move (MultiPV=1, depth 12)
        int[] chosenMove = null;
        boolean usedPrecomputed = false;
        if (precomputedReplyUci != null && chessEngine.isMoveLegal(precomputedReplyUci, blacklistedMoves)) {
            int[] cand = ChessEngine.uciToCoords(precomputedReplyUci);
            if (cand != null && chessEngine.isMoveValidOnLiveScreen(
                    cand[0], cand[1], cand[2], cand[3], occEngine, playAsWhite)) {
                chosenMove = cand;
                usedPrecomputed = true;
            }
        }
        if (chosenMove == null) {
            chosenMove = chessEngine.getBestMove(playAsWhite, occEngine, blacklistedMoves);
        }

        if (chosenMove == null || !chessEngine.isMoveValidOnLiveScreen(
                chosenMove[0], chosenMove[1], chosenMove[2], chosenMove[3], occEngine, playAsWhite)) {
            if (!blacklistedMoves.isEmpty()) {
                blacklistedMoves.clear();
            }
            calibrateBoardFromBitmap(bmp);
            grid = getEffectiveBoardGrid();
            repairBoardFromTemplates(bmp, grid[0], grid[1], grid[2], grid[3], occScreen);
            chessEngine.reconcileWithLiveScreen(occEngine, playAsWhite);
            chosenMove = chessEngine.getBestMove(playAsWhite, occEngine, blacklistedMoves);
            usedPrecomputed = false;
        }
        if (chosenMove == null || !chessEngine.isMoveValidOnLiveScreen(
                chosenMove[0], chosenMove[1], chosenMove[2], chosenMove[3], occEngine, playAsWhite)) {
            Log.w(TAG, "No screen-valid move resolved after full recovery; retrying next frame");
            setStateText(" " + getEngineTag() + " RETRY ");
            return;
        }

        final int[] move = chosenMove;
        final String moveKey = ChessEngine.coordsToKey(move[0], move[1], move[2], move[3]);
        final String moveUci = ChessEngine.coordsToUci(move[0], move[1], move[2], move[3]);
        final boolean useDragFallback = (sameMoveRetryCount == 1 && moveKey.equals(failedMoveKey));

        final int scrFr = bottomIsWhite ? move[0] : (7 - move[0]);
        final int scrFc = bottomIsWhite ? move[1] : (7 - move[1]);
        final int scrTr = bottomIsWhite ? move[2] : (7 - move[2]);
        final int scrTc = bottomIsWhite ? move[3] : (7 - move[3]);

        final float effLeft = grid[0];
        final float effTop = grid[1];
        final float effCellW = grid[2];
        final float effCellH = grid[3];

        final float fromX = effLeft + (scrFc + 0.5f) * effCellW;
        final float fromY = effTop + (scrFr + 0.5f) * effCellH;
        final float toX = effLeft + (scrTc + 0.5f) * effCellW;
        final float toY = effTop + (scrTr + 0.5f) * effCellH;

        final int[] delayCfg = getConfiguredDelaySettings();
        final int minDelayMs = delayCfg[0];
        final int randomDelayMs = tapDelayGate.computeRandomMoveDelayMs(delayCfg[0], delayCfg[1]);

        occupancyBeforeOurMove = copyGrid(occEngine);
        lastAttemptedMove = move;
        if (!useDragFallback) {
            failedMoveKey = moveKey;
        }
        moveInProgress = true;

        String prefix = getEngineTag() + (usedPrecomputed ? " FAST " : (useDragFallback ? " DRAG " : " "));
        setStateText(" " + prefix + moveUci + " ");

        if (useDragFallback) {
            final float[] neutralPt = findNeutralEmptySquareCoords(
                    occScreen, effLeft, effTop, effCellW, effCellH);
            dispatchGatedTap(neutralPt[0], neutralPt[1], 90, minDelayMs, new Runnable() {
                @Override
                public void run() {
                    dispatchGatedDrag(fromX, fromY, toX, toY, minDelayMs, new Runnable() {
                        @Override
                        public void run() {
                            onOurMoveDispatched(move, minDelayMs);
                        }
                    });
                }
            });
            return;
        }

        // Strict gated FROM tap -> full randomDelayMs -> TO tap (no tap ever < minDelayMs)
        dispatchGatedTap(fromX, fromY, 90, minDelayMs, new Runnable() {
            @Override
            public void run() {
                final long fromFiredAtMs = tapDelayGate.getLastTapElapsedMs();
                final long checkDelayMs = Math.min(TAP_HIGHLIGHT_CHECK_DELAY_MS, randomDelayMs);
                handler.postDelayed(new Runnable() {
                    @Override
                    public void run() {
                        Bitmap checkBmp = captureScreenBitmap();
                        if (checkBmp != null) {
                            boolean toBlue = hasBlueHighlight(
                                    checkBmp, effLeft, effTop, effCellW, effCellH, scrTr, scrTc);
                            boolean otherBlue = hasAnyOtherBlueHighlight(
                                    checkBmp, effLeft, effTop, effCellW, effCellH, scrTr, scrTc);

                            if (!toBlue && otherBlue) {
                                // Game says move is illegal/blocked: wait >= minDelayMs, deselect, blacklist & repair
                                checkBmp.recycle();
                                final Bitmap repairBmp = captureScreenBitmap();
                                final float[] neutralPt = findNeutralEmptySquareCoords(
                                        occScreen, effLeft, effTop, effCellW, effCellH);
                                blacklistedMoves.add(moveKey);
                                cancelPondering();
                                isWaitingForOpponent = false;
                                lastAttemptedMove = null;
                                occupancyBeforeOurMove = null;
                                setStateText(" " + getEngineTag() + " RESYNC ");

                                dispatchGatedTap(neutralPt[0], neutralPt[1], 90, minDelayMs, new Runnable() {
                                    @Override
                                    public void run() {
                                        botExecutor.execute(new Runnable() {
                                            @Override
                                            public void run() {
                                                try {
                                                    if (repairBmp != null) {
                                                        repairBoardFromFreshBitmap(
                                                                repairBmp, effLeft, effTop, effCellW, effCellH);
                                                    }
                                                } finally {
                                                    if (repairBmp != null) repairBmp.recycle();
                                                    handler.postDelayed(new Runnable() {
                                                        @Override
                                                        public void run() {
                                                            moveInProgress = false;
                                                        }
                                                    }, minDelayMs);
                                                }
                                            }
                                        });
                                    }
                                });
                                return;
                            }
                            checkBmp.recycle();
                        }

                        long elapsedSinceFrom = SystemClock.elapsedRealtime() - fromFiredAtMs;
                        long remainingDelayMs = Math.max(0L, randomDelayMs - elapsedSinceFrom);
                        handler.postDelayed(new Runnable() {
                            @Override
                            public void run() {
                                dispatchGatedTap(toX, toY, 90, minDelayMs, new Runnable() {
                                    @Override
                                    public void run() {
                                        onOurMoveDispatched(move, minDelayMs);
                                    }
                                });
                            }
                        }, remainingDelayMs);
                    }
                }, checkDelayMs);
            }
        });
    }

    private void dispatchGatedTap(
            final float x, final float y, final long durationMs, final int minDelayMs, final Runnable onFired) {
        long waitMs = tapDelayGate.getRequiredWaitMs(SystemClock.elapsedRealtime(), minDelayMs);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                long extraWait = tapDelayGate.getRequiredWaitMs(SystemClock.elapsedRealtime(), minDelayMs);
                if (extraWait > 0L) {
                    dispatchGatedTap(x, y, durationMs, minDelayMs, onFired);
                    return;
                }
                tapDelayGate.recordTap(SystemClock.elapsedRealtime());
                AutoClickService.tapHold(x, y, durationMs);
                if (onFired != null) {
                    onFired.run();
                }
            }
        }, waitMs);
    }

    private void dispatchGatedDrag(
            final float x1, final float y1, final float x2, final float y2,
            final int minDelayMs, final Runnable onFired) {
        long waitMs = tapDelayGate.getRequiredWaitMs(SystemClock.elapsedRealtime(), minDelayMs);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                long extraWait = tapDelayGate.getRequiredWaitMs(SystemClock.elapsedRealtime(), minDelayMs);
                if (extraWait > 0L) {
                    dispatchGatedDrag(x1, y1, x2, y2, minDelayMs, onFired);
                    return;
                }
                tapDelayGate.recordTap(SystemClock.elapsedRealtime());
                AutoClickService.drag(x1, y1, x2, y2);
                if (onFired != null) {
                    onFired.run();
                }
            }
        }, waitMs);
    }

    private int[] getConfiguredDelaySettings() {
        SharedPreferences prefs = getSharedPreferences(MainActivity.PREFS_SETTINGS, MODE_PRIVATE);
        int minDelay = StrictTapDelayGate.clampMinDelay(
                prefs.getInt(MainActivity.KEY_MIN_DELAY_MS, MainActivity.DEFAULT_MIN_DELAY_MS));
        int maxDelay = StrictTapDelayGate.clampMaxDelay(
                minDelay, prefs.getInt(MainActivity.KEY_MAX_DELAY_MS, MainActivity.DEFAULT_MAX_DELAY_MS));
        return new int[]{minDelay, maxDelay};
    }

    private void onOurMoveDispatched(final int[] move, final int minDelayMs) {
        chessEngine.applyMove(move[0], move[1], move[2], move[3]);
        isWaitingForOpponent = true;
        ourMoveTimestamp = System.currentTimeMillis();
        startPonderingReplies(chessEngine.getBoardClone(), playAsWhite);
        // Hold moveInProgress until both animation settle (550ms) and minDelayMs cooldown finish
        long lockHoldMs = Math.max(POST_MOVE_SETTLE_MS, minDelayMs);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                ourMoveTimestamp = System.currentTimeMillis();
                moveInProgress = false;
            }
        }, lockHoldMs);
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
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH) {
        int[][] freshOcc = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                freshOcc[r][c] = detectSquareColorHighlightSafe(bmp, boardLeft, boardTop, cellW, cellH, r, c);
            }
        }
        return repairBoardFromTemplates(bmp, boardLeft, boardTop, cellW, cellH, freshOcc);
    }

    private boolean repairBoardFromTemplates(
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int[][] occScreen) {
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
                                bmp, boardLeft, boardTop, cellW, cellH, sr, sc, occScreen[sr][sc]);
                    }
                }
            }
            return chessEngine.setBoardFromDetectedPieces(detectedPieces, playAsWhite);
        }
        int[][] occEngine = mapScreenToEngineOccupancy(occScreen, bottomIsWhite);
        return chessEngine.setBoardFromOccupancyFallback(occEngine, playAsWhite);
    }

    private boolean hasRedHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int r, int c) {
        float[][] offsets = {
                {0.12f, 0.12f}, {0.88f, 0.12f}, {0.12f, 0.88f}, {0.88f, 0.88f}, {0.50f, 0.10f}
        };
        int hits = 0;
        for (float[] off : offsets) {
            int px = clampX((int) (boardLeft + (c + off[0]) * cellW));
            int py = clampY((int) (boardTop + (r + off[1]) * cellH));
            if (isRedHighlightPixel(bmp.getPixel(px, py))) {
                hits++;
            }
        }
        return hits >= 2;
    }

    private boolean hasBlueHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int r, int c) {
        float[][] offsets = {
                {0.50f, 0.50f}, {0.50f, 0.36f}, {0.50f, 0.64f},
                {0.12f, 0.12f}, {0.88f, 0.12f}, {0.12f, 0.88f}, {0.88f, 0.88f}
        };
        int hits = 0;
        for (float[] off : offsets) {
            int px = clampX((int) (boardLeft + (c + off[0]) * cellW));
            int py = clampY((int) (boardTop + (r + off[1]) * cellH));
            if (isBlueHighlightPixel(bmp.getPixel(px, py))) {
                hits++;
            }
        }
        return hits >= 2;
    }

    private boolean hasAnyOtherBlueHighlight(
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int skipR, int skipC) {
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (r == skipR && c == skipC) continue;
                if (hasBlueHighlight(bmp, boardLeft, boardTop, cellW, cellH, r, c)) {
                    return true;
                }
            }
        }
        return false;
    }

    private boolean isRedHighlightPixel(int col) {
        // Theme "Classic" last-move highlights: light coral ~(177,78,57) and dark crimson ~(86,20,32)
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return r > 70 && r > g + 48 && r > b + 38
                && (r > 1.9f * g || (r > 130 && (r - g) > 80));
    }

    private boolean isBlueHighlightPixel(int col) {
        // Theme "Classic" legal-move/selection highlight: RGBA(43,165,232,225) -> (66,171,226) / (59,162,216)
        int r = Color.red(col);
        int g = Color.green(col);
        int b = Color.blue(col);
        return b > r + 55 && b > g + 20;
    }

    private int detectSquareColorHighlightSafe(
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int r, int c) {
        float cx = boardLeft + (c + 0.5f) * cellW;
        float cy = boardTop + (r + 0.5f) * cellH;
        float stepX = cellW * 0.09f;
        float stepY = cellH * 0.09f;

        int wp = 0;
        int bp = 0;
        for (int dy = -1; dy <= 1; dy++) {
            int py = clampY((int) (cy + dy * stepY));
            for (int dx = -1; dx <= 1; dx++) {
                int px = clampX((int) (cx + dx * stepX));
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
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, boolean isBottomWhite) {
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
                int[] sil = extractPieceSilhouette(bmp, boardLeft, boardTop, cellW, cellH, sr, sc, color);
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
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int r, int c, int color) {
        final int scanDim = 24;
        int[][] raw = new int[scanDim][scanDim];
        float x0 = boardLeft + (c + 0.10f) * cellW;
        float y0 = boardTop + (r + 0.10f) * cellH;
        float spanW = cellW * 0.80f;
        float spanH = cellH * 0.80f;

        int sumX = 0, sumY = 0, count = 0;
        for (int sy = 0; sy < scanDim; sy++) {
            int py = clampY((int) (y0 + (sy + 0.5f) * spanH / scanDim));
            for (int sx = 0; sx < scanDim; sx++) {
                int px = clampX((int) (x0 + (sx + 0.5f) * spanW / scanDim));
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
            Bitmap bmp, float boardLeft, float boardTop, float cellW, float cellH, int r, int c, int color) {
        int[] sil = extractPieceSilhouette(bmp, boardLeft, boardTop, cellW, cellH, r, c, color);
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

    private void saveCalibToPrefs() {
        getSharedPreferences(CALIB_PREFS, MODE_PRIVATE).edit()
                .putFloat("yOffsetPx", yOffsetPx)
                .putFloat("sizeAdjustPx", sizeAdjustPx)
                .apply();
    }

    private void loadCalibFromPrefs() {
        SharedPreferences prefs = getSharedPreferences(CALIB_PREFS, MODE_PRIVATE);
        yOffsetPx = prefs.getFloat("yOffsetPx", 0f);
        sizeAdjustPx = prefs.getFloat("sizeAdjustPx", 0f);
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
            int[][] occScreen, float boardLeft, float boardTop, float cellW, float cellH) {
        final float[] pt = findNeutralEmptySquareCoords(occScreen, boardLeft, boardTop, cellW, cellH);
        handler.post(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(pt[0], pt[1]);
            }
        });
    }

    private void tapNeutralEmptySquareDirect(
            int[][] occScreen, float boardLeft, float boardTop, float cellW, float cellH) {
        float[] pt = findNeutralEmptySquareCoords(occScreen, boardLeft, boardTop, cellW, cellH);
        AutoClickService.tap(pt[0], pt[1]);
    }

    private float[] findNeutralEmptySquareCoords(
            int[][] occScreen, float boardLeft, float boardTop, float cellW, float cellH) {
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
                boardLeft + (targetC + 0.5f) * cellW,
                boardTop + (targetR + 0.5f) * cellH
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
        return r > 180 && g > 170 && b > 155 && Math.abs(r - b) < 42 && (r - g) < 50 && b <= r + 40;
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
        return r < 50 && g < 50 && b < 50 && Math.abs(r - b) <= 15 && (r - g) < 25;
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
        handler.removeCallbacks(hideDotsRunnable);
        removeDotOverlay();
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

    private static class DotOverlayView extends View {
        private final Paint borderPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint dotOutlinePaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private final Paint dotFillPaint = new Paint(Paint.ANTI_ALIAS_FLAG);
        private float left, top, cellW, cellH;

        DotOverlayView(Context context) {
            super(context);
            borderPaint.setStyle(Paint.Style.STROKE);
            borderPaint.setStrokeWidth(3f);
            borderPaint.setColor(Color.argb(180, 0, 230, 118));

            dotOutlinePaint.setStyle(Paint.Style.FILL);
            dotOutlinePaint.setColor(Color.argb(220, 0, 40, 0));

            dotFillPaint.setStyle(Paint.Style.FILL);
            dotFillPaint.setColor(Color.argb(240, 0, 230, 118));
        }

        void setGrid(float left, float top, float cellW, float cellH) {
            this.left = left;
            this.top = top;
            this.cellW = cellW;
            this.cellH = cellH;
            invalidate();
        }

        @Override
        protected void onDraw(Canvas canvas) {
            super.onDraw(canvas);
            if (cellW <= 0 || cellH <= 0) return;

            int[] loc = new int[2];
            getLocationOnScreen(loc);
            float ox = left - loc[0];
            float oy = top - loc[1];

            canvas.drawRect(ox, oy, ox + 8f * cellW, oy + 8f * cellH, borderPaint);
            for (int r = 0; r < 8; r++) {
                float cy = oy + (r + 0.5f) * cellH;
                for (int c = 0; c < 8; c++) {
                    float cx = ox + (c + 0.5f) * cellW;
                    canvas.drawCircle(cx, cy, 7f, dotOutlinePaint);
                    canvas.drawCircle(cx, cy, 4.5f, dotFillPaint);
                }
            }
        }
    }
}
