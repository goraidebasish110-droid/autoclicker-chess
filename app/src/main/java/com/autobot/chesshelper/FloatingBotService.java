package com.autobot.chesshelper;

import android.app.Activity;
import android.app.Notification;
import android.app.NotificationChannel;
import android.app.NotificationManager;
import android.app.Service;
import android.content.Context;
import android.content.Intent;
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
    private static final long AD_CHECK_INTERVAL_MS = 120000L; // 2 minutes
    private static final long LOOP_INTERVAL_MS = 1800L;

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
    private long lastAdCloseCheckTime = 0L;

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

        btnToggle.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                isBotRunning = !isBotRunning;
                if (isBotRunning) {
                    btnToggle.setText("STOP");
                    btnToggle.setBackgroundColor(Color.parseColor("#E65100"));
                    tvState.setText(" RUN ");
                    chessEngine.resetBoard();
                    handler.post(botRunnable);
                } else {
                    btnToggle.setText("START");
                    btnToggle.setBackgroundColor(Color.parseColor("#4CAF50"));
                    tvState.setText(" PAUSED ");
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
        if (imageReader == null) return null;
        Image image = imageReader.acquireLatestImage();
        if (image == null) return null;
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
        return cropped;
    }

    private void processScreenFrame() {
        Bitmap bmp = captureScreenBitmap();
        if (bmp == null) return;

        if (isGameOverPopupVisible(bmp)) {
            inAdMode = false;
            tvState.setText(" POPUP ");
            AutoClickService.tap(screenW * 0.58f, screenH * 0.625f);
            chessEngine.resetBoard();
            lastAdCloseCheckTime = System.currentTimeMillis();
            bmp.recycle();
            return;
        }

        if (isChessBoardVisible(bmp)) {
            inAdMode = false;
            tvState.setText(" PLAY ");
            playBestChessMove(bmp);
            bmp.recycle();
            return;
        }

        if (!inAdMode) {
            inAdMode = true;
            lastAdCloseCheckTime = System.currentTimeMillis();
        }
        tvState.setText(" AD ");
        long now = System.currentTimeMillis();
        if (now - lastAdCloseCheckTime >= AD_CHECK_INTERVAL_MS) {
            lastAdCloseCheckTime = now;
            closeRewardAd();
        }
        bmp.recycle();
    }

    private boolean isGameOverPopupVisible(Bitmap bmp) {
        int btnCenter = bmp.getPixel((int) (screenW * 0.58f), (int) (screenH * 0.625f));
        int btnEdge = bmp.getPixel((int) (screenW * 0.54f), (int) (screenH * 0.625f));
        int overlayBg = bmp.getPixel((int) (screenW * 0.50f), (int) (screenH * 0.44f));
        return isBright(btnCenter, 200) && isDark(btnEdge, 45) && isDark(overlayBg, 70);
    }

    private boolean isChessBoardVisible(Bitmap bmp) {
        int bottomWood = bmp.getPixel((int) (screenW * 0.38f), (int) (screenH * 0.90f));
        int r = Color.red(bottomWood);
        int g = Color.green(bottomWood);
        int b = Color.blue(bottomWood);
        return (r > 90 && g > 55 && b < 80 && r > b + 25);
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

    private void playBestChessMove(Bitmap bmp) {
        float boardSize = screenW * 0.945f;
        float boardLeft = (screenW - boardSize) / 2f;
        float boardTop = (screenH - boardSize) / 2f;
        float cellSize = boardSize / 8f;

        int[][] occupancy = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int cx = (int) (boardLeft + (c + 0.5f) * cellSize);
                int cy = (int) (boardTop + (r + 0.5f) * cellSize);
                occupancy[r][c] = detectPieceColor(bmp, cx, cy, (int) (cellSize * 0.22f));
            }
        }

        chessEngine.syncWithDetectedOccupancy(occupancy);
        final int[] move = chessEngine.getBestMoveForWhite(3);
        if (move == null) return;

        final float fromX = boardLeft + (move[1] + 0.5f) * cellSize;
        final float fromY = boardTop + (move[0] + 0.5f) * cellSize;
        final float toX = boardLeft + (move[3] + 0.5f) * cellSize;
        final float toY = boardTop + (move[2] + 0.5f) * cellSize;

        AutoClickService.tap(fromX, fromY);
        handler.postDelayed(new Runnable() {
            @Override
            public void run() {
                AutoClickService.tap(toX, toY);
                chessEngine.applyMove(move[0], move[1], move[2], move[3]);
            }
        }, 280);
    }

    private int detectPieceColor(Bitmap bmp, int cx, int cy, int offset) {
        int whitePixels = 0;
        int blackPixels = 0;
        int[][] pts = {
                {0, 0}, {0, -offset / 2}, {0, offset / 2}, {-offset / 2, 0}, {offset / 2, 0}
        };
        for (int[] p : pts) {
            int px = Math.max(0, Math.min(screenW - 1, cx + p[0]));
            int py = Math.max(0, Math.min(screenH - 1, cy + p[1]));
            int col = bmp.getPixel(px, py);
            int r = Color.red(col), g = Color.green(col), b = Color.blue(col);
            if (r > 195 && g > 185 && b > 165) whitePixels++;
            if (r < 48 && g < 48 && b < 48) blackPixels++;
        }
        if (whitePixels >= 2) return 1;
        if (blackPixels >= 2) return -1;
        return 0;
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
        if (wakeLock != null && wakeLock.isHeld()) wakeLock.release();
    }

    @Override
    public IBinder onBind(Intent intent) {
        return null;
    }
}
