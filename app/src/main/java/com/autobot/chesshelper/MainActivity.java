package com.autobot.chesshelper;

import android.Manifest;
import android.app.Activity;
import android.content.Context;
import android.content.Intent;
import android.content.SharedPreferences;
import android.content.pm.PackageManager;
import android.content.res.ColorStateList;
import android.graphics.Color;
import android.media.projection.MediaProjectionManager;
import android.net.Uri;
import android.os.Build;
import android.os.Bundle;
import android.provider.Settings;
import android.view.View;
import android.widget.Button;
import android.widget.EditText;
import android.widget.TextView;
import android.widget.Toast;

import java.text.SimpleDateFormat;
import java.util.Date;
import java.util.Locale;

public class MainActivity extends Activity {
    private static final int REQ_OVERLAY = 101;
    private static final int REQ_MEDIA_PROJECTION = 102;
    private static final int REQ_POST_NOTIFICATIONS = 103;

    public static final String PREFS_SETTINGS = "ChessBotSettings";
    public static final String KEY_MIN_DELAY_MS = "min_tap_delay_ms";
    public static final String KEY_MAX_DELAY_MS = "max_tap_delay_ms";
    public static final String KEY_LAST_SAVED_TIME = "last_saved_time";

    public static final int DEFAULT_MIN_DELAY_MS = 1000;
    public static final int DEFAULT_MAX_DELAY_MS = 1500;
    public static final int MIN_ALLOWED_DELAY_MS = 200;
    public static final int MAX_ALLOWED_DELAY_MS = 10000;

    private static final int COLOR_GRAY = Color.parseColor("#616161");
    private static final int COLOR_DARK_GREEN = Color.parseColor("#1B5E20");

    private Button btnOverlay;
    private Button btnAccess;
    private Button btnStart;
    private TextView tvStatus;
    private EditText etMinDelayMs;
    private EditText etMaxDelayMs;
    private TextView tvLastSaved;
    private MediaProjectionManager projectionManager;

    @Override
    protected void onCreate(Bundle savedInstanceState) {
        super.onCreate(savedInstanceState);
        setContentView(R.layout.main);

        tvStatus = findViewById(R.id.tv_status);
        btnOverlay = findViewById(R.id.btn_overlay_perm);
        btnAccess = findViewById(R.id.btn_access_perm);
        btnStart = findViewById(R.id.btn_start_bot);
        etMinDelayMs = findViewById(R.id.et_min_delay_ms);
        etMaxDelayMs = findViewById(R.id.et_max_delay_ms);
        Button btnSaveSettings = findViewById(R.id.btn_save_settings);
        tvLastSaved = findViewById(R.id.tv_last_saved);

        projectionManager = (MediaProjectionManager)
                getSystemService(Context.MEDIA_PROJECTION_SERVICE);

        btnOverlay.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M &&
                        !Settings.canDrawOverlays(MainActivity.this)) {
                    Intent intent = new Intent(
                            Settings.ACTION_MANAGE_OVERLAY_PERMISSION,
                            Uri.parse("package:" + getPackageName()));
                    startActivityForResult(intent, REQ_OVERLAY);
                } else {
                    Toast.makeText(MainActivity.this,
                            "Overlay permission already granted", Toast.LENGTH_SHORT).show();
                }
            }
        });

        btnAccess.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                startActivity(new Intent(Settings.ACTION_ACCESSIBILITY_SETTINGS));
            }
        });

        btnStart.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.M &&
                        !Settings.canDrawOverlays(MainActivity.this)) {
                    Toast.makeText(MainActivity.this,
                            "Grant Overlay permission first", Toast.LENGTH_SHORT).show();
                    return;
                }
                if (!AutoClickService.isConnected()) {
                    Toast.makeText(MainActivity.this,
                            "Enable Accessibility Service first", Toast.LENGTH_SHORT).show();
                    return;
                }
                if (Build.VERSION.SDK_INT >= 33 &&
                        checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS)
                                != PackageManager.PERMISSION_GRANTED) {
                    requestPermissions(
                            new String[]{Manifest.permission.POST_NOTIFICATIONS},
                            REQ_POST_NOTIFICATIONS);
                }
                startActivityForResult(
                        projectionManager.createScreenCaptureIntent(), REQ_MEDIA_PROJECTION);
            }
        });

        btnSaveSettings.setOnClickListener(new View.OnClickListener() {
            @Override
            public void onClick(View v) {
                saveDelaySettings();
            }
        });

        if (Build.VERSION.SDK_INT >= 33 &&
                checkSelfPermission(Manifest.permission.POST_NOTIFICATIONS)
                        != PackageManager.PERMISSION_GRANTED) {
            requestPermissions(
                    new String[]{Manifest.permission.POST_NOTIFICATIONS},
                    REQ_POST_NOTIFICATIONS);
        }

        loadDelaySettings();
        updateStatusText();
    }

    @Override
    protected void onResume() {
        super.onResume();
        loadDelaySettings();
        updateStatusText();
    }

    private void loadDelaySettings() {
        SharedPreferences prefs = getSharedPreferences(PREFS_SETTINGS, MODE_PRIVATE);
        int minDelay = prefs.getInt(KEY_MIN_DELAY_MS, DEFAULT_MIN_DELAY_MS);
        int maxDelay = prefs.getInt(KEY_MAX_DELAY_MS, DEFAULT_MAX_DELAY_MS);
        long lastSaved = prefs.getLong(KEY_LAST_SAVED_TIME, 0L);

        etMinDelayMs.setText(String.valueOf(minDelay));
        etMaxDelayMs.setText(String.valueOf(maxDelay));
        updateLastSavedLabel(lastSaved);
    }

    private void saveDelaySettings() {
        String minStr = etMinDelayMs.getText().toString().trim();
        String maxStr = etMaxDelayMs.getText().toString().trim();

        int minDelay;
        int maxDelay;
        try {
            minDelay = Integer.parseInt(minStr);
            maxDelay = Integer.parseInt(maxStr);
        } catch (NumberFormatException e) {
            Toast.makeText(this,
                    "Enter valid delay values in milliseconds ("
                            + MIN_ALLOWED_DELAY_MS + "–" + MAX_ALLOWED_DELAY_MS + ")",
                    Toast.LENGTH_SHORT).show();
            return;
        }

        if (minDelay < MIN_ALLOWED_DELAY_MS || minDelay > MAX_ALLOWED_DELAY_MS ||
                maxDelay < MIN_ALLOWED_DELAY_MS || maxDelay > MAX_ALLOWED_DELAY_MS) {
            Toast.makeText(this,
                    "Delays must be between " + MIN_ALLOWED_DELAY_MS
                            + " and " + MAX_ALLOWED_DELAY_MS + " ms",
                    Toast.LENGTH_SHORT).show();
            return;
        }

        if (maxDelay < minDelay) {
            Toast.makeText(this,
                    "Max delay must be greater than or equal to Min delay",
                    Toast.LENGTH_SHORT).show();
            return;
        }

        long now = System.currentTimeMillis();
        getSharedPreferences(PREFS_SETTINGS, MODE_PRIVATE)
                .edit()
                .putInt(KEY_MIN_DELAY_MS, minDelay)
                .putInt(KEY_MAX_DELAY_MS, maxDelay)
                .putLong(KEY_LAST_SAVED_TIME, now)
                .apply();

        updateLastSavedLabel(now);
        Toast.makeText(this,
                "Saved delay: " + minDelay + "–" + maxDelay + " ms",
                Toast.LENGTH_SHORT).show();
    }

    private void updateLastSavedLabel(long timestampMs) {
        if (timestampMs <= 0L) {
            tvLastSaved.setText("Not saved yet (default: "
                    + DEFAULT_MIN_DELAY_MS + "–" + DEFAULT_MAX_DELAY_MS + " ms)");
        } else {
            SimpleDateFormat sdf = new SimpleDateFormat("dd MMM yyyy, hh:mm:ss a", Locale.getDefault());
            tvLastSaved.setText("Last Saved: " + sdf.format(new Date(timestampMs)));
        }
    }

    private void updateStatusText() {
        boolean overlayOk = Build.VERSION.SDK_INT < Build.VERSION_CODES.M ||
                Settings.canDrawOverlays(this);
        boolean accessOk = AutoClickService.isConnected();
        boolean allPermsOk = overlayOk && accessOk;

        stylePermissionButton(btnOverlay, overlayOk,
                overlayOk ? "✓ 1. Overlay Permission Granted" : "1. Grant Overlay Permission");
        stylePermissionButton(btnAccess, accessOk,
                accessOk ? "✓ 2. Accessibility Service Enabled" : "2. Enable Accessibility Service");
        stylePermissionButton(btnStart, allPermsOk,
                allPermsOk ? "✓ 3. Start Screen Capture & Bot" : "3. Start Screen Capture & Bot");

        tvStatus.setText("Overlay: " + (overlayOk ? "OK" : "NO") +
                " | Accessibility: " + (accessOk ? "OK" : "NO"));
    }

    private void stylePermissionButton(Button btn, boolean granted, String label) {
        int bgColor = granted ? COLOR_DARK_GREEN : COLOR_GRAY;
        btn.setText(label);
        btn.setTextColor(Color.WHITE);
        btn.setBackgroundColor(bgColor);
        btn.setBackgroundTintList(ColorStateList.valueOf(bgColor));
    }

    @Override
    protected void onActivityResult(int requestCode, int resultCode, Intent data) {
        super.onActivityResult(requestCode, resultCode, data);
        if (requestCode == REQ_MEDIA_PROJECTION && resultCode == RESULT_OK && data != null) {
            Intent serviceIntent = new Intent(this, FloatingBotService.class);
            serviceIntent.putExtra("resultCode", resultCode);
            serviceIntent.putExtra("data", data);
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                startForegroundService(serviceIntent);
            } else {
                startService(serviceIntent);
            }
            moveTaskToBack(true);
        }
    }
}