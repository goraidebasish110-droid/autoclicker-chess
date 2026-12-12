package com.autobot.chesshelper;

import android.accessibilityservice.AccessibilityService;
import android.accessibilityservice.GestureDescription;
import android.graphics.Path;
import android.graphics.Rect;
import android.os.Handler;
import android.os.Looper;
import android.view.accessibility.AccessibilityEvent;
import android.view.accessibility.AccessibilityNodeInfo;

import java.util.ArrayDeque;
import java.util.Locale;
import java.util.Queue;
import java.util.regex.Pattern;

public class AutoClickService extends AccessibilityService {
    private static AutoClickService instance;
    private static final Handler mainHandler = new Handler(Looper.getMainLooper());
    private static final Pattern COUNTDOWN_PATTERN =
            Pattern.compile(".*(\\b\\d+\\s*s\\b|reward\\s+in|seconds?|remaining|watch\\s+ad).*",
                    Pattern.CASE_INSENSITIVE);

    @Override
    protected void onServiceConnected() {
        super.onServiceConnected();
        instance = this;
    }

    @Override
    public void onAccessibilityEvent(AccessibilityEvent event) {
    }

    @Override
    public void onInterrupt() {
        instance = null;
    }

    @Override
    public void onDestroy() {
        super.onDestroy();
        instance = null;
    }

    public static boolean isConnected() {
        return instance != null;
    }

    public static void tap(float x, float y) {
        tapHold(x, y, 120);
    }

    public static void tapHold(float x, float y, long durationMs) {
        if (instance == null || x < 0 || y < 0) return;
        Path path = new Path();
        path.moveTo(x, y);
        GestureDescription.StrokeDescription stroke =
                new GestureDescription.StrokeDescription(path, 0, durationMs);
        GestureDescription.Builder builder = new GestureDescription.Builder();
        builder.addStroke(stroke);
        instance.dispatchGesture(builder.build(), null, null);
    }

    public static void drag(float x1, float y1, float x2, float y2) {
        if (instance == null || x1 < 0 || y1 < 0 || x2 < 0 || y2 < 0) return;
        Path path = new Path();
        path.moveTo(x1, y1);
        path.lineTo(x2, y2);
        GestureDescription.StrokeDescription stroke =
                new GestureDescription.StrokeDescription(path, 0, 320);
        GestureDescription.Builder builder = new GestureDescription.Builder();
        builder.addStroke(stroke);
        instance.dispatchGesture(builder.build(), null, null);
    }

    public static String getForegroundPackageName() {
        if (instance == null) return null;
        AccessibilityNodeInfo root = null;
        try {
            root = instance.getRootInActiveWindow();
            if (root != null && root.getPackageName() != null) {
                return root.getPackageName().toString();
            }
        } catch (Exception ignored) {
        } finally {
            if (root != null) {
                try {
                    root.recycle();
                } catch (Exception ignored) {
                }
            }
        }
        return null;
    }

    public static boolean isRedirectedExternally(String chessPackageName) {
        if (instance == null || chessPackageName == null || chessPackageName.isEmpty()) {
            return false;
        }
        String fg = getForegroundPackageName();
        if (fg == null || fg.isEmpty()) return false;
        return !fg.equals(chessPackageName)
                && !fg.equals(instance.getPackageName())
                && !fg.equals("com.android.systemui");
    }

    public static void recoverFromExternalRedirect(
            final String chessPackageName, final Runnable onRecovered) {
        if (instance == null) return;
        recoverRedirectAttempt(chessPackageName, 0, onRecovered);
    }

    private static void recoverRedirectAttempt(
            final String chessPackageName, final int attempt, final Runnable onRecovered) {
        if (instance == null) return;
        if (!isRedirectedExternally(chessPackageName) || attempt >= 3) {
            if (onRecovered != null) {
                mainHandler.post(onRecovered);
            }
            return;
        }

        instance.performGlobalAction(GLOBAL_ACTION_BACK);
        mainHandler.postDelayed(new Runnable() {
            @Override
            public void run() {
                recoverRedirectAttempt(chessPackageName, attempt + 1, onRecovered);
            }
        }, 850);
    }

    /**
     * Scans the active window accessibility tree for ad close/skip controls (ignoring countdowns)
     * and clicks via ACTION_CLICK or gesture tap. Falls back to corner coordinate taps if none found.
     */
    public static boolean dismissAdViaAccessibility(float screenW, float screenH) {
        if (instance == null) return false;
        AccessibilityNodeInfo root = null;
        try {
            root = instance.getRootInActiveWindow();
            if (root != null) {
                AccessibilityNodeInfo match = findAdCloseNode(root, screenW, screenH);
                if (match != null) {
                    boolean clicked = clickNodeOrTap(match);
                    try {
                        match.recycle();
                    } catch (Exception ignored) {
                    }
                    if (clicked) return true;
                }
            }
        } catch (Exception ignored) {
        } finally {
            if (root != null) {
                try {
                    root.recycle();
                } catch (Exception ignored) {
                }
            }
        }

        // Corner coordinate fallback
        tap(screenW * 0.93f, screenH * 0.06f);
        mainHandler.postDelayed(new Runnable() {
            @Override
            public void run() {
                tap(screenW * 0.07f, screenH * 0.06f);
            }
        }, 700);
        mainHandler.postDelayed(new Runnable() {
            @Override
            public void run() {
                tap(screenW * 0.92f, screenH * 0.10f);
            }
        }, 1400);
        return false;
    }

    private static AccessibilityNodeInfo findAdCloseNode(
            AccessibilityNodeInfo root, float screenW, float screenH) {
        Queue<AccessibilityNodeInfo> queue = new ArrayDeque<>();
        int count = root.getChildCount();
        for (int i = 0; i < count; i++) {
            AccessibilityNodeInfo child = root.getChild(i);
            if (child != null) queue.add(child);
        }

        AccessibilityNodeInfo bestMatch = null;
        while (!queue.isEmpty()) {
            AccessibilityNodeInfo node = queue.poll();
            if (node == null) continue;

            if (bestMatch == null && isMatchingAdCloseNode(node, screenW, screenH)) {
                bestMatch = node;
                // Still drain and recycle remaining queued nodes safely
                continue;
            }

            int childCount = node.getChildCount();
            for (int i = 0; i < childCount; i++) {
                AccessibilityNodeInfo child = node.getChild(i);
                if (child != null) queue.add(child);
            }
            try {
                node.recycle();
            } catch (Exception ignored) {
            }
        }
        return bestMatch;
    }

    private static boolean isMatchingAdCloseNode(
            AccessibilityNodeInfo node, float screenW, float screenH) {
        if (!node.isVisibleToUser()) return false;

        Rect bounds = new Rect();
        node.getBoundsInScreen(bounds);
        if (bounds.isEmpty() || bounds.width() <= 0 || bounds.height() <= 0) return false;
        // Skip oversized full-screen ad containers
        if (bounds.width() > screenW * 0.60f || bounds.height() > screenH * 0.25f) return false;

        CharSequence textCs = node.getText();
        CharSequence descCs = node.getContentDescription();
        String viewId = node.getViewIdResourceName();

        String text = textCs != null ? textCs.toString().trim() : "";
        String desc = descCs != null ? descCs.toString().trim() : "";

        if (isCountdownText(text) || isCountdownText(desc)) {
            return false;
        }

        if (matchesSkipKeyword(text) || matchesSkipKeyword(desc)) {
            return true;
        }

        if (viewId != null && (node.isClickable() || bounds.width() <= screenW * 0.25f)) {
            int slash = viewId.lastIndexOf('/');
            String shortId = (slash >= 0 ? viewId.substring(slash + 1) : viewId)
                    .toLowerCase(Locale.US);
            if (shortId.contains("skip") || shortId.contains("close") || shortId.contains("dismiss")) {
                return true;
            }
        }
        return false;
    }

    private static boolean isCountdownText(String s) {
        if (s == null || s.isEmpty()) return false;
        return COUNTDOWN_PATTERN.matcher(s).matches();
    }

    private static boolean matchesSkipKeyword(String raw) {
        if (raw == null || raw.isEmpty()) return false;
        String s = raw.toLowerCase(Locale.US).trim();
        if (s.equals("x") || s.equals("×") || s.equals("✕") || s.equals(">>")) return true;
        if (s.equals("skip") || s.equals("skip ad") || s.equals("skip video")) return true;
        if (s.equals("close") || s.equals("close ad") || s.equals("dismiss")) return true;
        if (s.equals("no thanks") || s.equals("continue")) return true;
        return s.contains("skip ad") || s.contains("close ad") || s.contains("no thanks");
    }

    private static boolean clickNodeOrTap(AccessibilityNodeInfo node) {
        AccessibilityNodeInfo target = node;
        boolean clicked = false;
        if (target.isClickable()) {
            clicked = target.performAction(AccessibilityNodeInfo.ACTION_CLICK);
        } else {
            AccessibilityNodeInfo p1 = target.getParent();
            if (p1 != null) {
                if (p1.isClickable()) {
                    clicked = p1.performAction(AccessibilityNodeInfo.ACTION_CLICK);
                } else {
                    AccessibilityNodeInfo p2 = p1.getParent();
                    if (p2 != null) {
                        if (p2.isClickable()) {
                            clicked = p2.performAction(AccessibilityNodeInfo.ACTION_CLICK);
                        }
                        try {
                            p2.recycle();
                        } catch (Exception ignored) {
                        }
                    }
                }
                try {
                    p1.recycle();
                } catch (Exception ignored) {
                }
            }
        }

        if (!clicked) {
            Rect rect = new Rect();
            node.getBoundsInScreen(rect);
            if (!rect.isEmpty()) {
                tap(rect.exactCenterX(), rect.exactCenterY());
                clicked = true;
            }
        }
        return clicked;
    }
}
