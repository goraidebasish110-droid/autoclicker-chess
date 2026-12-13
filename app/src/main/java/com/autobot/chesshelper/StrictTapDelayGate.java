package com.autobot.chesshelper;

import java.util.Random;

/**
 * Enforces an unbreakable minimum interval between consecutive Accessibility taps/drags
 * and computes human-like random delays within [minDelayMs, maxDelayMs].
 */
public class StrictTapDelayGate {
    public static final int ABSOLUTE_MIN_DELAY_MS = 200;
    public static final int ABSOLUTE_MAX_DELAY_MS = 10000;

    private final Random random;
    private long lastTapElapsedMs = 0L;

    public StrictTapDelayGate() {
        this(new Random());
    }

    public StrictTapDelayGate(Random random) {
        this.random = random;
    }

    public static int clampMinDelay(int minDelayMs) {
        return Math.max(ABSOLUTE_MIN_DELAY_MS, Math.min(ABSOLUTE_MAX_DELAY_MS, minDelayMs));
    }

    public static int clampMaxDelay(int minDelayMs, int maxDelayMs) {
        int clampedMin = clampMinDelay(minDelayMs);
        int clampedMax = Math.max(ABSOLUTE_MIN_DELAY_MS, Math.min(ABSOLUTE_MAX_DELAY_MS, maxDelayMs));
        return Math.max(clampedMin, clampedMax);
    }

    public synchronized int computeRandomMoveDelayMs(int minDelayMs, int maxDelayMs) {
        int min = clampMinDelay(minDelayMs);
        int max = clampMaxDelay(min, maxDelayMs);
        return min + random.nextInt(max - min + 1);
    }

    public synchronized long getRequiredWaitMs(long nowElapsedMs, int minDelayMs) {
        if (lastTapElapsedMs <= 0L) {
            return 0L;
        }
        int min = clampMinDelay(minDelayMs);
        long elapsed = nowElapsedMs - lastTapElapsedMs;
        if (elapsed < 0L) {
            return min;
        }
        return Math.max(0L, min - elapsed);
    }

    public synchronized void recordTap(long nowElapsedMs) {
        this.lastTapElapsedMs = nowElapsedMs;
    }

    public synchronized long getLastTapElapsedMs() {
        return lastTapElapsedMs;
    }

    public synchronized void reset() {
        lastTapElapsedMs = 0L;
    }
}
