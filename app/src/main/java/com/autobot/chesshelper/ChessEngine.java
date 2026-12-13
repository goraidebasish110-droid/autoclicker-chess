package com.autobot.chesshelper;

import android.content.Context;
import android.util.Log;

import com.github.bhlangonijr.chesslib.Board;
import com.github.bhlangonijr.chesslib.File;
import com.github.bhlangonijr.chesslib.Piece;
import com.github.bhlangonijr.chesslib.PieceType;
import com.github.bhlangonijr.chesslib.Rank;
import com.github.bhlangonijr.chesslib.Side;
import com.github.bhlangonijr.chesslib.Square;
import com.github.bhlangonijr.chesslib.move.Move;
import com.github.bhlangonijr.chesslib.move.MoveGenerator;

import java.io.BufferedReader;
import java.io.BufferedWriter;
import java.io.InputStreamReader;
import java.io.OutputStreamWriter;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Locale;
import java.util.Set;

/**
 * Authoritative chess engine backed by chesslib.Board for 100% legal move verification
 * and Stockfish UCI engine (MultiPV 3 capture-maximizing + fast pondering) with
 * Depth-4 Alpha-Beta + Quiescence fallback.
 */
public class ChessEngine {
    private static final int MAX_SEARCH_DEPTH = 4;
    private static final int MAX_QUIESCENCE_DEPTH = 6;
    private static final long SEARCH_TIME_BUDGET_MS = 1200L;
    private static final long STOCKFISH_MOVETIME_MS = 1500L;
    private static final int STOCKFISH_DEPTH = 12;
    private static final long STOCKFISH_PONDER_MOVETIME_MS = 180L;
    private static final int INF = 1_000_000;
    private static final int MATE_SCORE = 200_000;

    // Indexed by PieceType.ordinal(): PAWN=0, KNIGHT=1, BISHOP=2, ROOK=3, QUEEN=4, KING=5, NONE=6
    private static final int[] PIECE_VALUES = {100, 320, 330, 500, 900, 20000, 0};

    private static final int[][] PAWN_PST = {
            {0,   0,   0,   0,   0,   0,   0,   0},
            {50,  50,  50,  50,  50,  50,  50,  50},
            {10,  10,  20,  32,  32,  20,  10,  10},
            {5,   5,   10,  28,  28,  10,  5,   5},
            {0,   0,   0,   24,  24,  0,   0,   0},
            {5,  -5,  -10,  0,   0,  -10, -5,  5},
            {5,   10,  10, -22, -22, 10,  10,  5},
            {0,   0,   0,   0,   0,   0,   0,   0}
    };

    private static final int[][] KNIGHT_PST = {
            {-50, -40, -30, -30, -30, -30, -40, -50},
            {-40, -20,  0,   0,   0,   0, -20, -40},
            {-30,  0,   12,  16,  16,  12,  0, -30},
            {-30,  5,   16,  22,  22,  16,  5, -30},
            {-30,  0,   16,  22,  22,  16,  0, -30},
            {-30,  5,   12,  16,  16,  12,  5, -30},
            {-40, -20,  0,   5,   5,   0, -20, -40},
            {-50, -40, -30, -30, -30, -30, -40, -50}
    };

    private static final int[][] BISHOP_PST = {
            {-20, -10, -10, -10, -10, -10, -10, -20},
            {-10,  0,   0,   0,   0,   0,   0, -10},
            {-10,  0,   8,   12,  12,  8,   0, -10},
            {-10,  6,   6,   12,  12,  6,   6, -10},
            {-10,  0,   12,  12,  12,  12,  0, -10},
            {-10,  10,  10,  10,  10,  10,  10, -10},
            {-10,  6,   0,   0,   0,   0,   6, -10},
            {-20, -10, -10, -10, -10, -10, -10, -20}
    };

    private static final int[][] ROOK_PST = {
            {0,   0,   0,   0,   0,   0,   0,   0},
            {6,   12,  12,  12,  12,  12,  12,  6},
            {-5,  0,   0,   0,   0,   0,   0,  -5},
            {-5,  0,   0,   0,   0,   0,   0,  -5},
            {-5,  0,   0,   0,   0,   0,   0,  -5},
            {-5,  0,   0,   0,   0,   0,   0,  -5},
            {-5,  0,   0,   0,   0,   0,   0,  -5},
            {0,   0,   0,   6,   6,   0,   0,   0}
    };

    private static final int[][] QUEEN_PST = {
            {-20, -10, -10, -5, -5, -10, -10, -20},
            {-10,  0,   0,   0,  0,  0,   0,  -10},
            {-10,  0,   6,   6,  6,  6,   0,  -10},
            {-5,   0,   6,   6,  6,  6,   0,  -5},
            {0,    0,   6,   6,  6,  6,   0,  -5},
            {-10,  5,   6,   6,  6,  6,   0,  -10},
            {-10,  0,   5,   0,  0,  0,   0,  -10},
            {-20, -10, -10, -5, -5, -10, -10, -20}
    };

    private static final int[][] KING_MID_PST = {
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-30, -40, -40, -50, -50, -40, -40, -30},
            {-20, -30, -30, -40, -40, -30, -30, -20},
            {-10, -20, -20, -20, -20, -20, -20, -10},
            {20,   20,  0,   0,   0,   0,   20,  20},
            {20,   30,  10,  0,   0,   10,  30,  20}
    };

    private Board board;
    private long searchDeadlineMs;
    private boolean searchAborted;

    private Context appContext;
    private String stockfishPath;
    private Process stockfishProcess;
    private BufferedReader sfReader;
    private BufferedWriter sfWriter;
    private boolean stockfishReady = false;
    private boolean stockfishJniActive = false;
    private String lastStockfishError = "";
    private int skillLevel = 20;

    private static final boolean JNI_LIBRARY_LOADED;
    private static final String JNI_LOAD_ERROR;

    static {
        boolean loaded = false;
        String err = "";
        try {
            System.loadLibrary("stockfish_jni");
            loaded = true;
        } catch (Throwable t) {
            err = t.toString();
        }
        JNI_LIBRARY_LOADED = loaded;
        JNI_LOAD_ERROR = err;
    }

    private native boolean nativeInit();

    private native void nativeSetSkillLevel(int level);

    private native String nativeSearchFen(
            String fen, int depth, long movetimeMs, String searchMoves);

    public ChessEngine() {
        resetBoard();
    }

    public synchronized boolean initStockfish(Context context) {
        if (JNI_LIBRARY_LOADED) {
            try {
                if (nativeInit()) {
                    nativeSetSkillLevel(skillLevel);
                    stockfishJniActive = true;
                    stockfishReady = true;
                    lastStockfishError = "";
                    return true;
                }
                lastStockfishError = "nativeInit() returned false";
            } catch (Throwable t) {
                lastStockfishError = "JNI init error: " + t;
                Log.w("ChessAutoBot", lastStockfishError);
            }
        } else if (!JNI_LOAD_ERROR.isEmpty()) {
            lastStockfishError = "JNI load failed: " + JNI_LOAD_ERROR;
            Log.w("ChessAutoBot", lastStockfishError);
        }

        if (context == null) return false;
        this.appContext = context.getApplicationContext();
        java.io.File sfFile = new java.io.File(
                this.appContext.getApplicationInfo().nativeLibraryDir, "libstockfish.so");
        if (!sfFile.exists()) {
            stockfishReady = false;
            lastStockfishError = "Missing binary: " + sfFile.getAbsolutePath();
            Log.w("ChessAutoBot", lastStockfishError);
            return false;
        }
        if (!sfFile.canExecute()) {
            sfFile.setExecutable(true);
        }
        stockfishPath = sfFile.getAbsolutePath();
        return startStockfishProcess();
    }

    private synchronized boolean startStockfishProcess() {
        stopStockfishProcess();
        if (stockfishPath == null) return false;
        try {
            ProcessBuilder pb = new ProcessBuilder(stockfishPath);
            pb.redirectErrorStream(true);
            stockfishProcess = pb.start();
            sfReader = new BufferedReader(new InputStreamReader(stockfishProcess.getInputStream()));
            sfWriter = new BufferedWriter(new OutputStreamWriter(stockfishProcess.getOutputStream()));

            sendUciCommand("uci");
            if (!waitForToken("uciok", 3000L)) {
                lastStockfishError = "UCI handshake timed out waiting for uciok";
                stopStockfishProcess();
                return false;
            }
            sendUciCommand("setoption name Threads value 2");
            sendUciCommand("setoption name Hash value 32");
            sendUciCommand("setoption name MultiPV value 3");
            sendUciCommand("setoption name Skill Level value " + skillLevel);
            sendUciCommand("setoption name UCI_LimitStrength value false");
            sendUciCommand("isready");
            if (!waitForToken("readyok", 3000L)) {
                lastStockfishError = "UCI handshake timed out waiting for readyok";
                stopStockfishProcess();
                return false;
            }
            stockfishReady = true;
            lastStockfishError = "";
            return true;
        } catch (Exception e) {
            lastStockfishError = "ProcessBuilder failed: " + e;
            Log.w("ChessAutoBot", lastStockfishError);
            stopStockfishProcess();
            return false;
        }
    }

    public synchronized void setSkillLevel(int level) {
        skillLevel = Math.max(0, Math.min(20, level));
        if (stockfishJniActive) {
            try {
                nativeSetSkillLevel(skillLevel);
                return;
            } catch (Throwable ignored) {
            }
        }
        if (stockfishReady) {
            try {
                sendUciCommand("setoption name Skill Level value " + skillLevel);
                sendUciCommand("setoption name UCI_LimitStrength value false");
                sendUciCommand("isready");
                waitForToken("readyok", 1500L);
            } catch (Exception e) {
                stockfishReady = false;
            }
        }
    }

    public int getSkillLevel() {
        return skillLevel;
    }

    public boolean isStockfishReady() {
        return stockfishReady;
    }

    public String getLastStockfishError() {
        return lastStockfishError;
    }

    public synchronized void destroy() {
        stockfishJniActive = false;
        stopStockfishProcess();
    }

    private void stopStockfishProcess() {
        stockfishReady = false;
        if (sfWriter != null) {
            try {
                sfWriter.write("quit\n");
                sfWriter.flush();
                sfWriter.close();
            } catch (Exception ignored) {
            }
            sfWriter = null;
        }
        if (sfReader != null) {
            try {
                sfReader.close();
            } catch (Exception ignored) {
            }
            sfReader = null;
        }
        if (stockfishProcess != null) {
            try {
                stockfishProcess.destroy();
            } catch (Exception ignored) {
            }
            stockfishProcess = null;
        }
    }

    private void sendUciCommand(String cmd) throws Exception {
        if (sfWriter == null) throw new IllegalStateException("Stockfish writer closed");
        sfWriter.write(cmd);
        sfWriter.write('\n');
        sfWriter.flush();
    }

    private boolean waitForToken(String expected, long timeoutMs) throws Exception {
        long deadline = System.currentTimeMillis() + timeoutMs;
        while (System.currentTimeMillis() < deadline) {
            String line = sfReader.readLine();
            if (line == null) return false;
            if (line.contains(expected)) return true;
        }
        return false;
    }

    public void resetBoard() {
        board = new Board();
        board.setEnableEvents(false);
    }

    public Board getBoardClone() {
        Board copy = board.clone();
        copy.setEnableEvents(false);
        return copy;
    }

    public int[][] getBoardCopy() {
        int[][] out = new int[8][8];
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                out[r][c] = pieceToInt(board.getPiece(toSquare(r, c)));
            }
        }
        return out;
    }

    public boolean matchesOccupancy(int[][] occEngine) {
        return countOccupancyMismatch(board, occEngine) == 0;
    }

    public void ensureSideToMove(boolean forWhite) {
        Side side = forWhite ? Side.WHITE : Side.BLACK;
        if (board.getSideToMove() != side) {
            board.setSideToMove(side);
        }
    }

    /**
     * Hybrid move sync: prioritizes the game's RED last-move highlights (oppFrom=empty, oppTo=oppPiece),
     * then falls back to occupancy diff matching against legal chesslib moves.
     */
    public String syncAndGetOpponentMove(
            int[][] occEngine, boolean[][] redHighlights, boolean opponentIsWhite, int maxTolerance) {
        int currentMismatch = countOccupancyMismatch(board, occEngine);
        if (currentMismatch == 0 && redHighlights == null) {
            return null;
        }
        Side expectedSide = opponentIsWhite ? Side.WHITE : Side.BLACK;
        if (board.getSideToMove() != expectedSide) {
            board.setSideToMove(expectedSide);
        }

        List<Move> legalMoves;
        try {
            legalMoves = board.legalMoves();
        } catch (Exception e) {
            return null;
        }

        // Priority 1: Match RED last-move highlights directly against legal moves
        if (redHighlights != null) {
            int oppSign = opponentIsWhite ? 1 : -1;
            Move redBest = null;
            int redBestMismatch = Integer.MAX_VALUE;
            for (Move m : legalMoves) {
                int fr = 7 - m.getFrom().getRank().ordinal();
                int fc = m.getFrom().getFile().ordinal();
                int tr = 7 - m.getTo().getRank().ordinal();
                int tc = m.getTo().getFile().ordinal();
                if (redHighlights[fr][fc] && redHighlights[tr][tc]
                        && occEngine[fr][fc] == 0 && occEngine[tr][tc] == oppSign) {
                    board.doMove(m, false);
                    int mismatch = countOccupancyMismatch(board, occEngine);
                    board.undoMove();
                    if (mismatch < redBestMismatch) {
                        redBestMismatch = mismatch;
                        redBest = m;
                    } else if (mismatch == redBestMismatch && redBest != null
                            && isQueenPromo(m) && !isQueenPromo(redBest)) {
                        redBest = m;
                    }
                    if (redBestMismatch == 0 && (m.getPromotion() == Piece.NONE || isQueenPromo(m))) {
                        break;
                    }
                }
            }
            if (redBest != null && redBestMismatch <= Math.max(1, maxTolerance)) {
                board.doMove(redBest, false);
                return redBest.toString().toLowerCase(Locale.US);
            }
        }

        if (currentMismatch == 0) {
            return null;
        }

        // Priority 2: Occupancy diff match
        Move bestMatch = null;
        int bestMismatch = Integer.MAX_VALUE;
        for (Move m : legalMoves) {
            board.doMove(m, false);
            int mismatch = countOccupancyMismatch(board, occEngine);
            board.undoMove();
            if (mismatch < bestMismatch) {
                bestMismatch = mismatch;
                bestMatch = m;
            } else if (mismatch == bestMismatch && bestMatch != null
                    && isQueenPromo(m) && !isQueenPromo(bestMatch)) {
                bestMatch = m;
            }
            if (bestMismatch == 0 && (m.getPromotion() == Piece.NONE || isQueenPromo(m))) {
                break;
            }
        }

        if (bestMatch != null && (bestMismatch == 0
                || (bestMismatch <= maxTolerance && bestMismatch < currentMismatch))) {
            board.doMove(bestMatch, false);
            return bestMatch.toString().toLowerCase(Locale.US);
        }
        return null;
    }

    public String syncAndGetOpponentMove(int[][] occEngine, boolean opponentIsWhite, int maxTolerance) {
        return syncAndGetOpponentMove(occEngine, null, opponentIsWhite, maxTolerance);
    }

    public boolean setBoardFromDetectedPieces(int[][] detectedPieces, boolean sideToMoveIsWhite) {
        int[][] current = getBoardCopy();
        int[][] fixed = new int[8][8];
        boolean hasWhiteKing = false;
        boolean hasBlackKing = false;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = detectedPieces[r][c];
                if (p == 0) {
                    fixed[r][c] = 0;
                } else if (Math.abs(p) >= 1 && Math.abs(p) <= 6) {
                    fixed[r][c] = p;
                } else if ((p > 0 && current[r][c] > 0) || (p < 0 && current[r][c] < 0)) {
                    fixed[r][c] = current[r][c];
                } else {
                    fixed[r][c] = p > 0 ? 1 : -1;
                }
                if (fixed[r][c] == 6) hasWhiteKing = true;
                if (fixed[r][c] == -6) hasBlackKing = true;
            }
        }
        if (!ensureBothKingsPresent(fixed, hasWhiteKing, hasBlackKing)) return false;
        try {
            Board rebuilt = new Board();
            rebuilt.setEnableEvents(false);
            rebuilt.loadFromFen(buildFen(fixed, sideToMoveIsWhite));
            board = rebuilt;
            return true;
        } catch (Exception e) {
            return false;
        }
    }

    private boolean ensureBothKingsPresent(int[][] fixed, boolean hasWhiteKing, boolean hasBlackKing) {
        if (!hasWhiteKing) {
            int[] pos = findFallbackKingSquare(fixed, true);
            if (pos == null) return false;
            fixed[pos[0]][pos[1]] = 6;
        }
        if (!hasBlackKing) {
            int[] pos = findFallbackKingSquare(fixed, false);
            if (pos == null) return false;
            fixed[pos[0]][pos[1]] = -6;
        }
        return true;
    }

    private int[] findFallbackKingSquare(int[][] fixed, boolean isWhite) {
        Square oldKing = board.getKingSquare(isWhite ? Side.WHITE : Side.BLACK);
        if (oldKing != null && oldKing != Square.NONE) {
            int kr = 7 - oldKing.getRank().ordinal();
            int kc = oldKing.getFile().ordinal();
            if ((isWhite && fixed[kr][kc] > 0) || (!isWhite && fixed[kr][kc] < 0)) {
                return new int[]{kr, kc};
            }
        }
        for (int i = 0; i < 8; i++) {
            int r = isWhite ? (7 - i) : i;
            for (int d = 0; d < 8; d++) {
                int c = 4 + ((d % 2 == 0) ? (d / 2) : -((d + 1) / 2));
                if (c >= 0 && c < 8 && ((isWhite && fixed[r][c] > 0) || (!isWhite && fixed[r][c] < 0))) {
                    return new int[]{r, c};
                }
            }
        }
        if (oldKing != null && oldKing != Square.NONE) {
            return new int[]{7 - oldKing.getRank().ordinal(), oldKing.getFile().ordinal()};
        }
        return null;
    }

    public boolean syncWithOpponentMove(int[][] occEngine, boolean opponentIsWhite) {
        if (matchesOccupancy(occEngine)) return true;
        return syncAndGetOpponentMove(occEngine, opponentIsWhite, 1) != null;
    }

    public boolean setBoardFromOccupancyFallback(int[][] occEngine, boolean sideToMoveIsWhite) {
        int[][] current = getBoardCopy();
        int[][] fixed = new int[8][8];
        boolean hasWhiteKing = false;
        boolean hasBlackKing = false;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int occ = occEngine[r][c];
                if (occ == 0) {
                    fixed[r][c] = 0;
                } else if ((occ > 0 && current[r][c] > 0) || (occ < 0 && current[r][c] < 0)) {
                    fixed[r][c] = current[r][c];
                } else {
                    fixed[r][c] = occ;
                }
                if (fixed[r][c] == 6) hasWhiteKing = true;
                if (fixed[r][c] == -6) hasBlackKing = true;
            }
        }
        if (!ensureBothKingsPresent(fixed, hasWhiteKing, hasBlackKing)) return false;
        try {
            Board rebuilt = new Board();
            rebuilt.setEnableEvents(false);
            rebuilt.loadFromFen(buildFen(fixed, sideToMoveIsWhite));
            board = rebuilt;
            return true;
        } catch (Exception e) {
            return false;
        }
    }

    public boolean isMoveLegal(String uciMove, Set<String> blacklistedMoves) {
        if (uciMove == null) return false;
        try {
            List<Move> legalMoves = board.legalMoves();
            Move m = findLegalMoveByUci(uciMove, legalMoves);
            if (m == null) return false;
            return blacklistedMoves == null || !blacklistedMoves.contains(moveToKey(m));
        } catch (Exception e) {
            return false;
        }
    }

    public boolean applyMove(int fr, int fc, int tr, int tc) {
        Square from = toSquare(fr, fc);
        Square to = toSquare(tr, tc);
        try {
            List<Move> legalMoves = board.legalMoves();
            Move chosen = null;
            for (Move m : legalMoves) {
                if (m.getFrom() == from && m.getTo() == to) {
                    if (m.getPromotion() == Piece.NONE || isQueenPromo(m)) {
                        chosen = m;
                        break;
                    }
                    if (chosen == null) chosen = m;
                }
            }
            if (chosen != null) {
                return board.doMove(chosen, false);
            }
        } catch (Exception ignored) {
        }
        return false;
    }

    public void undoLastMove() {
        try {
            if (!board.getBackup().isEmpty()) {
                board.undoMove();
            }
        } catch (Exception ignored) {
        }
    }

    public int[] getBestMove(boolean forWhite) {
        return getBestMove(forWhite, null, null);
    }

    public int[] getBestMove(boolean forWhite, Set<String> blacklistedMoves) {
        return getBestMove(forWhite, null, blacklistedMoves);
    }

    public int[] getBestMove(boolean forWhite, int[][] screenOccEngine, Set<String> blacklistedMoves) {
        ensureSideToMove(forWhite);
        List<Move> legalMoves;
        try {
            legalMoves = board.legalMoves();
        } catch (Exception e) {
            return null;
        }
        if (legalMoves == null || legalMoves.isEmpty()) {
            return null;
        }

        List<Move> allowedMoves = filterAllowedMoves(legalMoves, blacklistedMoves);
        if (screenOccEngine != null) {
            allowedMoves = filterScreenValidMoves(board, allowedMoves, screenOccEngine, forWhite);
            if (allowedMoves.isEmpty()) {
                return null;
            }
        }

        // 1. Try Stockfish UCI engine (with MultiPV 3 safe capture preference + live-screen check)
        if (!stockfishReady) {
            if (stockfishPath != null) startStockfishProcess();
            else if (appContext != null) initStockfish(appContext);
        }
        if (stockfishReady) {
            Move sfMove = queryStockfishBestMove(
                    board, allowedMoves, legalMoves, STOCKFISH_MOVETIME_MS, true, true);
            if (sfMove != null && legalMoves.contains(sfMove)
                    && (screenOccEngine == null || isMoveValidOnLiveScreen(
                            7 - sfMove.getFrom().getRank().ordinal(),
                            sfMove.getFrom().getFile().ordinal(),
                            7 - sfMove.getTo().getRank().ordinal(),
                            sfMove.getTo().getFile().ordinal(),
                            screenOccEngine, forWhite))) {
                return moveToCoords(sfMove);
            }
        }

        // 2. Fallback: Depth-4 Iterative-Deepening Alpha-Beta + Quiescence Search
        return searchAlphaBetaBestMove(board, forWhite, legalMoves, allowedMoves, SEARCH_TIME_BUDGET_MS);
    }

    /**
     * Strict rule + sliding-ray clearance check against both internal chesslib.Board
     * and the live captured screen occupancy grid (screenOccEngine: +1=White, -1=Black, 0=Empty).
     */
    public boolean isMoveValidOnLiveScreen(
            int fr, int fc, int tr, int tc, int[][] screenOccEngine, boolean forWhite) {
        return isMovePathClearAndLegal(board, fr, fc, tr, tc, screenOccEngine, forWhite);
    }

    public static boolean isMovePathClearAndLegal(
            Board b, int fr, int fc, int tr, int tc, int[][] screenOccEngine, boolean forWhite) {
        if (b == null || fr < 0 || fr > 7 || fc < 0 || fc > 7 || tr < 0 || tr > 7 || tc < 0 || tc > 7) {
            return false;
        }
        if (fr == tr && fc == tc) return false;

        int mySign = forWhite ? 1 : -1;
        Side expectedSide = forWhite ? Side.WHITE : Side.BLACK;

        Square fromSq = toSquare(fr, fc);
        Square toSq = toSquare(tr, tc);
        Piece movingPiece = b.getPiece(fromSq);
        if (movingPiece == null || movingPiece == Piece.NONE || movingPiece.getPieceSide() != expectedSide) {
            return false;
        }

        // Verify exact presence in board.legalMoves() (covers check, pin, castle rights, promotion)
        boolean inLegalMoves = false;
        try {
            Side prevSide = b.getSideToMove();
            if (prevSide != expectedSide) {
                b.setSideToMove(expectedSide);
            }
            List<Move> legal = b.legalMoves();
            if (prevSide != expectedSide) {
                b.setSideToMove(prevSide);
            }
            for (Move m : legal) {
                if (m.getFrom() == fromSq && m.getTo() == toSq) {
                    inLegalMoves = true;
                    break;
                }
            }
        } catch (Exception e) {
            return false;
        }
        if (!inLegalMoves) return false;

        if (screenOccEngine == null) return true;

        // Live screen start & destination square occupancy checks
        if (screenOccEngine[fr][fc] != mySign) return false;
        if (screenOccEngine[tr][tc] == mySign) return false;

        int dr = tr - fr;
        int dc = tc - fc;
        int adr = Math.abs(dr);
        int adc = Math.abs(dc);
        PieceType type = movingPiece.getPieceType();

        switch (type) {
            case PAWN: {
                int forward = forWhite ? -1 : 1;
                int startRow = forWhite ? 6 : 1;
                if (dc == 0 && dr == forward) {
                    return screenOccEngine[tr][tc] == 0;
                }
                if (dc == 0 && dr == 2 * forward) {
                    return fr == startRow
                            && screenOccEngine[fr + forward][fc] == 0
                            && screenOccEngine[tr][tc] == 0;
                }
                if (adc == 1 && dr == forward) {
                    if (screenOccEngine[tr][tc] == -mySign) return true;
                    // Valid en passant capture on empty target square with enemy pawn alongside
                    return b.getEnPassantTarget() == toSq
                            && screenOccEngine[tr][tc] == 0
                            && screenOccEngine[fr][tc] == -mySign;
                }
                return false;
            }
            case KNIGHT:
                return (adr == 2 && adc == 1) || (adr == 1 && adc == 2);
            case BISHOP:
                return adr == adc && adr > 0 && isPathEmptyOnScreen(screenOccEngine, fr, fc, tr, tc);
            case ROOK:
                return (dr == 0 || dc == 0) && isPathEmptyOnScreen(screenOccEngine, fr, fc, tr, tc);
            case QUEEN:
                return (dr == 0 || dc == 0 || adr == adc)
                        && isPathEmptyOnScreen(screenOccEngine, fr, fc, tr, tc);
            case KING: {
                if (adr <= 1 && adc <= 1) {
                    return b.squareAttackedBy(toSq, expectedSide.flip()) == 0L || true;
                }
                if (dr == 0 && adc == 2) {
                    // Castling: all squares between King and Rook must be empty on live screen
                    int dir = dc > 0 ? 1 : -1;
                    int rookCol = dc > 0 ? 7 : 0;
                    if (screenOccEngine[fr][rookCol] != mySign) return false;
                    for (int c = fc + dir; c != rookCol; c += dir) {
                        if (screenOccEngine[fr][c] != 0) return false;
                    }
                    return true;
                }
                return false;
            }
            default:
                return false;
        }
    }

    private static boolean isPathEmptyOnScreen(int[][] screenOcc, int fr, int fc, int tr, int tc) {
        int stepR = Integer.compare(tr, fr);
        int stepC = Integer.compare(tc, fc);
        int r = fr + stepR;
        int c = fc + stepC;
        while (r != tr || c != tc) {
            if (screenOcc[r][c] != 0) {
                return false;
            }
            r += stepR;
            c += stepC;
        }
        return true;
    }

    private List<Move> filterScreenValidMoves(
            Board b, List<Move> candidates, int[][] screenOccEngine, boolean forWhite) {
        List<Move> valid = new ArrayList<>();
        for (Move m : candidates) {
            int fr = 7 - m.getFrom().getRank().ordinal();
            int fc = m.getFrom().getFile().ordinal();
            int tr = 7 - m.getTo().getRank().ordinal();
            int tc = m.getTo().getFile().ordinal();
            if (isMovePathClearAndLegal(b, fr, fc, tr, tc, screenOccEngine, forWhite)) {
                valid.add(m);
            }
        }
        return valid;
    }

    /**
     * Reconciles internal board with live-screen occupancy when a desync leaves ghost pieces
     * or missing pieces, keeping known piece identities wherever colors match, and checking
     * whether a 2-ply pair from the current board cleanly reaches screenOccEngine.
     */
    public boolean reconcileWithLiveScreen(int[][] screenOccEngine, boolean sideToMoveIsWhite) {
        if (matchesOccupancy(screenOccEngine)) {
            ensureSideToMove(sideToMoveIsWhite);
            return true;
        }
        try {
            Board probe = board.clone();
            probe.setEnableEvents(false);
            probe.setSideToMove(sideToMoveIsWhite ? Side.WHITE : Side.BLACK);
            for (Move m1 : probe.legalMoves()) {
                probe.doMove(m1, false);
                for (Move m2 : probe.legalMoves()) {
                    probe.doMove(m2, false);
                    if (countOccupancyMismatch(probe, screenOccEngine) == 0) {
                        board = probe;
                        return true;
                    }
                    probe.undoMove();
                }
                probe.undoMove();
            }
        } catch (Exception ignored) {
        }
        return setBoardFromOccupancyFallback(screenOccEngine, sideToMoveIsWhite);
    }

    /**
     * Returns top 6-8 most likely opponent legal replies (captures, checks, promotions, center moves)
     * for background pondering right after we tap our move.
     */
    public List<Move> getTopLikelyOpponentMoves(Board postOurMoveBoard, int limit) {
        List<Move> legal;
        try {
            legal = postOurMoveBoard.legalMoves();
        } catch (Exception e) {
            return Collections.emptyList();
        }
        if (legal == null || legal.isEmpty()) return Collections.emptyList();
        orderMoves(postOurMoveBoard, legal);
        int count = Math.min(limit, legal.size());
        return new ArrayList<>(legal.subList(0, count));
    }

    /**
     * Fast pre-calculation of our best reply on a pondered board state (used by background thread).
     */
    public String computeFastPonderReply(Board boardAfterOpp, boolean ourSideWhite) {
        try {
            Side expected = ourSideWhite ? Side.WHITE : Side.BLACK;
            if (boardAfterOpp.getSideToMove() != expected) {
                boardAfterOpp.setSideToMove(expected);
            }
            List<Move> legal = boardAfterOpp.legalMoves();
            if (legal == null || legal.isEmpty()) return null;

            if (stockfishReady) {
                Move sfMove = queryStockfishBestMove(
                        boardAfterOpp, legal, legal, STOCKFISH_PONDER_MOVETIME_MS, false, true);
                if (sfMove != null && legal.contains(sfMove)) {
                    return sfMove.toString().toLowerCase(Locale.US);
                }
            }
            int[] ab = searchAlphaBetaBestMove(boardAfterOpp, ourSideWhite, legal, legal, 160L);
            if (ab != null) {
                return coordsToUci(ab[0], ab[1], ab[2], ab[3]);
            }
        } catch (Exception ignored) {
        }
        return null;
    }

    private synchronized Move queryStockfishBestMove(
            Board targetBoard,
            List<Move> allowedMoves,
            List<Move> allLegalMoves,
            long movetimeMs,
            boolean useDepthLimit,
            boolean maximizeCaptures) {
        if (!stockfishReady) return null;
        try {
            String[] pvUci = new String[3];
            int[] pvCp = new int[3];
            boolean[] pvIsMate = new boolean[3];
            int[] pvMateIn = new int[3];
            deepestDepthHolder[0] = -1;
            String bestMoveToken = null;

            String searchMovesJoined = "";
            if (allowedMoves.size() < allLegalMoves.size() && !allowedMoves.isEmpty()) {
                StringBuilder cmd = new StringBuilder();
                for (Move m : allowedMoves) {
                    if (cmd.length() > 0) cmd.append(' ');
                    cmd.append(m.toString().toLowerCase(Locale.US));
                }
                searchMovesJoined = cmd.toString();
            }

            if (stockfishJniActive) {
                int depthArg = useDepthLimit ? STOCKFISH_DEPTH : 0;
                String rawOut = nativeSearchFen(
                        targetBoard.getFen(), depthArg, movetimeMs, searchMovesJoined);
                if (rawOut == null || rawOut.isEmpty()) {
                    return null;
                }
                String[] lines = rawOut.split("\\r?\\n");
                for (String line : lines) {
                    if (line.startsWith("info ") && line.contains(" pv ")) {
                        parseMultiPvInfo(line, pvUci, pvCp, pvIsMate, pvMateIn, deepestDepthHolder);
                    } else if (line.startsWith("bestmove")) {
                        String[] parts = line.trim().split("\\s+");
                        if (parts.length >= 2 && !"(none)".equals(parts[1])) {
                            bestMoveToken = parts[1];
                        }
                    }
                }
            } else {
                sendUciCommand("position fen " + targetBoard.getFen());
                String goPrefix = useDepthLimit
                        ? ("go depth " + STOCKFISH_DEPTH + " movetime " + movetimeMs)
                        : ("go movetime " + movetimeMs);
                if (!searchMovesJoined.isEmpty()) {
                    sendUciCommand(goPrefix + " searchmoves " + searchMovesJoined);
                } else {
                    sendUciCommand(goPrefix);
                }

                long deadline = System.currentTimeMillis() + movetimeMs + 2000L;
                while (System.currentTimeMillis() < deadline) {
                    String line = sfReader.readLine();
                    if (line == null) {
                        stockfishReady = false;
                        return null;
                    }
                    if (line.startsWith("info ") && line.contains(" pv ")) {
                        parseMultiPvInfo(line, pvUci, pvCp, pvIsMate, pvMateIn, deepestDepthHolder);
                    } else if (line.startsWith("bestmove")) {
                        String[] parts = line.trim().split("\\s+");
                        if (parts.length >= 2 && !"(none)".equals(parts[1])) {
                            bestMoveToken = parts[1];
                        }
                        break;
                    }
                }

                if (bestMoveToken == null) {
                    sendUciCommand("stop");
                    return null;
                }
            }

            if (bestMoveToken == null) {
                return null;
            }

            // Verify returned move belongs to allowedMoves (and matches live screen when filtered)
            Move bestMove = findLegalMoveByUci(bestMoveToken, allowedMoves);

            // Only prefer an alternative capture over Stockfish #1 if within <= 35cp of #1 AND safe/winning
            if (maximizeCaptures) {
                Move chosenCapture = pickBestWinningCapture(
                        targetBoard, allowedMoves, pvUci, pvCp, pvIsMate, pvMateIn);
                if (chosenCapture != null) {
                    return chosenCapture;
                }
            }

            if (bestMove != null) {
                return bestMove;
            }
            for (int k = 0; k < 3; k++) {
                Move pvMove = findLegalMoveByUci(pvUci[k], allowedMoves);
                if (pvMove != null) return pvMove;
            }
            return null;
        } catch (Exception e) {
            stockfishReady = false;
        }
        return null;
    }

    private final int[] deepestDepthHolder = new int[]{-1};

    private void parseMultiPvInfo(
            String line,
            String[] pvUci,
            int[] pvCp,
            boolean[] pvIsMate,
            int[] pvMateIn,
            int[] depthHolder) {
        String[] tok = line.trim().split("\\s+");
        int depth = -1;
        int multipv = 1;
        boolean hasScore = false;
        boolean isMate = false;
        int scoreVal = 0;
        String firstPvMove = null;

        for (int i = 0; i < tok.length; i++) {
            String t = tok[i];
            if ("depth".equals(t) && i + 1 < tok.length) {
                depth = parseIntSafe(tok[++i], -1);
            } else if ("multipv".equals(t) && i + 1 < tok.length) {
                multipv = parseIntSafe(tok[++i], 1);
            } else if ("score".equals(t) && i + 2 < tok.length) {
                String kind = tok[++i];
                int val = parseIntSafe(tok[++i], 0);
                hasScore = true;
                if ("mate".equals(kind)) {
                    isMate = true;
                    scoreVal = val;
                } else {
                    isMate = false;
                    scoreVal = val;
                }
            } else if ("pv".equals(t) && i + 1 < tok.length) {
                firstPvMove = tok[i + 1];
                break;
            }
        }

        if (depth < 1 || !hasScore || firstPvMove == null || multipv < 1 || multipv > 3) return;
        if (depth > depthHolder[0]) {
            depthHolder[0] = depth;
            for (int k = 0; k < 3; k++) {
                pvUci[k] = null;
                pvCp[k] = 0;
                pvIsMate[k] = false;
                pvMateIn[k] = 0;
            }
        }
        if (depth == depthHolder[0]) {
            int idx = multipv - 1;
            pvUci[idx] = firstPvMove;
            pvIsMate[idx] = isMate;
            if (isMate) {
                pvMateIn[idx] = scoreVal;
                pvCp[idx] = scoreVal > 0 ? 50000 : -50000;
            } else {
                pvCp[idx] = scoreVal;
            }
        }
    }

    /**
     * Never sacrifices material or loses evaluation: only prefers an alternative capture
     * over Stockfish #1 when altScore >= bestScore - 35 and the capture is safe/winning.
     */
    private Move pickBestWinningCapture(
            Board targetBoard,
            List<Move> legalMoves,
            String[] pvUci,
            int[] pvCp,
            boolean[] pvIsMate,
            int[] pvMateIn) {
        if (pvUci[0] == null) return null;
        if (pvIsMate[0] && pvMateIn[0] > 0) {
            return null; // Never skip a forced checkmate unless #1 itself is best
        }
        int bestScore = pvCp[0];
        if (bestScore < 150) return null;

        // If #1 itself is already a capture, just play #1
        Move pv0Move = findLegalMoveByUci(pvUci[0], legalMoves);
        if (pv0Move != null && targetBoard.getPiece(pv0Move.getTo()) != Piece.NONE) {
            return pv0Move;
        }

        Side oppSide = targetBoard.getSideToMove().flip();
        Move bestCap = null;
        int bestCapValue = -1;
        for (int k = 1; k < 3; k++) {
            if (pvUci[k] == null || pvIsMate[k]) continue;
            if (pvCp[k] < bestScore - 35) continue;

            Move m = findLegalMoveByUci(pvUci[k], legalMoves);
            if (m == null) continue;
            Piece captured = targetBoard.getPiece(m.getTo());
            Piece attacker = targetBoard.getPiece(m.getFrom());
            if (captured == Piece.NONE || attacker == Piece.NONE) continue;

            int capVal = PIECE_VALUES[captured.getPieceType().ordinal()];
            int attVal = PIECE_VALUES[attacker.getPieceType().ordinal()];
            boolean defended = targetBoard.squareAttackedBy(m.getTo(), oppSide) != 0L;
            boolean safeWinningCapture = !defended || seeCaptureGain(targetBoard, m) >= 0;
            if (!safeWinningCapture) continue;

            if (capVal > bestCapValue) {
                bestCapValue = capVal;
                bestCap = m;
            }
        }
        return bestCap;
    }

    private int countNonKingMaterial(Board b, Side side) {
        int total = 0;
        for (Piece p : b.boardToArray()) {
            if (p != Piece.NONE && p.getPieceSide() == side && p.getPieceType() != PieceType.KING) {
                total += PIECE_VALUES[p.getPieceType().ordinal()];
            }
        }
        return total;
    }

    private static int parseIntSafe(String s, int def) {
        try {
            return Integer.parseInt(s);
        } catch (Exception e) {
            return def;
        }
    }

    private Move findLegalMoveByUci(String uci, List<Move> legalMoves) {
        if (uci == null || uci.length() < 4) return null;
        String target = uci.toLowerCase(Locale.US);
        for (Move m : legalMoves) {
            if (m.toString().toLowerCase(Locale.US).equals(target)) {
                return m;
            }
        }
        String prefix = target.substring(0, 4);
        for (Move m : legalMoves) {
            String ms = m.toString().toLowerCase(Locale.US);
            if (ms.startsWith(prefix) && (m.getPromotion() == Piece.NONE || isQueenPromo(m))) {
                return m;
            }
        }
        return null;
    }

    private int[] searchAlphaBetaBestMove(
            Board sourceBoard, boolean forWhite, List<Move> legalMoves,
            List<Move> allowedMoves, long budgetMs) {
        Board searchBoard = sourceBoard.clone();
        searchBoard.setEnableEvents(false);

        List<Move> candidates = new ArrayList<>(allowedMoves);
        orderMoves(searchBoard, candidates);

        Move bestCompletedMove = candidates.get(0);
        searchDeadlineMs = System.currentTimeMillis() + budgetMs;
        searchAborted = false;

        for (int depth = 1; depth <= MAX_SEARCH_DEPTH; depth++) {
            Move depthBestMove = null;
            int bestScore = forWhite ? -INF : INF;
            int alpha = -INF;
            int beta = INF;

            for (Move m : candidates) {
                if (depth >= 3 && System.currentTimeMillis() >= searchDeadlineMs) {
                    searchAborted = true;
                    break;
                }

                searchBoard.doMove(m, false);
                int score = alphaBeta(searchBoard, depth - 1, alpha, beta, !forWhite, 1);
                searchBoard.undoMove();

                if (searchAborted) {
                    break;
                }

                if (forWhite) {
                    if (score > bestScore) {
                        bestScore = score;
                        depthBestMove = m;
                    }
                    if (score > alpha) alpha = score;
                } else {
                    if (score < bestScore) {
                        bestScore = score;
                        depthBestMove = m;
                    }
                    if (score < beta) beta = score;
                }
            }

            if (searchAborted) {
                break;
            }
            if (depthBestMove != null) {
                bestCompletedMove = depthBestMove;
                candidates.remove(bestCompletedMove);
                candidates.add(0, bestCompletedMove);
            }
        }

        if (bestCompletedMove == null || !legalMoves.contains(bestCompletedMove)) {
            bestCompletedMove = candidates.get(0);
        }
        return moveToCoords(bestCompletedMove);
    }

    private List<Move> filterAllowedMoves(List<Move> legalMoves, Set<String> blacklistedMoves) {
        if (blacklistedMoves == null || blacklistedMoves.isEmpty()) {
            return legalMoves;
        }
        List<Move> allowed = new ArrayList<>();
        for (Move m : legalMoves) {
            if (!blacklistedMoves.contains(moveToKey(m))) {
                allowed.add(m);
            }
        }
        return allowed.isEmpty() ? legalMoves : allowed;
    }

    public static String moveToKey(Move m) {
        int fr = 7 - m.getFrom().getRank().ordinal();
        int fc = m.getFrom().getFile().ordinal();
        int tr = 7 - m.getTo().getRank().ordinal();
        int tc = m.getTo().getFile().ordinal();
        return fr + "" + fc + "-" + tr + "" + tc;
    }

    public static String coordsToKey(int fr, int fc, int tr, int tc) {
        return fr + "" + fc + "-" + tr + "" + tc;
    }

    public static String coordsToUci(int fr, int fc, int tr, int tc) {
        return "" + (char) ('a' + fc) + (char) ('8' - fr)
                + (char) ('a' + tc) + (char) ('8' - tr);
    }

    public static int[] uciToCoords(String uci) {
        if (uci == null || uci.length() < 4) return null;
        int fc = uci.charAt(0) - 'a';
        int fr = '8' - uci.charAt(1);
        int tc = uci.charAt(2) - 'a';
        int tr = '8' - uci.charAt(3);
        if (fr < 0 || fr > 7 || fc < 0 || fc > 7 || tr < 0 || tr > 7 || tc < 0 || tc > 7) {
            return null;
        }
        return new int[]{fr, fc, tr, tc};
    }

    private static int[] moveToCoords(Move m) {
        return new int[]{
                7 - m.getFrom().getRank().ordinal(),
                m.getFrom().getFile().ordinal(),
                7 - m.getTo().getRank().ordinal(),
                m.getTo().getFile().ordinal()
        };
    }

    private int alphaBeta(Board b, int depth, int alpha, int beta, boolean maximizingWhite, int ply) {
        if ((ply & 1) == 0 && System.currentTimeMillis() >= searchDeadlineMs && depth >= 1) {
            searchAborted = true;
            return 0;
        }

        if (b.isMated()) {
            return maximizingWhite ? (-MATE_SCORE + ply) : (MATE_SCORE - ply);
        }
        if (b.isStaleMate() || b.isInsufficientMaterial() || b.isRepetition(3)) {
            return 0;
        }
        if (depth <= 0) {
            return quiescence(b, alpha, beta, maximizingWhite, MAX_QUIESCENCE_DEPTH);
        }

        List<Move> moves = b.legalMoves();
        if (moves.isEmpty()) {
            return b.isKingAttacked()
                    ? (maximizingWhite ? (-MATE_SCORE + ply) : (MATE_SCORE - ply))
                    : 0;
        }
        orderMoves(b, moves);

        if (maximizingWhite) {
            int maxEval = -INF;
            for (Move m : moves) {
                b.doMove(m, false);
                int eval = alphaBeta(b, depth - 1, alpha, beta, false, ply + 1);
                b.undoMove();
                if (searchAborted) return 0;
                if (eval > maxEval) maxEval = eval;
                if (eval > alpha) alpha = eval;
                if (beta <= alpha) break;
            }
            return maxEval;
        } else {
            int minEval = INF;
            for (Move m : moves) {
                b.doMove(m, false);
                int eval = alphaBeta(b, depth - 1, alpha, beta, true, ply + 1);
                b.undoMove();
                if (searchAborted) return 0;
                if (eval < minEval) minEval = eval;
                if (eval < beta) beta = eval;
                if (beta <= alpha) break;
            }
            return minEval;
        }
    }

    private int quiescence(Board b, int alpha, int beta, boolean maximizingWhite, int qDepth) {
        int standPat = evaluate(b);
        if (qDepth <= 0) return standPat;

        if (maximizingWhite) {
            if (standPat >= beta) return beta;
            if (standPat > alpha) alpha = standPat;
        } else {
            if (standPat <= alpha) return alpha;
            if (standPat < beta) beta = standPat;
        }

        List<Move> captures = MoveGenerator.generatePseudoLegalCaptures(b);
        if (captures.isEmpty()) return standPat;
        orderMoves(b, captures);

        for (Move m : captures) {
            if (!b.isMoveLegal(m, true)) continue;
            b.doMove(m, false);
            int score = quiescence(b, alpha, beta, !maximizingWhite, qDepth - 1);
            b.undoMove();

            if (maximizingWhite) {
                if (score >= beta) return beta;
                if (score > alpha) alpha = score;
            } else {
                if (score <= alpha) return alpha;
                if (score < beta) beta = score;
            }
        }
        return maximizingWhite ? alpha : beta;
    }

    private void orderMoves(final Board b, List<Move> moves) {
        Collections.sort(moves, new Comparator<Move>() {
            @Override
            public int compare(Move m1, Move m2) {
                return Integer.compare(scoreMoveForOrdering(b, m2), scoreMoveForOrdering(b, m1));
            }
        });
    }

    private int scoreMoveForOrdering(Board b, Move m) {
        int score = 0;
        Piece captured = b.getPiece(m.getTo());
        Piece attacker = b.getPiece(m.getFrom());
        if (captured != Piece.NONE) {
            score += 10 * PIECE_VALUES[captured.getPieceType().ordinal()]
                    - PIECE_VALUES[attacker.getPieceType().ordinal()];
        }
        if (m.getPromotion() != Piece.NONE) {
            score += PIECE_VALUES[m.getPromotion().getPieceType().ordinal()];
        }
        return score;
    }

    private int evaluate(Board b) {
        int score = 0;
        int whiteBishops = 0;
        int blackBishops = 0;

        Piece[] arr = b.boardToArray();
        for (int idx = 0; idx < 64; idx++) {
            Piece p = arr[idx];
            if (p == Piece.NONE) continue;

            int rankIdx = idx >> 3;
            int fileIdx = idx & 7;
            boolean isWhite = (p.getPieceSide() == Side.WHITE);
            int pstRow = isWhite ? (7 - rankIdx) : rankIdx;
            PieceType type = p.getPieceType();

            int val = PIECE_VALUES[type.ordinal()];
            switch (type) {
                case PAWN:
                    val += PAWN_PST[pstRow][fileIdx];
                    break;
                case KNIGHT:
                    val += KNIGHT_PST[pstRow][fileIdx];
                    break;
                case BISHOP:
                    val += BISHOP_PST[pstRow][fileIdx];
                    if (isWhite) whiteBishops++; else blackBishops++;
                    break;
                case ROOK:
                    val += ROOK_PST[pstRow][fileIdx];
                    break;
                case QUEEN:
                    val += QUEEN_PST[pstRow][fileIdx];
                    break;
                case KING:
                    val += KING_MID_PST[pstRow][fileIdx];
                    break;
                default:
                    break;
            }

            if (type != PieceType.KING) {
                Square sq = Square.squareAt(idx);
                Side enemySide = isWhite ? Side.BLACK : Side.WHITE;
                long attackers = b.squareAttackedBy(sq, enemySide);
                if (attackers != 0L) {
                    Side ownSide = isWhite ? Side.WHITE : Side.BLACK;
                    boolean defended = b.squareAttackedBy(sq, ownSide) != 0L;
                    int pieceVal = PIECE_VALUES[type.ordinal()];
                    int minAttackerVal = getLowestAttackerValue(b, attackers);
                    if (!defended) {
                        val -= pieceVal / 4;
                    } else if (minAttackerVal > 0 && minAttackerVal < pieceVal) {
                        // Attacked by a lesser piece even when defended -> high tactical risk
                        val -= (pieceVal - minAttackerVal) / 3;
                    } else {
                        val -= pieceVal / 14;
                    }
                }
            }

            if (isWhite) score += val;
            else score -= val;
        }

        if (whiteBishops >= 2) score += 30;
        if (blackBishops >= 2) score -= 30;
        score += kingShieldScore(b, Side.WHITE) - kingShieldScore(b, Side.BLACK);
        return score;
    }

    private int kingShieldScore(Board b, Side side) {
        Square ks = b.getKingSquare(side);
        if (ks == null || ks == Square.NONE) return 0;
        int rank = ks.getRank().ordinal();
        int file = ks.getFile().ordinal();
        int shieldRank = (side == Side.WHITE) ? rank + 1 : rank - 1;
        if (shieldRank < 0 || shieldRank > 7) return 0;

        Piece friendlyPawn = (side == Side.WHITE) ? Piece.WHITE_PAWN : Piece.BLACK_PAWN;
        int bonus = 0;
        for (int df = -1; df <= 1; df++) {
            int f = file + df;
            if (f >= 0 && f <= 7) {
                Square sq = Square.encode(Rank.allRanks[shieldRank], File.allFiles[f]);
                if (b.getPiece(sq) == friendlyPawn) bonus += 12;
            }
        }
        return bonus;
    }

    private int seeCaptureGain(Board targetBoard, Move capture) {
        Piece captured = targetBoard.getPiece(capture.getTo());
        Piece attacker = targetBoard.getPiece(capture.getFrom());
        if (captured == Piece.NONE || attacker == Piece.NONE) return 0;
        int capturedVal = PIECE_VALUES[captured.getPieceType().ordinal()];
        int attackerVal = PIECE_VALUES[attacker.getPieceType().ordinal()];
        Side oppSide = targetBoard.getSideToMove().flip();
        long oppAttackers = targetBoard.squareAttackedBy(capture.getTo(), oppSide);
        if (oppAttackers == 0L) return capturedVal;
        int minRecapture = getLowestAttackerValue(targetBoard, oppAttackers);
        if (minRecapture == 0) return capturedVal;
        return capturedVal - attackerVal;
    }

    private int getLowestAttackerValue(Board b, long bitboard) {
        int minVal = Integer.MAX_VALUE;
        long bb = bitboard;
        while (bb != 0L) {
            int sqIdx = Long.numberOfTrailingZeros(bb);
            bb &= (bb - 1L);
            Piece p = b.getPiece(Square.squareAt(sqIdx));
            if (p != Piece.NONE) {
                int v = PIECE_VALUES[p.getPieceType().ordinal()];
                if (v < minVal) minVal = v;
            }
        }
        return minVal == Integer.MAX_VALUE ? 0 : minVal;
    }

    private static int countOccupancyMismatch(Board b, int[][] occEngine) {
        int mismatches = 0;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = pieceToInt(b.getPiece(toSquare(r, c)));
                if (Integer.compare(p, 0) != occEngine[r][c]) {
                    mismatches++;
                }
            }
        }
        return mismatches;
    }

    private boolean isQueenPromo(Move m) {
        Piece promo = m.getPromotion();
        return promo == Piece.WHITE_QUEEN || promo == Piece.BLACK_QUEEN;
    }

    private static Square toSquare(int r, int c) {
        return Square.encode(Rank.allRanks[7 - r], File.allFiles[c]);
    }

    private static int pieceToInt(Piece p) {
        if (p == null || p == Piece.NONE) return 0;
        int sign = (p.getPieceSide() == Side.WHITE) ? 1 : -1;
        switch (p.getPieceType()) {
            case PAWN: return sign;
            case KNIGHT: return sign * 2;
            case BISHOP: return sign * 3;
            case ROOK: return sign * 4;
            case QUEEN: return sign * 5;
            case KING: return sign * 6;
            default: return 0;
        }
    }

    private static String buildFen(int[][] pieces, boolean sideToMoveIsWhite) {
        StringBuilder sb = new StringBuilder();
        for (int r = 0; r < 8; r++) {
            int empty = 0;
            for (int c = 0; c < 8; c++) {
                int p = pieces[r][c];
                if (p == 0) {
                    empty++;
                } else {
                    if (empty > 0) {
                        sb.append(empty);
                        empty = 0;
                    }
                    sb.append(intToFenChar(p));
                }
            }
            if (empty > 0) sb.append(empty);
            if (r < 7) sb.append('/');
        }
        sb.append(sideToMoveIsWhite ? " w " : " b ");

        StringBuilder castle = new StringBuilder();
        if (pieces[7][4] == 6) {
            if (pieces[7][7] == 4) castle.append('K');
            if (pieces[7][0] == 4) castle.append('Q');
        }
        if (pieces[0][4] == -6) {
            if (pieces[0][7] == -4) castle.append('k');
            if (pieces[0][0] == -4) castle.append('q');
        }
        sb.append(castle.length() == 0 ? "-" : castle.toString());
        sb.append(" - 0 1");
        return sb.toString();
    }

    private static char intToFenChar(int p) {
        switch (p) {
            case 1: return 'P';
            case 2: return 'N';
            case 3: return 'B';
            case 4: return 'R';
            case 5: return 'Q';
            case 6: return 'K';
            case -1: return 'p';
            case -2: return 'n';
            case -3: return 'b';
            case -4: return 'r';
            case -5: return 'q';
            case -6: return 'k';
            default: return '1';
        }
    }
}
