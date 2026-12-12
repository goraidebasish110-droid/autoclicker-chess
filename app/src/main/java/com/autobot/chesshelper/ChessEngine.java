package com.autobot.chesshelper;

import android.content.Context;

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
 * and Stockfish UCI engine (native libstockfish.so) with Depth-4 Alpha-Beta + Quiescence fallback.
 */
public class ChessEngine {
    private static final int MAX_SEARCH_DEPTH = 4;
    private static final int MAX_QUIESCENCE_DEPTH = 4;
    private static final long SEARCH_TIME_BUDGET_MS = 900L;
    private static final long STOCKFISH_MOVETIME_MS = 800L;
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

    private String stockfishPath;
    private Process stockfishProcess;
    private BufferedReader sfReader;
    private BufferedWriter sfWriter;
    private boolean stockfishReady = false;
    private int skillLevel = 20;

    public ChessEngine() {
        resetBoard();
    }

    public synchronized boolean initStockfish(Context context) {
        if (context == null) return false;
        java.io.File sfFile = new java.io.File(
                context.getApplicationInfo().nativeLibraryDir, "libstockfish.so");
        if (!sfFile.exists()) {
            stockfishReady = false;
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
                stopStockfishProcess();
                return false;
            }
            sendUciCommand("setoption name Threads value 2");
            sendUciCommand("setoption name Hash value 32");
            sendUciCommand("setoption name Skill Level value " + skillLevel);
            sendUciCommand("setoption name UCI_LimitStrength value false");
            sendUciCommand("isready");
            if (!waitForToken("readyok", 3000L)) {
                stopStockfishProcess();
                return false;
            }
            stockfishReady = true;
            return true;
        } catch (Exception e) {
            stopStockfishProcess();
            return false;
        }
    }

    public synchronized void setSkillLevel(int level) {
        skillLevel = Math.max(0, Math.min(20, level));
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

    public synchronized void destroy() {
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
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = pieceToInt(board.getPiece(toSquare(r, c)));
                int sign = Integer.compare(p, 0);
                if (sign != occEngine[r][c]) return false;
            }
        }
        return true;
    }

    /**
     * Hybrid move sync: finds the legal chesslib move whose resulting occupancy matches
     * the observed 8x8 color occupancy on screen (including castling, en passant, promotions).
     */
    public boolean syncWithOpponentMove(int[][] occEngine, boolean opponentIsWhite) {
        if (matchesOccupancy(occEngine)) {
            return true;
        }
        Side expectedSide = opponentIsWhite ? Side.WHITE : Side.BLACK;
        if (board.getSideToMove() != expectedSide) {
            board.setSideToMove(expectedSide);
        }

        List<Move> legalMoves;
        try {
            legalMoves = board.legalMoves();
        } catch (Exception e) {
            return false;
        }

        Move bestMatch = null;
        int bestMismatch = Integer.MAX_VALUE;
        for (Move m : legalMoves) {
            board.doMove(m, false);
            int mismatch = countOccupancyMismatch(occEngine);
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

        if (bestMatch != null && bestMismatch <= 1) {
            board.doMove(bestMatch, false);
            return true;
        }
        return false;
    }

    public boolean setBoardFromDetectedPieces(int[][] detectedPieces, boolean sideToMoveIsWhite) {
        int[][] fixed = new int[8][8];
        boolean hasWhiteKing = false;
        boolean hasBlackKing = false;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                fixed[r][c] = detectedPieces[r][c];
                if (fixed[r][c] == 6) hasWhiteKing = true;
                if (fixed[r][c] == -6) hasBlackKing = true;
            }
        }
        if (!hasWhiteKing) {
            Square wk = board.getKingSquare(Side.WHITE);
            if (wk != null && wk != Square.NONE) {
                fixed[7 - wk.getRank().ordinal()][wk.getFile().ordinal()] = 6;
                hasWhiteKing = true;
            }
        }
        if (!hasBlackKing) {
            Square bk = board.getKingSquare(Side.BLACK);
            if (bk != null && bk != Square.NONE) {
                fixed[7 - bk.getRank().ordinal()][bk.getFile().ordinal()] = -6;
                hasBlackKing = true;
            }
        }
        if (!hasWhiteKing || !hasBlackKing) {
            return false;
        }

        String fen = buildFen(fixed, sideToMoveIsWhite);
        try {
            Board rebuilt = new Board();
            rebuilt.setEnableEvents(false);
            rebuilt.loadFromFen(fen);
            board = rebuilt;
            return true;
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
        return getBestMove(forWhite, null);
    }

    public int[] getBestMove(boolean forWhite, Set<String> blacklistedMoves) {
        Side side = forWhite ? Side.WHITE : Side.BLACK;
        if (board.getSideToMove() != side) {
            board.setSideToMove(side);
        }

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

        // 1. Try Stockfish UCI engine first
        if (stockfishReady || (stockfishPath != null && startStockfishProcess())) {
            Move sfMove = queryStockfishBestMove(board.getFen(), allowedMoves, legalMoves);
            if (sfMove != null && legalMoves.contains(sfMove)) {
                return moveToCoords(sfMove);
            }
        }

        // 2. Fallback: Depth-4 Iterative-Deepening Alpha-Beta + Quiescence Search over chesslib
        return searchAlphaBetaBestMove(forWhite, legalMoves, allowedMoves);
    }

    private synchronized Move queryStockfishBestMove(
            String fen, List<Move> allowedMoves, List<Move> allLegalMoves) {
        if (!stockfishReady) return null;
        try {
            sendUciCommand("position fen " + fen);
            if (allowedMoves.size() < allLegalMoves.size() && !allowedMoves.isEmpty()) {
                StringBuilder cmd = new StringBuilder("go movetime ")
                        .append(STOCKFISH_MOVETIME_MS)
                        .append(" searchmoves");
                for (Move m : allowedMoves) {
                    cmd.append(' ').append(m.toString().toLowerCase(Locale.US));
                }
                sendUciCommand(cmd.toString());
            } else {
                sendUciCommand("go movetime " + STOCKFISH_MOVETIME_MS);
            }

            long deadline = System.currentTimeMillis() + STOCKFISH_MOVETIME_MS + 1500L;
            while (System.currentTimeMillis() < deadline) {
                String line = sfReader.readLine();
                if (line == null) {
                    stockfishReady = false;
                    return null;
                }
                if (line.startsWith("bestmove")) {
                    String[] parts = line.trim().split("\\s+");
                    if (parts.length >= 2 && !"(none)".equals(parts[1])) {
                        Move matched = findLegalMoveByUci(parts[1], allLegalMoves);
                        if (matched != null) return matched;
                    }
                    return null;
                }
            }
            sendUciCommand("stop");
        } catch (Exception e) {
            stockfishReady = false;
        }
        return null;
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
            boolean forWhite, List<Move> legalMoves, List<Move> allowedMoves) {
        Board searchBoard = board.clone();
        searchBoard.setEnableEvents(false);

        List<Move> candidates = new ArrayList<>(allowedMoves);
        orderMoves(searchBoard, candidates);

        Move bestCompletedMove = candidates.get(0);
        searchDeadlineMs = System.currentTimeMillis() + SEARCH_TIME_BUDGET_MS;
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
                if (b.squareAttackedBy(sq, enemySide) != 0L) {
                    Side ownSide = isWhite ? Side.WHITE : Side.BLACK;
                    boolean defended = b.squareAttackedBy(sq, ownSide) != 0L;
                    val -= defended ? (PIECE_VALUES[type.ordinal()] / 14)
                                    : (PIECE_VALUES[type.ordinal()] / 5);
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

    private int countOccupancyMismatch(int[][] occEngine) {
        int mismatches = 0;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = pieceToInt(board.getPiece(toSquare(r, c)));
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
