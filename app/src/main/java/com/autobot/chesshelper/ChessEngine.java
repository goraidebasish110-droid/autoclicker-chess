package com.autobot.chesshelper;

import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;

public class ChessEngine {
    // 0=Empty, +1..+6=White (P,N,B,R,Q,K), -1..-6=Black (p,n,b,r,q,k)
    private int[][] board = new int[8][8];
    private static final int[] PIECE_VALUES = {0, 100, 320, 330, 500, 900, 20000};

    private static final int[][] PAWN_PST = {
            {0,  0,  0,  0,  0,  0,  0,  0},
            {50, 50, 50, 50, 50, 50, 50, 50},
            {10, 10, 20, 30, 30, 20, 10, 10},
            {5,  5, 10, 27, 27, 10,  5,  5},
            {0,  0,  0, 24, 24,  0,  0,  0},
            {5, -5,-10,  0,  0,-10, -5,  5},
            {5, 10, 10,-22,-22, 10, 10,  5},
            {0,  0,  0,  0,  0,  0,  0,  0}
    };

    private static final int[][] KNIGHT_PST = {
            {-50,-40,-30,-30,-30,-30,-40,-50},
            {-40,-20,  0,  0,  0,  0,-20,-40},
            {-30,  0, 10, 15, 15, 10,  0,-30},
            {-30,  5, 15, 20, 20, 15,  5,-30},
            {-30,  0, 15, 20, 20, 15,  0,-30},
            {-30,  5, 10, 15, 15, 10,  5,-30},
            {-40,-20,  0,  5,  5,  0,-20,-40},
            {-50,-40,-30,-30,-30,-30,-40,-50}
    };

    private static final int[][] BISHOP_PST = {
            {-20,-10,-10,-10,-10,-10,-10,-20},
            {-10,  0,  0,  0,  0,  0,  0,-10},
            {-10,  0,  5, 10, 10,  5,  0,-10},
            {-10,  5,  5, 10, 10,  5,  5,-10},
            {-10,  0, 10, 10, 10, 10,  0,-10},
            {-10, 10, 10, 10, 10, 10, 10,-10},
            {-10,  5,  0,  0,  0,  0,  5,-10},
            {-20,-10,-10,-10,-10,-10,-10,-20}
    };

    public ChessEngine() {
        resetBoard();
    }

    public void resetBoard() {
        board = new int[][]{
                {-4, -2, -3, -5, -6, -3, -2, -4},
                {-1, -1, -1, -1, -1, -1, -1, -1},
                {0, 0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0},
                {0, 0, 0, 0, 0, 0, 0, 0},
                {1, 1, 1, 1, 1, 1, 1, 1},
                {4, 2, 3, 5, 6, 3, 2, 4}
        };
    }

    public void setBoard(int[][] newBoard) {
        for (int r = 0; r < 8; r++) {
            System.arraycopy(newBoard[r], 0, board[r], 0, 8);
        }
    }

    public void setBoardFromScreen(int[][] detectedBoard) {
        setBoard(detectedBoard);
    }

    public int[][] getBoardCopy() {
        int[][] copy = new int[8][8];
        for (int r = 0; r < 8; r++) {
            System.arraycopy(board[r], 0, copy[r], 0, 8);
        }
        return copy;
    }

    public void applyMove(int fr, int fc, int tr, int tc) {
        int p = board[fr][fc];
        board[tr][tc] = p;
        board[fr][fc] = 0;
        if (p == 1 && tr == 0) board[tr][tc] = 5;
        if (p == -1 && tr == 7) board[tr][tc] = -5;
        // Castling rook movement
        if (Math.abs(p) == 6 && Math.abs(tc - fc) == 2) {
            if (tc == 6) {
                board[tr][5] = board[tr][7];
                board[tr][7] = 0;
            } else if (tc == 2) {
                board[tr][3] = board[tr][0];
                board[tr][0] = 0;
            }
        }
    }

    public int[] getBestMove(boolean forWhite, int depth) {
        List<int[]> moves = generateLegalMoves(forWhite);
        if (moves.isEmpty()) return null;
        sortMoves(moves);

        int[] bestMove = moves.get(0);
        int bestScore = forWhite ? Integer.MIN_VALUE : Integer.MAX_VALUE;
        for (int[] m : moves) {
            int[][] saved = getBoardCopy();
            applyMove(m[0], m[1], m[2], m[3]);
            int score = alphaBeta(depth - 1, Integer.MIN_VALUE + 1, Integer.MAX_VALUE - 1, !forWhite);
            setBoard(saved);
            if ((forWhite && score > bestScore) || (!forWhite && score < bestScore)) {
                bestScore = score;
                bestMove = m;
            }
        }
        return bestMove;
    }

    public void syncWithOccupancy(int[][] occ, boolean expectedMoveWasWhite) {
        int fromR = -1, fromC = -1, toR = -1, toC = -1;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                boolean wasTargetColor = expectedMoveWasWhite ? (board[r][c] > 0) : (board[r][c] < 0);
                int targetSign = expectedMoveWasWhite ? 1 : -1;
                if (wasTargetColor && occ[r][c] == 0) {
                    fromR = r;
                    fromC = c;
                } else if (!wasTargetColor && occ[r][c] == targetSign) {
                    toR = r;
                    toC = c;
                }
            }
        }
        if (fromR != -1 && toR != -1) {
            applyMove(fromR, fromC, toR, toC);
        }
    }

    private int alphaBeta(int depth, int alpha, int beta, boolean isWhite) {
        if (depth == 0) return evaluateBoard();
        List<int[]> moves = generateLegalMoves(isWhite);
        if (moves.isEmpty()) {
            if (isKingInCheck(isWhite)) return isWhite ? (-18000 - depth) : (18000 + depth);
            return 0; // Stalemate
        }
        sortMoves(moves);

        if (isWhite) {
            int maxEval = Integer.MIN_VALUE;
            for (int[] m : moves) {
                int[][] saved = getBoardCopy();
                applyMove(m[0], m[1], m[2], m[3]);
                int eval = alphaBeta(depth - 1, alpha, beta, false);
                setBoard(saved);
                maxEval = Math.max(maxEval, eval);
                alpha = Math.max(alpha, eval);
                if (beta <= alpha) break;
            }
            return maxEval;
        } else {
            int minEval = Integer.MAX_VALUE;
            for (int[] m : moves) {
                int[][] saved = getBoardCopy();
                applyMove(m[0], m[1], m[2], m[3]);
                int eval = alphaBeta(depth - 1, alpha, beta, true);
                setBoard(saved);
                minEval = Math.min(minEval, eval);
                beta = Math.min(beta, eval);
                if (beta <= alpha) break;
            }
            return minEval;
        }
    }

    private void sortMoves(List<int[]> moves) {
        Collections.sort(moves, new Comparator<int[]>() {
            @Override
            public int compare(int[] a, int[] b) {
                int capA = Math.abs(board[a[2]][a[3]]);
                int capB = Math.abs(board[b[2]][b[3]]);
                int scoreA = capA > 0 ? PIECE_VALUES[capA] * 10 - PIECE_VALUES[Math.abs(board[a[0]][a[1]])] : 0;
                int scoreB = capB > 0 ? PIECE_VALUES[capB] * 10 - PIECE_VALUES[Math.abs(board[b[0]][b[1]])] : 0;
                return Integer.compare(scoreB, scoreA);
            }
        });
    }

    private int evaluateBoard() {
        int score = 0;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p == 0) continue;
                int type = Math.abs(p);
                boolean white = p > 0;
                int pstRow = white ? r : (7 - r);
                int val = PIECE_VALUES[type];
                if (type == 1) val += PAWN_PST[pstRow][c];
                else if (type == 2) val += KNIGHT_PST[pstRow][c];
                else if (type == 3) val += BISHOP_PST[pstRow][c];
                else if (r >= 2 && r <= 5 && c >= 2 && c <= 5) val += 15;
                if (white) score += val;
                else score -= val;
            }
        }
        return score;
    }

    private List<int[]> generateLegalMoves(boolean isWhite) {
        List<int[]> pseudo = generatePseudoMoves(isWhite);
        List<int[]> legal = new ArrayList<>();
        for (int[] m : pseudo) {
            int[][] saved = getBoardCopy();
            applyMove(m[0], m[1], m[2], m[3]);
            if (!isKingInCheck(isWhite)) {
                legal.add(m);
            }
            setBoard(saved);
        }
        return legal;
    }

    private boolean isKingInCheck(boolean whiteKing) {
        int target = whiteKing ? 6 : -6;
        int kr = -1, kc = -1;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (board[r][c] == target) {
                    kr = r;
                    kc = c;
                    break;
                }
            }
        }
        if (kr == -1) return true;
        return isSquareAttacked(kr, kc, !whiteKing);
    }

    private boolean isSquareAttacked(int r, int c, boolean byWhite) {
        List<int[]> oppMoves = generatePseudoMovesWithoutCastling(byWhite);
        for (int[] m : oppMoves) {
            if (m[2] == r && m[3] == c) return true;
        }
        return false;
    }

    private List<int[]> generatePseudoMoves(boolean isWhite) {
        List<int[]> moves = generatePseudoMovesWithoutCastling(isWhite);
        int row = isWhite ? 7 : 0;
        int king = isWhite ? 6 : -6;
        int rook = isWhite ? 4 : -4;
        if (board[row][4] == king && !isSquareAttacked(row, 4, !isWhite)) {
            if (board[row][7] == rook && board[row][5] == 0 && board[row][6] == 0
                    && !isSquareAttacked(row, 5, !isWhite)
                    && !isSquareAttacked(row, 6, !isWhite)) {
                moves.add(new int[]{row, 4, row, 6});
            }
            if (board[row][0] == rook && board[row][1] == 0 && board[row][2] == 0 && board[row][3] == 0
                    && !isSquareAttacked(row, 3, !isWhite)
                    && !isSquareAttacked(row, 2, !isWhite)) {
                moves.add(new int[]{row, 4, row, 2});
            }
        }
        return moves;
    }

    private List<int[]> generatePseudoMovesWithoutCastling(boolean isWhite) {
        List<int[]> moves = new ArrayList<>();
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if ((isWhite && p <= 0) || (!isWhite && p >= 0)) continue;
                addPieceMoves(r, c, p, moves);
            }
        }
        return moves;
    }

    private void addPieceMoves(int r, int c, int p, List<int[]> moves) {
        int type = Math.abs(p);
        boolean white = p > 0;
        if (type == 1) {
            int dir = white ? -1 : 1;
            int startRow = white ? 6 : 1;
            if (inBounds(r + dir, c) && board[r + dir][c] == 0) {
                moves.add(new int[]{r, c, r + dir, c});
                if (r == startRow && board[r + 2 * dir][c] == 0) {
                    moves.add(new int[]{r, c, r + 2 * dir, c});
                }
            }
            for (int dc : new int[]{-1, 1}) {
                if (inBounds(r + dir, c + dc) && isEnemy(r + dir, c + dc, white)) {
                    moves.add(new int[]{r, c, r + dir, c + dc});
                }
            }
        } else if (type == 2) {
            int[][] d = {
                    {-2, -1}, {-2, 1}, {-1, -2}, {-1, 2},
                    {1, -2}, {1, 2}, {2, -1}, {2, 1}
            };
            for (int[] mv : d) {
                int nr = r + mv[0], nc = c + mv[1];
                if (inBounds(nr, nc) && !isFriendly(nr, nc, white)) {
                    moves.add(new int[]{r, c, nr, nc});
                }
            }
        } else if (type == 6) {
            for (int dr = -1; dr <= 1; dr++) {
                for (int dc = -1; dc <= 1; dc++) {
                    if (dr == 0 && dc == 0) continue;
                    int nr = r + dr, nc = c + dc;
                    if (inBounds(nr, nc) && !isFriendly(nr, nc, white)) {
                        moves.add(new int[]{r, c, nr, nc});
                    }
                }
            }
        } else {
            int[][] dirs;
            if (type == 3) dirs = new int[][]{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}};
            else if (type == 4) dirs = new int[][]{{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
            else dirs = new int[][]{
                    {-1, -1}, {-1, 1}, {1, -1}, {1, 1},
                    {-1, 0}, {1, 0}, {0, -1}, {0, 1}
            };
            for (int[] d : dirs) {
                int nr = r + d[0], nc = c + d[1];
                while (inBounds(nr, nc)) {
                    if (board[nr][nc] == 0) {
                        moves.add(new int[]{r, c, nr, nc});
                    } else {
                        if (isEnemy(nr, nc, white)) moves.add(new int[]{r, c, nr, nc});
                        break;
                    }
                    nr += d[0];
                    nc += d[1];
                }
            }
        }
    }

    private boolean inBounds(int r, int c) {
        return r >= 0 && r < 8 && c >= 0 && c < 8;
    }

    private boolean isFriendly(int r, int c, boolean white) {
        return white ? board[r][c] > 0 : board[r][c] < 0;
    }

    private boolean isEnemy(int r, int c, boolean white) {
        return white ? board[r][c] < 0 : board[r][c] > 0;
    }
}
