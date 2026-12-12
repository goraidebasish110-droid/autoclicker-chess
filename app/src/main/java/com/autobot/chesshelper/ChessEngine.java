package com.autobot.chesshelper;

import java.util.ArrayList;
import java.util.List;

public class ChessEngine {
    private int[][] board = new int[8][8];
    private static final int[] PIECE_VALUES = {0, 100, 320, 330, 500, 900, 20000};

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

    public void syncWithDetectedOccupancy(int[][] occ) {
        int fromR = -1, fromC = -1, toR = -1, toC = -1;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                if (board[r][c] < 0 && occ[r][c] == 0) {
                    fromR = r;
                    fromC = c;
                } else if (board[r][c] >= 0 && occ[r][c] == -1) {
                    toR = r;
                    toC = c;
                }
            }
        }
        if (fromR != -1 && toR != -1) {
            board[toR][toC] = board[fromR][fromC];
            board[fromR][fromC] = 0;
        }
    }

    public void applyMove(int fr, int fc, int tr, int tc) {
        int p = board[fr][fc];
        board[tr][tc] = p;
        board[fr][fc] = 0;
        if (p == 1 && tr == 0) board[tr][tc] = 5;
        if (p == -1 && tr == 7) board[tr][tc] = -5;
    }

    public int[] getBestMoveForWhite(int depth) {
        List<int[]> moves = generateAllMoves(true);
        if (moves.isEmpty()) return null;
        int[] bestMove = moves.get(0);
        int bestScore = Integer.MIN_VALUE;
        for (int[] m : moves) {
            int captured = board[m[2]][m[3]];
            int moved = board[m[0]][m[1]];
            applyMove(m[0], m[1], m[2], m[3]);
            int score = alphaBeta(depth - 1, Integer.MIN_VALUE + 1, Integer.MAX_VALUE - 1, false);
            board[m[0]][m[1]] = moved;
            board[m[2]][m[3]] = captured;
            if (score > bestScore) {
                bestScore = score;
                bestMove = m;
            }
        }
        return bestMove;
    }

    private int alphaBeta(int depth, int alpha, int beta, boolean isWhite) {
        if (depth == 0) return evaluateBoard();
        List<int[]> moves = generateAllMoves(isWhite);
        if (moves.isEmpty()) return isWhite ? -15000 : 15000;

        if (isWhite) {
            int maxEval = Integer.MIN_VALUE;
            for (int[] m : moves) {
                int cap = board[m[2]][m[3]];
                int mov = board[m[0]][m[1]];
                applyMove(m[0], m[1], m[2], m[3]);
                int eval = alphaBeta(depth - 1, alpha, beta, false);
                board[m[0]][m[1]] = mov;
                board[m[2]][m[3]] = cap;
                maxEval = Math.max(maxEval, eval);
                alpha = Math.max(alpha, eval);
                if (beta <= alpha) break;
            }
            return maxEval;
        } else {
            int minEval = Integer.MAX_VALUE;
            for (int[] m : moves) {
                int cap = board[m[2]][m[3]];
                int mov = board[m[0]][m[1]];
                applyMove(m[0], m[1], m[2], m[3]);
                int eval = alphaBeta(depth - 1, alpha, beta, true);
                board[m[0]][m[1]] = mov;
                board[m[2]][m[3]] = cap;
                minEval = Math.min(minEval, eval);
                beta = Math.min(beta, eval);
                if (beta <= alpha) break;
            }
            return minEval;
        }
    }

    private int evaluateBoard() {
        int score = 0;
        for (int r = 0; r < 8; r++) {
            for (int c = 0; c < 8; c++) {
                int p = board[r][c];
                if (p == 0) continue;
                int val = PIECE_VALUES[Math.abs(p)];
                int centerBonus = (r >= 2 && r <= 5 && c >= 2 && c <= 5) ? 12 : 0;
                if (p > 0) score += (val + centerBonus);
                else score -= (val + centerBonus);
            }
        }
        return score;
    }

    private List<int[]> generateAllMoves(boolean isWhite) {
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
            if (type == 3) {
                dirs = new int[][]{{-1, -1}, {-1, 1}, {1, -1}, {1, 1}};
            } else if (type == 4) {
                dirs = new int[][]{{-1, 0}, {1, 0}, {0, -1}, {0, 1}};
            } else {
                dirs = new int[][]{
                        {-1, -1}, {-1, 1}, {1, -1}, {1, 1},
                        {-1, 0}, {1, 0}, {0, -1}, {0, 1}
                };
            }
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
