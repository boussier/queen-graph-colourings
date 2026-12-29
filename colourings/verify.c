/*
 * verify - checks a colouring of the n x n queen graph.
 *
 * This program knows nothing about the constructions: it assumes no particular
 * form.  It reads a square board (one row of the board per line, colours
 * separated by commas or spaces) and compares every pair of cells that lie in a
 * common row, column or diagonal.
 *
 * Usage:       verify file.sol
 * Exit status: 0 if the colouring is proper, 1 otherwise, 2 on a reading error.
 * Build:       cc -O2 -o verify verify.c
 */
#include <ctype.h>
#include <stdio.h>
#include <stdlib.h>

#define MAXN 2048

static int b[MAXN][MAXN];
static int count[MAXN * MAXN + 1];

static long pairs = 0, bad = 0;

/* compares the cell (r1, c1) with every cell reached from it in direction (dr, dc) */
static void scan(int n, int r1, int c1, int dr, int dc)
{
    for (int r2 = r1 + dr, c2 = c1 + dc; r2 < n && c2 >= 0 && c2 < n; r2 += dr, c2 += dc) {
        pairs++;
        if (b[r1][c1] == b[r2][c2]) {
            if (bad < 5)
                printf("  conflict: cells (%d,%d) and (%d,%d), colour %d\n", r1, c1, r2, c2, b[r1][c1]);
            bad++;
        }
    }
}

int main(int argc, char **argv)
{
    if (argc != 2) { fprintf(stderr, "usage: %s file.sol\n", argv[0]); return 2; }
    FILE *f = fopen(argv[1], "r");
    if (!f) { perror(argv[1]); return 2; }

    /* reading: one line of the file = one row of the board */
    int n = 0, width = -1, c = 0, ch, val = 0, in = 0;
    while ((ch = fgetc(f)) != EOF) {
        if (isdigit(ch)) { val = 10 * val + (ch - '0'); in = 1; continue; }
        if (in) {
            if (n >= MAXN || c >= MAXN) { fprintf(stderr, "board too large\n"); return 2; }
            b[n][c++] = val; val = 0; in = 0;
        }
        if (ch == '\n' && c > 0) {
            if (width < 0) width = c;
            if (c != width) { printf("INVALID: rows of different lengths\n"); return 1; }
            n++; c = 0;
        }
    }
    fclose(f);
    if (in) {
        if (n >= MAXN || c >= MAXN) { fprintf(stderr, "board too large\n"); return 2; }
        b[n][c++] = val;
    }
    if (c > 0) { if (c != width) { printf("INVALID: last row incomplete\n"); return 1; } n++; }
    if (n == 0 || n != width) { printf("INVALID: the board is not square (%d rows, %d columns)\n", n, width); return 1; }

    /* number of colours */
    int ncolours = 0;
    for (int r = 0; r < n; r++)
        for (int k = 0; k < n; k++) {
            if (b[r][k] < 0 || b[r][k] > MAXN * MAXN) { printf("INVALID: colour out of range\n"); return 1; }
            if (!count[b[r][k]]++) ncolours++;
        }

    /* every pair of cells that attack each other, each pair once */
    for (int r = 0; r < n; r++)
        for (int k = 0; k < n; k++) {
            for (int k2 = k + 1; k2 < n; k2++) {           /* same row */
                pairs++;
                if (b[r][k] == b[r][k2]) {
                    if (bad < 5)
                        printf("  conflict: cells (%d,%d) and (%d,%d), colour %d\n", r, k, r, k2, b[r][k]);
                    bad++;
                }
            }
            scan(n, r, k, 1, 0);                           /* same column */
            scan(n, r, k, 1, 1);                           /* same diagonal */
            scan(n, r, k, 1, -1);                          /* same antidiagonal */
        }

    printf("board %d x %d, %d colours, %ld pairs of attacking cells, %ld with the same colour\n",
           n, n, ncolours, pairs, bad);
    if (bad == 0 && ncolours == n) { printf("VALID: proper colouring with %d colours\n", ncolours); return 0; }
    if (bad == 0) { printf("PROPER, but with %d colours on a board of order %d\n", ncolours, n); return 1; }
    printf("INVALID\n");
    return 1;
}
