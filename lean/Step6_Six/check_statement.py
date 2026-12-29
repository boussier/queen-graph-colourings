#!/usr/bin/env python3
"""Check of the statement of `Statement.lean` against the known certificates.

This program rewrites in Python, word for word, the definitions of
`Statement.lean` (hypotheses of Proposition D, construction of the board), and
tries them on the 50 certificates `data/s<n>.txt` (n from 36 to 546), copies
of `colourings/certificates/`.

It checks that each of them satisfies the hypotheses in the sense of the Lean
statement, and that the board built from it is a colouring (checked cell by
cell, without going through the theorem). For 42 and 54, it also compares the
board with `queens42.sol` and `queens54.sol`. This is not a proof: it is a
safeguard against a copying error in the statement.

Usage (from this folder):  python3 check_statement.py
"""
import re
from pathlib import Path

here = Path(__file__).parent


def hyp_D(t, n, a):
    L = range(2, n - 2)
    d = lambda i: (a[i] + n - i) % n
    s = lambda i: (a[i] + i) % n
    return (n == 6 * t and t >= 4
            and all(a[i] < n for i in L)
            and all(a[n - 1 - i] == (2 * n - 2 - a[i]) % n for i in L)
            and len({a[i] for i in L}) == n - 4
            and len({d(i) for i in L}) == n - 4
            and len({s(i) for i in L}) == n - 4
            and all(a[i] not in (t - 1, 3 * t - 1, 5 * t - 1, 6 * t - 1) for i in L)
            and all(d(i) not in (t + 1, 3 * t - 1, 3 * t, 5 * t - 2) for i in L)
            and all(s(i) not in (0, t - 2, 5 * t - 1, 6 * t - 3) for i in L)
            and all(5 * t <= i for i in L if s(i) == 3 * t - 1)
            and all(5 * t <= i for i in L if d(i) == 5 * t - 1)
            and all(3 * t + 1 <= i for i in L if s(i) == 5 * t)
            and all(5 * t + 1 <= i for i in L if d(i) == t - 2)
            and all(4 * t + 1 <= i for i in L if s(i) == t)
            and all(4 * t + 1 <= i for i in L if d(i) == 6 * t - 2))


def eps(n, l, m):
    if l == 0:
        return 3 if m % 2 == 0 else 5
    if l == 1:
        return 6 if 4 <= m else 5 if m % 2 == 0 else 1
    if l == n - 2:
        return 6 if m <= 3 else 5 if m == 4 else 1
    return 1 if m % 2 == 0 else 3


def colour(t, n, a, l, c):
    border = l in (0, 1, n - 2, n - 1)
    shift = eps(n, l, c // t) * t - 1 if border else a[l]
    return (c + n - shift) % n


def is_colouring(n, f):
    seen = set()
    for l in range(n):
        for c in range(n):
            for key in (("R", l), ("C", c), ("D", l - c), ("A", l + c)):
                if (key, f[l][c]) in seen:
                    return False
                seen.add((key, f[l][c]))
    return True


def main():
    orders = []
    for f in sorted((here / "data").glob("s*.txt"), key=lambda p: int(re.findall(r"\d+", p.name)[0])):
        v = [int(x) for x in f.read_text().split()]
        n = len(v) + 4
        t = n // 6
        a = [None, None] + v + [None, None]
        assert hyp_D(t, n, a), "hypotheses false: %d" % n
        board = [[colour(t, n, a, l, c) for c in range(n)] for l in range(n)]
        assert is_colouring(n, board), "the board is not a colouring: %d" % n
        sol = here / "data" / ("queens%d.sol" % n)
        if sol.exists():
            ref = [[int(x) % n for x in l.replace(",", " ").split()] for l in sol.read_text().splitlines() if l.strip()]
            assert ref == board, "board differs from the file: %d" % n
            print("n = %d: board identical to %s" % (n, sol.name))
        orders.append(n)
    print("%d certificates: hypotheses true and colourings checked:" % len(orders), " ".join(map(str, orders)))


if __name__ == "__main__":
    main()
