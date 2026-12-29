#!/usr/bin/env python3
"""Check of the statement of `Statement.lean` on the known bands.

This program rewrites in Python, word for word, the definitions of
`Statement.lean` (band, free colour, suitable band, construction of the
board), and tries them on the 35 bands of `known_bands.txt`
(orders 20 to 124), copied from `colourings/certificates/e<n>.txt`.

It checks that each of them is a suitable band in the sense of the Lean
statement, and that the board constructed is a colouring (checked cell by
cell, without going through the theorem). This is not a proof: it is a
safeguard against a copying error in the statement.

Usage (from this folder):  python3 check_statement.py
"""
from pathlib import Path


def attack(l, c, l2, c2):
    return (l != l2 or c != c2) and (l == l2 or c == c2 or l + c2 == l2 + c or l + c == l2 + c2)


def is_band(n, b):
    L = range(1, n - 1)
    return (n % 2 == 0 and n >= 4
            and all(b[l] < n for l in L)
            and all(b[n - 1 - l] == (2 * n - 2 - b[l]) % n for l in L)
            and len({b[l] for l in L}) == n - 2
            and len({(b[l] + n - l) % n for l in L}) == n - 2
            and len({(b[l] + l) % n for l in L}) == n - 2)


def free(n, b, i):
    return all(not attack(0, (i + n - 1) % n, l, (b[l] + i) % n)
               and not attack(n - 1, (i + n // 2 - 1) % n, l, (b[l] + i) % n)
               for l in range(1, n - 1))


def free_class(n, b, t):
    return free(n, b, t) and free(n, b, t + n // 2)


def associated(n, t):
    return (n // 2 + 1 - t) % (n // 2)


def suitable(n, b):
    return is_band(n, b) and all(free_class(n, b, t) or free_class(n, b, associated(n, t))
                                 for t in range(n // 2))


def colour(n, b, T, l, c):
    h = n // 2
    if l == 0:
        x = c + 1 if T[(c + 1) % h] else c + 1 + h
    elif l == n - 1:
        x = c + 1 + h if T[(c + 1) % h] else c + 1
    else:
        x = c + n - b[l]
    return x % n


def is_colouring(n, f):
    seen = {}
    for l in range(n):
        for c in range(n):
            for key in (("R", l), ("C", c), ("D", l - c), ("A", l + c)):
                if (key, f[l][c]) in seen:
                    return False
                seen[(key, f[l][c])] = True
    return True


def main():
    here = Path(__file__).parent
    orders = []
    for line in (here / "known_bands.txt").read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        v = [int(x) for x in line.split()]
        n, b = v[0], [None] + v[1:] + [None]
        assert len(v) == n - 1, n
        assert suitable(n, b), "band not suitable: %d" % n
        T = [free_class(n, b, t) for t in range(n // 2)]
        f = [[colour(n, b, T, l, c) for c in range(n)] for l in range(n)]
        assert is_colouring(n, f), "the board is not a colouring: %d" % n
        orders.append(n)
    print("%d suitable bands, %d colourings checked:" % (len(orders), len(orders)),
          " ".join(map(str, orders)))


if __name__ == "__main__":
    main()
