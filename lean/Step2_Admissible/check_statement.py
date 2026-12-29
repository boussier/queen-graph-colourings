#!/usr/bin/env python3
"""Check, in Python, of the statement written in `Statement.lean`.

This script proves nothing: it copies word for word the hypotheses and the
construction of `Statement.lean`, and checks on the known sequences of the
folder `colourings/certificates/` that
  1. each sequence does satisfy the hypotheses as Lean reads them;
  2. the board constructed as in `Statement.lean` is indeed a colouring;
  3. the sequence read on the board `queens27.sol` of step 1 is indeed that of
     the file `seq27.txt`, satisfies the hypotheses and gives back this board.

Its purpose is to detect a copying error in the statement, not to replace Lean.

Usage:  python3 check_statement.py
"""
from pathlib import Path

here = Path(__file__).parent
certificates = here.parent.parent / "colourings" / "certificates"


def admissible(W, n, a):
    """The fields of the structure `Admissible`, in the same order."""
    R = range(n)
    return {
        "order": n == 3 * W,
        "W_odd": W % 2 == 1,
        "W_min": 3 <= W,
        "perm_lt": all(a[l] < n for l in R),
        "perm_inj": all(l == m for l in R for m in R if a[l] == a[m]),
        "A1_a0": a[0] == (W - 3) // 2,
        "A1_a1": a[1] == (a[0] + 2 * W) % n,
        "A1_sym": all(a[n - 1 - l] == n - 1 - a[l] for l in R),
        "A2": all(l == m for l in R for m in R
                  if (a[l] + n - l) % n == (a[m] + n - m) % n),
        "A3_collisions": all((l == 0 and m == n - 2) or (l == 1 and m == n - 1)
                             for m in R for l in range(m)       # l < m
                             if (a[l] + l) % n == (a[m] + m) % n),
        "A3_excluded": all((a[l] + l) % n != (a[0] + 1) % n and (a[l] + l) % n != a[1]
                           for l in R),
        "A4_one": all(2 * W + 1 <= l for l in R if (a[l] + n - l) % n == a[1]),
        "A4_two": all(2 * W + 2 <= l for l in R
                      if (a[l] + n - l) % n == (a[0] + n - 1) % n),
    }


def L(n, a, l, c):
    return (c + n - a[l]) % n


def C1(W, c):
    return c == W - 1 or c == 2 * W - 1 or c == 3 * W - 1


def C2(W, c):
    return c == 0 or c == W or c == 2 * W


def source_row(W, n, l, c):
    if C1(W, c):
        return 1 if l == 0 else 0 if l == 1 else l
    if C2(W, c):
        return n - 1 if l == n - 2 else n - 2 if l == n - 1 else l
    return l


def L_prime(W, n, a, l, c):
    return L(n, a, source_row(W, n, l, c), c)


def is_colouring(n, f):
    """No row, column or diagonal carries the same colour twice."""
    for key in (lambda l, c: l, lambda l, c: c, lambda l, c: l - c, lambda l, c: l + c):
        seen = set()
        for l in range(n):
            for c in range(n):
                x = (key(l, c), f[l][c])
                if x in seen:
                    return False
                seen.add(x)
    return True


files = sorted(certificates.glob("a*.txt"), key=lambda p: int(p.stem[1:]))
count = 0
orders = []
for file in files:
    a = [int(x) for x in file.read_text().split()]
    n = len(a)
    if n > 600:          # 2187 and 6561: too long for this naive check
        continue
    W = n // 3
    fields = admissible(W, n, a)
    failed = [name for name, ok in fields.items() if not ok]
    assert not failed, f"{file.name}: hypotheses not satisfied {failed}"
    board = [[L_prime(W, n, a, l, c) for c in range(n)] for l in range(n)]
    assert is_colouring(n, board), f"{file.name}: not a colouring"
    count += 1
    orders.append(n)

print(f"{count} sequences checked (n from {min(orders)} to {max(orders)}): "
      "hypotheses satisfied, board coloured")

# The board of step 1. Its sequence is read on column 1, which the exchanges
# do not touch: colour(l, 1) = 1 - a(l) modulo 27.
sol = [[int(x) for x in line.replace(",", " ").split()]
       for line in (here.parent / "Step1_Board27" / "queens27.sol").read_text().splitlines()
       if line.strip()]
a = [(1 - row[1]) % 27 for row in sol]
failed = [name for name, ok in admissible(9, 27, a).items() if not ok]
assert not failed, f"sequence of the board of step 1: hypotheses not satisfied {failed}"
board = [[L_prime(9, 27, a, l, c) for c in range(27)] for l in range(27)]
assert [[k if k else 27 for k in row] for row in board] == sol, "27: different board"
assert (here / "seq27.txt").read_text().split() == [str(x) for x in a], "seq27.txt differs"
print("n = 27: the sequence read on queens27.sol is admissible and gives back this board")
print("        seq27.txt:", " ".join(map(str, a)))
