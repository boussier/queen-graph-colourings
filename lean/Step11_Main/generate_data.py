#!/usr/bin/env python3
"""Writes `Data9.lean` and `Data10.lean`: the placements of n queens, for n = 9 and n = 10.

Nothing that this program writes has to be trusted: Lean recomputes everything in `Exceptions.lean`
(`decide +kernel`) and would reject a wrong or incomplete list. The lists only serve to split the
computation into pieces, so that Lean does not have to keep everything in memory at once.

For each n:
- `sol<n>_<c>`: the placements whose queen of the first row is in column c, in the order in which
  `Search.extend n (n − 1) [c]` produces them; a placement is the list of its columns, from the
  last row to the first;
- `cands<n>`: for each column j, the masks of the placements whose queen of the last row is in
  column j (`Search.candidates n`).

Usage (from this folder):  python3 generate_data.py
"""
from pathlib import Path

here = Path(__file__).parent


def placements(n):
    """All the placements, in the lexicographic order of rows 0, 1, …, n − 1."""
    out = []

    def rec(p):
        k = len(p)
        if k == n:
            out.append(tuple(p))
            return
        for c in range(n):
            if all(p[i] != c and abs(p[i] - c) != k - i for i in range(k)):
                p.append(c)
                rec(p)
                p.pop()

    rec([])
    return out


def wrapped_list(v, width=96, margin="  "):
    lines, cur = [], margin + "["
    for k, x in enumerate(v):
        word = str(x) + ("," if k < len(v) - 1 else "]")
        if len(cur) + len(word) + 1 > width:
            lines.append(cur)
            cur = margin + " " + word
        else:
            cur += ("" if cur.endswith("[") else " ") + word
    if not v:
        cur += "]"
    lines.append(cur)
    return "\n".join(lines)


for n in (9, 10):
    P = placements(n)
    reverse = lambda p: list(reversed(p))            # last row first
    mask = lambda p: sum(1 << (c + n * i) for i, c in enumerate(reverse(p)))
    chunks = []
    for c in range(n):
        group = [reverse(p) for p in P if p[0] == c]
        body = ",\n".join("   [" + ", ".join(map(str, s)) + "]" for s in group)
        chunks.append(f"/-- The {len(group)} placements whose queen of the first row is in column {c}. -/\n"
                      f"def sol{n}_{c} : List (List Nat) :=\n  [\n{body}\n  ]\n")
    cands = [[mask(p) for p in P if p[n - 1] == j] for j in range(n)]
    body = ",\n".join(wrapped_list(L, margin="   ") for L in cands)
    chunks.append(f"/-- For each column j: the masks of the placements whose queen of the last row\n"
                  f"is in column j ({', '.join(str(len(L)) for L in cands)} placements). -/\n"
                  f"def cands{n} : List (List Nat) :=\n  [\n{body}\n  ]\n")
    (here / f"Data{n}.lean").write_text(f"""/-
# Step 11 — The {len(P)} placements of {n} queens on the {n} × {n} board

GENERATED FILE, written by `generate_data.py`: do not edit it by hand.
Nothing here has to be trusted: Lean recomputes these lists in `Exceptions.lean`.
-/

namespace Queens.Search

""" + "\n".join(chunks) + """
end Queens.Search
""")
    print(f"Data{n}.lean written: {len(P)} placements; first lists of candidates: "
          f"{[len(L) for L in cands]}")
