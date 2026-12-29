#!/usr/bin/env python3
"""Copies the boards `queens<n>.sol` (n = 14, 15, 16, 18, 30) into `Table<n>.lean`.

No computation: each number of the .sol file is copied unchanged, at the same
place. The two files can therefore be compared by eye.

Usage (from this folder):  python3 generate_table.py
"""
from pathlib import Path

here = Path(__file__).parent

for n in (14, 15, 16, 18, 30):
    rows = [
        [int(x) for x in line.replace(",", " ").split()]
        for line in (here / f"queens{n}.sol").read_text().splitlines()
        if line.strip()
    ]
    assert len(rows) == n and all(len(row) == n for row in rows), f"the board must be {n} x {n}"

    body = ",\n".join("  [" + ", ".join(f"{v:2d}" for v in row) + "]" for row in rows)

    (here / f"Table{n}.lean").write_text(f"""/-
# Step 8 — The {n} × {n} board, copied

GENERATED FILE, written by `generate_table.py` from `queens{n}.sol`: do not
edit it by hand. The numbers are those of the .sol file, at the same place:
one row of the board per line, colours from 0 to {n - 1}.
-/

namespace Queens

/-- The {n} × {n} board of the file `queens{n}.sol` (colours from 0 to {n - 1}). -/
def table{n} : List (List Nat) := [
{body}
]

end Queens
""")
    print(f"Table{n}.lean written:", len(rows), "rows")
