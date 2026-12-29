#!/usr/bin/env python3
"""Copies the board `queens27.sol` into a Lean file, `Table27.lean`.

No computation: each number of the .sol file is copied unchanged, at the same
place. The two files can therefore be compared by eye.

Usage (from this folder):  python3 generate_table.py
"""
from pathlib import Path

here = Path(__file__).parent
rows = [
    [int(x) for x in line.replace(",", " ").split()]
    for line in (here / "queens27.sol").read_text().splitlines()
    if line.strip()
]
assert len(rows) == 27 and all(len(row) == 27 for row in rows), "the board must be 27 x 27"

body = ",\n".join("  [" + ", ".join(f"{v:2d}" for v in row) + "]" for row in rows)

(here / "Table27.lean").write_text(f"""/-
# Step 1 — The 27 × 27 board, copied

GENERATED FILE, written by `generate_table.py` from `queens27.sol`: do not
edit it by hand. The numbers are those of the .sol file, at the same place:
one row of the board per line, colours from 1 to 27.
-/

namespace Queens

/-- The 27 × 27 board of the file `queens27.sol` (colours from 1 to 27). -/
def table27 : List (List Nat) := [
{body}
]

end Queens
""")
print("Table27.lean written:", len(rows), "rows")
