#!/usr/bin/env python3
"""Copies the bands and the boards of the examples into `CertData.lean`.

No computation: the numbers are copied unchanged.
- the bands of order 20 and 22 come from `known_bands.txt`;
- the boards come from `queens20.sol` and `queens22.sol` (colours from 1 to n).

Usage (from this folder):  python3 generate_data.py
"""
from pathlib import Path

here = Path(__file__).parent
bands = {}
for line in (here / "known_bands.txt").read_text().splitlines():
    if line.strip() and not line.startswith("#"):
        v = [int(x) for x in line.split()]
        bands[v[0]] = v[1:]

chunks = []
for n in (20, 22):
    b = bands[n]
    assert len(b) == n - 2
    table = [[int(x) for x in line.replace(",", " ").split()]
             for line in (here / f"queens{n}.sol").read_text().splitlines() if line.strip()]
    assert len(table) == n and all(len(row) == n for row in table)
    body = ",\n".join("  [" + ", ".join(f"{v:2d}" for v in row) + "]" for row in table)
    chunks.append(f"""/-- The band of order {n} of `known_bands.txt`: b(1), …, b({n - 2}). -/
def list{n} : List Nat :=
  [{", ".join(map(str, b))}]

/-- The {n} × {n} board of the file `queens{n}.sol` (colours from 1 to {n}). -/
def table{n} : List (List Nat) := [
{body}
]
""")

(here / "CertData.lean").write_text("""/-
# Step 3 — The data of the examples

GENERATED FILE, written by `generate_data.py`: do not edit it by hand.
-/

namespace Queens.EvenOrders

""" + "\n".join(chunks) + """
end Queens.EvenOrders
""")
print("CertData.lean written")
