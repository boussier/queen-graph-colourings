#!/usr/bin/env python3
"""Copies the data of step 10 (multiples of 12) into Lean files, and checks them.

Here n = 6t with t even; we write t = 2τ, n = 12τ.

Files written:

- `Table12.lean`, `Table24.lean`: the 12 × 12 and 24 × 24 boards of `data/chv12.sol` and
  `data/chv24.sol` (published colourings, web page of V. Chvátal; colours from 1 to n in the file,
  the colour n is written 0 in Lean, the others are unchanged);
- `DirectData.lean`: the direct certificates `data/s<n>.txt` copied as they are, with three
  inverse tables computed here (Lean does not trust them: it checks that they bring each row back
  to itself);
- `Insertion/BaseData.lean`: the four insertion bases. For each base map (576, 600, 612, 624), the
  first extension whose middle has at least 24 columns is rebuilt as in the search programs (not in
  this repository); we give its pattern (one code per row) and the inverse tables of its map. Lean
  trusts none of this: it checks that the map of the pattern satisfies the hypotheses of
  Proposition D.

Checks made here (they are not proofs, only safeguards): each certificate satisfies the hypotheses
of Proposition D as they are written in Lean; the Lean definitions of the pattern, of its map, of
the insertion and of "base" are rewritten in Python and tried; the extensions give back the known
certificates 648, 768, 972 and 1536.

Usage (from this folder):  python3 generate_data.py
"""
import sys
from pathlib import Path

here = Path(__file__).parent
sys.path.insert(0, str(here.parent / "Step6_Six"))
from check_statement import hyp_D  # noqa: E402  (the hypotheses of Proposition D, as in Lean)

OFFSETS = range(-5, 2)
# Direct certificates: multiples of 12 below the families, the four base maps
# (576, 600, 612, 624) and 648.
DIRECT = [48, 72, 96, 108, 144, 192, 216, 288, 324, 384, 432, 576, 600, 612, 624, 648]
# (τ0, A): base map of order 12·τ0, seam zone A; translation (6, 0, 0), stride 6.
FAMILIES = [(48, 16), (50, 18), (51, 16), (52, 16)]
STRIDE = 6


def lean_list(v, width=96):
    lines, cur = [], "  ["
    for k, x in enumerate(v):
        word = str(x) + ("," if k < len(v) - 1 else "]")
        if len(cur) + len(word) + 1 > width:
            lines.append(cur)
            cur = "   " + word
        else:
            cur += ("" if cur.endswith("[") else " ") + word
    lines.append(cur)
    return "\n".join(lines)


def read(n):
    v = [int(x) for x in (here / "data" / f"s{n}.txt").read_text().split()]
    assert len(v) == n - 4, n
    return {i: x for i, x in enumerate(v, start=2)}


def grid(n, a):
    return [None, None] + [a[i] for i in range(2, n - 2)] + [None, None]


def inverses(n, a):
    """The three inverse tables of a, δ, σ."""
    iA, iD, iS = [0] * n, [0] * n, [0] * n
    for i, x in a.items():
        iA[x] = i
        iD[(x + n - i) % n] = i
        iS[(x + i) % n] = i
    return iA, iD, iS


# ---------------------------------------------------------------- Lean definitions, in Python

def site(tau, i):
    return (3 * i % tau, 3 * i // tau)


def cJ(tau, i, v):
    """The offset and the level of row i: a(i) = −2i + c + 2τ·J modulo 12τ."""
    n, t = 12 * tau, 2 * tau
    th = (v + 2 * i) % n
    cand = [(c, ((th - c) // t) % 6) for c in OFFSETS if (th - c) % t == 0]
    assert len(cand) == 1, (tau, i)
    return cand[0]


def pattern(tau, a):
    return {site(tau, i): cJ(tau, i, v) for i, v in a.items()}


def app(tau, P, i):
    """Lean definition (`EvenT.app`): a(i) = (−2i + c + 2τ·J) mod 12τ."""
    c, J = P(*site(tau, i))
    return (-2 * i + c + 2 * tau * J) % (12 * tau)


def insert_period(P, a, q):
    """Lean definition (`Ins.insertPeriod`)."""
    return lambda z, lam: P(z, lam) if z <= a + q - 1 else P(z - q, lam)


def is_base(tau, P, a, q):
    """Lean definition of `EvenT.Base`, without the hypotheses of Proposition D (checked separately)."""
    L = range(2, 12 * tau - 2)
    val = all(-5 <= P(*site(tau, i))[0] <= 1 and 0 <= P(*site(tau, i))[1] <= 5 for i in L)
    per = all(P(z + q, lam) == P(z, lam)
              for z in range(tau) if a <= z and z + q + a + 3 <= tau for lam in range(36))
    return q % 3 == 0 and q > 0 and a >= 6 and 2 * a + q + 20 <= tau and val and per


def extend(tau, a, T, A):
    """The map a[Σ, Φ ; 2(τ + T)] of the article (left chart and right chart)."""
    B = tau - 3 - A
    left, right = {}, {}
    for i, v in a.items():
        z, lam = site(tau, i)
        if z <= B:
            left[(z, lam)] = cJ(tau, i, v)
        else:
            right[(z - tau, (lam + 1) % 36)] = cJ(tau, i, v)
    t2 = tau + T
    B2 = t2 - 3 - A
    a2 = {}
    for i in range(2, 12 * t2 - 2):
        z, lam = site(t2, i)
        if z < A:
            c, J = left[(z, lam)]
        elif z > B2:
            c, J = right[(z - t2, (lam + 1) % 36)]
        else:
            m = (z - A) // STRIDE
            c, J = left[(z - m * STRIDE, lam)]
        a2[i] = (-2 * i + c + 2 * t2 * J) % (12 * t2)
    return a2


def as_function(P):
    return lambda z, lam: P.get((z, lam), (0, 0))


# ---------------------------------------------------------------- boards 12 and 24

def is_colouring(n, f):
    for l in range(n):
        for c in range(n):
            for l2 in range(l, n):
                for c2 in range(n):
                    if (l, c) < (l2, c2) and (l == l2 or c == c2 or l + c2 == l2 + c or l + c == l2 + c2):
                        if f[l][c] == f[l2][c2]:
                            return False
    return True


for n in (12, 24):
    rows = [[int(x) % n for x in line.replace(",", " ").split()]
            for line in (here / "data" / f"chv{n}.sol").read_text().splitlines() if line.strip()]
    assert len(rows) == n and all(len(l) == n for l in rows)
    assert is_colouring(n, rows), n
    body = ",\n".join("  [" + ", ".join(f"{v:2d}" for v in l) + "]" for l in rows)
    (here / f"Table{n}.lean").write_text(f"""/-
# Step 10 — The {n} × {n} board, copied

FILE GENERATED by `generate_data.py` from `data/chv{n}.sol`: do not edit it by
hand. The numbers are those of the .sol file, at the same place, except the
colour {n}, written 0: one row of the board per line, with colours from 0
to {n - 1}.
-/

namespace Queens

/-- The {n} × {n} board of the file `chv{n}.sol` (colours from 0 to {n - 1}). -/
def table{n} : List (List Nat) := [
{body}
]

end Queens
""")
    print(f"Table{n}.lean written (colouring checked in Python)")


# ---------------------------------------------------------------- direct certificates

chunks = []
for n in DIRECT:
    t = n // 6
    a = read(n)
    assert hyp_D(t, n, grid(n, a)), n
    iA, iD, iS = inverses(n, a)
    chunks.append(f"/-- The map of order {n} = 6 × {t}: a(2), …, a({n - 3}). -/\n"
                  f"def s{n} : List Nat :=\n{lean_list([a[i] for i in range(2, n - 2)])}\n\n"
                  f"def iA{n} : List Nat :=\n{lean_list(iA)}\n\n"
                  f"def iD{n} : List Nat :=\n{lean_list(iD)}\n\n"
                  f"def iS{n} : List Nat :=\n{lean_list(iS)}\n")

(here / "DirectData.lean").write_text("""/-
# Step 10 — The direct certificates (multiples of 12)

FILE GENERATED by `generate_data.py` from `data/s<n>.txt`: do not edit it by
hand. For each order: the map, then the three inverse tables of a, δ and σ.
-/

namespace Queens.Six.EvenT.DirectCerts

""" + "\n".join(chunks) + """
end Queens.Six.EvenT.DirectCerts
""")
print("DirectData.lean written:", len(DIRECT), "certificates (hypotheses D checked in Python)")


# ---------------------------------------------------------------- insertion bases

# The extensions give back the known certificates.
assert extend(48, read(576), 6, 16) == read(648)
assert extend(52, read(624), 12, 16) == read(768)
assert extend(51, read(612), 30, 16) == read(972)
assert extend(50, read(600), 78, 18) == read(1536)
print("extensions: 648, 768, 972 and 1536 recovered")

chunks, summary = [], []
for tau0, A in FAMILIES:
    a0 = read(12 * tau0)
    assert hyp_D(2 * tau0, 12 * tau0, grid(12 * tau0, a0)), tau0
    s = 0
    while 2 * A + STRIDE + 20 > tau0 + STRIDE * s:
        s += 1
    tau1 = tau0 + STRIDE * s
    n1 = 12 * tau1
    a1 = extend(tau0, a0, STRIDE * s, A)
    assert hyp_D(2 * tau1, n1, grid(n1, a1)), tau1
    P = pattern(tau1, a1)
    f = as_function(P)
    assert all(app(tau1, f, i) == a1[i] for i in a1), tau1
    assert is_base(tau1, f, A, STRIDE), tau1
    # one period inserted = the next extension, and one more
    g, tau = f, tau1
    for k in (1, 2, 3):
        g, tau = insert_period(g, A, STRIDE), tau + STRIDE
        ak = extend(tau0, a0, STRIDE * (s + k), A)
        assert all(app(tau, g, i) == ak[i] for i in ak), (tau1, k)
        assert hyp_D(2 * tau, 12 * tau, grid(12 * tau, ak)), tau
    code = [0] * n1
    for i in range(2, n1 - 2):
        c, J = P[site(tau1, i)]
        code[i] = 6 * (c + 5) + J
    iA, iD, iS = inverses(n1, a1)
    chunks.append(f"/-- Insertion base τ = {tau1} (n = {n1}; extension number {s} of the base map of\n"
                  f"order {12 * tau0}, seam zone A = {A}): codes of the pattern, row by row\n"
                  f"(rows 0 to n − 1; 0 for the border rows). -/\n"
                  f"def m{tau1} : List Nat :=\n{lean_list(code)}\n\n"
                  f"def iA{tau1} : List Nat :=\n{lean_list(iA)}\n\n"
                  f"def iD{tau1} : List Nat :=\n{lean_list(iD)}\n\n"
                  f"def iS{tau1} : List Nat :=\n{lean_list(iS)}\n")
    summary.append((tau0, A, s, tau1, n1))
    print(f"base {12 * tau0} (τ0 = {tau0}, A = {A}): insertion base τ1 = {tau1} (n = {n1}), "
          f"pattern, hypotheses D, three insertions = next extensions")

(here / "Insertion" / "BaseData.lean").write_text("""/-
# Step 10 — The four insertion bases (t even)

FILE GENERATED by `generate_data.py`: do not edit it by hand.

For each base map (576, 600, 612, 624; files `data/s<n>.txt`), the first
extension whose middle has at least 24 columns is rebuilt. We give here its
pattern (one code per row: 6·(c + 5) + J, where c is the offset and J the
level) and the three inverse tables of its map. None of this needs to be
trusted: Lean checks in `Bases.lean` that the map of the pattern satisfies the
hypotheses of Proposition D.
-/

namespace Queens.Six.EvenT

""" + "\n".join(chunks) + """
end Queens.Six.EvenT
""")
print("Insertion/BaseData.lean written:", len(chunks), "bases")
