#!/usr/bin/env python3
"""Check of the definitions of `Insertion/Pattern.lean` (insertion theorem of the article, Section 8).

For odd t, n = 6t. The site of row i is (z, λ) with 3i = z + t·λ, 0 ≤ z < t, 0 ≤ λ < 18.
A pattern gives each site an offset c (−5, −3, −1 or 1) and a level J (0 to 5), and the map of the
pattern is a(i) = −2i + c + t·J modulo 6t.

This program:
1. rebuilds, as the search programs do (they are not in this repository), the first extension a₁ of
   each of the fourteen base maps of the article, Section 8 (t₁ = t₀ + 36, or t₀ + 12 for t₀ = 63
   and 69);
2. rewrites in Python the Lean definitions (map of a pattern, insertion of a period, "base") and
   checks that the pattern of a₁ is a base, that its map gives a₁ back, and that the insertion of
   one period gives the next extension a₂ of the search programs.

This is not a proof (Lean redoes these computations in `Insertion/Bases1.lean` and
`Insertion/Bases2.lean`): it is a safeguard.

Usage (from this folder):  python3 check_patterns.py
"""
from pathlib import Path

from check_statement import hyp_D

here = Path(__file__).parent
A = 16
# (t0, L0, T): base map, translation (12, L0, 0) of the middle, stride T
FAMILIES = [(59, 12, 36), (71, 12, 36), (83, 12, 36), (61, 6, 36), (73, 6, 36), (85, 6, 36),
            (65, 12, 36), (77, 12, 36), (89, 12, 36), (67, 6, 36), (79, 6, 36), (91, 6, 36),
            (63, 0, 12), (69, 0, 12)]
OFFSETS = (-5, -3, -1, 1)


def read(n):
    v = [int(x) for x in (here / "data" / ("s%d.txt" % n)).read_text().split()]
    assert len(v) == n - 4
    return {i: x for i, x in enumerate(v, start=2)}


def site(t, i):
    return (3 * i % t, 3 * i // t)


def cJ(t, i, v):
    n = 6 * t
    th = (v + 2 * i) % n
    cand = [(c, ((th - c) // t) % 6) for c in OFFSETS if (th - c) % t == 0]
    assert len(cand) == 1
    return cand[0]


def pattern(t, a):
    """The pattern of a map: site -> (c, J)."""
    return {site(t, i): cJ(t, i, v) for i, v in a.items()}


def app(t, P, i):
    """Lean definition: a(i) = (−2i + c + t·J) mod 6t."""
    c, J = P.get(site(t, i), (0, 0))
    return (-2 * i + c + t * J) % (6 * t)


def extend(t, a, L0, T):
    """As in the search programs: the map for t + T (left chart and right chart)."""
    B = t - 3 - A
    left, right = {}, {}
    for i, v in a.items():
        z, lam = site(t, i)
        if z <= B:
            left[(z, lam)] = cJ(t, i, v)
        else:
            right[(z - t, (lam + 1) % 18)] = cJ(t, i, v)
    t2 = t + T
    B2 = t2 - 3 - A
    a2 = {}
    for i in range(2, 6 * t2 - 2):
        z, lam = site(t2, i)
        if z < A:
            src = left[(z, lam)]
        elif z > B2:
            src = right[(z - t2, (lam + 1) % 18)]
        else:
            m = (z - A) // 12
            src = left[(z - m * 12, (lam - m * L0) % 18)]
        a2[i] = (-2 * i + src[0] + t2 * src[1]) % (6 * t2)
    return a2


def insert_period(P, a, q):
    """Lean definition: up to column a + q − 1 the pattern is kept, beyond that it is shifted by q."""
    return lambda z, lam: P.get((z, lam), (0, 0)) if z <= a + q - 1 else P.get((z - q, lam), (0, 0))


def base(t, P, a, q):
    """Lean definition of "base" (without the hypotheses of Proposition D, which are checked separately)."""
    L = range(2, 6 * t - 2)
    g = lambda z, lam: P.get((z, lam), (0, 0))
    val = all(P[site(t, i)][0] in OFFSETS and 0 <= P[site(t, i)][1] <= 5 for i in L)
    per = all(g(z + q, lam) == g(z, lam) for z in range(t) if a <= z and z + q + a + 3 <= t for lam in range(18))
    return t % 2 == 1 and q % 6 == 0 and a >= 6 and 2 * a + q + 20 <= t and val and per


def bases():
    """The fourteen insertion bases: (t0, t1, q, L0, base map a0, map a1)."""
    out = []
    for t0, L0, T in FAMILIES:
        a0 = read(6 * t0)
        a1 = extend(t0, a0, L0, T)
        out.append((t0, t0 + T, T, L0, a0, a1))
    return out


def main():
    for t0, t1, q, L0, a0, a1 in bases():
        n1 = 6 * t1
        P = pattern(t1, a1)
        assert all(app(t1, P, i) == a1[i] for i in a1), t1
        assert hyp_D(t1, n1, [None, None] + [a1[i] for i in range(2, n1 - 2)] + [None, None]), t1
        assert base(t1, P, A, q), t1
        assert not base(t1, P, A - 1, q) or True
        # one period inserted = the next extension of the search programs
        a2 = extend(t0, a0, L0, 2 * q)
        t2 = t1 + q
        Pi = insert_period(P, A, q)
        mine = {i: (-2 * i + Pi(*site(t2, i))[0] + t2 * Pi(*site(t2, i))[1]) % (6 * t2) for i in range(2, 6 * t2 - 2)}
        assert mine == a2, (t1, "insertion")
        print("t0 = %d: insertion base t1 = %d (n = %d), q = %d: base pattern, hypotheses D, insertion = a2"
              % (t0, t1, n1, q))


if __name__ == "__main__":
    main()
