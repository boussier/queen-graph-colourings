#!/usr/bin/env python3
"""Checks the appendices of the article exactly as they are printed.

    python3 verify_appendices.py                    (a few seconds)
    python3 verify_appendices.py -sol DIR           also writes the colourings to DIR/queens<n>.sol
    python3 verify_appendices.py -pump MMAX CMAX    additional checks of Section 5.4 (see below)
    python3 verify_appendices.py -bands NMAX CMAX   additional checks of Section 7.4 (see below)

Appendices A, B, C.  Reads gen_odd.tex, gen_even.tex and gen_six.tex, rebuilds every colouring
from the statements of the paper (Theorem 3.3, Proposition 6.3, Proposition 6.5) and tests it by
brute force.  With the option -sol DIR the colourings are also written to DIR/queens<n>.sol so
that they can be checked by ../colourings/verify.

Section 6.3 and Appendix C (multiples of 6, two border rows on each side).  Checks
  * Proposition 6.7: each map of Appendix C satisfies (S1), (S2) and (T1)-(T3), tested as they
    are stated;
  * Proposition 6.5 for n = 24, 30, ..., 150: each of the four border
    rows (12) contains every colour once; a colour occupies in them the four columns that (T1)
    leaves free; two cells of the same colour in the border rows never attack each other; and,
    for every row i and every value v allowed by (T1), the cyclic row of shift v placed in row i
    and its image under the half-turn are free of attacks with the border rows if and only if
    neither of them takes a value forbidden by (T2) or (T3).  Together with Lemma 2.1 this
    proves the proposition for these orders, and shows that under (S1) and (S2) conditions
    (T1)-(T3) are also necessary for the map c of Section 6.3 to be a colouring;
  * the last sentence of Section 6.3: no map satisfies the hypotheses of Proposition 6.5 for
    n = 24 and n = 30, by an exhaustive search;
  * Remark 6.6 on the colourings of Appendices B and C: the set O of the offsets of the border
    rows, and the failure of the identity c(rho) = 1 - c in the border rows when n/2 is odd.

Appendix D and Section 5.  Reads gen_bases.tex, gen_ninebases.tex, gen_basetable.tex and
gen_ninetable.tex and checks
  * that every base sequence is admissible (and that its colouring is valid, by brute force);
  * Proposition 5.7: each of the six sequences of the first part is regular and satisfies
    (H1)-(H3) with q = 18 and the value of ell printed in Table 2, which is the largest possible;
  * Proposition 5.11: each of the two sequences of the second part is regular and satisfies
    (H1') and (H2') with q = 4 and the printed value of ell, which is the largest possible;
  * the other columns of Table 2 and of the table of Section 5.3;
  * Lemmas 5.4 and 5.9 (conditions (P1)-(P6) and (P1')-(P6')) against Definition 3.1, on the
    patterns of these sequences and on patterns modified at one or two sites;
  * Lemma 5.5 for every m < 2000;
  * Theorems 5.6 and 5.10 on the first values of s (conditions (A1)-(A4), then the colouring);
  * the case analysis in the proofs of Theorem 1.3 and Corollary 1.4.
With -pump MMAX CMAX, the sequence given by Theorem 5.6 or 5.10 is built for every odd m <= MMAX
to which these theorems apply, and conditions (A1)-(A4) are checked directly; for m <= CMAX, and
for the orders 2187 and 6561, the colouring is expanded and verified cell by cell.  The numbers
quoted in the paper are those of -pump 2001 401 (about one minute).

Appendix F and Section 8 (multiples of 6, insertion of periods).  Reads gen_sixbases.tex,
gen_sixbasetable.tex (t odd), gen_sixevenbases.tex and gen_sixevenbasetable.tex (t even) and checks
  * Propositions 8.7 and 8.8: each base map satisfies (S1), (S2), (T1)-(T3) (and its colouring is
    valid, by brute force), is linear modulo t, and its middle is invariant under the translation
    of Table 6 or 7, with A = 16 for t odd and the value of A of Table 7 for t even; the numerical
    hypotheses of Theorem 8.6; the columns t_1 and "middle" of Table 7;
  * Theorem 8.6 on the first three prolongations of each base map (hypotheses of Proposition 6.5,
    form a[Sigma, Phi; t], and the colouring cell by cell up to n = 700 and, for t even, for all the
    maps up to a_1);
  * Lemmas 8.1 and 8.2 against the definition, on random pairs of rows, for ten values of t;
  * the case analysis in the proof of Theorem 1.9 for every odd t < 2000, and that of Theorem 1.11
    for every multiple of 12 up to 240000.

Appendix E and Section 7.  Reads gen_evenbases.tex, gen_evenbases2.tex and gen_evenbasetable.tex
and checks
  * Proposition 6.4: the bands of Appendix B are suitable bands (tested on the definition), and
    their orders are exactly the even orders n >= 20 not divisible by 3 that Table 5 does not reach;
  * Lemma 7.1 against the definition, on every band met by the script, suitable or not;
  * Lemma 6.2 (a band omits the values -1 and h-1) on every band met by the script;
  * Proposition 7.2: the final congruence of its proof for every even n < 20000; the statement
    itself for n = 12, by an enumeration of all the maps b (without (B1)) such that b, delta_b,
    sigma_b are injective and a direct search of the rows 0 and n-1, done for n <= 14 (and for
    n = 16 with -bands: 8 of the 11 344 maps with b(1) = 0 can be completed, and they satisfy the
    conclusion of Step 4 of the proof); the enumeration of all bands for n <= 20, which gives
    the first rows of Table 4;
  * Proposition 7.11: each base band is a band, is suitable (tested on the definition), is regular
    of its kind, has the type printed in Table 5 and satisfies the hypotheses of Theorem 7.6 or
    7.10 with the printed q and a, which is the smallest admissible value of a; the other columns
    of Table 5;
  * Lemmas 7.4 and 7.8 against the definition, on patterns chosen at random, together with the
    description of the rows i_A, i_B, i_C, i_D by the A-, B-, C- and D-sites and of their position
    by the high and the low sites (proofs of Lemmas 7.5 and 7.9); the mirror of a site and the
    high and the low sites for every m < 1500;
  * Lemmas 7.5 and 7.9 (conditions (Q1)-(Q4)) against the definition, on the patterns of the base
    bands, on patterns modified at one or two sites, and on regular bands most of which are not
    suitable (obtained by backtracking, without the solver);
  * Theorems 7.6 and 7.10 on the first values of s;
  * the remarks of Section 7.5 that do not rest on the solver (offsets of the band of order 170,
    slopes of the bands of Appendix B found with the solver);
  * the case analysis in the proofs of Theorem 1.5 and Corollary 1.6.
With -bands NMAX CMAX, the band b_s is built for every order n <= NMAX obtained from Table 5 and
it is checked on the definition that it is a suitable band; for n <= CMAX the colouring is
expanded and verified cell by cell.  The numbers quoted in the paper are those of
-bands 2000 400 (about one minute).

The statements of Sections 5.5, 6.2 and 7.5 that rest on the solver, on the local search or on an
exhaustive enumeration (periods that do not work, Table 3, Table 4 for n >= 22, orders without a
band of a given form) are not rechecked here.

This script shares no code with the programs that produced the certificates.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def items(name):
    out = []
    for line in open(os.path.join(HERE, name)):
        m = re.match(r"\\certitem\{(.*)\}\{([0-9 ]+)\}\s*$", line)
        if m:
            out.append((m.group(1), [int(x) for x in m.group(2).split()]))
    return out


def is_colouring(c):
    """c[i][j] in 0..n-1 ; every pair of cells in a common line gets two colours."""
    n = len(c)
    lines = {}
    for i in range(n):
        for j in range(n):
            k = c[i][j]
            if not 0 <= k < n:
                return False
            for key in (("row", i), ("col", j), ("diag", j - i), ("anti", j + i)):
                seen = lines.setdefault(key, set())
                if k in seen:
                    return False
                seen.add(k)
    return True


# ---------------------------------------------------------------------------
# Appendix A: admissible sequences (Definition 3.1, Theorem 3.3)
# ---------------------------------------------------------------------------

def full_sequence(first):
    """first = a(0), ..., a((n-3)/2).  Returns the sequence a(0), ..., a(n-1)."""
    n = 2 * len(first) + 1
    a = [None] * n
    for i, v in enumerate(first):
        a[i] = v
        a[n - 1 - i] = n - 1 - v
    a[(n - 1) // 2] = (n - 1) // 2
    return a


def violated(a):
    """The first of the conditions of Definition 3.1 that fails, or None if a is admissible."""
    n = len(a)
    m = n // 3
    if n % 6 != 3 or m < 3:
        return "order"
    if sorted(a) != list(range(n)):
        return "not a permutation"
    if not (a[0] == (m - 3) // 2 and a[1] == (a[0] + 2 * m) % n and all(a[n - 1 - i] == n - 1 - a[i] for i in range(n))):
        return "(A1)"
    d = [(a[i] - i) % n for i in range(n)]
    s = [(a[i] + i) % n for i in range(n)]
    if sorted(d) != list(range(n)):
        return "(A2)"
    if not (len(set(s[: n - 2])) == n - 2 and (a[0] + 1) % n not in s and a[1] not in s):
        return "(A3)"
    if not (d.index(a[1]) >= 2 * m + 1 and d.index((a[0] - 1) % n) >= 2 * m + 2):
        return "(A4)"
    return None


def colouring_of(a):
    """The square L* of Theorem 3.3."""
    n = len(a)
    m = n // 3
    c = [[(j - a[i]) % n for j in range(n)] for i in range(n)]
    for j in (m - 1, 2 * m - 1, 3 * m - 1):
        c[0][j], c[1][j] = c[1][j], c[0][j]
    for j in (0, m, 2 * m):
        c[n - 2][j], c[n - 1][j] = c[n - 1][j], c[n - 2][j]
    return c


def odd(first):
    """first = a(0), ..., a((n-3)/2).  Returns (n, colouring) or raises."""
    a = full_sequence(first)
    assert violated(a) is None, violated(a)
    return len(a), colouring_of(a)


# ---------------------------------------------------------------------------
# Appendix B: bands (Definition 6.1, Proposition 6.3)
# ---------------------------------------------------------------------------

def even(first):
    """first = b(1), ..., b(n/2-1).  Returns (n, colouring) or raises."""
    h = len(first) + 1
    n = 2 * h
    b = {}
    for i, v in enumerate(first, start=1):
        b[i] = v
        b[n - 1 - i] = (n - 2 - v) % n
    rows = range(1, n - 1)
    for f in (lambda i: b[i], lambda i: (b[i] - i) % n, lambda i: (b[i] + i) % n):
        assert len({f(i) for i in rows}) == n - 2, "(B2)"

    def direct_free(k):
        top, bottom = (k - 1) % n, (k + h - 1) % n
        for i in rows:
            p = (b[i] + k) % n
            if abs(p - top) == i or abs(p - bottom) == n - 1 - i:
                return False
        return True

    T = set()
    for t in range(h):
        u = (1 - t) % h
        if u < t:
            continue
        if direct_free(t) and direct_free(t + h):
            T.add(t)
        else:
            assert u != t and direct_free(u) and direct_free(u + h), "hypothesis of Proposition 6.3"
            T.add(u)
    c = [[None] * n for _ in range(n)]
    for i in rows:
        for j in range(n):
            c[i][j] = (j - b[i]) % n
    for j in range(n):
        inT = (j + 1) % h in T
        c[0][j] = (j + 1) % n if inT else (j + 1 + h) % n
        c[n - 1][j] = (j + 1 + h) % n if inT else (j + 1) % n
    return n, c


# ---------------------------------------------------------------------------
# Section 6.3 and Appendix C: multiples of 6, two border rows on each side
# ---------------------------------------------------------------------------

def offsets12(n):
    """The offsets (12) of the six blocks of columns, for the rows 0, 1, n-2 and n-1."""
    t = n // 6
    return {0: (3 * t - 1, 5 * t - 1, 3 * t - 1, 5 * t - 1, 3 * t - 1, 5 * t - 1),
            1: (5 * t - 1, t - 1, 5 * t - 1, t - 1, -1, -1),
            n - 2: (-1, -1, -1, -1, 5 * t - 1, t - 1),
            n - 1: (t - 1, 3 * t - 1, t - 1, 3 * t - 1, t - 1, 3 * t - 1)}


def border12(n):
    """The four border rows defined by (11) and (12): row -> list of colours."""
    t = n // 6
    return {r: [(j - e[j // t]) % n for j in range(n)] for r, e in offsets12(n).items()}


def six_map(n, first):
    """The map a on {2, ..., n-3}: the printed values a(2), ..., a(n/2-1), completed by (S1)."""
    assert n % 6 == 0 and len(first) == n // 2 - 2, n
    a = {}
    for i, v in enumerate(first, start=2):
        a[i] = v % n
        a[n - 1 - i] = (n - 2 - v) % n
    return a


def hypotheses65(a, n):
    """(S1), (S2), (T1), (T2), (T3) of Proposition 6.5, as they are stated."""
    t = n // 6
    rows = list(range(2, n - 2))
    if n % 6 or t < 4 or sorted(a) != rows:
        return False
    if any((a[n - 1 - i] + a[i] - (n - 2)) % n for i in rows):                         # (S1)
        return False
    delta = [(a[i] - i) % n for i in rows]
    sigma = [(a[i] + i) % n for i in rows]
    values = [a[i] % n for i in rows]
    if len(set(values)) < n - 4 or len(set(delta)) < n - 4 or len(set(sigma)) < n - 4:   # (S2)
        return False
    everything = set(range(n))
    if everything - set(values) != {t - 1, 3 * t - 1, 5 * t - 1, 6 * t - 1}:            # (T1)
        return False
    if everything - set(delta) != {t + 1, 3 * t - 1, 3 * t, 5 * t - 2}:                 # (T2)
        return False
    if everything - set(sigma) != {0, t - 2, 5 * t - 1, 6 * t - 3}:
        return False
    i1 = rows[sigma.index(3 * t - 1)]                                                    # (T3)
    i2 = rows[delta.index(5 * t - 1)]
    i3 = rows[sigma.index(5 * t)]
    i4 = rows[delta.index(t - 2)]
    i5 = rows[sigma.index(t)]
    i6 = rows[delta.index(n - 2)]
    return i1 >= 5 * t and i2 >= 5 * t and i3 >= 3 * t + 1 and i4 >= 5 * t + 1 and i5 >= 4 * t + 1 and i6 >= 4 * t + 1


def six_colouring(a, n):
    c = [None] * n
    for i in range(2, n - 2):
        c[i] = [(j - a[i]) % n for j in range(n)]
    for r, row in border12(n).items():
        c[r] = row
    return c


def forbidden65(n, i, v):
    """(T2) and (T3) read on the single row i: the value v cannot be a(i)."""
    t = n // 6
    d, s = (v - i) % n, (v + i) % n
    if d in (t + 1, 3 * t - 1, 3 * t, 5 * t - 2) or s in (0, t - 2, 5 * t - 1, 6 * t - 3):
        return True
    return ((s == 3 * t - 1 and i < 5 * t) or (d == 5 * t - 1 and i < 5 * t) or (s == 5 * t and i < 3 * t + 1)
            or (d == t - 2 and i < 5 * t + 1) or (s == t and i < 4 * t + 1) or (d == n - 2 and i < 4 * t + 1))


def proposition65(orders):
    """The proof of Proposition 6.5, by brute force, for the given orders n = 6t (t >= 4)."""
    for n in orders:
        t = n // 6
        assert n % 6 == 0 and t >= 4
        omitted = {t - 1, 3 * t - 1, 5 * t - 1, 6 * t - 1}
        border = border12(n)
        cells = {k: [] for k in range(n)}                    # colour -> its cells in the border rows
        for r, row in border.items():
            assert sorted(row) == list(range(n)), (n, r)
            for x, k in enumerate(row):
                cells[k].append((r, x))
        for k, lst in cells.items():
            assert len(lst) == 4 and {(x - k) % n for _, x in lst} == omitted, (n, k)
            for u in range(4):
                for w in range(u + 1, 4):
                    (r1, x1), (r2, x2) = lst[u], lst[w]
                    assert x1 != x2 and abs(x1 - x2) != abs(r1 - r2), (n, k)

        def attacked(i, v):
            for k in range(n):
                p = (v + k) % n
                for r, x in cells[k]:
                    assert p != x
                    if abs(p - x) == abs(i - r):
                        return True
            return False

        memo = {}
        for i in range(2, n - 2):
            for v in range(n):
                if v in omitted:
                    continue
                memo[(i, v)] = attacked(i, v)
        for (i, v), att in memo.items():
            i2, v2 = n - 1 - i, (n - 2 - v) % n
            assert v2 not in omitted
            free = not att and not memo[(i2, v2)]
            allowed = not forbidden65(n, i, v) and not forbidden65(n, i2, v2)
            assert free == allowed, (n, i, v)


def count_maps65(n):
    """The number of maps satisfying the hypotheses of Proposition 6.5, by an exhaustive search."""
    t = n // 6
    omitted = {t - 1, 3 * t - 1, 5 * t - 1, 6 * t - 1}
    half = list(range(2, n // 2))
    cand = {i: [v for v in range(n) if v not in omitted and not forbidden65(n, i, v)
                and not forbidden65(n, n - 1 - i, (n - 2 - v) % n)] for i in half}
    used, usedd, useds = set(), set(), set()
    count = 0

    def place(pos):
        nonlocal count
        if pos == len(half):
            count += 1
            return
        i = half[pos]
        i2 = n - 1 - i
        for v in cand[i]:
            v2 = (n - 2 - v) % n
            d, d2, s, s2 = (v - i) % n, (v2 - i2) % n, (v + i) % n, (v2 + i2) % n
            if v == v2 or v in used or v2 in used or d == d2 or d in usedd or d2 in usedd or s == s2 or s in useds or s2 in useds:
                continue
            used.update((v, v2)); usedd.update((d, d2)); useds.update((s, s2))
            place(pos + 1)
            used.difference_update((v, v2)); usedd.difference_update((d, d2)); useds.difference_update((s, s2))

    place(0)
    return count


def remark66(n, c, T):
    """Remark 6.6 on a colouring with T border rows on each side: the offsets of the border rows."""
    h = n // 2
    border = list(range(T)) + list(range(n - T, n))
    O = {(x - c[r][x]) % n for r in border for x in range(n)}
    assert len(O) == 2 * T and {n - 1, h - 1} <= O and all((-2 - e) % n in O for e in O), n
    assert sum(O) % n == (h - 2 * T) % n, n
    for r in border:
        assert sum(1 for x in range(n) if (x - c[r][x]) % 2) % 2 == 0, (n, r)
    symmetric = all((c[r][x] + c[n - 1 - r][n - 1 - x] - 1) % n == 0 for r in border for x in range(n))
    assert not (h % 2 and symmetric), n
    return symmetric


# ---------------------------------------------------------------------------
# Section 5 and Appendix D: regular sequences, patterns, insertion of periods
# ---------------------------------------------------------------------------

def offset(a, i):
    """The offset omega(i) of Definition 5.1, or None if the row i is not regular."""
    n = len(a)
    m = n // 3
    found = [w for w in (-1, 0, 1) if (-2 * (i - w) + (m - 3) // 2 - a[i]) % m == 0]
    return found[0] if len(found) == 1 else None


# ---- Sections 5.1 and 5.2: m coprime to 3, sites (z, r) = (3i mod m, i mod 3)

def row_of(z, r, m):
    y = (z * pow(3, -1, m)) % m
    return next(y + v * m for v in range(3) if (y + v * m) % 3 == r)


def pattern(a):
    """Pattern Phi of a regular map: dict (z, r) -> (omega, alpha); None if a is not regular."""
    n = len(a)
    m = n // 3
    if m % 2 == 0 or m % 3 == 0:
        return None
    Phi = {}
    for i in range(n):
        if offset(a, i) is None:
            return None
        Phi[((3 * i) % m, i % 3)] = (offset(a, i), a[i] % 3)
    return Phi


def regular_map(Phi, m):
    """The regular map with pattern Phi."""
    c0 = (m - 3) // 2
    a = [None] * (3 * m)
    for (z, r), (omega, alpha) in Phi.items():
        i = row_of(z, r, m)
        residue = (-2 * (i - omega) + c0) % m
        a[i] = next(residue + t * m for t in range(3) if (residue + t * m) % 3 == alpha)
    return a


def lemma54(Phi, m):
    """The truth values of (P1), ..., (P6)."""
    def collisions(e, sign):                       # Lemma 5.3: z - z' = e d, alpha + sign r = alpha' + sign r'
        found = set()
        for (z, r), (omega, alpha) in Phi.items():
            for omega2 in (-1, 0, 1):
                z2 = (z - e * (omega - omega2)) % m
                for r2 in range(3):
                    if (z2, r2) != (z, r) and Phi[(z2, r2)][0] == omega2 \
                            and (alpha + sign * r - Phi[(z2, r2)][1] - sign * r2) % 3 == 0:
                        found.add(frozenset(((z, r), (z2, r2))))
        return found
    P1 = Phi[(0, 0)] == (0, (-m) % 3) and Phi[(3 % m, 1)] == (1, m % 3)
    P2 = all(Phi[((-3 - z) % m, (2 - r) % 3)] == (-omega, (2 - alpha) % 3) for (z, r), (omega, alpha) in Phi.items())
    P3 = not collisions(3, 0) and not collisions(2, -1)
    P4 = collisions(6, 1) <= {frozenset(((0, 0), ((-6) % m, 1))), frozenset(((3 % m, 1), ((-3) % m, 2)))}
    P5 = not any((z - 6 * omega + 3) % m == 0 and (alpha + r - 1 + m) % 3 == 0 for (z, r), (omega, alpha) in Phi.items())
    P6 = True
    for (z, r), (omega, alpha) in Phi.items():
        i = row_of(z, r, m)
        if (z - 2 * omega) % m == 0 and (alpha - r - m) % 3 == 0 and i < 2 * m + 1:
            P6 = False
        if (z - 2 * omega - 1) % m == 0 and (alpha - r + m + 1) % 3 == 0 and i < 2 * m + 2:
            P6 = False
    return [P1, P2, P3, P4, P5, P6]


def H1(Phi, centre, q, ell, fibre):
    return all(Phi[(x, u)] == Phi[(x + q, u)] for x in range(centre - ell, centre + ell - q + 1) for u in range(fibre))


def hypotheses(Phi, m, q, ell):
    """The hypotheses of Theorem 5.6: q is a multiple of 18, (H1), (H2), (H3)."""
    zs = (m - 3) // 2
    return q % 18 == 0 and m % 2 == 1 and m % 3 != 0 and H1(Phi, zs, q, ell, 3) and 2 * ell + 1 >= q + 12 and zs - ell > 3


def insert_periods(Phi0, size, centre, q, ell, s, fibre):
    """The pattern Phi_s defined by formula (5).  Returns (Phi_s, size + s q)."""
    Phi = {}
    for x in range(size + s * q):
        if x <= centre:
            source = x
        elif x >= centre + s * q:
            source = x - s * q
        else:
            source = x
            while source > centre + ell:            # an integer j such that x - jq belongs to M
                source -= q
            assert centre - ell <= source <= centre + ell
        for u in range(fibre):
            Phi[(x, u)] = Phi0[(source, u)]
    return Phi, size + s * q


# ---- Section 5.3: m = 3k, sites (y, v) with i = y + v k

def pattern3(a):
    """Pattern of a regular map of order 9k: dict (y, v) -> (omega, theta); None if a is not regular."""
    n = len(a)
    if n % 9:
        return None
    k, m = n // 9, n // 3
    Phi = {}
    for i in range(n):
        omega = offset(a, i)
        if omega is None:
            return None
        theta = ((a[i] + 2 * (i - omega) - (m - 3) // 2) % n) // m
        Phi[(i % k, i // k)] = (omega, theta)
    return Phi


def regular_map3(Phi, k):
    """The regular map with pattern Phi (formula (10))."""
    n, m = 9 * k, 3 * k
    return [(-2 * (y + v * k - omega) + (m - 3) // 2 + theta * m) % n
            for v in range(9) for y in range(k) for omega, theta in [Phi[(y, v)]]]


def lemma59(Phi, k):
    """The truth values of (P1'), ..., (P6')."""
    def collisions(kind):                           # Lemma 5.8
        found = set()
        for (y, v), (omega, theta) in Phi.items():
            for (y2, v2), (omega2, theta2) in Phi.items():
                if (y2, v2) == (y, v):
                    continue
                d = omega - omega2
                if kind == "delta":
                    hit = y == y2 and d == 0 and (theta - v - theta2 + v2) % 3 == 0
                else:
                    c = d if kind == "a" else 2 * d
                    hit = any(y - y2 == c + e * k and (3 * (theta - theta2) - (2 if kind == "a" else 1) * (e + v - v2)) % 9 == 0
                              for e in (-1, 0, 1))
                if hit:
                    found.add(frozenset(((y, v), (y2, v2))))
        return found
    P1 = Phi[(0, 0)] == (0, 0) and Phi[(1, 0)] == (1, 2)
    P2 = all(Phi[(k - 1 - y, 8 - v)] == (-omega, (-1 - theta) % 3) for (y, v), (omega, theta) in Phi.items())
    P3 = not collisions("a") and not collisions("delta")
    P4 = collisions("sigma") <= {frozenset(((0, 0), (k - 2, 8))), frozenset(((1, 0), (k - 1, 8)))}
    P5 = not any(y == 2 * omega - 1 + e * k and (v + e - 3 * theta) % 9 == 0
                 for (y, v), (omega, theta) in Phi.items() for e in (0, 1))
    P6 = not any(Phi[(0, v)] == (0, (v + 2) % 3) or Phi[(1, v)] == (1, v % 3) for v in range(7))
    return [P1, P2, P3, P4, P5, P6]


def hypotheses3(Phi, k, q, ell):
    """The hypotheses of Theorem 5.10: k >= 7 odd, q even, 0 <= ell <= y*, (H1'), (H2')."""
    ys = (k - 1) // 2
    return k % 2 == 1 and k >= 7 and q > 0 and q % 2 == 0 and 0 <= ell <= ys and H1(Phi, ys, q, ell, 9) and 2 * ell + 1 >= q + 4


def base_table(name, letter):
    """The rows of Table 2, or of the table of Section 5.3, as printed: list of dicts."""
    rows = []
    for line in open(os.path.join(HERE, name)):
        f = [x.strip().strip("\\").strip() for x in line.split("&")]
        if len(f) != 8 or not re.match(r"^\$\d+\$$", f[0]):
            continue
        num = lambda x: int(x.strip("$"))
        lo, hi = map(int, re.match(r"^\$\[(\d+),(\d+)\]\$$", f[4]).groups())
        res, mod = map(int, re.match(r"^\$" + letter + r"\\equiv (\d+) \\pmod\{(\d+)\}\$$", f[7]).groups())
        rows.append(dict(x0=num(f[0]), n0=num(f[1]), centre=num(f[2]), ell=num(f[3]), lo=lo, hi=hi,
                         width=num(f[5]), need=num(f[6]), res=res, mod=mod))
    return rows


def is_colouring_fast(a):
    """The same test as is_colouring for the square L* of Theorem 3.3, line by line (for large orders)."""
    from array import array
    n = len(a)
    m = n // 3
    rows = [array("i", [(j - a[i]) % n for j in range(n)]) for i in range(n)]
    for j in (m - 1, 2 * m - 1, 3 * m - 1):
        rows[0][j], rows[1][j] = rows[1][j], rows[0][j]
    for j in (0, m, 2 * m):
        rows[n - 2][j], rows[n - 1][j] = rows[n - 1][j], rows[n - 2][j]
    if any(len(set(row)) != n or min(row) < 0 or max(row) >= n for row in rows):
        return False
    if any(len({row[j] for row in rows}) != n for j in range(n)):
        return False
    for d in range(-(n - 1), n):                    # diagonals j - i = d and antidiagonals i + j = n - 1 + d
        lo, hi = max(0, -d), min(n, n - d)
        if len({rows[i][i + d] for i in range(lo, hi)}) != hi - lo:
            return False
        if len({rows[i][n - 1 + d - i] for i in range(max(0, d), min(n, n + d))}) != min(n, n + d) - max(0, d):
            return False
    return True


def section5(done, pump, appendix_a):
    """Checks Appendix D, Table 2, Propositions 5.7 and 5.11, Lemmas 5.4, 5.5 and 5.9 and
    Theorems 5.6 and 5.10.  Appends the colourings to done.  appendix_a is the set of the orders
    of Appendix A."""
    import random
    rnd = random.Random(2026)
    # ---- first part of Appendix D: m coprime to 3
    q = 18
    rows = base_table("gen_basetable.tex", "m")
    bases = items("gen_bases.tex")
    assert len(rows) == len(bases) == 6
    print("Appendix D, first part (Proposition 5.7 and Table 2):")
    data = []
    for row, (label, first) in zip(rows, bases):
        m0 = int(re.match(r"^\$m_0=(\d+)\$$", label).group(1))
        a = full_sequence(first)
        assert len(a) == 3 * m0 and violated(a) is None, (label, violated(a))
        assert is_colouring(colouring_of(a)), label
        done.append((len(a), colouring_of(a)))
        Phi = pattern(a)
        assert Phi is not None and regular_map(Phi, m0) == a, (label, "not regular")
        assert all(lemma54(Phi, m0)), (label, "Lemma 5.4")
        ell = row["ell"]
        zs = (m0 - 3) // 2
        assert (row["x0"], row["n0"], row["centre"]) == (m0, 3 * m0, zs)
        assert (row["lo"], row["hi"], row["width"], row["need"]) == (zs - ell, zs + ell, 2 * ell + 1, q + 12)
        assert (row["res"], row["mod"]) == (m0 % 18, 18)
        assert hypotheses(Phi, m0, q, ell), (label, "(H1)-(H3)")
        assert not (zs - ell - 1 > 3 and H1(Phi, zs, q, ell + 1, 3)), (label, "ell is not the largest possible value")
        data.append((m0, ell, Phi))
        print("  m0 = %d: admissible, regular, (H1)-(H3) hold with q = 18 and ell = %d, M = [%d, %d]"
              % (m0, ell, zs - ell, zs + ell))
    assert sorted(m0 % 18 for m0, ell, Phi in data) == [1, 5, 7, 11, 13, 17]
    for m0, ell, Phi0 in data:                      # Theorem 5.6 (also with the smallest ell allowed by (H2))
        zs = (m0 - 3) // 2
        ellmin = (q + 12) // 2
        assert hypotheses(Phi0, m0, q, ellmin)
        for s in (1, 2, 3):
            Phi, m = insert_periods(Phi0, m0, zs, q, ell, s, 3)
            assert insert_periods(Phi0, m0, zs, q, ellmin, s, 3)[0] == Phi
            a = regular_map(Phi, m)
            assert violated(a) is None and all(lemma54(Phi, m)), (m0, s, violated(a))
            assert is_colouring(colouring_of(a)), (m0, s)
            done.append((len(a), colouring_of(a)))
    print("  Theorem 5.6 checked on the first three sequences obtained from each base sequence")
    tested = admissible = 0
    for m0, ell, Phi0 in data:                      # Lemma 5.4 on modified patterns
        sites = sorted(Phi0)
        for _ in range(40):
            Phi = dict(Phi0)
            st = rnd.choice(sites)
            Phi[st] = (rnd.choice((-1, 0, 1)), rnd.randrange(3))
            if rnd.random() < 0.7:
                Phi[((-3 - st[0]) % m0, (2 - st[1]) % 3)] = (-Phi[st][0], (2 - Phi[st][1]) % 3)
            ok = violated(regular_map(Phi, m0)) is None
            assert all(lemma54(Phi, m0)) == ok, (m0, st)
            tested += 1
            admissible += ok
    print("  Lemma 5.4 agrees with Definition 3.1 on %d modified patterns (%d of them admissible)" % (tested, admissible))
    for m in range(13, 2000, 2):                    # Lemma 5.5
        if m % 3 == 0:
            continue
        for t in range(-9, 10):
            for r in range(3):
                i, i2 = row_of(t % m, r, m), row_of(t % (m + 18), r, m + 18)
                assert i // m == i2 // (m + 18)
                assert (i % m == 0) == (t == 0) == (i2 % (m + 18) == 0) and (i % m == 1) == (t == 3) == (i2 % (m + 18) == 1)
    print("  Lemma 5.5 checked for every m < 2000 coprime to 6 (m and m + 18 compared, |t| <= 9)")
    # ---- second part of Appendix D: m = 3k
    q3 = 4
    rows3 = base_table("gen_ninetable.tex", "k")
    bases3 = items("gen_ninebases.tex")
    assert len(rows3) == len(bases3) == 2
    print("Appendix D, second part (Proposition 5.11 and the table of Section 5.3):")
    data3 = []
    for row, (label, first) in zip(rows3, bases3):
        k0 = int(re.match(r"^\$k_0=(\d+)\$$", label).group(1))
        a = full_sequence(first)
        assert len(a) == 9 * k0 and violated(a) is None, (label, violated(a))
        assert is_colouring(colouring_of(a)), label
        done.append((len(a), colouring_of(a)))
        Phi = pattern3(a)
        assert Phi is not None and regular_map3(Phi, k0) == a, (label, "not regular")
        assert all(lemma59(Phi, k0)), (label, "Lemma 5.9")
        ell = row["ell"]
        ys = (k0 - 1) // 2
        assert (row["x0"], row["n0"], row["centre"]) == (k0, 9 * k0, ys)
        assert (row["lo"], row["hi"], row["width"], row["need"]) == (ys - ell, ys + ell, 2 * ell + 1, q3 + 4)
        assert (row["res"], row["mod"]) == (k0 % 4, 4)
        assert hypotheses3(Phi, k0, q3, ell), (label, "(H1'), (H2')")
        assert not (ys - ell - 1 >= 0 and H1(Phi, ys, q3, ell + 1, 9)), (label, "ell is not the largest possible value")
        data3.append((k0, ell, Phi))
        print("  k0 = %d: admissible, regular, (H1') and (H2') hold with q = 4 and ell = %d, M = [%d, %d]"
              % (k0, ell, ys - ell, ys + ell))
    assert sorted(k0 % 4 for k0, ell, Phi in data3) == [1, 3]
    for k0, ell, Phi0 in data3:                     # Theorem 5.10
        ys = (k0 - 1) // 2
        ellmin = (q3 + 4) // 2
        assert hypotheses3(Phi0, k0, q3, ellmin)
        for s in (1, 2, 3):
            Phi, k = insert_periods(Phi0, k0, ys, q3, ell, s, 9)
            assert insert_periods(Phi0, k0, ys, q3, ellmin, s, 9)[0] == Phi
            a = regular_map3(Phi, k)
            assert violated(a) is None and all(lemma59(Phi, k)), (k0, s, violated(a))
            assert is_colouring(colouring_of(a)), (k0, s)
            done.append((len(a), colouring_of(a)))
    print("  Theorem 5.10 checked on the first three sequences obtained from each base sequence")
    tested = admissible = 0
    for k0, ell, Phi0 in data3:                     # Lemma 5.9 on modified patterns
        sites = sorted(Phi0)
        for _ in range(60):
            Phi = dict(Phi0)
            st = rnd.choice(sites)
            Phi[st] = (rnd.choice((-1, 0, 1)), rnd.randrange(3))
            if rnd.random() < 0.7:
                Phi[(k0 - 1 - st[0], 8 - st[1])] = (-Phi[st][0], (-1 - Phi[st][1]) % 3)
            ok = violated(regular_map3(Phi, k0)) is None
            assert all(lemma59(Phi, k0)) == ok, (k0, st)
            tested += 1
            admissible += ok
    print("  Lemma 5.9 agrees with Definition 3.1 on %d modified patterns (%d of them admissible)" % (tested, admissible))

    # ---- the case analysis in the proofs of Theorem 1.3 and Corollary 1.4
    def source(m):
        """('A', n), ('5.6', m0, s) or ('5.10', k0, s): where the admissible sequence of order 3m comes from."""
        if m % 3:
            reached = [m0 for m0, ell, Phi0 in data if m >= m0 and (m - m0) % 18 == 0]
            if reached:
                assert len(reached) == 1
                return ("5.6", reached[0], (m - reached[0]) // 18)
        else:
            reached = [k0 for k0, ell, Phi0 in data3 if m // 3 >= k0 and (m // 3 - k0) % 4 == 0]
            if reached:
                assert len(reached) == 1
                return ("5.10", reached[0], (m // 3 - reached[0]) // 4)
        assert 3 * m in appendix_a, m
        return ("A", 3 * m)
    used = set()
    for m in range(7, 5000, 2):
        src = source(m)
        if src[0] == "A":
            used.add(src[1])
            assert (m % 3 and m <= 43) or (m % 3 == 0 and m <= 27), m
    assert used == appendix_a and len(used) == 17, sorted(used ^ appendix_a)
    assert macro("SmallMmax") == "43" and macro("BaseMmin") == "47"
    for n in range(5, 20000, 2):
        assert n == 9 or gcd(n, 6) == 1 or n == 15 or (n % 3 == 0 and n // 3 >= 7)
    print("  proofs of Theorem 1.3 and Corollary 1.4: every odd m < 5000 and every odd n < 20000 are covered;")
    print("  the %d sequences of Appendix A are exactly those that these proofs use" % len(used))
    if pump:
        mmax, cmax = pump
        count = ccount = cn = 0
        for m in range(7, mmax + 1, 2):
            src = source(m)
            if src[0] == "A":
                continue
            if src[0] == "5.6":
                m0, ell, Phi0 = next(d for d in data if d[0] == src[1])
                Phi, ms = insert_periods(Phi0, m0, (m0 - 3) // 2, 18, ell, src[2], 3)
                a = regular_map(Phi, ms)
            else:
                k0, ell, Phi0 = next(d for d in data3 if d[0] == src[1])
                Phi, ks = insert_periods(Phi0, k0, (k0 - 1) // 2, 4, ell, src[2], 9)
                a = regular_map3(Phi, ks)
            assert len(a) == 3 * m and violated(a) is None, (m, violated(a))
            count += 1
            if m <= cmax:
                assert is_colouring_fast(a), m
                ccount += 1
                cn = max(cn, 3 * m)
        print("  -pump: %d odd integers m <= %d to which Theorem 5.6 or 5.10 applies, conditions (A1)-(A4) hold for all of them;" % (count, mmax))
        print("         %d colourings with m <= %d (orders up to %d) verified cell by cell" % (ccount, cmax, cn))
        for n in (2187, 6561):
            src = source(n // 3)
            k0, ell, Phi0 = next(d for d in data3 if d[0] == src[1])
            Phi, ks = insert_periods(Phi0, k0, (k0 - 1) // 2, 4, ell, src[2], 9)
            a = regular_map3(Phi, ks)
            assert len(a) == n and violated(a) is None and is_colouring_fast(a), n
            print("         order %d: admissible sequence, colouring verified cell by cell" % n)


# ---------------------------------------------------------------------------
# Section 7 and Appendix E: suitable bands, the two kinds of regular bands, insertion of periods
# ---------------------------------------------------------------------------

def full_band(first):
    """first = b(1), ..., b(n/2-1).  Returns (b, n) with b a dict on the rows 1, ..., n-2 (uses (B1))."""
    n = 2 * (len(first) + 1)
    b = {}
    for i, v in enumerate(first, start=1):
        b[i] = v
        b[n - 1 - i] = (n - 2 - v) % n
    return b, n


def is_band(b, n):
    """Definition 6.1."""
    rows = range(1, n - 1)
    if sorted(b) != list(rows) or any((b[n - 1 - i] - (n - 2 - b[i])) % n for i in rows):
        return False
    return all(len({f(i) for i in rows}) == n - 2
               for f in (lambda i: b[i] % n, lambda i: (b[i] - i) % n, lambda i: (b[i] + i) % n))


def direct_free_classes(b, n):
    """The list, indexed by t in Z_h, of the truth values 'the class t is direct-free' (Section 6.1)."""
    h = n // 2
    rows = [(i, b[i] % n, n - 1 - i) for i in b]

    def direct_free(k):
        top, bottom = (k - 1) % n, (k + h - 1) % n
        for i, v, j in rows:
            p = (v + k) % n
            if abs(p - top) == i or abs(p - bottom) == j:
                return False
        return True
    return [direct_free(t) and direct_free(t + h) for t in range(h)]


def is_suitable(b, n):
    """Hypothesis of Proposition 6.3, on the definition."""
    h = n // 2
    free = direct_free_classes(b, n)
    return all(free[t] or free[(1 - t) % h] for t in range(h))


def lemma71(b, n):
    """The type given by Lemma 7.1: 'I', 'II' or None."""
    h = n // 2
    delta = {(b[i] - i) % n: i for i in b}
    sigma = {(b[i] + i) % n: i for i in b}
    omits = lambda f, values: all(v % n not in f for v in values)
    if omits(delta, (-1, 0)) and omits(sigma, (h - 2, h - 1)):
        iC, iD = sigma[n - 1], delta[h]
        if 2 * iC >= 3 * h and 2 * iD + 2 <= h:
            return "I"
    if omits(delta, (h - 1, h)) and omits(sigma, (-2, -1)):
        iA, iB = delta[n - 1], sigma[(h - 2) % n]
        if 2 * iA >= 3 * h and 2 * iB + 2 <= h:
            return "II"
    return None


def colouring_of_band(b, n):
    """The colouring of Proposition 6.3 (T contains the smaller element of each orbit when possible)."""
    h = n // 2
    free = direct_free_classes(b, n)
    T = set()
    for t in range(h):
        u = (1 - t) % h
        if u < t:
            continue
        if free[t]:
            T.add(t)
        else:
            assert free[u], "hypothesis of Proposition 6.3"
            T.add(u)
    c = [[None] * n for _ in range(n)]
    for i in b:
        for j in range(n):
            c[i][j] = (j - b[i]) % n
    for j in range(n):
        inT = (j + 1) % h in T
        c[0][j] = (j + 1) % n if inT else (j + 1 + h) % n
        c[n - 1][j] = (j + 1 + h) % n if inT else (j + 1) % n
    return c


def all_bands(n):
    """All the bands of order n (Definition 6.1), by backtracking on b(1), ..., b(n/2 - 1)."""
    h = n // 2
    out, b = [], {}
    used = (set(), set(), set())

    def place(i):
        if i == h:
            out.append(dict(b))
            return
        j = n - 1 - i
        for v in range(n):
            w = (n - 2 - v) % n
            new = ((v, w), ((v - i) % n, (w - j) % n), ((v + i) % n, (w + j) % n))
            if any(x == y or x in seen or y in seen for (x, y), seen in zip(new, used)):
                continue
            for (x, y), seen in zip(new, used):
                seen.update((x, y))
            b[i], b[j] = v, w
            place(i + 1)
            for (x, y), seen in zip(new, used):
                seen.difference_update((x, y))
        b.pop(i, None)
        b.pop(j, None)

    place(1)
    return out


def free_bands(n):
    """All the maps b: {1, ..., n-2} -> Z_n such that b, delta_b and sigma_b are injective, with b(1) = 0
    (every such map is a translate of one of these); (B1) is not assumed."""
    out, b = [], {}
    used = (set(), set(), set())

    def place(i):
        if i == n - 1:
            out.append(dict(b))
            return
        for v in (range(n) if i > 1 else [0]):
            t = (v, (v - i) % n, (v + i) % n)
            if any(x in seen for x, seen in zip(t, used)):
                continue
            for x, seen in zip(t, used):
                seen.add(x)
            b[i] = v
            place(i + 1)
            for x, seen in zip(t, used):
                seen.discard(x)
        b.pop(i, None)

    place(1)
    return out


def border_rows(b, n):
    """A colouring of Q_n whose rows 1, ..., n-2 are those of L_b, found by a direct search of the rows 0 and n-1
    (None if there is none).  Written from the definition: no symmetry, no use of Section 7."""
    omitted = sorted(set(range(n)) - {v % n for v in b.values()})
    if len(omitted) != 2:
        return None
    free = lambda k, r, x: all(abs((b[i] + k) % n - x) != abs(i - r) for i in b)
    options = []
    for k in range(n):
        ok = []
        for o, o2 in ((omitted[0], omitted[1]), (omitted[1], omitted[0])):
            x, y = (k + o) % n, (k + o2) % n                    # columns in row 0 and in row n-1
            if free(k, 0, x) and free(k, n - 1, y) and abs(x - y) != n - 1:
                ok.append((x, y))
        if not ok:
            return None
        options.append(ok)
    top, bottom = {}, {}

    def rec(k):
        if k == n:
            return True
        for x, y in options[k]:
            if x not in top and y not in bottom:
                top[x], bottom[y] = k, k
                if rec(k + 1):
                    return True
                del top[x], bottom[y]
        return False

    if not rec(0):
        return None
    c = [[None] * n for _ in range(n)]
    for i in b:
        for j in range(n):
            c[i][j] = (j - b[i]) % n
    for x in range(n):
        c[0][x], c[n - 1][x] = top[x], bottom[x]
    return c


def proposition72(orders):
    """Proposition 7.2 without (B1), by enumeration: for each n, the number of maps b with b(1) = 0 and b, delta_b,
    sigma_b injective, and the number of those for which rows 0 and n-1 can be completed.  For the latter the
    conclusion of Step 4 of the proof is checked: a translate of b omits -1 and h-1, with delta omitting -1, 0 and
    sigma omitting h-2, h-1."""
    out = []
    for n in orders:
        h = n // 2
        found = free_bands(n)
        good = 0
        for b in found:
            c = border_rows(b, n)
            if c is None:
                continue
            assert is_colouring(c), n
            good += 1
            ok = False
            for t in range(n):
                bt = {i: (v + t) % n for i, v in b.items()}
                O = set(range(n)) - set(bt.values())
                D = set(range(n)) - {(bt[i] - i) % n for i in bt}
                S = set(range(n)) - {(bt[i] + i) % n for i in bt}
                ok = ok or (O == {n - 1, h - 1} and D == {n - 1, 0} and S == {h - 2, h - 1})
            assert ok, ("Step 4 of the proof of Proposition 7.2", n)
        out.append((n, len(found), good))
    return out


# ---- Sections 7.2 and 7.3: the two kinds of regular maps ----
# THIRD: orders n = 4m, maps that are regular of slope 1/3 (Definition 7.3), sites 2i = z + m u.
# SIX:   orders n = 2m with m odd, maps that are regular with six offsets (Definition 7.7), sites 3i = z + m u.
# A pattern is a dict site -> (omega, theta), a site being a pair (z, u).  I = [a, m - end - a].

THIRD = dict(label="slope 1/3", macro="\\BandTableThird", side=4, mult=2, nrows=8, offsets=(-2, -1, 0, 1),
             R=6, amin=3, end=2, q=6, mmin=7)
SIX = dict(label="six offsets", macro="\\BandTableSix", side=2, mult=3, nrows=6, offsets=(-3, -2, -1, 0, 1, 2),
           R=30, amin=16, end=3, q=12, mmin=37)


def admissible_order(K, m):
    """The values of m allowed in Section 7.2, respectively 7.3."""
    return m >= K["mmin"] and m % 3 != 0 and (K is THIRD or m % 2 == 1)


def regular_value(K, m, i, omega, theta):
    """The value b(i) given by (12) for the slope 1/3 and by (19) for six offsets."""
    if K is THIRD:
        n = 4 * m
        v = ((i - omega + 2 * m * theta) * pow(3, -1, n) - 1) % n
        assert (3 * (v + 1) - (i - omega + 2 * m * theta)) % n == 0
        return v
    return (2 * (i - omega) - 1 + m * theta) % (2 * m)


def site_of(K, m, i):
    return ((K["mult"] * i) % m, (K["mult"] * i) // m)


def sites(K, m):
    """dict site -> row, for the rows 0, ..., n-1."""
    return {site_of(K, m, i): i for i in range(K["side"] * m)}


def empty_sites(K, m):
    return ((0, 0), (m - K["end"], K["nrows"] - 1))


def pattern_of(K, m, b):
    """The pattern of the map b, or None if b is not regular of the kind K."""
    Phi = {}
    for i in b:
        found = [(omega, theta) for omega in K["offsets"] for theta in (0, 1)
                 if regular_value(K, m, i, omega, theta) == b[i] % (K["side"] * m)]
        if len(found) != 1:
            assert not found, "the pair (omega, theta) is unique"
            return None
        Phi[site_of(K, m, i)] = found[0]
    return Phi


def map_of(K, m, Phi):
    """The regular map with pattern Phi; Phi must be defined exactly on the non-empty sites."""
    rows = sites(K, m)
    assert set(Phi) == set(rows) - set(empty_sites(K, m)), "a pattern is defined on the non-empty sites"
    return {rows[st]: regular_value(K, m, rows[st], omega, theta) for st, (omega, theta) in Phi.items()}


def mirror(K, m, st):
    z, u = st
    if K is THIRD:
        return (m - 2 - z, 7 - u) if z <= m - 2 else (m - 1, 6 - u)
    return (m - 3 - z, 5 - u) if z <= m - 3 else (2 * m - 3 - z, 4 - u)


def collisions(K, m, Phi):
    """The pairs of sites in b-, delta- and sigma-collision according to Lemma 7.4 (THIRD) or 7.8 (SIX):
    three sets of unordered pairs."""
    out = (set(), set(), set())
    by_column = {}
    for (z, u), value in Phi.items():
        by_column.setdefault(z, []).append((u, value))
    for (z, u), (omega, theta) in Phi.items():
        for omega2 in K["offsets"]:
            d = omega - omega2
            if K is THIRD:
                # (kind, z - z' + cm, modulus, residue of u - u' - c as a function of theta, theta')
                rules = [(0, 2 * d, 8, lambda t2: 4 * (t2 - theta)), (1, -d, 4, lambda t2: 2 * (theta - t2))]
                if d % 2 == 0:
                    rules.append((2, d // 2, 2, lambda t2: t2 - theta))
            else:
                rules = [(0, 3 * d, 3, lambda t2: 0 if t2 == theta else None), (1, 6 * d, 6, lambda t2: 3 * (t2 - theta)),
                         (2, 2 * d, 2, lambda t2: t2 - theta)]
            for kind, shift, modulus, residue in rules:
                for c in (-1, 0, 1):
                    z2 = z - shift + c * m                       # z - z2 = shift - c m
                    for u2, (om, theta2) in by_column.get(z2, ()):
                        r = residue(theta2)
                        if om == omega2 and (z2, u2) != (z, u) and r is not None and (u - u2 - r - c) % modulus == 0:
                            out[kind].add(frozenset(((z, u), (z2, u2))))
    return out


def special_sites(K, m, Phi):
    """The A-, B-, C- and D-sites of a pattern (Sections 7.2 and 7.3)."""
    A, B, C, D = [], [], [], []
    for (z, u), (omega, theta) in Phi.items():
        if K is THIRD:
            if (z, omega) in ((0, 0), (2, -2)) and (u - 2 * theta) % 4 == 0:
                A.append((z, u))
            if (z, omega) in ((m - 1, 1), (m - 2, -1)) and (u - theta) % 2 == 0:
                B.append((z, u))
            if ((z, omega) == (0, 0) and (u - theta) % 2 == 0) or ((z, omega) == (m - 1, -2) and (u - theta - 1) % 2 == 0):
                C.append((z, u))
            if (z, omega) in ((m - 2, -1), (m - 4, 1)) and (u - 2 * theta - 1) % 4 == 0:
                D.append((z, u))
        else:
            if (z == 6 * omega and (u - 3 * theta) % 6 == 0) or (z == m + 6 * omega and (u - 3 * theta - 5) % 6 == 0):
                A.append((z, u))
            if (z == 2 * omega - 1 and (u + theta) % 2 == 1) or (z == m + 2 * omega - 1 and (u + theta) % 2 == 0):
                B.append((z, u))
            if (z == 2 * omega and (u + theta) % 2 == 0) or (z == m + 2 * omega and (u + theta) % 2 == 1):
                C.append((z, u))
            if (z == 6 * omega + 3 and (u - 3 * theta - 3) % 6 == 0) or (z == m + 6 * omega + 3 and (u - 3 * theta - 2) % 6 == 0):
                D.append((z, u))
    return A, B, C, D


def high_low(K, m, st):
    """(is high, is low) for a site; for six offsets these words are defined in the columns 0, ..., 15 and
    m - 18, ..., m - 1 only, and None is returned elsewhere."""
    z, u = st
    if K is THIRD:
        return u >= 6, u == 0 or (u == 1 and z <= m - 2)
    if z <= 15:
        return u == 5, u <= 1
    if z >= m - 18:
        return u >= 4, u == 0
    return None


def lemma75(K, m, Phi):
    """(is a band, type) according to Lemma 7.5 (THIRD) or Lemma 7.9 (SIX), computed on the pattern only:
    the first value says whether (Q1) and (Q2) hold, the second one is 'I', 'II' or None."""
    for st, (omega, theta) in Phi.items():                                       # (Q1)
        if Phi.get(mirror(K, m, st)) != (-1 - omega, theta):
            return False, None
    if any(collisions(K, m, Phi)):                                               # (Q2)
        return False, None
    A, B, C, D = special_sites(K, m, Phi)
    high = lambda st: high_low(K, m, st)[0]
    low = lambda st: high_low(K, m, st)[1]
    if not A and not B and all(high(st) for st in C) and all(low(st) for st in D):
        return True, "I"
    if not C and not D and all(high(st) for st in A) and all(low(st) for st in B):
        return True, "II"
    return True, None


def J1(K, m0, Phi, q, a):
    return all(Phi.get((z, u)) == Phi.get((z + q, u))
               for z in range(a, m0 - K["end"] - a - q + 1) for u in range(K["nrows"]))


def hypotheses_band(K, m0, Phi, q, a):
    """The hypotheses of Theorem 7.6 (THIRD) or 7.10 (SIX) on q, a and I = [a, m0 - end - a]."""
    size = m0 - K["end"] - 2 * a + 1
    return q > 0 and q % (2 if K is THIRD else 6) == 0 and a >= K["amin"] and size >= q + K["R"] and J1(K, m0, Phi, q, a)


def insert_periods_band(K, m0, Phi0, q, a, s):
    """The pattern Phi_s defined by (14).  Returns (Phi_s, m_s)."""
    ms = m0 + s * q
    last = ms - K["end"] - a                                    # I_s = [a, last]
    Phi = {}
    for z in range(ms):
        source = z if z < a else z - s * q if z > last else a + (z - a) % q
        for u in range(K["nrows"]):
            if (source, u) in Phi0:                             # undefined when the right-hand side is
                Phi[(z, u)] = Phi0[(source, u)]
    return Phi, ms


def regular_bands(K, m, fixed, limit, rnd=None, max_nodes=10 ** 6):
    """Maps that are regular of the kind K, are bands (Definition 6.1) and extend the partial map `fixed`
    (a dict on a set of rows that is stable under i -> n-1-i).  Backtracking on the remaining rows, in the
    order of the columns of their sites; at most `limit` results (all of them if the search ends before)."""
    n = K["side"] * m
    column = lambda i: min(site_of(K, m, i)[0], site_of(K, m, n - 1 - i)[0])
    todo = sorted({min(i, n - 1 - i) for i in range(1, n - 1) if i not in fixed}, key=lambda i: (column(i), i))
    b = dict(fixed)
    used = ({v % n for v in b.values()}, {(b[i] - i) % n for i in b}, {(b[i] + i) % n for i in b})
    options = [(omega, theta) for omega in K["offsets"] for theta in (0, 1)]
    out, nodes = [], [0]

    def place(k):
        if len(out) >= limit or nodes[0] > max_nodes:
            return
        if k == len(todo):
            out.append(dict(b))
            return
        i = todo[k]
        j = n - 1 - i
        choice = list(options)
        if rnd:
            rnd.shuffle(choice)
        for omega, theta in choice:
            nodes[0] += 1
            v = regular_value(K, m, i, omega, theta)
            w = (n - 2 - v) % n                                 # (B1)
            new = ((v, w), ((v - i) % n, (w - j) % n), ((v + i) % n, (w + j) % n))
            if any(x == y or x in seen or y in seen for (x, y), seen in zip(new, used)):
                continue
            for pair, seen in zip(new, used):
                seen.update(pair)
            b[i], b[j] = v, w
            place(k + 1)
            for pair, seen in zip(new, used):
                seen.difference_update(pair)
            del b[i], b[j]

    place(0)
    return out


def table5():
    """The rows of Table 5 as printed: list of dicts."""
    rows = []
    for line in open(os.path.join(HERE, "gen_evenbasetable.tex")):
        f = [x.strip() for x in line.rstrip().rstrip("\\").split("&")]
        if len(f) != 9 or not re.match(r"^\$\d+=\d\\cdot \d+\$$", f[0]):
            continue
        num = lambda x: int(x.strip("$"))
        n0, side, m0 = map(int, re.match(r"^\$(\d+)=(\d)\\cdot (\d+)\$$", f[0]).groups())
        lo, hi = map(int, re.match(r"^\$\[(\d+),(\d+)\]\$$", f[5]).groups())
        side2, res, mod = map(int, re.match(r"^\$(\d)m\$, \$m\\equiv (\d+) \\pmod\{(\d+)\}\$$", f[8]).groups())
        rows.append(dict(n0=n0, side=side, m0=m0, kind=f[1], type=f[2], q=num(f[3]), a=num(f[4]), lo=lo, hi=hi,
                         size=num(f[6]), need=num(f[7]), side2=side2, res=res, mod=mod))
    return rows


def macro(name):
    """The value of a macro of gen_status.tex."""
    for line in open(os.path.join(HERE, "gen_status.tex")):
        m = re.match(r"\\newcommand\{\\%s\}\{(.*)\}\s*$" % name, line)
        if m:
            return m.group(1)
    raise KeyError(name)


TABLE4 = {8: (4, 0), 10: (8, 0), 12: (8, 0), 14: (64, 0), 16: (144, 0), 18: (608, 0), 20: (1408, 16)}   # as printed


def section7(done, bands, appendix_b):
    """Checks Appendix E, Table 5, Propositions 6.4, 7.2 and 7.11, Lemmas 7.1, 7.4, 7.5, 7.8, 7.9 and
    Theorems 7.6 and 7.10.  appendix_b: dict n -> band of Appendix B.  Appends the colourings to done."""
    import random
    rnd = random.Random(2026)
    agree = [0, 0]                               # Lemma 7.1 against the definition: [suitable, not suitable]

    def typed(b, n):
        """Checks Lemma 7.1 on the band b and returns its type (None if b is not suitable)."""
        t = lemma71(b, n)
        assert (t is not None) == is_suitable(b, n), ("Lemma 7.1", n)
        agree[t is None] += 1
        assert sorted(set(range(n)) - {b[i] % n for i in b}) == sorted((n // 2 - 1, n - 1)), ("Lemma 6.2", n)
        return t

    # ---- Appendix B (Proposition 6.4)
    for n, b in sorted(appendix_b.items()):
        assert is_band(b, n) and typed(b, n) is not None, n

    # ---- Table 4 for n <= 20, and Proposition 7.2
    for n, (number, suitable) in sorted(TABLE4.items()):
        found = all_bands(n)
        assert all(is_band(b, n) for b in found) and len({tuple(sorted(b.items())) for b in found}) == len(found)
        assert (len(found), sum(typed(b, n) is not None for b in found)) == (number, suitable), ("Table 4", n)
    print("Section 7.1: the bands of order n <= 20 were enumerated (%s); the numbers of bands and of"
          % ", ".join("%d" % TABLE4[n][0] for n in sorted(TABLE4)))
    print("  suitable bands are those of Table 4; in particular there is no suitable band of order 12 or 18")
    counts = proposition72((6, 8, 10, 12, 14) + ((16,) if bands else ()))
    assert [x[1:] for x in counts[:5]] == [(4, 0), (16, 0), (68, 0), (192, 0), (1272, 0)], counts
    assert not bands or counts[5][1:] == (11344, 8), counts
    print("  Proposition 7.2 without (B1): maps b with b(1) = 0 and b, delta, sigma injective, and those that can be completed:")
    print("    " + ", ".join("n = %d: %d, %d" % x for x in counts) + ("" if bands else "   (n = 16 with -bands)"))
    for n in range(2, 20000, 2):
        h = n // 2
        Q = (n - 1) * n * (2 * n - 1) // 6
        assert Q == sum(x * x for x in range(n)) if n <= 200 else True
        assert ((Q - h) % n == 0) == (n % 3 != 0), ("Proposition 7.2", n)
    print("  Proposition 7.2: Q = h (mod n) holds if and only if 3 does not divide n, for every even n < 20000")

    # ---- Proposition 7.11 and Table 5
    rows = table5()
    first_part, second_part = items("gen_evenbases.tex"), items("gen_evenbases2.tex")
    assert len(rows) == 8 and len(first_part) == len(second_part) == 4
    print("Appendix E (Proposition 7.11 and Table 5):")
    data = []
    for row, (label, first), K in zip(rows, first_part + second_part, [THIRD] * 4 + [SIX] * 4):
        n0, side, m0 = map(int, re.match(r"^\$(\d+)=(\d)\\cdot (\d+)\$$", label).groups())
        b, n = full_band(first)
        assert n == n0 == side * m0 and side == K["side"] and admissible_order(K, m0), label
        assert is_band(b, n), label
        typ = typed(b, n)
        assert typ is not None, (label, "not suitable")
        c = colouring_of_band(b, n)
        assert is_colouring(c), label
        done.append((n, c))
        Phi = pattern_of(K, m0, b)
        assert Phi is not None, (label, "not regular")
        assert map_of(K, m0, Phi) == b and lemma75(K, m0, Phi) == (True, typ), (label, "Lemma 7.5 or 7.9")
        # Table 5
        q, a = row["q"], row["a"]
        last = m0 - K["end"] - a
        assert (row["n0"], row["side"], row["m0"], row["kind"], row["type"], q) == (n, side, m0, K["macro"], typ, K["q"]), label
        assert (row["lo"], row["hi"], row["size"], row["need"]) == (a, last, last - a + 1, q + K["R"]), label
        assert (row["side2"], row["res"], row["mod"]) == (side, m0 % q, q), label
        # Proposition 7.11
        assert hypotheses_band(K, m0, Phi, q, a), (label, "hypotheses of Theorem 7.6 or 7.10")
        assert a == K["amin"] or not J1(K, m0, Phi, q, a - 1), (label, "a is not the smallest admissible value")
        data.append((K, m0, q, a, Phi, typ))
        print("  n = %d x %2d = %3d: suitable band of type %-2s, regular (%s), period %d on I = [%d, %d] (%d >= %d columns)"
              % (side, m0, n, typ, K["label"], q, a, last, last - a + 1, q + K["R"]))
    assert sorted(m0 % 6 for K, m0, q, a, Phi, typ in data if K is THIRD) == [1, 2, 4, 5]
    assert sorted(m0 % 12 for K, m0, q, a, Phi, typ in data if K is SIX) == [1, 5, 7, 11]
    assert (int(macro("FigBandMzero")), int(macro("FigBandLo")), int(macro("FigBandHi"))) == (data[0][1], data[0][3], data[0][1] - 2 - data[0][3])
    assert (int(macro("FigBandMs")), int(macro("FigBandHiS"))) == (data[0][1] + 6, data[0][1] + 6 - 2 - data[0][3])
    assert (int(macro("FigBandNzero")), int(macro("FigBandNs"))) == (4 * data[0][1], 4 * data[0][1] + 24)

    # ---- Theorems 7.6 and 7.10 on the first values of s (and with the largest a allowed by the hypotheses)
    for K, m0, q, a, Phi0, typ in data:
        amax = (m0 - K["end"] + 1 - q - K["R"]) // 2
        assert amax >= a and hypotheses_band(K, m0, Phi0, q, amax) and not hypotheses_band(K, m0, Phi0, q, amax + 1)
        for s in (1, 2, 3):
            Phi, m = insert_periods_band(K, m0, Phi0, q, a, s)
            assert insert_periods_band(K, m0, Phi0, q, amax, s)[0] == Phi
            b = map_of(K, m, Phi)
            n = K["side"] * m
            assert is_band(b, n) and typed(b, n) == typ and lemma75(K, m, Phi) == (True, typ), (K["label"], m0, s)
            if n <= 500:
                c = colouring_of_band(b, n)
                assert is_colouring(c), (K["label"], m0, s)
                done.append((n, c))
    print("  Theorems 7.6 and 7.10 checked on the first three bands obtained from each base band")

    # ---- Lemmas 7.4 and 7.8, and the A-, B-, C- and D-sites, on patterns chosen at random
    for K, ms, lemma in ((THIRD, (7, 8, 10, 11, 13, 14), "7.4"), (SIX, (37, 41, 43, 47), "7.8")):
        tested = special = 0
        for m in ms:
            assert admissible_order(K, m)
            n, h = K["side"] * m, K["side"] * m // 2
            rows_of = sites(K, m)
            free = sorted(set(rows_of) - set(empty_sites(K, m)))
            for _ in range(20 if K is THIRD else 8):
                Phi = {st: (rnd.choice(K["offsets"]), rnd.randrange(2)) for st in free}
                b = map_of(K, m, Phi)
                assert pattern_of(K, m, b) == Phi
                for kind, f in enumerate((lambda i: b[i], lambda i: b[i] - i, lambda i: b[i] + i)):
                    real = {frozenset((site_of(K, m, i), site_of(K, m, j))) for i in b for j in b if i < j and (f(i) - f(j)) % n == 0}
                    assert collisions(K, m, Phi)[kind] == real, ("Lemma " + lemma, m, kind)
                # proofs of Lemmas 7.5 and 7.9: delta(i) = -1, sigma(i) = h - 2, sigma(i) = -1 and delta(i) = h hold
                # exactly at the A-, B-, C- and D-sites; these sites are high (low) exactly when 2i >= 3h (2i + 2 <= h)
                rows_with = lambda sign, v: sorted(site_of(K, m, i) for i in b if (b[i] + sign * i - v) % n == 0)
                A, B, C, D = map(sorted, special_sites(K, m, Phi))
                assert (A, B, C, D) == (rows_with(-1, -1), rows_with(1, h - 2), rows_with(1, -1), rows_with(-1, h)), m
                for st in A + B + C + D:
                    i = rows_of[st]
                    assert high_low(K, m, st) == (2 * i >= 3 * h, 2 * i + 2 <= h), (m, st)
                    special += 1
                tested += 1
        print("  Lemma %s agrees with the definition on %d random patterns (%s); their %d A-, B-, C- and D-sites"
              % (lemma, tested, K["label"], special))
        print("    are the sites of the rows i_A, i_B, i_C, i_D, and they are high or low as stated")

    # ---- the mirror of a site, and the high and the low sites, for every m < 1500
    for K in (THIRD, SIX):
        for m in range(K["mmin"], 1500):
            if not admissible_order(K, m):
                continue
            n, h = K["side"] * m, K["side"] * m // 2
            rows_of = sites(K, m)
            assert len(rows_of) == n and all(0 <= z < m and 0 <= u < K["nrows"] and (z + m * u) % K["mult"] == 0 for z, u in rows_of)
            assert (rows_of[empty_sites(K, m)[0]], rows_of[empty_sites(K, m)[1]]) == (0, n - 1)
            for st, i in rows_of.items():
                hl = high_low(K, m, st)
                assert hl is None or hl == (2 * i >= 3 * h, 2 * i + 2 <= h), (K["label"], m, st)
                if m < 300 or st[0] < 20 or st[0] >= m - 20:
                    assert rows_of[mirror(K, m, st)] == n - 1 - i, (K["label"], m, st)
    print("  mirror, high and low sites checked for every admissible m < 1500 (both kinds)")

    # ---- Lemmas 7.5 and 7.9 on modified patterns
    for K, lemma in ((THIRD, "7.5"), (SIX, "7.9")):
        tested = nbands = nsuitable = 0
        for K0, m0, q, a, Phi0, typ in data:
            if K0 is not K:
                continue
            where = sorted(Phi0)
            for _ in range(60):
                Phi = dict(Phi0)
                st = rnd.choice(where)
                Phi[st] = (rnd.choice(K["offsets"]), rnd.randrange(2))
                if rnd.random() < 0.7:
                    Phi[mirror(K, m0, st)] = (-1 - Phi[st][0], Phi[st][1])
                b = map_of(K, m0, Phi)
                band = is_band(b, K["side"] * m0)
                assert lemma75(K, m0, Phi) == (band, typed(b, K["side"] * m0) if band else None), ("Lemma " + lemma, m0, st)
                tested += 1
                nbands += band
                nsuitable += band and lemma71(b, K["side"] * m0) is not None
        print("  Lemma %s agrees with the definition on %d modified patterns (%d bands, %d of them suitable)"
              % (lemma, tested, nbands, nsuitable))

    # ---- Lemmas 7.5 and 7.9 on regular bands, most of which are not suitable.  They are obtained without the solver:
    # for the slope 1/3 and small m, by backtracking; for both kinds, by filling in another way the columns
    # x, ..., x + width - 1 (and their mirrors) of a base band; then by insertion of periods and by b -> b + h.
    found = []
    for m in (7, 8, 10):
        for _ in range(5):
            found += [(THIRD, m, b) for b in regular_bands(THIRD, m, {}, 10, rnd, 150000)]
    windows = {88: (2, 5), 104: (0, 3), 166: (0, 12), 178: (0, 9)}
    for K, m0, q, a, Phi0, typ in data:
        n = K["side"] * m0
        if n not in windows:
            continue
        x, width = windows[n]
        b0 = map_of(K, m0, Phi0)
        column = lambda i: min(site_of(K, m0, i)[0], site_of(K, m0, n - 1 - i)[0])
        others = regular_bands(K, m0, {i: v for i, v in b0.items() if not x <= column(i) < x + width}, 60)
        assert b0 in others
        for b in others:
            found.append((K, m0, b))
            Phi = pattern_of(K, m0, b)
            if b != b0 and hypotheses_band(K, m0, Phi, q, a):
                for s in (1, 2):
                    Phis, ms = insert_periods_band(K, m0, Phi, q, a, s)
                    found.append((K, ms, map_of(K, ms, Phis)))
    found += [(K, m, {i: (v + K["side"] * m // 2) % (K["side"] * m) for i, v in b.items()}) for K, m, b in found]
    for K, lemma in ((THIRD, "7.5"), (SIX, "7.9")):
        count = [0, 0]
        for K0, m, b in found:
            if K0 is K:
                n = K["side"] * m
                Phi = pattern_of(K, m, b)
                assert Phi is not None and is_band(b, n), (K["label"], m)
                typ = typed(b, n)
                assert lemma75(K, m, Phi) == (True, typ), ("Lemma " + lemma, m)
                count[typ is None] += 1
        print("  Lemma %s agrees with the definition on %d regular bands (%d suitable, %d not suitable)"
              % (lemma, sum(count), count[0], count[1]))
        assert count[1] >= 8

    # ---- Section 7.5: the remarks that do not rest on the solver
    K, m0, q, a, Phi0, typ = next(x for x in data if x[0] is SIX and x[1] == 85)
    assert {omega for omega, theta in Phi0.values()} == {-1, 0}
    print("  Section 7.5: the band of order 170 only uses the offsets -1 and 0")
    slopes = {int(n): int(l) for n, l in re.findall(r"\$(\d+)\$ \(\$\\lambda=(\d+)\$\)", macro("EvenSolverSlopes"))}
    assert sorted(slopes) == [int(n) for n in re.findall(r"\$(\d+)\$", macro("EvenSolverOrders"))]
    for n, slope in sorted(slopes.items()):
        b, m = appendix_b[n], n // 2
        assert m % 2 == 1 and all(any((slope * (i - w) - 1 - b[i]) % m == 0 for w in (-1, 0)) for i in b), (n, slope)
    print("  Section 7.5: the bands of Appendix B of orders", " ".join("%d" % n for n in sorted(slopes)),
          "have two offsets, with the stated slopes")

    # ---- the case analysis in the proofs of Theorem 1.5 and Corollary 1.6
    small4, small2 = set(), set()
    for n in range(20, 20000, 2):
        if n % 3 == 0:
            continue
        K = THIRD if n % 4 == 0 else SIX
        m = n // K["side"]
        reached = [m0 for K0, m0, q, a, Phi0, typ in data if K0 is K and m >= m0 and (m - m0) % q == 0]
        assert len(reached) == 1 or (not reached and n in appendix_b), n
        if not reached:
            (small4 if K is THIRD else small2).add(m)
        assert len([m0 for K0, m0, q, a, Phi0, typ in data if K0 is K and (m - m0) % q == 0]) == 1
    assert sorted(small4) == [5, 7, 8, 10, 11, 13, 14, 16, 17, 20]
    assert sorted(small2) == [m for m in range(11, 80, 2) if m % 3]
    assert sorted(appendix_b) == sorted([4 * m for m in small4] + [2 * m for m in small2])
    assert (int(macro("NbEvenSmall")), int(macro("EvenSmallMax"))) == (len(appendix_b), max(appendix_b)) == (34, 158)
    local = sorted(set(appendix_b) - set(slopes))
    assert (int(macro("NbEvenSolver")), int(macro("NbEvenLocal")), int(macro("EvenLocalMax"))) == (len(slopes), len(local), max(local))
    for n in range(11, 20000):                   # Corollary 1.6
        if n % 6:
            assert (n % 2 == 1 and n >= 5 and n != 9) or n in (14, 16) or (n % 2 == 0 and n % 3 != 0 and n >= 20), n
    print("  proofs of Theorem 1.5 and Corollary 1.6: every even order 20 <= n < 20000 not divisible by 3 is covered,")
    print("    by Table 5 or by one of the %d orders of Appendix B" % len(appendix_b))

    if bands:
        nmax, cmax = bands
        count = ccount = 0
        for K, m0, q, a, Phi0, typ in data:
            for m in range(m0, nmax // K["side"] + 1, q):
                Phi, ms = insert_periods_band(K, m0, Phi0, q, a, (m - m0) // q)
                b = map_of(K, ms, Phi)
                n = K["side"] * m
                assert ms == m and is_band(b, n) and typed(b, n) == typ, (K["label"], m0, m)
                count += 1
                if n <= cmax:
                    assert is_colouring(colouring_of_band(b, n)), (K["label"], m0, m)
                    ccount += 1
        print("  -bands: %d orders n <= %d, each b_s is a band and is suitable (tested on the definition);" % (count, nmax))
        print("          %d colourings with n <= %d verified cell by cell" % (ccount, cmax))
    print("  Lemma 7.1 agrees with the definition on %d bands (%d suitable, %d not suitable)" % (sum(agree), agree[0], agree[1]))


def gcd(x, y):
    while y:
        x, y = y, x % y
    return x


# ---------------------------------------------------------------------------
# Section 8 and Appendix F: multiples of 6, insertion of periods
# ---------------------------------------------------------------------------

class Frame8:
    """n = 6t.  t' = t (t odd) or t/2 (t even), M = 18t/t'.  Row i <-> (z, lam) with 3i = z + t'*lam,
    0 <= z < t'.  a(i) = -2i + c + t*J with the offset c in C and the level J in Z_6."""
    def __init__(self, t):
        self.t, self.n = t, 6 * t
        self.odd = t % 2 == 1
        self.tp = t if self.odd else t // 2
        self.M = 18 if self.odd else 36
        self.w = 1 if self.odd else 2
        self.C = (-5, -3, -1, 1) if self.odd else (-5, -4, -3, -2, -1, 0, 1)

    def site(self, i):
        z = (3 * i) % self.tp
        return z, (3 * i - z) // self.tp

    def offset_level(self, i, v):
        th = (v + 2 * i) % self.n
        for c in self.C:
            if (th - c) % self.t == 0:
                return c, ((th - c) // self.t) % 6
        return None

    def value(self, i, c, J):
        return (-2 * i + c + self.t * J) % self.n


def charts8(F, a, A):
    """The seam and the motif of a map: left chart (-(A+2) <= z <= t'-3-A), split into the sites with z >= 0
    and those with z < 0."""
    B = F.tp - 3 - A
    left, right = {}, {}
    for i, v in a.items():
        z, lam = F.site(i)
        cJ = F.offset_level(i, v)
        if cJ is None:
            return None, None
        if z <= B:
            left[(z, lam)] = cJ
        else:
            right[(z - F.tp, (lam + 1) % F.M)] = cJ
    return left, right


def invariant8(F, left, A, Z0, L0, J0):
    B = F.tp - 3 - A
    return all(left.get((z + Z0, (lam + L0) % F.M)) == (c, (J + J0) % 6)
               for (z, lam), (c, J) in left.items() if A <= z and z + Z0 <= B)


def prolong8(F, left, right, A, Z0, L0, J0, T):
    """The map a[Sigma, Phi; t] of Section 8.2 for t' + T."""
    F2 = Frame8(F.t + (T if F.odd else 2 * T))
    B2 = F2.tp - 3 - A
    a2 = {}
    for i in range(2, F2.n - 2):
        z, lam = F2.site(i)
        if z < A:
            src = left.get((z, lam))
        elif z > B2:
            src = right.get((z - F2.tp, (lam + 1) % F2.M))
        else:
            m = (z - A) // Z0
            src = left.get((z - m * Z0, (lam - m * L0) % F2.M))
            src = (src[0], (src[1] + m * J0) % 6) if src else None
        if src is None:
            return F2, None
        a2[i] = F2.value(i, src[0], src[1])
    return F2, a2


def lemma82(t, samples, rng):
    """Lemmas 8.1 and 8.2 against the definition: for random pairs of rows whose sites are at distance at most 20,
    with random offsets and levels, a = a', delta = delta', sigma = sigma' hold exactly under the conditions of
    Lemma 8.2.  Returns the numbers of collisions met."""
    F = Frame8(t)
    n = F.n
    rows = [i for i in range(n) if 10 <= F.site(i)[0] <= F.tp - 10]
    met = [0, 0, 0]
    for _ in range(samples):
        i, i2 = rng.choice(rows), rng.choice(rows)
        (z, lam), (z2, lam2) = F.site(i), F.site(i2)
        if i == i2 or abs(z - z2) > 20:
            continue
        c, c2, J, J2 = rng.choice(F.C), rng.choice(F.C), rng.randrange(6), rng.randrange(6)
        v, v2 = F.value(i, c, J), F.value(i2, c2, J2)
        real = (v == v2, (v - i) % n == (v2 - i2) % n, (v + i) % n == (v2 + i2) % n)
        dz, dc, dl, dJ = z2 - z, c2 - c, lam2 - lam, J2 - J
        rule = tuple(mu * dz == 3 * dc and (mu * dl - 3 * F.w * dJ) % F.M == 0 for mu in (2, 3, 1))
        assert real == rule, (t, i, i2, c, c2, J, J2)
        for k in range(3):
            met[k] += real[k]
    return met


def section8(done):
    import random
    table = []
    for line in open(os.path.join(HERE, "gen_sixbasetable.tex")):
        m = re.match(r"(\d+) & (\d+) & \$\((\d+),(\d+),(\d+)\)\$ & (\d+) & (\d+) ", line)
        if m:
            t0, n0, Z0, L0, J0, T, res = (int(x) for x in m.groups())
            assert res == t0 % T
            table.append((t0, n0, 16, Z0, L0, J0, T, None, None))
    bases = {int(label): values for label, values in items("gen_sixbases.tex")}
    assert len(table) == len(bases) and sorted(bases) == sorted(row[1] for row in table)
    # the base maps for t even (Table 7, second part of Appendix F): t0, n0, t0', A, translation, T, t0' mod T, t1, middle of a_1
    even_table = []
    for line in open(os.path.join(HERE, "gen_sixevenbasetable.tex")):
        m = re.match(r"(\d+) & (\d+) & (\d+) & (\d+) & \$\((\d+),(\d+),(\d+)\)\$ & (\d+) & (\d+) & (\d+) & (\d+) ", line)
        if m:
            t0, n0, tp0, A, Z0, L0, J0, T, res, t1, mid = (int(x) for x in m.groups())
            assert t0 == 2 * tp0 and res == tp0 % T and t1 % 2 == 0
            even_table.append((t0, n0, A, Z0, L0, J0, T, t1, mid))
    even_bases = {int(label): values for label, values in items("gen_sixevenbases.tex")}
    assert len(even_table) == len(even_bases) and sorted(even_bases) == sorted(row[1] for row in even_table)
    bases.update(even_bases)
    families, checked, verified = [], [], []
    for (t0, n0, A, Z0, L0, J0, T, t1, mid) in table + even_table:
        assert n0 == 6 * t0
        F = Frame8(t0)
        a = six_map(n0, bases[n0])
        assert hypotheses65(a, n0), n0                               # Propositions 8.7 and 8.8
        c = six_colouring(a, n0)
        assert is_colouring(c), n0
        done.append((n0, c))
        left, right = charts8(F, a, A)
        assert left is not None, n0                                  # linear modulo t
        assert invariant8(F, left, A, Z0, L0, J0), n0                # the middle is invariant under (Z0, L0, J0)
        k = T // Z0                                                  # hypotheses of Theorem 8.6
        assert T % Z0 == 0 and T % 3 == 0 and (k * L0) % F.M == 0 and (k * J0) % 6 == 0
        assert (Z0 + F.tp * L0) % 3 == 0 and A >= 13 and F.tp >= 2 * A + 3
        assert F.tp - 3 - A >= A + Z0 - 1                            # the middle of the base contains a period
        s1 = 1                                                       # a_1 is the s1-th prolongation
        while (F.tp + s1 * T) - 2 - 2 * A < 18 + Z0:                 # length of the middle of a_1
            s1 += 1
        if F.odd:
            assert s1 == 1                                           # a_1 = a[Sigma, Phi; t0 + T] (Proposition 8.7)
        else:
            assert F.tp - 2 - 2 * A < 18 + Z0                        # the middle of a_0 is too short
            assert 1 <= s1 <= 3 and t1 == 2 * (F.tp + s1 * T) and mid == (F.tp + s1 * T) - 2 - 2 * A
        for s in (1, 2, 3):                                          # in particular all the maps from a_0 to a_1
            F2, a2 = prolong8(F, left, right, A, Z0, L0, J0, T * s)
            assert a2 is not None and hypotheses65(a2, F2.n), (t0, s)
            left2, right2 = charts8(F2, a2, A)                       # a2 is again of the form a[Sigma, Phi; t]
            assert left2 is not None and invariant8(F2, left2, A, Z0, L0, J0), (t0, s)
            if F2.n <= 700 or (not F.odd and s <= s1):
                c2 = six_colouring(a2, F2.n)
                assert is_colouring(c2), (t0, s)
                done.append((F2.n, c2))
                checked.append(F2.n)
        families.append((t0, T if F.odd else 2 * T))
        verified.append(t0)
    rng = random.Random(8)
    met = [lemma82(t, 60000, rng) for t in (59, 61, 63, 64, 66, 68, 96, 100, 102, 104)]
    # proof of Theorems 1.9 and 1.11: every t >= 3, odd or even
    direct = {int(label) for label, _ in items("gen_six.tex")}
    literature = {12, 18, 24, 30}
    def status(n, memo={}):
        if n not in memo:
            t = n // 6
            if n in literature or n in direct or any(t >= t0 and (t - t0) % step == 0 for t0, step in families):
                memo[n] = True
            else:
                memo[n] = any(n % p == 0 and p % 2 and p % 3 and status(n // p) for p in range(5, n // 12 + 1))
        return memo[n]
    assert all(status(6 * t) for t in range(3, 2001, 2))
    odd_families = [(t0, step) for t0, step in families if t0 % 2]
    even_families = [(t0, step) for t0, step in families if t0 % 2 == 0]
    assert sorted({t0 % 36 for t0, step in odd_families if step == 36}) == [1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35]
    assert sorted({t0 % 12 for t0, step in odd_families if step == 12}) == [3, 9]
    small = sorted(t for t in range(3, max(t0 for t0, _ in odd_families), 2)
                   if not any(t >= t0 and (t - t0) % step == 0 for t0, step in odd_families))
    by = {"direct": [t for t in small if 6 * t in direct], "literature": [t for t in small if 6 * t in literature]}
    by["product"] = [t for t in small if t not in by["direct"] and t not in by["literature"]]
    # proof of Theorem 1.11 as it is written: n = 12 t'; the classes 0, 2, 3, 4 of t' modulo 6 from the base maps,
    # the classes 1 and 5 by the product theorem from the order 12, and the orders below the bases by Theorem 1.7(b)
    assert all(step == 12 for _, step in even_families)
    assert sorted((t0 // 2) % 6 for t0, _ in even_families) == [0, 2, 3, 4]
    tp_min = min(t0 // 2 for t0, _ in even_families)
    assert max(t0 // 2 for t0, _ in even_families) <= tp_min + 5
    def proof_even(tp):
        if tp % 2 and tp % 3:
            return "product"                                         # 12 t' with t' coprime to 6
        if any(2 * tp >= t0 and (2 * tp - t0) % step == 0 for t0, step in even_families):
            return "family"
        if tp < tp_min + 5 and (12 * tp in literature or status(12 * tp)):
            return "below"                                           # literature, Appendix C or products of these
        return None
    assert all(proof_even(tp) for tp in range(1, 20001))
    below = [12 * tp for tp in range(1, tp_min + 5) if proof_even(tp) == "below"]
    assert max(below) <= 12 * (tp_min + 4) and all(status(n) for n in below)
    still_open = [n for n in range(12, 20001, 6) if not status(n)]
    assert not still_open
    print("Section 8: %d base maps of Appendix F (%d for t odd, %d for t even) satisfy (S1), (S2), (T1)-(T3), are linear"
          % (len(verified), len(table), len(even_table)))
    print("  modulo t and have a middle invariant under the translation of Tables 6 and 7; hypotheses of Theorem 8.6")
    print("  checked; prolongations s = 1, 2, 3 satisfy the hypotheses of Proposition 6.5 and are again of the form")
    print("  a[Sigma, Phi; t] (colouring verified cell by cell for n = %s);" % " ".join(map(str, sorted(checked))))
    print("  Lemmas 8.1 and 8.2 tested on random pairs of rows for t = 59, 61, 63, 64, 66, 68, 96, 100, 102, 104"
          " (%d collisions met);" % sum(sum(x) for x in met))
    print("  proof of Theorem 1.9: every odd t from 3 to 1999 is reached; below the bases, direct maps for t = %s,"
          % " ".join(map(str, by["direct"])))
    print("  known orders for t = %s, products for t = %s;" % (" ".join(map(str, by["literature"])), " ".join(map(str, by["product"]))))
    print("  proof of Theorem 1.11: every multiple of 12 up to 240000 is reached (classes 0, 2, 3, 4 of t' modulo 6 from")
    print("  t' = %s, classes 1 and 5 by products from the order 12, smaller orders by Theorem 1.7(b));"
          % ", ".join(str(t0 // 2) for t0, _ in sorted(even_families)))
    print("  no multiple of 6 from 12 to 20000 is left open")


def main():
    outdir = pump = bands = None
    args = sys.argv[1:]
    if len(args) == 2 and args[0] == "-sol":
        outdir = args[1]
        os.makedirs(outdir, exist_ok=True)
    elif len(args) == 3 and args[0] == "-pump":
        pump = (int(args[1]), int(args[2]))
    elif len(args) == 3 and args[0] == "-bands":
        bands = (int(args[1]), int(args[2]))
    elif args:
        sys.exit(__doc__)
    done = []
    appendix_a = set()
    appendix_b = {}
    todo = [(odd, v) for _, v in items("gen_odd.tex")] + [(even, v) for _, v in items("gen_even.tex")]
    for build, values in todo:
        n, c = build(values)
        assert is_colouring(c), n
        done.append((n, c))
        if build is odd:
            appendix_a.add(n)
        else:
            appendix_b[n] = full_band(values)[0]
    for n, c in done:                                    # Remark 6.6 with T = 1
        if n % 2 == 0:
            assert remark66(n, c, 1) == (n % 4 == 0), n
    six = []
    for label, values in items("gen_six.tex"):
        n = int(label)
        a = six_map(n, values)
        assert hypotheses65(a, n), n                     # Proposition 6.7
        c = six_colouring(a, n)
        assert is_colouring(c), n
        remark66(n, c, 2)
        done.append((n, c))
        six.append(n)
    assert six == sorted(set(six)) and six[0] == 36
    assert count_maps65(24) == 0 and count_maps65(30) == 0
    tested = list(range(24, 151, 6))
    proposition65(tested)
    print("Section 6.3: %d maps of Appendix C satisfy (S1), (S2), (T1)-(T3) (orders %s); Proposition 6.5 checked by"
          % (len(six), " ".join(map(str, six))))
    print("  brute force for every multiple of 6 from %d to %d; no map for n = 24 and n = 30" % (tested[0], tested[-1]))
    orders = sorted(n for n, _ in done)
    print("%d colourings rebuilt from the printed appendices A, B, C and verified:" % len(orders))
    print(" ".join(map(str, orders)))
    first = len(done)
    section5(done, pump, appendix_a)
    more = sorted(n for n, _ in done[first:])
    print("%d further colourings (Appendix D and Theorems 5.6 and 5.10) verified:" % len(more))
    print(" ".join(map(str, more)))
    first = len(done)
    section7(done, bands, appendix_b)
    more = sorted(n for n, _ in done[first:])
    print("%d further colourings (Appendix E and Theorems 7.6 and 7.10) verified:" % len(more))
    print(" ".join(map(str, more)))
    first = len(done)
    section8(done)
    more = sorted(n for n, _ in done[first:])
    print("%d further colourings (Appendix F and Theorem 8.6) verified:" % len(more))
    print(" ".join(map(str, more)))
    written = set()
    for n, c in done:
        if outdir:
            name = "queens%d.sol" % n
            k = 1
            while name in written:              # another colouring of the same order (Appendices D, E)
                k += 1
                name = "queens%d_%d.sol" % (n, k)
            written.add(name)
            with open(os.path.join(outdir, name), "w") as f:
                for row in c:
                    f.write(",".join(str(k if k else n) for k in row) + ",\n")


if __name__ == "__main__":
    main()
