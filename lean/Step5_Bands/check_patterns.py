#!/usr/bin/env python3
"""Check of the definitions of `PartA/Pattern.lean` and `PartB/Pattern.lean`.

This program rewrites in Python the Lean definitions (band of a pattern,
collisions, sites A to D, conditions "good" and "base") and tries them on the
eight base bands of `data/bases/`. It checks that the pattern of each of them
is "good", is a base, and that the band of the pattern gives the file back.

This is not a proof (Lean redoes these computations in `Bases.lean`): it is a
safeguard, and the tool that was used to work out the definitions.

Usage (from this folder):  python3 check_patterns.py
"""
from pathlib import Path

here = Path(__file__).parent


def read(name):
    v = [int(x) for x in (here / "data" / "bases" / name).read_text().split()]
    return [None] + v + [None]


def near(M, p, z, z2):
    return (z <= z2 + p and z2 <= z + p) or z + M <= z2 + p or z2 + M <= z + p


# ---------------------------------------------------------------- part A

class A:
    OFFSETS = (-2, -1, 0, 1)
    NU = 8

    @staticmethod
    def site(M, l):
        return (2 * l % M, 2 * l // M)

    @staticmethod
    def pattern(M, b):
        n = 4 * M
        P = {}
        for l in range(1, n - 1):
            cand = [(w, t) for w in A.OFFSETS for t in (0, 1) if (3 * (b[l] + 1) - (l - w + 2 * M * t)) % n == 0]
            assert len(cand) == 1
            P[A.site(M, l)] = cand[0]
        return P

    @staticmethod
    def band(M, P, l):
        N = 4 * M
        w, t = P.get(A.site(M, l), (0, 0))
        x = (l - w + 2 * M * t) % N
        y = x // 3 if x % 3 == 0 else (x + N) // 3 if (x + N) % 3 == 0 else (x + 2 * N) // 3
        return (y + N - 1) % N

    @staticmethod
    def colB(M, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return ((z - z2 == 2 * d and (u - u2 + 4 * th) % 8 == 0)
                or (z - z2 == 2 * d - M and (u - u2 + 4 * th - 1) % 8 == 0)
                or (z - z2 == 2 * d + M and (u - u2 + 4 * th + 1) % 8 == 0))

    @staticmethod
    def colD(M, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return ((z - z2 == -d and (u - u2 - 2 * th) % 4 == 0)
                or (z - z2 == -d - M and (u - u2 - 2 * th - 1) % 4 == 0)
                or (z - z2 == -d + M and (u - u2 - 2 * th + 1) % 4 == 0))

    @staticmethod
    def colS(M, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return ((2 * (z - z2) == d and (u - u2 + th) % 2 == 0)
                or (2 * (z - z2) == d - 2 * M and (u - u2 + th - 1) % 2 == 0)
                or (2 * (z - z2) == d + 2 * M and (u - u2 + th + 1) % 2 == 0))

    @staticmethod
    def good(M, P, I):
        n = 4 * M
        L = range(1, n - 1)
        S = {l: A.site(M, l) for l in range(n)}
        ok = all(P[S[l]][0] in A.OFFSETS and P[S[l]][1] in (0, 1) for l in L)
        ok &= all(P[S[n - 1 - l]] == (-1 - P[S[l]][0], P[S[l]][1]) for l in L)
        for col, p in ((A.colB, 6), (A.colD, 3), (A.colS, 2)):
            ok &= all(l == l2 for l in L for l2 in L
                      if near(M, p, S[l][0], S[l2][0]) and col(M, P, S[l], S[l2]))
        for l in L:
            (z, u), (w, t) = S[l], P[S[l]]
            high, low = u >= 6, u == 0 or (u == 1 and z + 2 <= M)
            sA = ((z == 0 and w == 0) or (z == 2 and w == -2)) and (u - 2 * t) % 4 == 0
            sB = ((z + 1 == M and w == 1) or (z + 2 == M and w == -1)) and (u - t) % 2 == 0
            sC = (z == 0 and w == 0 and (u - t) % 2 == 0) or (z + 1 == M and w == -2 and (u - t - 1) % 2 == 0)
            sD = ((z + 2 == M and w == -1) or (z + 4 == M and w == 1)) and (u - 2 * t - 1) % 4 == 0
            ok &= (not sA or (not I and high)) and (not sB or (not I and low))
            ok &= (not sC or (I and high)) and (not sD or (I and low))
        return ok

    @staticmethod
    def base(M, P, I, a):
        g = lambda z, u: P.get((z, u), (0, 0))
        per = all(g(z + 6, u) == g(z, u) for z in range(M) if a <= z and z + a + 8 <= M for u in range(8))
        return M % 3 != 0 and a >= 3 and 2 * a + 13 <= M and A.good(M, P, I) and per


BASES_A = [(19, True, 3), (22, True, 3), (23, True, 3), (26, True, 5)]


# ---------------------------------------------------------------- part B

class B:
    OFFSETS = (-3, -2, -1, 0, 1, 2)

    @staticmethod
    def site(m, l):
        return (3 * l % m, 3 * l // m)

    @staticmethod
    def pattern(m, b):
        P = {}
        for l in range(1, 2 * m - 1):
            cand = [(w, t) for w in B.OFFSETS for t in (0, 1) if (2 * (l - w) - 1 + m * t) % (2 * m) == b[l]]
            assert len(cand) == 1
            P[B.site(m, l)] = cand[0]
        return P

    @staticmethod
    def band(m, P, l):
        w, t = P.get(B.site(m, l), (0, 0))
        return (2 * (l - w) - 1 + m * t) % (2 * m)

    @staticmethod
    def colB(m, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return th == 0 and ((z - z2 == 3 * d and (u - u2) % 3 == 0)
                            or (z - z2 == 3 * d - m and (u - u2 - 1) % 3 == 0)
                            or (z - z2 == 3 * d + m and (u - u2 + 1) % 3 == 0))

    @staticmethod
    def colD(m, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return ((z - z2 == 6 * d and (u - u2 + 3 * th) % 6 == 0)
                or (z - z2 == 6 * d - m and (u - u2 + 3 * th - 1) % 6 == 0)
                or (z - z2 == 6 * d + m and (u - u2 + 3 * th + 1) % 6 == 0))

    @staticmethod
    def colS(m, P, s, s2):
        (z, u), (z2, u2) = s, s2
        d, th = P[s][0] - P[s2][0], P[s][1] - P[s2][1]
        return ((z - z2 == 2 * d and (u - u2 + th) % 2 == 0)
                or (z - z2 == 2 * d - m and (u - u2 + th - 1) % 2 == 0)
                or (z - z2 == 2 * d + m and (u - u2 + th + 1) % 2 == 0))

    @staticmethod
    def good(m, P, I):
        n = 2 * m
        L = range(1, n - 1)
        S = {l: B.site(m, l) for l in range(n)}
        ok = all(P[S[l]][0] in B.OFFSETS and P[S[l]][1] in (0, 1) for l in L)
        ok &= all(P[S[n - 1 - l]] == (-1 - P[S[l]][0], P[S[l]][1]) for l in L)
        for col, p in ((B.colB, 15), (B.colD, 30), (B.colS, 10)):
            ok &= all(l == l2 for l in L for l2 in L
                      if near(m, p, S[l][0], S[l2][0]) and col(m, P, S[l], S[l2]))
        for l in L:
            (z, u), (w, t) = S[l], P[S[l]]
            high = (z <= 15 and u == 5) or (m <= z + 18 and 4 <= u)
            low = (z <= 15 and u <= 1) or (m <= z + 18 and u == 0)
            sA = (z == 6 * w and (u + 3 * t) % 6 == 0) or (z == m + 6 * w and (u + 3 * t + 1) % 6 == 0)
            sB = (z == 2 * w - 1 and (u + t - 1) % 2 == 0) or (z == m + 2 * w - 1 and (u + t) % 2 == 0)
            sC = (z == 2 * w and (u + t) % 2 == 0) or (z == m + 2 * w and (u + t + 1) % 2 == 0)
            sD = (z == 6 * w + 3 and (u + 3 * t - 3) % 6 == 0) or (z == m + 6 * w + 3 and (u + 3 * t - 2) % 6 == 0)
            ok &= (not sA or (not I and high)) and (not sB or (not I and low))
            ok &= (not sC or (I and high)) and (not sD or (I and low))
        return ok

    @staticmethod
    def base(m, P, I, a):
        g = lambda z, u: P.get((z, u), (0, 0))
        per = all(g(z + 12, u) == g(z, u) for z in range(m) if a <= z and z + a + 15 <= m for u in range(6))
        return m % 2 == 1 and m % 3 != 0 and a >= 16 and 2 * a + 44 <= m and B.good(m, P, I) and per


BASES_B = [(83, True, 19), (85, True, 16), (89, False, 17), (91, True, 19)]


def main():
    for M, I, a in BASES_A:
        b = read("t%d.txt" % (4 * M))
        P = A.pattern(M, b)
        assert all(A.band(M, P, l) == b[l] for l in range(1, 4 * M - 1)), M
        assert A.base(M, P, I, a), M
        assert not A.base(M, P, not I, a) and not A.base(M, P, I, a - 1)
        print("part A, M = %d: good pattern (type %s), base with a = %d, band recovered" % (M, "I" if I else "II", a))
    for m, I, a in BASES_B:
        b = read("d%d.txt" % (2 * m))
        P = B.pattern(m, b)
        assert all(B.band(m, P, l) == b[l] for l in range(1, 2 * m - 1)), m
        assert B.base(m, P, I, a), m
        assert not B.base(m, P, not I, a) and not B.base(m, P, I, a - 1)
        print("part B, m = %d: good pattern (type %s), base with a = %d, band recovered" % (m, "I" if I else "II", a))


if __name__ == "__main__":
    main()
