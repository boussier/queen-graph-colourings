#!/usr/bin/env python3
"""Copies the sequences of `data/` into Lean (step 4).

    python3 Step4_Odd/generate_data.py      (from the folder lean/)

Files read:
    data/bases/a<n>.txt         the eight base sequences
    data/small_orders/a<n>.txt  the seventeen sequences of small order
    data/examples/a<n>.txt      four sequences given by the search programs
The first two folders hold the base sequences of the article (Appendix D) and
the sequences of small order of `colourings/certificates/` (Appendix A); the
third one was produced by the search programs (not in this repository), for
n = 135, 171, 195, 249.

Files written:
    Case1/BaseData.lean   base sequences 141 to 183 and their patterns
    Case2/BaseData.lean   base sequences 99 and 117 and their patterns
    SmallData.lean        the seventeen small sequences
    ExampleData.lean      the four example sequences

The pattern of a base sequence is computed here (as in the search programs),
but this computation does not have to be trusted: Lean then checks that the
sequence of the pattern is indeed, term by term, the sequence of the file.
"""
import os

HERE = os.path.dirname(os.path.abspath(__file__))
BASES1 = [47, 49, 53, 55, 59, 61]
BASES2 = [11, 13]
SMALL = [21, 27, 33, 39, 45, 51, 57, 63, 69, 75, 81, 87, 93, 105, 111, 123, 129]
EXAMPLES = [135, 171, 195, 249]


def read_sequence(folder, n):
    return [int(x) for x in open(os.path.join(HERE, "data", folder, "a%d.txt" % n)).read().split()]


def lean_list(name, typ, values, doc):
    lines = ["/-- %s -/" % doc, "def %s : List %s :=" % (name, typ)]
    body = ", ".join(str(x) for x in values)
    # split into lines of fewer than 100 characters
    out, cur = [], "  ["
    for word in body.split(" "):
        if len(cur) + len(word) + 1 > 98:
            out.append(cur.rstrip())
            cur = "   "
        cur += word + " "
    out.append(cur.rstrip() + "]")
    return "\n".join(lines + out) + "\n"


def pattern1(a):
    """Case 1: (z, r) -> (w, alpha), stored at index 3 z + r."""
    n = len(a)
    m = n // 3
    c0 = (m - 3) // 2
    W, A = [None] * n, [None] * n
    for i in range(n):
        ws = [w for w in (-1, 0, 1) if (-2 * (i - w) + c0 - a[i]) % m == 0]
        assert len(ws) == 1
        j = 3 * ((3 * i) % m) + i % 3
        assert W[j] is None
        W[j], A[j] = ws[0], a[i] % 3
    return W, A


def pattern2(a):
    """Case 2: (y, v) -> (w, t), stored at index 9 y + v."""
    n = len(a)
    k, m = n // 9, n // 3
    c0 = (m - 3) // 2
    W, T = [None] * n, [None] * n
    for i in range(n):
        wt = [(w, t) for w in (-1, 0, 1) for t in range(3) if (-2 * (i - w) + c0 + t * m - a[i]) % n == 0]
        assert len(wt) == 1
        j = 9 * (i % k) + i // k
        W[j], T[j] = wt[0]
    return W, T


HEADER = """/-
# Step 4 — %s

GENERATED FILE, written by `generate_data.py` from `data/`. Do not edit it by
hand.
-/

namespace %s

"""


def write_file(path, title, namespace, blocks):
    with open(os.path.join(HERE, path), "w") as f:
        f.write(HEADER % (title, namespace))
        f.write("\n".join(blocks))
        f.write("\nend %s\n" % namespace)
    print("written", path)


blocks = []
for m in BASES1:
    a = read_sequence("bases", 3 * m)
    W, A = pattern1(a)
    blocks.append(lean_list("a%d" % (3 * m), "Nat", a, "The base sequence of order %d = 3 × %d (`bases/a%d.txt`)." % (3 * m, m, 3 * m)))
    blocks.append(lean_list("w%d" % m, "Int", W, "Offsets ω of the pattern of `a%d`; the site (z, r) is at index 3z + r." % (3 * m)))
    blocks.append(lean_list("al%d" % m, "Int", A, "Residues α of the pattern of `a%d`; the site (z, r) is at index 3z + r." % (3 * m)))
write_file("Case1/BaseData.lean", "Case 1: the six base sequences and their patterns", "Queens.Case1", blocks)

blocks = []
for k in BASES2:
    a = read_sequence("bases", 9 * k)
    W, T = pattern2(a)
    blocks.append(lean_list("a%d" % (9 * k), "Nat", a, "The base sequence of order %d = 9 × %d (`bases/a%d.txt`)." % (9 * k, k, 9 * k)))
    blocks.append(lean_list("w%d" % k, "Int", W, "Offsets ω of the pattern of `a%d`; the site (y, v) is at index 9y + v." % (9 * k)))
    blocks.append(lean_list("t%d" % k, "Int", T, "Residues θ of the pattern of `a%d`; the site (y, v) is at index 9y + v." % (9 * k)))
write_file("Case2/BaseData.lean", "Case 2: the two base sequences and their patterns", "Queens.Case2", blocks)

blocks = []
for n in SMALL:
    blocks.append(lean_list("s%d" % n, "Nat", read_sequence("small_orders", n), "The sequence of order %d (`small_orders/a%d.txt`)." % (n, n)))
write_file("SmallData.lean", "The seventeen sequences of small order", "Queens.Small", blocks)

blocks = []
for n in EXAMPLES:
    blocks.append(lean_list("a%d" % n, "Nat", read_sequence("examples", n), "The sequence of order %d given by the search programs (`examples/a%d.txt`)." % (n, n)))
write_file("ExampleData.lean", "Four sequences given by the search programs (not in this repository)", "Queens.Examples", blocks)
