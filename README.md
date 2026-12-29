# Queen graph colourings

A proof that the n × n queen graph has chromatic number n for every n ≥ 11, with a
Lean 4 formalisation, a written article and the colourings themselves.

```lean
theorem Queens.chromatic_number_queen_graph (n : Nat) :
    (queenGraph n).chromaticNumber = n ↔
      n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10
```

The queen graph Q_n has one vertex per cell of an n × n board. Two distinct cells are
adjacent when they share a row, a column, a diagonal or an antidiagonal. The graph is
defined in `lean/Step11_Main/ChromaticNumber.lean` as a Mathlib `SimpleGraph` on
`Fin n × Fin n`, and the chromatic number is the one of Mathlib.

In particular χ(Q_27) = 27 (`chi_27`). The 27 × 27 board was, until December 2026, the
smallest case listed as open.

## Status

**Independent work, no claim of priority.** On 16 December 2026, J. Madeira Pereira,
L. Sá Neves, B. Przybocki, Z. Battleman and M. J. H. Heule made public a Lean 4 proof that
χ(Q_n) = n for every n ≥ 11:
[bprzybocki/queens-chromatic](https://github.com/bprzybocki/queens-chromatic). Their result
was public before ours. The work in this repository was done independently, without
knowledge of theirs. According to our own records, the 27 × 27 board and every n ≥ 11 that
is not a multiple of 12 were proved in Lean by 19 November 2026, and the complete theorem
by 7 December 2026.

**Work done with an AI system.** The research was carried out by the authors together with
Claude (Anthropic), used through Claude Code. It started from an exact search program
written by Michel Vasquez. The AI system wrote the search programs, proposed the
constructions, drafted the proofs and the article, and wrote the Lean formalisation, under
the direction of the authors.

**What has been reviewed.** No human has reviewed the Lean development line by line, and
nobody outside the project has reviewed the formalisation or the article. The human authors
have not checked the proofs written in the article line by line. The definitions on which
every statement rests are in one short file, `lean/Step0_Definitions/Colouring.lean`; they
have not yet been audited by a person either.

**What is checked by machine.**

| What | How |
|---|---|
| The theorem above and every intermediate statement | `lake build` in `lean/`: no `sorry`, no `native_decide`; the only axioms are `propext`, `Classical.choice` and `Quot.sound` |
| Every finite certificate used by the proof | the Lean kernel, with `decide +kernel` |
| The 163 colourings of `colourings/` | `colourings/verify.c`, a program that compares every pair of attacking cells and knows nothing about the constructions |
| The appendices of the article, as printed | `verification/verify_appendices.py` |

## Contents

| Folder | Contents |
|---|---|
| [`lean/`](lean/) | the Lean 4 proof, in twelve steps |
| [`article/`](article/README.md) | *Near-cyclic colourings of queen graphs: the 27 × 27 board and all larger orders*, in Markdown |
| [`colourings/`](colourings/) | 163 colourings `queens<n>.sol` (one row of the board per line, colours 1 to n), their short certificates in `certificates/`, and the checker `verify.c` |
| [`verification/`](verification/) | the program that rebuilds every colouring from the appendices of the article and checks the computer-verified propositions |

## The proof in brief

Every n ≥ 11 falls in one of five cases.

| Orders | Colouring | Lean theorem |
|---|---|---|
| n coprime to 6 | the classical cyclic formula | `colourable_coprime_to_6` |
| n = 3m, m odd, n ≥ 21 | a cyclic Latin square repaired in twelve cells | `theorem_T` |
| n even, not a multiple of 3, n ≥ 20 | all rows cyclic except the first and the last | `theorem_P` |
| n = 6t, t odd, n ≥ 18 | two non-cyclic rows on each side of the board | `theorem_E` |
| n a multiple of 12 | the same shape | `theorem_F` |

The orders 12, 14, 15, 16, 18, 24 and 30 are covered by one board each, checked cell by
cell. The seven exceptions 2, 3, 4, 6, 8, 9, 10 are shown not to be n-colourable by an
exhaustive search that the Lean kernel checks.

In every family a colouring is described by one integer per row, the cyclic shift of that
row, together with a fixed repair of the border rows. A family is obtained by inserting
periods into a few such lists found by computer: 8 base sequences for the odd multiples
of 3, 8 base bands for the even orders, 14 and 4 base maps for the multiples of 6. The
largest order checked by computation is 762. As an example, the certificate of the board of
order 648 is a list of 644 integers.

Vasquez's product theorem (if χ(Q_s) = s and gcd(k, 6) = 1 then χ(Q_sk) = sk) is
formalised in `lean/Step7_Classical/Product.lean` and is used for a few classes of
multiples of 6.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.36.0) is pinned
in `lean/lean-toolchain` and Mathlib (v4.36.0) in `lean/lakefile.toml`.

```sh
cd lean
lake exe cache get   # download a prebuilt Mathlib
lake build
```

The first build takes between 45 and 90 minutes. The largest checks need 6 to 20 GB of
memory each and Lake runs several of them at once: on a machine with 48 GB the build used
about 65 GB, swap included.

To check the colourings and the appendices:

```sh
cc -O2 -o verify colourings/verify.c
./verify colourings/queens27.sol

cd verification && python3 verify_appendices.py
```

## What is not here

The search programs that found the certificates are not part of the repository. They are
not needed to check the proof: the Lean kernel checks every certificate.

The Lean development was first written in French and then translated: identifiers, file
names and comments. The translation was checked by building the project again.

## Authors

Sylvain Boussier and Michel Vasquez, with Claude (Anthropic).

## Licence

- Lean code and programs: [Apache License 2.0](LICENSE).
- Article and colourings: [Creative Commons Attribution 4.0](LICENSE-CC-BY-4.0).
