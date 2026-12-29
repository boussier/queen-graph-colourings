/-
# Step 10, insertion theorem for t even — The definitions

The article, Section 8, for t even. We write t = 2τ
(τ is the t′ of the article), so n = 6t = 12τ.

The *site* of row l is (z, λ), where 3l = z + τ·λ, 0 ≤ z < τ, 0 ≤ λ ≤ 35:
z = 3l mod τ and λ = 3l div τ (the "fundamental pair" of the article). A *pattern*
gives each site an offset c (from −5 to 1) and a level J (from 0 to 5), and
the map of the pattern is

    a(l) = −2l + c + t·J = −2l + c + 2τ·J   modulo 12τ.

Compared with step 6 (t odd): there are 36 values of λ instead of 18,
even offsets are allowed, and the congruences of the conflicts change
(table of the article, Section 8, column "t even").

This file contains only definitions. They are internal to the proof:
the final theorem does not mention them. The structure `Pattern` and the insertion
of a period `insertPeriod` are those of step 6.
-/
import Step4_Odd.Tools
import Step6_Six.Statement
import Step6_Six.Insertion.Pattern

namespace Queens.Six.EvenT

open Queens.Six.Ins (Pattern insertPeriod)

/-- The value before reduction modulo 12τ: −2l + c + 2τ·J. -/
def raw (τ : Nat) (Φ : Pattern) (l : Nat) : Int :=
  -2 * (l : Int) + Φ.c (3 * l % τ) (3 * l / τ) + 2 * ((τ : Int) * Φ.J (3 * l % τ) (3 * l / τ))

/-- The map of the pattern Φ. -/
def app (τ : Nat) (Φ : Pattern) (l : Nat) : Nat :=
  (raw τ Φ l % (12 * (τ : Int))).toNat

/-- The values of the pattern on the cyclic rows: offsets between −5 and 1,
levels between 0 and 5. -/
def Values (τ : Nat) (Φ : Pattern) : Prop :=
  ∀ l, l < 12 * τ - 2 → 2 ≤ l →
    (-5 ≤ Φ.c (3 * l % τ) (3 * l / τ) ∧ Φ.c (3 * l % τ) (3 * l / τ) ≤ 1) ∧
    (0 ≤ Φ.J (3 * l % τ) (3 * l / τ) ∧ Φ.J (3 * l % τ) (3 * l / τ) ≤ 5)

instance (τ : Nat) (Φ : Pattern) : Decidable (Values τ Φ) := by
  unfold Values; infer_instance

/-! ## The conflicts (Lemmas 1 and 2 of the article, t even)

The three cases of each definition: the two sites are neighbours, or they are
neighbours across the seam, in one direction or the other.
-/

/-- The sites (z, λ) and (z′, λ′) are in conflict for a:
2Δz = 3Δc and Δλ ≡ 3ΔJ (mod 18). -/
def colA (τ : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l')) % 18 = 0) ∨
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') - 2 * τ ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') - 1) % 18 = 0) ∨
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') + 2 * τ ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') + 1) % 18 = 0)

/-- The sites (z, λ) and (z′, λ′) are in conflict for δ:
Δz = Δc and Δλ ≡ 2ΔJ (mod 12). -/
def colD (τ : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' ∧
    (((l : Int) - l') - 2 * (Φ.J z l - Φ.J z' l')) % 12 = 0) ∨
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' - τ ∧
    (((l : Int) - l') - 2 * (Φ.J z l - Φ.J z' l') - 1) % 12 = 0) ∨
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' + τ ∧
    (((l : Int) - l') - 2 * (Φ.J z l - Φ.J z' l') + 1) % 12 = 0)

/-- The sites (z, λ) and (z′, λ′) are in conflict for σ:
Δz = 3Δc and Δλ ≡ 6ΔJ (mod 36). -/
def colS (τ : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') ∧
    (((l : Int) - l') - 6 * (Φ.J z l - Φ.J z' l')) % 36 = 0) ∨
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') - τ ∧
    (((l : Int) - l') - 6 * (Φ.J z l - Φ.J z' l') - 1) % 36 = 0) ∨
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') + τ ∧
    (((l : Int) - l') - 6 * (Φ.J z l - Φ.J z' l') + 1) % 36 = 0)

/-! ## The special values (Lemma 3 of the article, t even)

A value e·t + f = 2e·τ + f of a, of δ or of σ is read on the site: on the
left of the seam (first case) or on the right (second case).
-/

/-- The site (z, λ) gives a the value e·t − 1. -/
def specA (τ : Nat) (Φ : Pattern) (z l : Nat) (e : Int) : Prop :=
  (2 * (z : Int) = 3 * (Φ.c z l + 1) ∧ ((l : Int) - 3 * (Φ.J z l - e)) % 18 = 0) ∨
  (2 * (z : Int) = 3 * (Φ.c z l + 1) + 2 * τ ∧
    ((l : Int) - 3 * (Φ.J z l - e) + 1) % 18 = 0)

/-- The site (z, λ) gives δ the value e·t + f. -/
def specD (τ : Nat) (Φ : Pattern) (z l : Nat) (e f : Int) : Prop :=
  ((z : Int) = Φ.c z l - f ∧ ((l : Int) - 2 * (Φ.J z l - e)) % 12 = 0) ∨
  ((z : Int) = Φ.c z l - f + τ ∧ ((l : Int) - 2 * (Φ.J z l - e) + 1) % 12 = 0)

/-- The site (z, λ) gives σ the value e·t + f. -/
def specS (τ : Nat) (Φ : Pattern) (z l : Nat) (e f : Int) : Prop :=
  ((z : Int) = 3 * (Φ.c z l - f) ∧ ((l : Int) - 6 * (Φ.J z l - e)) % 36 = 0) ∨
  ((z : Int) = 3 * (Φ.c z l - f) + τ ∧ ((l : Int) - 6 * (Φ.J z l - e) + 1) % 36 = 0)

/-! ## The insertion base (Theorem I) -/

/-- An *insertion base* for t = 2τ: a pattern whose map satisfies the
hypotheses of Proposition D (for t = 2τ, n = 12τ), and which has period q
on columns a to τ − 3 − a, this middle having at least q + 18
columns (2a + q + 20 ≤ τ). -/
structure Base (τ : Nat) (Φ : Pattern) (a q : Nat) : Prop where
  stride : q % 3 = 0
  stride_pos : 0 < q
  a_min : 6 ≤ a
  wide : 2 * a + q + 20 ≤ τ
  values : Values τ Φ
  hyp : HypD (2 * τ) (12 * τ) (app τ Φ)
  period : ∀ z, z < τ → a ≤ z → z + q + a + 3 ≤ τ → ∀ l, l < 36 →
    Φ.c (z + q) l = Φ.c z l ∧ Φ.J (z + q) l = Φ.J z l

/-- A pattern stored in a list of codes, one per row. The site (z, λ) is
that of row (z + τ·λ)/3, when z + τ·λ is a multiple of 3; the code of
this row is 6·(c + 5) + J: the offset is c = (code div 6) − 5, the level
J = code mod 6. Outside the sites, the pattern is (0, 0). -/
def patternOf (τ : Nat) (L : List Nat) : Pattern where
  c z l := if (z + τ * l) % 3 = 0 then ((L.getD ((z + τ * l) / 3) 0 / 6 : Nat) : Int) - 5
    else 0
  J z l := if (z + τ * l) % 3 = 0 then ((L.getD ((z + τ * l) / 3) 0 % 6 : Nat) : Int) else 0

end Queens.Six.EvenT
