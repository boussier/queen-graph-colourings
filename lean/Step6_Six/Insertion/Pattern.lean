/-
# Step 6, insertion theorem — The definitions

The article, Section 8, for odd t. Here n = 6t.

The *site* of row l is (z, λ), where 3l = z + t·λ, 0 ≤ z < t, 0 ≤ λ ≤ 17:
z = 3l mod t and λ = 3l div t (the "fundamental pair" of the article). A
*pattern* gives each site an offset c (−5, −3, −1 or 1) and a level J (from 0
to 5), and the map of the pattern is

    a(l) = −2l + c + t·J   modulo 6t.

This file contains only definitions. They are internal to the proof:
the final theorem does not mention them.
-/
import Step4_Odd.Tools
import Step6_Six.Statement

namespace Queens.Six.Ins

/-- A pattern: the offset `c z λ` and the level `J z λ` of the site (z, λ). -/
structure Pattern where
  c : Nat → Nat → Int
  J : Nat → Nat → Int

/-- The value before reduction modulo 6t: −2l + c + t·J. -/
def raw (t : Nat) (Φ : Pattern) (l : Nat) : Int :=
  -2 * (l : Int) + Φ.c (3 * l % t) (3 * l / t) + (t : Int) * Φ.J (3 * l % t) (3 * l / t)

/-- The map of the pattern Φ. -/
def app (t : Nat) (Φ : Pattern) (l : Nat) : Nat :=
  (raw t Φ l % (6 * (t : Int))).toNat

/-- The values of the pattern on the cyclic rows: odd offsets between −5
and 1, levels between 0 and 5. -/
def Values (t : Nat) (Φ : Pattern) : Prop :=
  ∀ l, l < 6 * t - 2 → 2 ≤ l →
    (-5 ≤ Φ.c (3 * l % t) (3 * l / t) ∧ Φ.c (3 * l % t) (3 * l / t) ≤ 1 ∧
     Φ.c (3 * l % t) (3 * l / t) % 2 = 1) ∧
    (0 ≤ Φ.J (3 * l % t) (3 * l / t) ∧ Φ.J (3 * l % t) (3 * l / t) ≤ 5)

instance (t : Nat) (Φ : Pattern) : Decidable (Values t Φ) := by
  unfold Values; infer_instance

/-! ## The conflicts (Lemmas 1 and 2 of the article)

The three cases of each definition: the two sites are neighbours, or they are
neighbours across the seam, in one direction or the other.
-/

/-- The sites (z, λ) and (z′, λ′) are in conflict for a. -/
def colA (t : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') ∧
    (2 * ((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l')) % 18 = 0) ∨
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') - 2 * t ∧
    (2 * ((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') - 2) % 18 = 0) ∨
  (2 * ((z : Int) - z') = 3 * (Φ.c z l - Φ.c z' l') + 2 * t ∧
    (2 * ((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') + 2) % 18 = 0)

/-- The sites (z, λ) and (z′, λ′) are in conflict for δ. -/
def colD (t : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' ∧
    (((l : Int) - l') - (Φ.J z l - Φ.J z' l')) % 6 = 0) ∨
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' - t ∧
    (((l : Int) - l') - (Φ.J z l - Φ.J z' l') - 1) % 6 = 0) ∨
  ((z : Int) - z' = Φ.c z l - Φ.c z' l' + t ∧
    (((l : Int) - l') - (Φ.J z l - Φ.J z' l') + 1) % 6 = 0)

/-- The sites (z, λ) and (z′, λ′) are in conflict for σ. -/
def colS (t : Nat) (Φ : Pattern) (z l z' l' : Nat) : Prop :=
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l')) % 18 = 0) ∨
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') - t ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') - 1) % 18 = 0) ∨
  ((z : Int) - z' = 3 * (Φ.c z l - Φ.c z' l') + t ∧
    (((l : Int) - l') - 3 * (Φ.J z l - Φ.J z' l') + 1) % 18 = 0)

/-! ## The special values (Lemma 3 of the article)

A value e·t + f of a, of δ or of σ is read off the site: on the left of the
seam (first case) or on the right (second case).
-/

/-- The site (z, λ) gives a the value e·t − 1. -/
def specA (t : Nat) (Φ : Pattern) (z l : Nat) (e : Int) : Prop :=
  (2 * (z : Int) = 3 * (Φ.c z l + 1) ∧ (2 * (l : Int) - 3 * (Φ.J z l - e)) % 18 = 0) ∨
  (2 * (z : Int) = 3 * (Φ.c z l + 1) + 2 * t ∧
    (2 * (l : Int) - 3 * (Φ.J z l - e) + 2) % 18 = 0)

/-- The site (z, λ) gives δ the value e·t + f. -/
def specD (t : Nat) (Φ : Pattern) (z l : Nat) (e f : Int) : Prop :=
  ((z : Int) = Φ.c z l - f ∧ ((l : Int) - (Φ.J z l - e)) % 6 = 0) ∨
  ((z : Int) = Φ.c z l - f + t ∧ ((l : Int) - (Φ.J z l - e) + 1) % 6 = 0)

/-- The site (z, λ) gives σ the value e·t + f. -/
def specS (t : Nat) (Φ : Pattern) (z l : Nat) (e f : Int) : Prop :=
  ((z : Int) = 3 * (Φ.c z l - f) ∧ ((l : Int) - 3 * (Φ.J z l - e)) % 18 = 0) ∨
  ((z : Int) = 3 * (Φ.c z l - f) + t ∧ ((l : Int) - 3 * (Φ.J z l - e) + 1) % 18 = 0)

/-! ## The insertion of a period (Theorem I) -/

/-- The pattern obtained by inserting q columns: up to column a + q − 1 we
keep Φ, beyond it we shift it by q. -/
def insertPeriod (a q : Nat) (Φ : Pattern) : Pattern where
  c z l := if z ≤ a + q - 1 then Φ.c z l else Φ.c (z - q) l
  J z l := if z ≤ a + q - 1 then Φ.J z l else Φ.J (z - q) l

/-- An *insertion base*: a pattern whose map satisfies the
hypotheses of Proposition D, and which has period q on columns a to
t − 3 − a, this middle having at least q + 18 columns (2a + q + 20 ≤ t). -/
structure Base (t : Nat) (Φ : Pattern) (a q : Nat) : Prop where
  odd : t % 2 = 1
  stride : q % 6 = 0
  stride_pos : 0 < q
  a_min : 6 ≤ a
  wide : 2 * a + q + 20 ≤ t
  values : Values t Φ
  hyp : HypD t (6 * t) (app t Φ)
  period : ∀ z, z < t → a ≤ z → z + q + a + 3 ≤ t → ∀ l, l < 18 →
    Φ.c (z + q) l = Φ.c z l ∧ Φ.J (z + q) l = Φ.J z l

/-- A pattern stored in a list of codes, one per row. The site (z, λ) is
that of row (z + t·λ)/3, when z + t·λ is a multiple of 3; the code of
this row is 6·(c + 5)/2 + J: the offset is c = 2·(code div 6) − 5, the level
J = code mod 6. Outside the sites, the pattern takes the value (0, 0). -/
def patternOf (t : Nat) (L : List Nat) : Pattern where
  c z l := if (z + t * l) % 3 = 0 then 2 * ((L.getD ((z + t * l) / 3) 0 / 6 : Nat) : Int) - 5
    else 0
  J z l := if (z + t * l) % 3 = 0 then ((L.getD ((z + t * l) / 3) 0 % 6 : Nat) : Int) else 0

end Queens.Six.Ins
