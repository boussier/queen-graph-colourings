/-
# Step 5, part B (n = 2m, m odd) — The definitions

The article, Section 7.3. Here n = 2m, where m is odd and not a multiple of 3.

The *site* of row l is (z, u), where 3l = z + m·u, 0 ≤ z < m, 0 ≤ u ≤ 5:
z = 3l mod m and u = 3l div m. A *pattern* gives each site an offset ω
(from −3 to 2) and a bit θ (0 or 1), and the band of the pattern is

    b(l) = 2·(l − ω) − 1 + m·θ   modulo 2m.

This file contains only definitions. They are internal to the proof: the
final theorem (`Theorem.lean`) does not mention them.
-/
import Step4_Odd.Tools
import Step5_Bands.LemmaS

namespace Queens.EvenOrders.B

/-- A pattern: the offset `w z u` and the bit `t z u` of the site (z, u). -/
structure Pattern where
  w : Nat → Nat → Int
  t : Nat → Nat → Int

/-- The value before reduction modulo 2m: 2(l − ω) − 1 + m·θ. -/
def raw (m : Nat) (Φ : Pattern) (l : Nat) : Int :=
  2 * ((l : Int) - Φ.w (3 * l % m) (3 * l / m)) - 1 + (m : Int) * Φ.t (3 * l % m) (3 * l / m)

/-- The band of the pattern Φ. -/
def band (m : Nat) (Φ : Pattern) (l : Nat) : Nat :=
  (raw m Φ l % (2 * (m : Int))).toNat

/-! ## The collisions (Lemma B1)

With d = ω − ω′ and Θ = θ − θ′. The three cases of each definition are
c = 0, c = 1, c = −1 of the article.
-/

/-- The sites (z, u) and (z′, u′) are in b-collision. -/
def colB (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  ((z : Int) - z' = 3 * (Φ.w z u - Φ.w z' u') ∧
    (Φ.t z u = Φ.t z' u' ∧ ((u : Int) - u') % 3 = 0)) ∨
  ((z : Int) - z' = 3 * (Φ.w z u - Φ.w z' u') - m ∧
    (Φ.t z u = Φ.t z' u' ∧ ((u : Int) - u' - 1) % 3 = 0)) ∨
  ((z : Int) - z' = 3 * (Φ.w z u - Φ.w z' u') + m ∧
    (Φ.t z u = Φ.t z' u' ∧ ((u : Int) - u' + 1) % 3 = 0))

/-- The sites (z, u) and (z′, u′) are in δ-collision. -/
def colD (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  ((z : Int) - z' = 6 * (Φ.w z u - Φ.w z' u') ∧
    ((u : Int) - u' + 3 * (Φ.t z u - Φ.t z' u')) % 6 = 0) ∨
  ((z : Int) - z' = 6 * (Φ.w z u - Φ.w z' u') - m ∧
    ((u : Int) - u' + 3 * (Φ.t z u - Φ.t z' u') - 1) % 6 = 0) ∨
  ((z : Int) - z' = 6 * (Φ.w z u - Φ.w z' u') + m ∧
    ((u : Int) - u' + 3 * (Φ.t z u - Φ.t z' u') + 1) % 6 = 0)

/-- The sites (z, u) and (z′, u′) are in σ-collision. -/
def colS (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u')) % 2 = 0) ∨
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') - m ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u') - 1) % 2 = 0) ∨
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') + m ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u') + 1) % 2 = 0)

instance (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colB m Φ z u z' u') := by
  unfold colB; infer_instance
instance (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colD m Φ z u z' u') := by
  unfold colD; infer_instance
instance (m : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colS m Φ z u z' u') := by
  unfold colS; infer_instance

/-- The abscissas z and z′ are at distance at most p, modulo m (directly,
or across the seam between m−1 and 0). Two sites in collision are always
near each other. -/
def Near (m p z z' : Nat) : Prop :=
  (z ≤ z' + p ∧ z' ≤ z + p) ∨ z + m ≤ z' + p ∨ z' + m ≤ z + p

instance (m p z z' : Nat) : Decidable (Near m p z z') := by
  unfold Near; infer_instance

/-! ## The sites A, B, C, D (Lemma B2) -/

def SiteA (m : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z : Int) = 6 * Φ.w z u ∧ ((u : Int) + 3 * Φ.t z u) % 6 = 0) ∨
  ((z : Int) = m + 6 * Φ.w z u ∧ ((u : Int) + 3 * Φ.t z u + 1) % 6 = 0)

def SiteB (m : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z : Int) = 2 * Φ.w z u - 1 ∧ ((u : Int) + Φ.t z u - 1) % 2 = 0) ∨
  ((z : Int) = m + 2 * Φ.w z u - 1 ∧ ((u : Int) + Φ.t z u) % 2 = 0)

def SiteC (m : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z : Int) = 2 * Φ.w z u ∧ ((u : Int) + Φ.t z u) % 2 = 0) ∨
  ((z : Int) = m + 2 * Φ.w z u ∧ ((u : Int) + Φ.t z u + 1) % 2 = 0)

def SiteD (m : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z : Int) = 6 * Φ.w z u + 3 ∧ ((u : Int) + 3 * Φ.t z u - 3) % 6 = 0) ∨
  ((z : Int) = m + 6 * Φ.w z u + 3 ∧ ((u : Int) + 3 * Φ.t z u - 2) % 6 = 0)

/-- A high site (columns 0 to 15, or m−18 to m−1): its row l satisfies
2l ≥ 3h. -/
def High (m z u : Nat) : Prop := (z ≤ 15 ∧ u = 5) ∨ (m ≤ z + 18 ∧ 4 ≤ u)

/-- A low site (columns 0 to 15, or m−18 to m−1): its row l satisfies
2l + 2 ≤ h. -/
def Low (m z u : Nat) : Prop := (z ≤ 15 ∧ u ≤ 1) ∨ (m ≤ z + 18 ∧ u = 0)

instance (m : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteA m Φ z u) := by
  unfold SiteA; infer_instance
instance (m : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteB m Φ z u) := by
  unfold SiteB; infer_instance
instance (m : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteC m Φ z u) := by
  unfold SiteC; infer_instance
instance (m : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteD m Φ z u) := by
  unfold SiteD; infer_instance
instance (m z u : Nat) : Decidable (High m z u) := by unfold High; infer_instance
instance (m z u : Nat) : Decidable (Low m z u) := by unfold Low; infer_instance

/-! ## The conditions (R1) to (R4) of Lemma B2

They are written row by row: “for every row l of the band” is written
`l < 2 * m - 1` and `1 ≤ l`, and the site of row l is
`(3 * l % m, 3 * l / m)`.

The Boolean `I` gives the type: `true` for type I (no site A and no site B,
the sites C high, the sites D low), `false` for type II (no site C and no
site D, the sites A high, the sites B low).
-/

/-- The pattern Φ satisfies the conditions of Lemma B2 for the order m. -/
structure Good (m : Nat) (Φ : Pattern) (I : Bool) : Prop where
  /-- the offsets range from −3 to 2, and the bits are 0 or 1 -/
  values : ∀ l, l < 2 * m - 1 → 1 ≤ l →
    (-3 ≤ Φ.w (3 * l % m) (3 * l / m) ∧ Φ.w (3 * l % m) (3 * l / m) ≤ 2) ∧
    (Φ.t (3 * l % m) (3 * l / m) = 0 ∨ Φ.t (3 * l % m) (3 * l / m) = 1)
  /-- (R1) at the site of row n−1−l, the pattern is (−1−ω, θ) -/
  R1 : ∀ l, l < 2 * m - 1 → 1 ≤ l →
    Φ.w (3 * (2 * m - 1 - l) % m) (3 * (2 * m - 1 - l) / m)
      = -1 - Φ.w (3 * l % m) (3 * l / m) ∧
    Φ.t (3 * (2 * m - 1 - l) % m) (3 * (2 * m - 1 - l) / m) = Φ.t (3 * l % m) (3 * l / m)
  /-- (R2) no b-collision between two distinct rows -/
  R2b : ∀ l, l < 2 * m - 1 → 1 ≤ l → ∀ l', l' < 2 * m - 1 → 1 ≤ l' →
    Near m 15 (3 * l % m) (3 * l' % m) →
    colB m Φ (3 * l % m) (3 * l / m) (3 * l' % m) (3 * l' / m) → l = l'
  /-- (R2) no δ-collision -/
  R2d : ∀ l, l < 2 * m - 1 → 1 ≤ l → ∀ l', l' < 2 * m - 1 → 1 ≤ l' →
    Near m 30 (3 * l % m) (3 * l' % m) →
    colD m Φ (3 * l % m) (3 * l / m) (3 * l' % m) (3 * l' / m) → l = l'
  /-- (R2) no σ-collision -/
  R2s : ∀ l, l < 2 * m - 1 → 1 ≤ l → ∀ l', l' < 2 * m - 1 → 1 ≤ l' →
    Near m 10 (3 * l % m) (3 * l' % m) →
    colS m Φ (3 * l % m) (3 * l / m) (3 * l' % m) (3 * l' / m) → l = l'
  /-- a site A exists only in type II, and it is high -/
  sA : ∀ l, l < 2 * m - 1 → 1 ≤ l → SiteA m Φ (3 * l % m) (3 * l / m) →
    I = false ∧ High m (3 * l % m) (3 * l / m)
  /-- a site B exists only in type II, and it is low -/
  sB : ∀ l, l < 2 * m - 1 → 1 ≤ l → SiteB m Φ (3 * l % m) (3 * l / m) →
    I = false ∧ Low m (3 * l % m) (3 * l / m)
  /-- a site C exists only in type I, and it is high -/
  sC : ∀ l, l < 2 * m - 1 → 1 ≤ l → SiteC m Φ (3 * l % m) (3 * l / m) →
    I = true ∧ High m (3 * l % m) (3 * l / m)
  /-- a site D exists only in type I, and it is low -/
  sD : ∀ l, l < 2 * m - 1 → 1 ≤ l → SiteD m Φ (3 * l % m) (3 * l / m) →
    I = true ∧ Low m (3 * l % m) (3 * l / m)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- For a given m and a given pattern, “Φ is good” is checked by computation. -/
instance (m : Nat) (Φ : Pattern) (I : Bool) : Decidable (Good m Φ I) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
     fun h => ⟨h.values, h.R1, h.R2b, h.R2d, h.R2s, h.sA, h.sB, h.sC, h.sD⟩⟩

/-! ## The insertion of a period (Theorem B3) -/

/-- The pattern obtained by inserting twelve columns: up to column a + 11 we
keep Φ, beyond it we shift it by 12. -/
def insertPeriod (a : Nat) (Φ : Pattern) : Pattern where
  w z u := if z ≤ a + 11 then Φ.w z u else Φ.w (z - 12) u
  t z u := if z ≤ a + 11 then Φ.t z u else Φ.t (z - 12) u

/-- A *base band*: a pattern that satisfies the conditions of Lemma B2 and
that has period 12 on columns a to m−3−a (hypotheses (H1) and (H2) of
Theorem B3, with q = 12; (H2) is written 2a + 44 ≤ m).

The article also assumes that m is not a multiple of 3. The Lean proof does
not use it: the hypothesis is therefore not repeated here. -/
structure Base (m : Nat) (Φ : Pattern) (I : Bool) (a : Nat) : Prop where
  odd : m % 2 = 1
  a_min : 16 ≤ a
  wide : 2 * a + 44 ≤ m
  good : Good m Φ I
  period : ∀ z, z < m → a ≤ z → z + a + 15 ≤ m → ∀ u, u < 6 →
    Φ.w (z + 12) u = Φ.w z u ∧ Φ.t (z + 12) u = Φ.t z u

/-- For a given m and a given pattern, “Φ is a base band” is checked by
computation. -/
instance (m : Nat) (Φ : Pattern) (I : Bool) (a : Nat) : Decidable (Base m Φ I a) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun h => ⟨h.odd, h.a_min, h.wide, h.good, h.period⟩⟩

/-- A pattern stored in two lists: the site (z, u) is at index 6z + u. -/
def patternOf (W T : List Int) : Pattern where
  w z u := W.getD (6 * z + u) 0
  t z u := T.getD (6 * z + u) 0

end Queens.EvenOrders.B
