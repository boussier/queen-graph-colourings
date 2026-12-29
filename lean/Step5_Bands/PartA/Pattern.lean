/-
# Step 5, part A (n = 4M) — The definitions

The article, Section 7.2. Here n = 4M, where M is not a multiple of 3.

The *site* of row l is (z, u), where 2l = z + M·u, 0 ≤ z < M, 0 ≤ u ≤ 7:
z = 2l mod M and u = 2l div M. A *pattern* gives each site an offset ω
(−2, −1, 0 or 1) and a bit θ (0 or 1), and the band of the pattern is the
unique b(l) between 0 and n−1 such that

    3·(b(l) + 1) ≡ l − ω + 2M·θ   (mod 4M).

This file contains only definitions. They are internal to the proof: the
final theorem (`Theorem.lean`) does not mention them.
-/
import Step4_Odd.Tools
import Step5_Bands.LemmaS

namespace Queens.EvenOrders.A

/-- A pattern: the offset `w z u` and the bit `t z u` of the site (z, u). -/
structure Pattern where
  w : Nat → Nat → Int
  t : Nat → Nat → Int

/-- The right-hand side: l − ω + 2M·θ. -/
def raw (M : Nat) (Φ : Pattern) (l : Nat) : Int :=
  (l : Int) - Φ.w (2 * l % M) (2 * l / M) + 2 * ((M : Int) * Φ.t (2 * l % M) (2 * l / M))

/-- The third of x modulo N (N not a multiple of 3): the integer y between 0
and N−1 such that 3y ≡ x. Among r, r + N, r + 2N (where r is the remainder of
x), the one that is a multiple of 3 is divided by 3. -/
def third (N x : Int) : Int :=
  if x % N % 3 = 0 then x % N / 3
  else if (x % N + N) % 3 = 0 then (x % N + N) / 3
  else (x % N + 2 * N) / 3

/-- The band of the pattern Φ: b(l) + 1 is the third of l − ω + 2M·θ modulo 4M. -/
def band (M : Nat) (Φ : Pattern) (l : Nat) : Nat :=
  ((third (4 * (M : Int)) (raw M Φ l) + 4 * (M : Int) - 1) % (4 * (M : Int))).toNat

/-! ## The collisions (Lemma A1)

With d = ω − ω′ and Θ = θ − θ′. The three cases of each definition are
c = 0, c = 1, c = −1 of the article.
-/

/-- The sites (z, u) and (z′, u′) are in b-collision. -/
def colB (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') ∧
    ((u : Int) - u' + 4 * (Φ.t z u - Φ.t z' u')) % 8 = 0) ∨
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') - M ∧
    ((u : Int) - u' + 4 * (Φ.t z u - Φ.t z' u') - 1) % 8 = 0) ∨
  ((z : Int) - z' = 2 * (Φ.w z u - Φ.w z' u') + M ∧
    ((u : Int) - u' + 4 * (Φ.t z u - Φ.t z' u') + 1) % 8 = 0)

/-- The sites (z, u) and (z′, u′) are in δ-collision. -/
def colD (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  ((z : Int) - z' = -(Φ.w z u - Φ.w z' u') ∧
    ((u : Int) - u' - 2 * (Φ.t z u - Φ.t z' u')) % 4 = 0) ∨
  ((z : Int) - z' = -(Φ.w z u - Φ.w z' u') - M ∧
    ((u : Int) - u' - 2 * (Φ.t z u - Φ.t z' u') - 1) % 4 = 0) ∨
  ((z : Int) - z' = -(Φ.w z u - Φ.w z' u') + M ∧
    ((u : Int) - u' - 2 * (Φ.t z u - Φ.t z' u') + 1) % 4 = 0)

/-- The sites (z, u) and (z′, u′) are in σ-collision. -/
def colS (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Prop :=
  (2 * ((z : Int) - z') = Φ.w z u - Φ.w z' u' ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u')) % 2 = 0) ∨
  (2 * ((z : Int) - z') = Φ.w z u - Φ.w z' u' - 2 * M ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u') - 1) % 2 = 0) ∨
  (2 * ((z : Int) - z') = Φ.w z u - Φ.w z' u' + 2 * M ∧
    ((u : Int) - u' + (Φ.t z u - Φ.t z' u') + 1) % 2 = 0)

instance (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colB M Φ z u z' u') := by
  unfold colB; infer_instance
instance (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colD M Φ z u z' u') := by
  unfold colD; infer_instance
instance (M : Nat) (Φ : Pattern) (z u z' u' : Nat) : Decidable (colS M Φ z u z' u') := by
  unfold colS; infer_instance

/-- The abscissas z and z′ are at distance at most p, modulo M (directly,
or across the seam between M−1 and 0). Two sites in collision are always
near each other. -/
def Near (M p z z' : Nat) : Prop :=
  (z ≤ z' + p ∧ z' ≤ z + p) ∨ z + M ≤ z' + p ∨ z' + M ≤ z + p

instance (M p z z' : Nat) : Decidable (Near M p z z') := by
  unfold Near; infer_instance

/-! ## The sites A, B, C, D (Lemma A2) -/

def SiteA (Φ : Pattern) (z u : Nat) : Prop :=
  ((z = 0 ∧ Φ.w z u = 0) ∨ (z = 2 ∧ Φ.w z u = -2)) ∧ ((u : Int) - 2 * Φ.t z u) % 4 = 0

def SiteB (M : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z + 1 = M ∧ Φ.w z u = 1) ∨ (z + 2 = M ∧ Φ.w z u = -1)) ∧ ((u : Int) - Φ.t z u) % 2 = 0

def SiteC (M : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  (z = 0 ∧ Φ.w z u = 0 ∧ ((u : Int) - Φ.t z u) % 2 = 0) ∨
  (z + 1 = M ∧ Φ.w z u = -2 ∧ ((u : Int) - Φ.t z u - 1) % 2 = 0)

def SiteD (M : Nat) (Φ : Pattern) (z u : Nat) : Prop :=
  ((z + 2 = M ∧ Φ.w z u = -1) ∨ (z + 4 = M ∧ Φ.w z u = 1)) ∧
  ((u : Int) - 2 * Φ.t z u - 1) % 4 = 0

/-- A high site: its row l satisfies 2l ≥ 3h. -/
def High (u : Nat) : Prop := 6 ≤ u

/-- A low site: its row l satisfies 2l + 2 ≤ h. -/
def Low (M z u : Nat) : Prop := u = 0 ∨ (u = 1 ∧ z + 2 ≤ M)

instance (Φ : Pattern) (z u : Nat) : Decidable (SiteA Φ z u) := by unfold SiteA; infer_instance
instance (M : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteB M Φ z u) := by
  unfold SiteB; infer_instance
instance (M : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteC M Φ z u) := by
  unfold SiteC; infer_instance
instance (M : Nat) (Φ : Pattern) (z u : Nat) : Decidable (SiteD M Φ z u) := by
  unfold SiteD; infer_instance
instance (u : Nat) : Decidable (High u) := by unfold High; infer_instance
instance (M z u : Nat) : Decidable (Low M z u) := by unfold Low; infer_instance

/-! ## The conditions (R1) to (R4) of Lemma A2

They are written row by row: “for every row l of the band” is written
`l < 4 * M - 1` and `1 ≤ l`, and the site of row l is
`(2 * l % M, 2 * l / M)`.

The Boolean `I` gives the type: `true` for type I (no site A and no site B,
the sites C high, the sites D low), `false` for type II (no site C and no
site D, the sites A high, the sites B low).
-/

/-- The pattern Φ satisfies the conditions of Lemma A2 for the order M. -/
structure Good (M : Nat) (Φ : Pattern) (I : Bool) : Prop where
  /-- the offsets are −2, −1, 0 or 1, and the bits 0 or 1 -/
  values : ∀ l, l < 4 * M - 1 → 1 ≤ l →
    (Φ.w (2 * l % M) (2 * l / M) = -2 ∨ Φ.w (2 * l % M) (2 * l / M) = -1 ∨
     Φ.w (2 * l % M) (2 * l / M) = 0 ∨ Φ.w (2 * l % M) (2 * l / M) = 1) ∧
    (Φ.t (2 * l % M) (2 * l / M) = 0 ∨ Φ.t (2 * l % M) (2 * l / M) = 1)
  /-- (R1) at the site of row n−1−l, the pattern is (−1−ω, θ) -/
  R1 : ∀ l, l < 4 * M - 1 → 1 ≤ l →
    Φ.w (2 * (4 * M - 1 - l) % M) (2 * (4 * M - 1 - l) / M)
      = -1 - Φ.w (2 * l % M) (2 * l / M) ∧
    Φ.t (2 * (4 * M - 1 - l) % M) (2 * (4 * M - 1 - l) / M) = Φ.t (2 * l % M) (2 * l / M)
  /-- (R2) no b-collision between two distinct rows -/
  R2b : ∀ l, l < 4 * M - 1 → 1 ≤ l → ∀ l', l' < 4 * M - 1 → 1 ≤ l' →
    Near M 6 (2 * l % M) (2 * l' % M) →
    colB M Φ (2 * l % M) (2 * l / M) (2 * l' % M) (2 * l' / M) → l = l'
  /-- (R2) no δ-collision -/
  R2d : ∀ l, l < 4 * M - 1 → 1 ≤ l → ∀ l', l' < 4 * M - 1 → 1 ≤ l' →
    Near M 3 (2 * l % M) (2 * l' % M) →
    colD M Φ (2 * l % M) (2 * l / M) (2 * l' % M) (2 * l' / M) → l = l'
  /-- (R2) no σ-collision -/
  R2s : ∀ l, l < 4 * M - 1 → 1 ≤ l → ∀ l', l' < 4 * M - 1 → 1 ≤ l' →
    Near M 2 (2 * l % M) (2 * l' % M) →
    colS M Φ (2 * l % M) (2 * l / M) (2 * l' % M) (2 * l' / M) → l = l'
  /-- a site A exists only in type II, and it is high -/
  sA : ∀ l, l < 4 * M - 1 → 1 ≤ l → SiteA Φ (2 * l % M) (2 * l / M) →
    I = false ∧ High (2 * l / M)
  /-- a site B exists only in type II, and it is low -/
  sB : ∀ l, l < 4 * M - 1 → 1 ≤ l → SiteB M Φ (2 * l % M) (2 * l / M) →
    I = false ∧ Low M (2 * l % M) (2 * l / M)
  /-- a site C exists only in type I, and it is high -/
  sC : ∀ l, l < 4 * M - 1 → 1 ≤ l → SiteC M Φ (2 * l % M) (2 * l / M) →
    I = true ∧ High (2 * l / M)
  /-- a site D exists only in type I, and it is low -/
  sD : ∀ l, l < 4 * M - 1 → 1 ≤ l → SiteD M Φ (2 * l % M) (2 * l / M) →
    I = true ∧ Low M (2 * l % M) (2 * l / M)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- For a given M and a given pattern, “Φ is good” is checked by computation. -/
instance (M : Nat) (Φ : Pattern) (I : Bool) : Decidable (Good M Φ I) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
     fun h => ⟨h.values, h.R1, h.R2b, h.R2d, h.R2s, h.sA, h.sB, h.sC, h.sD⟩⟩

/-! ## The insertion of a period (Theorem A3) -/

/-- The pattern obtained by inserting six columns: up to column a + 5 we
keep Φ, beyond it we shift it by 6. -/
def insertPeriod (a : Nat) (Φ : Pattern) : Pattern where
  w z u := if z ≤ a + 5 then Φ.w z u else Φ.w (z - 6) u
  t z u := if z ≤ a + 5 then Φ.t z u else Φ.t (z - 6) u

/-- A *base band*: a pattern that satisfies the conditions of Lemma A2 and
that has period 6 on columns a to M−2−a (hypotheses (H1) and (H2) of
Theorem A3, with q = 6; (H2) is written 2a + 13 ≤ M). -/
structure Base (M : Nat) (Φ : Pattern) (I : Bool) (a : Nat) : Prop where
  non_multiple_of_3 : M % 3 ≠ 0
  a_min : 3 ≤ a
  wide : 2 * a + 13 ≤ M
  good : Good M Φ I
  period : ∀ z, z < M → a ≤ z → z + a + 8 ≤ M → ∀ u, u < 8 →
    Φ.w (z + 6) u = Φ.w z u ∧ Φ.t (z + 6) u = Φ.t z u

/-- For a given M and a given pattern, “Φ is a base band” is checked by
computation. -/
instance (M : Nat) (Φ : Pattern) (I : Bool) (a : Nat) : Decidable (Base M Φ I a) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun h => ⟨h.non_multiple_of_3, h.a_min, h.wide, h.good, h.period⟩⟩

/-- A pattern stored in two lists: the site (z, u) is at index 8z + u. -/
def patternOf (W T : List Int) : Pattern where
  w z u := W.getD (8 * z + u) 0
  t z u := T.getD (8 * z + u) 0

end Queens.EvenOrders.A
