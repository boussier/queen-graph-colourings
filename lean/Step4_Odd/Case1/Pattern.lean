/-
# Step 4, case 1 (m coprime to 3) — The definitions

Section 5 of the article. Here n = 3m with m odd and not a multiple of 3.

The *site* of row i is (z, r) = (3i mod m, i mod 3). A *pattern* gives
each site an offset ω (−1, 0 or 1) and a remainder α (0, 1 or 2), and the sequence
of the pattern is the unique a(i) between 0 and n−1 such that

    a(i) ≡ −2·(i − ω) + c0  (mod m)     and     a(i) ≡ α  (mod 3),

with c0 = (m − 3)/2.

This file contains only definitions. They are internal to the proof:
the final theorem (`Theorem.lean`) does not mention them.
-/
import Step4_Odd.Tools

namespace Queens.Case1

/-- A pattern: the offset `w z r` and the remainder `al z r` of the site (z, r). -/
structure Pattern where
  w : Nat → Nat → Int
  al : Nat → Nat → Int

/-- The fixed point of the symmetry, z* = (m − 3)/2. It is also c0. -/
def zs (m : Nat) : Nat := (m - 3) / 2

/-- The remainder of a(l) modulo m, between 0 and m−1: c0 + 2ω − 2l modulo m. -/
def restM (m : Nat) (Φ : Pattern) (l : Nat) : Int :=
  ((zs m : Int) + 2 * Φ.w (3 * l % m) (l % 3) - 2 * (l : Int)) % (m : Int)

/-- The sequence of the pattern Φ: among u, u + m, u + 2m (where u is the remainder
modulo m), the one that is congruent to α modulo 3. -/
def seq (m : Nat) (Φ : Pattern) (l : Nat) : Nat :=
  (if restM m Φ l % 3 = Φ.al (3 * l % m) (l % 3) then restM m Φ l
   else if (restM m Φ l + m) % 3 = Φ.al (3 * l % m) (l % 3) then restM m Φ l + m
   else restM m Φ l + 2 * m).toNat

/-! ## The collisions (Lemma 1) -/

/-- The sites (z, r) and (z′, r′) are in a-collision. -/
def colA (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Prop :=
  ((z : Int) = z' + 3 * (Φ.w z r - Φ.w z' r') ∨
   (z : Int) = z' + 3 * (Φ.w z r - Φ.w z' r') + m ∨
   (z : Int) + m = z' + 3 * (Φ.w z r - Φ.w z' r')) ∧
  Φ.al z r = Φ.al z' r'

/-- The sites (z, r) and (z′, r′) are in δ-collision. -/
def colD (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Prop :=
  ((z : Int) = z' + 2 * (Φ.w z r - Φ.w z' r') ∨
   (z : Int) = z' + 2 * (Φ.w z r - Φ.w z' r') + m ∨
   (z : Int) + m = z' + 2 * (Φ.w z r - Φ.w z' r')) ∧
  (Φ.al z r - (r : Int) - (Φ.al z' r' - (r' : Int))) % 3 = 0

/-- The sites (z, r) and (z′, r′) are in σ-collision. -/
def colS (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Prop :=
  ((z : Int) = z' + 6 * (Φ.w z r - Φ.w z' r') ∨
   (z : Int) = z' + 6 * (Φ.w z r - Φ.w z' r') + m ∨
   (z : Int) + m = z' + 6 * (Φ.w z r - Φ.w z' r')) ∧
  (Φ.al z r + (r : Int) - (Φ.al z' r' + (r' : Int))) % 3 = 0

instance (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Decidable (colA m Φ z r z' r') := by
  unfold colA; infer_instance
instance (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Decidable (colD m Φ z r z' r') := by
  unfold colD; infer_instance
instance (m : Nat) (Φ : Pattern) (z r z' r' : Nat) : Decidable (colS m Φ z r z' r') := by
  unfold colS; infer_instance

/-- The two sites are equal, or form one of the two pairs allowed by
(P4): {(0, 0), (m−6, 1)} and {(3, 1), (m−3, 2)}. -/
def Allowed (m z r z' r' : Nat) : Prop :=
  (z = z' ∧ r = r') ∨
  (z = 0 ∧ r = 0 ∧ z' + 6 = m ∧ r' = 1) ∨ (z' = 0 ∧ r' = 0 ∧ z + 6 = m ∧ r = 1) ∨
  (z = 3 ∧ r = 1 ∧ z' + 3 = m ∧ r' = 2) ∨ (z' = 3 ∧ r' = 1 ∧ z + 3 = m ∧ r = 2)

instance (m z r z' r' : Nat) : Decidable (Allowed m z r z' r') := by
  unfold Allowed; infer_instance

/-- The abscissae z and z′ are at distance at most p, modulo m. Two sites in
collision are always close (p = 6, 4 or 12 depending on the collision):
conditions (P3) and (P4) therefore only look at close sites, which
shortens their verification by computation considerably. -/
def Near (m p z z' : Nat) : Prop :=
  (z ≤ z' + p ∧ z' ≤ z + p) ∨ z + m ≤ z' + p ∨ z' + m ≤ z + p

instance (m p z z' : Nat) : Decidable (Near m p z z') := by
  unfold Near; infer_instance

/-- The sites (z, r) and (z′, r′) are exchanged by the symmetry of (P2):
z′ ≡ −3 − z (mod m). -/
def Mirror (m z z' : Nat) : Prop := z + z' + 3 = m ∨ z + z' + 3 = 2 * m

instance (m z z' : Nat) : Decidable (Mirror m z z') := by
  unfold Mirror; infer_instance

/-! ## Conditions (P1) to (P6) of Lemma 2 -/

/-- The pattern Φ satisfies conditions (P1) to (P6) for the value m. -/
structure Good (m : Nat) (Φ : Pattern) : Prop where
  /-- the offsets are −1, 0 or 1, and the remainders 0, 1 or 2 -/
  values : ∀ z, z < m → ∀ r, r < 3 →
    (Φ.w z r = -1 ∨ Φ.w z r = 0 ∨ Φ.w z r = 1) ∧ (Φ.al z r = 0 ∨ Φ.al z r = 1 ∨ Φ.al z r = 2)
  /-- (P1) Φ(0, 0) = (0, −m mod 3) and Φ(3, 1) = (1, m mod 3) -/
  P1 : Φ.w 0 0 = 0 ∧ (Φ.al 0 0 + m) % 3 = 0 ∧ Φ.w 3 1 = 1 ∧ (Φ.al 3 1 - m) % 3 = 0
  /-- (P2) Φ(−3−z, 2−r) = (−ω, 2−α) -/
  P2 : ∀ z, z < m → ∀ r, r < 3 → ∀ z', z' < m → Mirror m z z' →
    Φ.w z' (2 - r) = -Φ.w z r ∧ Φ.al z' (2 - r) = 2 - Φ.al z r
  /-- (P3) no a-collision between two distinct sites -/
  P3a : ∀ z, z < m → ∀ r, r < 3 → ∀ z', z' < m → Near m 6 z z' → ∀ r', r' < 3 →
    colA m Φ z r z' r' → z = z' ∧ r = r'
  /-- (P3) no δ-collision between two distinct sites -/
  P3d : ∀ z, z < m → ∀ r, r < 3 → ∀ z', z' < m → Near m 4 z z' → ∀ r', r' < 3 →
    colD m Φ z r z' r' → z = z' ∧ r = r'
  /-- (P4) the only σ-collisions are {(0,0), (−6,1)} and {(3,1), (−3,2)} -/
  P4 : ∀ z, z < m → ∀ r, r < 3 → ∀ z', z' < m → Near m 12 z z' → ∀ r', r' < 3 →
    colS m Φ z r z' r' → Allowed m z r z' r'
  /-- (P5) no site with z ≡ 6ω − 3 (mod m) and α + r ≡ 1 − m (mod 3) -/
  P5 : ∀ z, z < m → ∀ r, r < 3 →
    ¬ (((z : Int) = 6 * Φ.w z r - 3 ∨ (z : Int) = 6 * Φ.w z r - 3 + m) ∧
       (Φ.al z r + (r : Int) + m - 1) % 3 = 0)
  /-- (P6) if z ≡ 2ω (mod m) and α − r ≡ m (mod 3), the row is ≥ 2m + 1 -/
  P6a : ∀ l, l < 3 * m →
    (((3 * l % m : Nat) : Int) = 2 * Φ.w (3 * l % m) (l % 3) ∨
     ((3 * l % m : Nat) : Int) = 2 * Φ.w (3 * l % m) (l % 3) + m) ∧
    (Φ.al (3 * l % m) (l % 3) - ((l % 3 : Nat) : Int) - m) % 3 = 0 → 2 * m + 1 ≤ l
  /-- (P6) if z ≡ 2ω + 1 (mod m) and α − r ≡ −m − 1 (mod 3), the row is ≥ 2m + 2 -/
  P6b : ∀ l, l < 3 * m →
    (((3 * l % m : Nat) : Int) = 2 * Φ.w (3 * l % m) (l % 3) + 1 ∨
     ((3 * l % m : Nat) : Int) = 2 * Φ.w (3 * l % m) (l % 3) + 1 + m) ∧
    (Φ.al (3 * l % m) (l % 3) - ((l % 3 : Nat) : Int) + m + 1) % 3 = 0 → 2 * m + 2 ≤ l

-- Conditions (P3) and (P4) involve four indices at once; Lean must be
-- given a little more time than usual to find out how to check them
-- by computation. This changes nothing in what is checked.
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- For a given m and a given pattern, "Φ is good" is checked by computation. -/
instance (m : Nat) (Φ : Pattern) : Decidable (Good m Φ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
     fun h => ⟨h.values, h.P1, h.P2, h.P3a, h.P3d, h.P4, h.P5, h.P6a, h.P6b⟩⟩

/-! ## The insertion of a period (Theorem 1) -/

/-- The pattern obtained by inserting eighteen columns in the middle: to the left of
z* + 15 we keep Φ, to the right we shift it by 18. -/
def insertPeriod (m : Nat) (Φ : Pattern) : Pattern where
  w z r := if z ≤ zs m + 15 then Φ.w z r else Φ.w (z - 18) r
  al z r := if z ≤ zs m + 15 then Φ.al z r else Φ.al (z - 18) r

/-- A *base sequence*: a pattern that satisfies (P1) to (P6) and that has
period 18 on the columns z* − 15 to z* + 15 (hypotheses (H1), (H2), (H3) of
Theorem 1, with q = 18 and ℓ = 15; (H3) then reads m ≥ 41). -/
structure Base (m : Nat) (Φ : Pattern) : Prop where
  odd : m % 2 = 1
  coprime_to_3 : m % 3 ≠ 0
  m_min : 41 ≤ m
  good : Good m Φ
  period : ∀ z, z < m → ∀ r, r < 3 → zs m ≤ z + 15 → z + 3 ≤ zs m →
    Φ.w (z + 18) r = Φ.w z r ∧ Φ.al (z + 18) r = Φ.al z r

/-- For a given m and a given pattern, "Φ is a base sequence" is checked by
computation. -/
instance (m : Nat) (Φ : Pattern) : Decidable (Base m Φ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
     fun h => ⟨h.odd, h.coprime_to_3, h.m_min, h.good, h.period⟩⟩

/-- A pattern stored in two lists: the site (z, r) is at index 3z + r. -/
def patternOf (W A : List Int) : Pattern where
  w z r := W.getD (3 * z + r) 0
  al z r := A.getD (3 * z + r) 0

end Queens.Case1
