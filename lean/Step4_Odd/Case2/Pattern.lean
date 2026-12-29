/-
# Step 4, case 2 (m = 3k) — The definitions

Section 5 of the article. Here n = 9k with k odd, and m = 3k.

Every row can be written i = y + k·v with 0 ≤ y < k and 0 ≤ v ≤ 8; the pair (y, v)
is the *site* of the row. A *pattern* gives each site an offset ω (−1, 0
or 1) and a remainder θ (0, 1 or 2), and the sequence of the pattern is

    a(i) = −2·(i − ω) + c0 + θ·m   modulo n,      c0 = (m − 3)/2.

This file contains only definitions. They are internal to the proof:
the final theorem (`Theorem.lean`) does not mention them.
-/
import Step4_Odd.Tools

namespace Queens.Case2

/-- A pattern: the offset `w y v` and the remainder `t y v` of the site (y, v). -/
structure Pattern where
  w : Nat → Nat → Int
  t : Nat → Nat → Int

/-- The middle column, y* = (k − 1)/2. We have c0 = 3·y*. -/
def ys (k : Nat) : Nat := (k - 1) / 2

/-- The value of a(l) before reduction modulo n:
c0 + 2ω + 3kθ − 2l, where (ω, θ) is the value of the pattern at the site of row l. -/
def raw (k : Nat) (Φ : Pattern) (l : Nat) : Int :=
  3 * (ys k : Int) + 2 * Φ.w (l % k) (l / k) + 3 * ((k : Int) * Φ.t (l % k) (l / k)) - 2 * (l : Int)

/-- The sequence of the pattern Φ: the defining formula of the article, Section 5. -/
def seq (k : Nat) (Φ : Pattern) (l : Nat) : Nat := (raw k Φ l % (9 * (k : Int))).toNat

/-! ## The collisions (Lemma 4) -/

/-- The sites (y, v) and (y′, v′) are in a-collision. -/
def colA (k : Nat) (Φ : Pattern) (y v y' v' : Nat) : Prop :=
  ((y : Int) = y' + (Φ.w y v - Φ.w y' v') ∧
      (3 * (Φ.t y v - Φ.t y' v') - 2 * ((v : Int) - v')) % 9 = 0) ∨
  ((y : Int) = y' + (Φ.w y v - Φ.w y' v') + k ∧
      (3 * (Φ.t y v - Φ.t y' v') - 2 * ((v : Int) - v' + 1)) % 9 = 0) ∨
  ((y : Int) + k = y' + (Φ.w y v - Φ.w y' v') ∧
      (3 * (Φ.t y v - Φ.t y' v') - 2 * ((v : Int) - v' - 1)) % 9 = 0)

/-- The sites (y, v) and (y′, v′) are in δ-collision. -/
def colD (Φ : Pattern) (y v y' v' : Nat) : Prop :=
  y = y' ∧ Φ.w y v = Φ.w y' v' ∧ (Φ.t y v - (v : Int) - (Φ.t y' v' - (v' : Int))) % 3 = 0

/-- The sites (y, v) and (y′, v′) are in σ-collision. -/
def colS (k : Nat) (Φ : Pattern) (y v y' v' : Nat) : Prop :=
  ((y : Int) = y' + 2 * (Φ.w y v - Φ.w y' v') ∧
      (3 * (Φ.t y v - Φ.t y' v') - ((v : Int) - v')) % 9 = 0) ∨
  ((y : Int) = y' + 2 * (Φ.w y v - Φ.w y' v') + k ∧
      (3 * (Φ.t y v - Φ.t y' v') - ((v : Int) - v' + 1)) % 9 = 0) ∨
  ((y : Int) + k = y' + 2 * (Φ.w y v - Φ.w y' v') ∧
      (3 * (Φ.t y v - Φ.t y' v') - ((v : Int) - v' - 1)) % 9 = 0)

instance (k : Nat) (Φ : Pattern) (y v y' v' : Nat) : Decidable (colA k Φ y v y' v') := by
  unfold colA; infer_instance
instance (Φ : Pattern) (y v y' v' : Nat) : Decidable (colD Φ y v y' v') := by
  unfold colD; infer_instance
instance (k : Nat) (Φ : Pattern) (y v y' v' : Nat) : Decidable (colS k Φ y v y' v') := by
  unfold colS; infer_instance

/-- The two sites are equal, or form one of the two pairs allowed by
(P4′): {(0, 0), (k−2, 8)} and {(1, 0), (k−1, 8)}. -/
def Allowed (k y v y' v' : Nat) : Prop :=
  (y = y' ∧ v = v') ∨
  (y = 0 ∧ v = 0 ∧ y' + 2 = k ∧ v' = 8) ∨ (y' = 0 ∧ v' = 0 ∧ y + 2 = k ∧ v = 8) ∨
  (y = 1 ∧ v = 0 ∧ y' + 1 = k ∧ v' = 8) ∨ (y' = 1 ∧ v' = 0 ∧ y + 1 = k ∧ v = 8)

instance (k y v y' v' : Nat) : Decidable (Allowed k y v y' v') := by
  unfold Allowed; infer_instance

/-! ## Conditions (P1′) to (P6′) of Lemma 5 -/

/-- The pattern Φ satisfies conditions (P1′) to (P6′) for the value k. -/
structure Good (k : Nat) (Φ : Pattern) : Prop where
  /-- the offsets are −1, 0 or 1, and the remainders 0, 1 or 2 -/
  values : ∀ y, y < k → ∀ v, v < 9 →
    (Φ.w y v = -1 ∨ Φ.w y v = 0 ∨ Φ.w y v = 1) ∧ (Φ.t y v = 0 ∨ Φ.t y v = 1 ∨ Φ.t y v = 2)
  /-- (P1′) Φ(0, 0) = (0, 0) and Φ(1, 0) = (1, 2) -/
  P1 : Φ.w 0 0 = 0 ∧ Φ.t 0 0 = 0 ∧ Φ.w 1 0 = 1 ∧ Φ.t 1 0 = 2
  /-- (P2′) Φ(k−1−y, 8−v) = (−ω, −1−θ); modulo 3, −1−θ equals 2−θ -/
  P2 : ∀ y, y < k → ∀ v, v < 9 →
    Φ.w (k - 1 - y) (8 - v) = -Φ.w y v ∧ Φ.t (k - 1 - y) (8 - v) = 2 - Φ.t y v
  /-- (P3′) no a-collision between two distinct sites -/
  P3a : ∀ y, y < k → ∀ v, v < 9 → ∀ y', y' < k → ∀ v', v' < 9 →
    colA k Φ y v y' v' → y = y' ∧ v = v'
  /-- (P3′) no δ-collision between two distinct sites -/
  P3d : ∀ y, y < k → ∀ v, v < 9 → ∀ y', y' < k → ∀ v', v' < 9 →
    colD Φ y v y' v' → y = y' ∧ v = v'
  /-- (P4′) the only σ-collisions are {(0,0), (k−2,8)} and {(1,0), (k−1,8)} -/
  P4 : ∀ y, y < k → ∀ v, v < 9 → ∀ y', y' < k → ∀ v', v' < 9 →
    colS k Φ y v y' v' → Allowed k y v y' v'
  /-- (P5′) no site with y = 2ω − 1 + e·k and v + e ≡ 3θ (mod 9), e = 0 or 1 -/
  P5 : ∀ y, y < k → ∀ v, v < 9 →
    ¬ (((y : Int) = 2 * Φ.w y v - 1 ∧ ((v : Int) - 3 * Φ.t y v) % 9 = 0) ∨
       ((y : Int) = 2 * Φ.w y v - 1 + k ∧ ((v : Int) + 1 - 3 * Φ.t y v) % 9 = 0))
  /-- (P6′) no site (0, v), v ≤ 6, with value (0, v+2 mod 3) -/
  P6a : ∀ v, v < 7 → ¬ (Φ.w 0 v = 0 ∧ (Φ.t 0 v - (v : Int) - 2) % 3 = 0)
  /-- (P6′) no site (1, v), v ≤ 6, with value (1, v mod 3) -/
  P6b : ∀ v, v < 7 → ¬ (Φ.w 1 v = 1 ∧ (Φ.t 1 v - (v : Int)) % 3 = 0)

-- Conditions (P3′) and (P4′) involve four indices at once; Lean must be
-- given a little more time than usual to find out how to check them
-- by computation. This changes nothing in what is checked.
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- For a given k and a given pattern, "Φ is good" is checked by computation. -/
instance (k : Nat) (Φ : Pattern) : Decidable (Good k Φ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
     fun h => ⟨h.values, h.P1, h.P2, h.P3a, h.P3d, h.P4, h.P5, h.P6a, h.P6b⟩⟩

/-! ## The insertion of a period (Theorem 2) -/

/-- The pattern obtained by inserting four columns in the middle: to the left of
y* + 4 we keep Φ, to the right we shift it by 4. -/
def insertPeriod (k : Nat) (Φ : Pattern) : Pattern where
  w y v := if y ≤ ys k + 4 then Φ.w y v else Φ.w (y - 4) v
  t y v := if y ≤ ys k + 4 then Φ.t y v else Φ.t (y - 4) v

/-- A *base sequence*: a pattern that satisfies (P1′) to (P6′) and that has
period 4 on the columns y* − 4 to y* + 4 (hypotheses (H1′) and (H2′) of
Theorem 2, with q = 4 and ℓ = 4). -/
structure Base (k : Nat) (Φ : Pattern) : Prop where
  odd : k % 2 = 1
  k_min : 11 ≤ k
  good : Good k Φ
  period : ∀ y, y < k → ∀ v, v < 9 → ys k ≤ y + 4 → y ≤ ys k →
    Φ.w (y + 4) v = Φ.w y v ∧ Φ.t (y + 4) v = Φ.t y v

/-- For a given k and a given pattern, "Φ is a base sequence" is checked by
computation. -/
instance (k : Nat) (Φ : Pattern) : Decidable (Base k Φ) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩,
     fun h => ⟨h.odd, h.k_min, h.good, h.period⟩⟩

end Queens.Case2
