/-
# Step 4 — The seventeen small orders

The insertion theorems give an admissible sequence for m ≥ 47 (case 1) and
for m = 3k with k ≥ 11 (case 2). Seventeen orders remain: n = 3m with m
coprime to 6 and 7 ≤ m ≤ 43, and n = 27, 45, 63, 81.

For each of them, `data/small_orders/a<n>.txt` gives a sequence, and Lean checks by
computation that it is admissible, in the exact sense of `Step2_Admissible/Statement.lean`.
-/
import Step4_Odd.Tools
import Step4_Odd.SmallData

namespace Queens.Small

-- Lean must be given a little more time than usual to find out how to
-- check the thirteen hypotheses by computation. This changes nothing in
-- what is checked.
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- For given W, n and a given sequence, "a is admissible" is checked by
computation: each of the thirteen hypotheses concerns a finite number of rows. -/
instance (W n : Nat) (a : Nat → Nat) : Decidable (Admissible W n a) :=
  decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ =>
      ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩,
     fun h => ⟨h.order, h.W_odd, h.W_min, h.perm_lt, h.perm_inj, h.A1_a0, h.A1_a1,
      h.A1_sym, h.A2, h.A3_collisions, h.A3_excluded, h.A4_one, h.A4_two⟩⟩

/-- A list viewed as a sequence: `entry s l` is the term of index `l`. -/
def entry (s : List Nat) (l : Nat) : Nat := s.getD l 0

theorem admissible_21 : Admissible 7 21 (entry s21) := by decide +kernel
theorem admissible_27 : Admissible 9 27 (entry s27) := by decide +kernel
theorem admissible_33 : Admissible 11 33 (entry s33) := by decide +kernel
theorem admissible_39 : Admissible 13 39 (entry s39) := by decide +kernel
theorem admissible_45 : Admissible 15 45 (entry s45) := by decide +kernel
theorem admissible_51 : Admissible 17 51 (entry s51) := by decide +kernel
theorem admissible_57 : Admissible 19 57 (entry s57) := by decide +kernel
theorem admissible_63 : Admissible 21 63 (entry s63) := by decide +kernel
theorem admissible_69 : Admissible 23 69 (entry s69) := by decide +kernel
theorem admissible_75 : Admissible 25 75 (entry s75) := by decide +kernel
theorem admissible_81 : Admissible 27 81 (entry s81) := by decide +kernel
theorem admissible_87 : Admissible 29 87 (entry s87) := by decide +kernel
theorem admissible_93 : Admissible 31 93 (entry s93) := by decide +kernel
theorem admissible_105 : Admissible 35 105 (entry s105) := by decide +kernel
theorem admissible_111 : Admissible 37 111 (entry s111) := by decide +kernel
theorem admissible_123 : Admissible 41 123 (entry s123) := by decide +kernel
theorem admissible_129 : Admissible 43 129 (entry s129) := by decide +kernel

end Queens.Small
