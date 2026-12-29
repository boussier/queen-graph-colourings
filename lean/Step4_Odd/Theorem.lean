/-
# Step 4 — Theorem T: all odd orders that are multiples of 3

This is the file to review for this step. The statements involve only
`Admissible` (step 2, `Step2_Admissible/Statement.lean`) and `Colourable` (step 0,
`Step0_Definitions/Colouring.lean`): none of the definitions introduced
for the proof (patterns, sites, collisions…) appears in them.

Source: the article, Section 5, Theorem T and its corollary.
-/
import Step2_Admissible.Theorem
import Step4_Odd.Case1.Bases
import Step4_Odd.Case2.Bases
import Step4_Odd.SmallOrders

namespace Queens

/--
**Theorem T (existence).** For every odd m ≥ 7, there exists an admissible
sequence for n = 3m.
-/
theorem theorem_T (m : Nat) (h2 : m % 2 = 1) (h7 : 7 ≤ m) :
    ∃ a : Nat → Nat, Admissible m (3 * m) a := by
  by_cases h3 : m % 3 = 0
  · -- case 2: m = 3k
    obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
    by_cases hk : 11 ≤ k
    · obtain ⟨a, ha⟩ := Case2.exists_admissible k (by omega) hk
      have e : 3 * (3 * k) = 9 * k := by omega
      rw [e]
      exact ⟨a, ha⟩
    · rcases (by omega : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9) with rfl | rfl | rfl | rfl
      · exact ⟨_, Small.admissible_27⟩
      · exact ⟨_, Small.admissible_45⟩
      · exact ⟨_, Small.admissible_63⟩
      · exact ⟨_, Small.admissible_81⟩
  · -- case 1: m not a multiple of 3
    by_cases h47 : 47 ≤ m
    · exact Case1.exists_admissible m h2 h3 h47
    · rcases (by omega : m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨ m = 23 ∨ m = 25 ∨
          m = 29 ∨ m = 31 ∨ m = 35 ∨ m = 37 ∨ m = 41 ∨ m = 43) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, Small.admissible_21⟩
      · exact ⟨_, Small.admissible_33⟩
      · exact ⟨_, Small.admissible_39⟩
      · exact ⟨_, Small.admissible_51⟩
      · exact ⟨_, Small.admissible_57⟩
      · exact ⟨_, Small.admissible_69⟩
      · exact ⟨_, Small.admissible_75⟩
      · exact ⟨_, Small.admissible_87⟩
      · exact ⟨_, Small.admissible_93⟩
      · exact ⟨_, Small.admissible_105⟩
      · exact ⟨_, Small.admissible_111⟩
      · exact ⟨_, Small.admissible_123⟩
      · exact ⟨_, Small.admissible_129⟩

/--
**Proposition 0.** There is no admissible sequence for n = 9, nor for n = 15.
-/
theorem proposition_0 : (¬ ∃ a : Nat → Nat, Admissible 3 9 a) ∧ (¬ ∃ a : Nat → Nat, Admissible 5 15 a) :=
  ⟨no_admissible_9, no_admissible_15⟩

/--
**Theorem T.** Let m ≥ 3 be odd. There exists an admissible sequence for n = 3m
if and only if m ≥ 7.
-/
theorem theorem_T_iff (m : Nat) (h2 : m % 2 = 1) (h3 : 3 ≤ m) :
    (∃ a : Nat → Nat, Admissible m (3 * m) a) ↔ 7 ≤ m := by
  constructor
  · intro h
    by_contra hc
    rcases (by omega : m = 3 ∨ m = 5) with rfl | rfl
    · exact no_admissible_9 h
    · exact no_admissible_15 h
  · exact theorem_T m h2

/--
**Corollary.** For every odd m ≥ 7, the 3m × 3m board can be coloured with 3m
colours.
-/
theorem colourable_odd_multiple_of_3 (m : Nat) (h2 : m % 2 = 1) (h7 : 7 ≤ m) :
    Colourable (3 * m) := by
  obtain ⟨a, ha⟩ := theorem_T m h2 h7
  exact colourable_of_admissible ha

/-- The same thing, stated with n: the n × n board can be coloured with n colours
for every odd n that is a multiple of 3, from 21 on. -/
theorem colourable_odd_multiple_of_3' (n : Nat) (h2 : n % 2 = 1) (h3 : n % 3 = 0)
    (h21 : 21 ≤ n) : Colourable n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
  exact colourable_odd_multiple_of_3 m (by omega) (by omega)

/-! ## What the proof relies on -/

#print axioms theorem_T
#print axioms colourable_odd_multiple_of_3

end Queens
