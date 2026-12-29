/-
# Step 9 — Assembly: the orders that are not multiples of 6

> The n × n board can be coloured with n colours for every n ≥ 11 that is not
> a multiple of 6.

This is the corollary of the article, Section 7. This file proves nothing new:
it brings together

- the odd orders (`OddOrders.lean`, steps 2, 4, 7 and 8);
- the even orders that are not multiples of 3, from 20 on (steps 3 and 5);
- the 14 × 14 and 16 × 16 boards, checked cell by cell (step 8).

This is THE file to read for the current state of the result: one statement,
which involves only `Colourable` (step 0).
-/
import Step5_Bands.Theorem
import Step8_SmallOrders.Board14
import Step8_SmallOrders.Board16
import Step9_Assembly.OddOrders

namespace Queens

/-- **Theorem.** Every board of order n ≥ 11 that is not a multiple of 6 is
colourable. -/
theorem colourable_non_multiple_of_6 (n : Nat) (h11 : 11 ≤ n) (h6 : n % 6 ≠ 0) :
    Colourable n := by
  by_cases h2 : n % 2 = 1
  · -- n odd
    exact colourable_odd n h2 (by omega) (by omega)
  · -- n even, not a multiple of 3
    by_cases h20 : 20 ≤ n
    · exact EvenOrders.colourable_even_non_multiple_of_3 n (by omega) (by omega) h20
    · rcases (by omega : n = 14 ∨ n = 16) with rfl | rfl
      · exact colourable_14
      · exact colourable_16

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms colourable_non_multiple_of_6

end Queens
