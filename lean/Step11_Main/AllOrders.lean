/-
# Step 11 — All orders from 11 on

> For every n ≥ 11, the n × n board can be coloured with n colours.

This is the "existence" part of Theorem 1.12 of the article. This file
proves nothing new: it brings together

- the orders that are not multiples of 12 (`Step9_Assembly/FinalStatement.lean`);
- the multiples of 12 (`Step10_Twelve/Theorem.lean`).

This is THE file to read for the overall result: a single statement, which
involves only `Colourable` (step 0).
-/
import Step9_Assembly.FinalStatement
import Step10_Twelve.Theorem

namespace Queens

/-- **Theorem.** Every board of order n ≥ 11 is colourable. -/
theorem colourable_from_11 (n : Nat) (h11 : 11 ≤ n) : Colourable n := by
  by_cases h12 : n % 12 = 0
  · exact Six.EvenT.colourable_multiple_of_12 n h12 (by omega)
  · exact final_statement n h11 h12

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms colourable_from_11

end Queens
