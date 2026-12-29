/-
# Step 9 — Assembly: the final statement

> For every n ≥ 11 that is not a multiple of 12, the n × n board can be
> coloured with n colours.

This is Corollary 1.10 of the article, the statement aimed at by the whole
project. It is proved here without hypothesis: the 18 × 18 and 30 × 30 boards,
which the texts call "known", are checked in step 8.

This file proves nothing new: it brings together

- the orders that are not multiples of 6 (`NonMultiplesOf6.lean`);
- the orders n ≡ 6 (mod 12), that is, n = 6t with t odd
  (`Step6_Six/TheoremE.lean`).

This is THE file to read for the overall result: a single statement, which
involves only `Colourable` (step 0).
-/
import Step6_Six.TheoremE
import Step9_Assembly.NonMultiplesOf6

namespace Queens

/-- **The final statement.** Every board of order n ≥ 11 that is not a
multiple of 12 is colourable. -/
theorem final_statement (n : Nat) (h11 : 11 ≤ n) (h12 : n % 12 ≠ 0) : Colourable n := by
  by_cases h6 : n % 6 = 0
  · exact Six.colourable_6_mod_12 n (by omega) (by omega)
  · exact colourable_non_multiple_of_6 n h11 h6

/-! ## What the result rests on -/

#print axioms final_statement

end Queens
