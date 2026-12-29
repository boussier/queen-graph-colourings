/-
# Step 5 — Checks: Lean's bands are those of the search programs

Lean inserts the periods one at a time; the article (Section 7) and the search
programs (not in this repository) insert them all at once, by another formula.
This file checks, for six orders, that the two procedures give exactly the
same band.

These checks are not needed for Theorem P.
-/
import Step5_Bands.PartA.Bases
import Step5_Bands.PartB.Bases
import Step5_Bands.ExampleData

namespace Queens.EvenOrders.Examples

/-! ## Part A (n = 4M) -/

/-- n = 100 = 4 × 25: the base M = 19, one period inserted. -/
theorem example_100 : ∀ l, l < 99 → 1 ≤ l →
    A.band 25 (A.insertPeriod 3 A.Φ19) l = b100.getD (l - 1) 0 := by decide +kernel

/-- n = 124 = 4 × 31: the base M = 19, two periods inserted. -/
theorem example_124 : ∀ l, l < 123 → 1 ≤ l →
    A.band 31 (A.insertPeriod 3 (A.insertPeriod 3 A.Φ19)) l = b124.getD (l - 1) 0 := by decide +kernel

/-- n = 112 = 4 × 28: the base M = 22, one period inserted. -/
theorem example_112 : ∀ l, l < 111 → 1 ≤ l →
    A.band 28 (A.insertPeriod 3 A.Φ22) l = b112.getD (l - 1) 0 := by decide +kernel

/-! ## Part B (n = 2m) -/

/-- n = 190 = 2 × 95: the base m = 83, one period inserted. -/
theorem example_190 : ∀ l, l < 189 → 1 ≤ l →
    B.band 95 (B.insertPeriod 19 B.Φ83) l = b190.getD (l - 1) 0 := by decide +kernel

/-- n = 202 = 2 × 101: the base m = 89 (type II), one period inserted. -/
theorem example_202 : ∀ l, l < 201 → 1 ≤ l →
    B.band 101 (B.insertPeriod 17 B.Φ89) l = b202.getD (l - 1) 0 := by decide +kernel

/-- n = 214 = 2 × 107: the base m = 83, two periods inserted. -/
theorem example_214 : ∀ l, l < 213 → 1 ≤ l →
    B.band 107 (B.insertPeriod 19 (B.insertPeriod 19 B.Φ83)) l = b214.getD (l - 1) 0 := by decide +kernel

/-! ## The hypotheses do not always hold -/

/-- The pattern of the base M = 19 is not a base band for M = 22. -/
theorem pattern_19_rejected_for_22 : ¬ A.Base 22 A.Φ19 true 3 := by decide +kernel

/-- The base m = 89 is of type II: it is rejected as a base of type I. -/
theorem base_89_not_of_type_I : ¬ B.Base 89 B.Φ89 true 17 := by decide +kernel

end Queens.EvenOrders.Examples
