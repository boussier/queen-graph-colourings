/-
# Step 4 — The Lean sequences are those of the search programs

Theorem T only says that an admissible sequence exists. This file checks in
addition that the construction followed by Lean is indeed that of the article,
Section 5: for four orders, the sequence obtained by inserting one or two
periods into a base pattern is, term by term, the one given by the search
programs (not in this repository).

| order | case | base pattern | inserted periods |
|---|---|---|---|
| 135 = 9 × 15 | 2 | k = 11 | 1 |
| 171 = 9 × 19 | 2 | k = 11 | 2 |
| 195 = 3 × 65 | 1 | m = 47 | 1 |
| 249 = 3 × 83 | 1 | m = 47 | 2 |

It also checks that "being a base sequence" does not always hold: the
pattern of k = 11 is not one for k = 13.

These checks are not used in the proof.
-/
import Step4_Odd.Case1.Bases
import Step4_Odd.Case2.Bases
import Step4_Odd.ExampleData

namespace Queens.Examples

theorem example_135 :
    ∀ l, l < 135 → Case2.seq 15 (Case2.insertPeriod 11 Case2.Φ11) l = a135.getD l 0 := by
  decide +kernel

theorem example_171 :
    ∀ l, l < 171 →
      Case2.seq 19 (Case2.insertPeriod 15 (Case2.insertPeriod 11 Case2.Φ11)) l = a171.getD l 0 := by
  decide +kernel

theorem example_195 :
    ∀ l, l < 195 → Case1.seq 65 (Case1.insertPeriod 47 Case1.Φ47) l = a195.getD l 0 := by
  decide +kernel

theorem example_249 :
    ∀ l, l < 249 →
      Case1.seq 83 (Case1.insertPeriod 65 (Case1.insertPeriod 47 Case1.Φ47)) l = a249.getD l 0 := by
  decide +kernel

/-- An arbitrary pattern is not a base sequence: that of k = 11, read as
a pattern for k = 13, is rejected. -/
theorem pattern_11_rejected_for_13 : ¬ Case2.Base 13 Case2.Φ11 := by decide +kernel

end Queens.Examples
