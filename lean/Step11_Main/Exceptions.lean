/-
# Step 11 — The seven exceptions: 2, 3, 4, 6, 8, 9 and 10

> The 2 × 2, 3 × 3, 4 × 4, 6 × 6, 8 × 8, 9 × 9 and 10 × 10 boards cannot be
> coloured with n colours.

These results are known (they are not ours): they come from
exhaustive searches by computer. Here Lean redoes this exhaustive
search, and `Search.lean` proves that it misses no possibility.

For each order: Lean draws up the list of all placements of n queens
(there are 0, 0, 2, 4, 92, 352 and 724 of them), then observes that one cannot
choose n of them that are pairwise disjoint.

For 9 and 10 the computation is cut into pieces (one cell of the first
row at a time for the list of placements, then the search by
slices), so that Lean does not have to keep everything in memory. The lists of
`Data9.lean` and `Data10.lean` are not taken on trust: Lean recomputes them.

Nothing needs to be reviewed here, except the seven statements at the end,
which involve only `Colourable` (step 0).
-/
import Step11_Main.Search
import Step11_Main.Data9
import Step11_Main.Data10

namespace Queens

namespace Search

/-! ## The 9 × 9 board -/

namespace Nine

set_option maxHeartbeats 0 in
theorem sol_0 : extend 9 8 [0] = sol9_0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_1 : extend 9 8 [1] = sol9_1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_2 : extend 9 8 [2] = sol9_2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_3 : extend 9 8 [3] = sol9_3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_4 : extend 9 8 [4] = sol9_4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_5 : extend 9 8 [5] = sol9_5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_6 : extend 9 8 [6] = sol9_6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_7 : extend 9 8 [7] = sol9_7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_8 : extend 9 8 [8] = sol9_8 := by decide +kernel

/-- The complete list of the placements of 9 queens. -/
theorem all_found :
    partials 9 9 = sol9_0 ++ (sol9_1 ++ (sol9_2 ++ (sol9_3 ++ (sol9_4 ++ (sol9_5 ++ (sol9_6 ++ (sol9_7 ++ (sol9_8 ++ [])))))))) := by
  have h := partial_add 9 1 8
  have h1 : partials 9 1 = [[0], [1], [2], [3], [4], [5], [6], [7], [8]] := by decide
  rw [h1] at h
  simp only [List.flatMap_cons, List.flatMap_nil, sol_0, sol_1, sol_2, sol_3, sol_4, sol_5, sol_6, sol_7, sol_8] at h
  exact h

set_option maxHeartbeats 0 in
theorem cands : candidates 9 = cands9 := by
  unfold candidates
  rw [all_found]
  decide +kernel

set_option maxHeartbeats 0 in
theorem slice_0 : slice 8 cands9 14 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_1 : slice 8 cands9 14 1 = false := by decide +kernel

/-- The search fails: one cannot choose 9 pairwise disjoint placements. -/
theorem failure : search 9 (candidates 9) = false := by
  rw [cands]
  refine search_by_slices 8 cands9 14 2 (by decide) (by decide) (by decide +kernel) ?_
  intro i hi
  interval_cases i
  · exact slice_0
  · exact slice_1

end Nine

/-! ## The 10 × 10 board -/

namespace Ten

set_option maxHeartbeats 0 in
theorem sol_0 : extend 10 9 [0] = sol10_0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_1 : extend 10 9 [1] = sol10_1 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_2 : extend 10 9 [2] = sol10_2 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_3 : extend 10 9 [3] = sol10_3 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_4 : extend 10 9 [4] = sol10_4 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_5 : extend 10 9 [5] = sol10_5 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_6 : extend 10 9 [6] = sol10_6 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_7 : extend 10 9 [7] = sol10_7 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_8 : extend 10 9 [8] = sol10_8 := by decide +kernel

set_option maxHeartbeats 0 in
theorem sol_9 : extend 10 9 [9] = sol10_9 := by decide +kernel

/-- The complete list of the placements of 10 queens. -/
theorem all_found :
    partials 10 10 = sol10_0 ++ (sol10_1 ++ (sol10_2 ++ (sol10_3 ++ (sol10_4 ++ (sol10_5 ++ (sol10_6 ++ (sol10_7 ++ (sol10_8 ++ (sol10_9 ++ []))))))))) := by
  have h := partial_add 10 1 9
  have h1 : partials 10 1 = [[0], [1], [2], [3], [4], [5], [6], [7], [8], [9]] := by decide
  rw [h1] at h
  simp only [List.flatMap_cons, List.flatMap_nil, sol_0, sol_1, sol_2, sol_3, sol_4, sol_5, sol_6, sol_7, sol_8, sol_9] at h
  exact h

set_option maxHeartbeats 0 in
theorem cands : candidates 10 = cands10 := by
  unfold candidates
  rw [all_found]
  decide +kernel

set_option maxHeartbeats 0 in
theorem slice_0 : slice 9 cands10 4 0 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_1 : slice 9 cands10 4 1 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_2 : slice 9 cands10 4 2 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_3 : slice 9 cands10 4 3 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_4 : slice 9 cands10 4 4 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_5 : slice 9 cands10 4 5 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_6 : slice 9 cands10 4 6 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_7 : slice 9 cands10 4 7 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_8 : slice 9 cands10 4 8 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_9 : slice 9 cands10 4 9 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_10 : slice 9 cands10 4 10 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_11 : slice 9 cands10 4 11 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_12 : slice 9 cands10 4 12 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_13 : slice 9 cands10 4 13 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_14 : slice 9 cands10 4 14 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem slice_15 : slice 9 cands10 4 15 = false := by decide +kernel

/-- The search fails: one cannot choose 10 pairwise disjoint placements. -/
theorem failure : search 10 (candidates 10) = false := by
  rw [cands]
  refine search_by_slices 9 cands10 4 16 (by decide) (by decide) (by decide +kernel) ?_
  intro i hi
  interval_cases i
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11
  · exact slice_12
  · exact slice_13
  · exact slice_14
  · exact slice_15

end Ten

end Search

open Search

/-! ## The seven statements -/

theorem not_colourable_2 : ¬ Colourable 2 :=
  not_colourable_of_search 2 (by decide +kernel)

theorem not_colourable_3 : ¬ Colourable 3 :=
  not_colourable_of_search 3 (by decide +kernel)

theorem not_colourable_4 : ¬ Colourable 4 :=
  not_colourable_of_search 4 (by decide +kernel)

theorem not_colourable_6 : ¬ Colourable 6 :=
  not_colourable_of_search 6 (by decide +kernel)

set_option maxHeartbeats 0 in
theorem not_colourable_8 : ¬ Colourable 8 :=
  not_colourable_of_search 8 (by decide +kernel)

theorem not_colourable_9 : ¬ Colourable 9 :=
  not_colourable_of_search 9 Nine.failure

theorem not_colourable_10 : ¬ Colourable 10 :=
  not_colourable_of_search 10 Ten.failure

/-! ## Checks

The number of placements of n queens: these are the known numbers (sequence
A000170 of the OEIS: 1, 0, 0, 2, 10, 4, 40, 92, 352, 724). And the search
does answer "yes" for 5 and 7, which are colourable.
-/

example : (partials 4 4).length = 2 := by decide +kernel
example : (partials 5 5).length = 10 := by decide +kernel
example : (partials 6 6).length = 4 := by decide +kernel
example : (partials 7 7).length = 40 := by decide +kernel
example : (partials 8 8).length = 92 := by decide +kernel
example : (partials 9 9).length = 352 := by rw [Nine.all_found]; decide +kernel
example : (partials 10 10).length = 724 := by rw [Ten.all_found]; decide +kernel
example : search 5 (candidates 5) = true := by decide +kernel
example : search 7 (candidates 7) = true := by decide +kernel

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms not_colourable_8
#print axioms not_colourable_9
#print axioms not_colourable_10

end Queens
