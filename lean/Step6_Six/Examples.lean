/-
# Step 6 — Proposition D applied: the 36 × 36 and 42 × 42 boards

A theorem whose hypotheses were never satisfied would be true,
but vacuous. This file shows that this is not the case.

1. The map of order 42 (`data/s42.txt`) satisfies the hypotheses, in the
   exact sense of `Statement.lean`: the 42 × 42 board is colourable. And the
   board constructed is, cell for cell, that of `queens42.sol`.
2. Likewise for 36, which is a multiple of 12.
3. An arbitrary map does not satisfy the hypotheses.
-/
import Step6_Six.Theorem
import Step6_Six.Compute
import Step6_Six.CertData

namespace Queens.Six

/-- A list a(2), …, a(n−3) seen as a function: `entry s i` is a(i). -/
def entry (s : List Nat) (i : Nat) : Nat := s.getD (i - 2) 0

/-! ## 1. The 42 × 42 board (t = 7) -/

def a42 : Nat → Nat := entry s42

/-- The map of order 42 satisfies the hypotheses of Proposition D. Lean
checks them by computation, on 38 numbers. -/
theorem hyp_42 : HypD 7 42 a42 := by decide +kernel

/-- The 42 × 42 board is colourable. -/
theorem colourable_42 : Colourable 42 := colourable_of_hypD hyp_42

/-- The board constructed by the proposition from `a42` is exactly
that of `queens42.sol`: in each of the 1764 cells, the colour constructed
is the number in the file, the colour 0 being written 42. -/
theorem board42_matches_file :
    ∀ l c : Fin 42,
      (board 7 42 a42 (by decide) l c).val = (table42.getD l []).getD c 0 % 42 := by
  decide +kernel

/-- The four border rows for t = 7: in each block of 7 columns, 7
consecutive colours. Here is row 0. -/
example : (List.range 42).map (colour 7 42 a42 0) =
    [22, 23, 24, 25, 26, 27, 28,   15, 16, 17, 18, 19, 20, 21,
     36, 37, 38, 39, 40, 41,  0,   29, 30, 31, 32, 33, 34, 35,
      8,  9, 10, 11, 12, 13, 14,    1,  2,  3,  4,  5,  6,  7] := by decide +kernel

/-! ## 2. The 36 × 36 board (t = 6): a multiple of 12 -/

def a36 : Nat → Nat := entry s36

theorem hyp_36 : HypD 6 36 a36 := by decide +kernel

/-- The 36 × 36 board is colourable. -/
theorem colourable_36 : Colourable 36 := colourable_of_hypD hyp_36

/-! ## 3. The hypotheses are not always true -/

/-- An arbitrary map does not satisfy the hypotheses. -/
example : ¬ HypD 6 36 (fun i => i) := by decide +kernel

/-- The map of order 42, corrupted in one row, is rejected. -/
example : ¬ HypD 7 42 (fun i => if i = 10 then a42 11 else a42 i) := by decide +kernel

end Queens.Six
