/-
# Step 7 — The formulas put to the test

Checks, not needed for the theorem. Each `example` is a small
theorem that Lean checks; if one of them were false, the compilation
would fail.
-/
import Step7_Classical.Theorem
import Step0_Definitions.Examples

namespace Queens

/-! ## 1. What the two colourings look like

The 5 × 5 board, row by row. Each row is the previous one shifted by
two steps: to the left for `c + 2l`, to the right for `c − 2l`.
-/

/-- The n × n board of a formula, written as a list of rows. -/
def grid {n : Nat} (f : Fin n → Fin n → Fin n) : List (List Nat) :=
  (List.finRange n).map fun l => (List.finRange n).map fun c => (f l c).val

example : grid (classicalColour 5) =
    [[0, 1, 2, 3, 4],
     [2, 3, 4, 0, 1],
     [4, 0, 1, 2, 3],
     [1, 2, 3, 4, 0],
     [3, 4, 0, 1, 2]] := by decide

example : grid (articleColour 5) =
    [[0, 1, 2, 3, 4],
     [3, 4, 0, 1, 2],
     [1, 2, 3, 4, 0],
     [4, 0, 1, 2, 3],
     [2, 3, 4, 0, 1]] := by decide

/-! ## 2. It is indeed the 5 × 5 colouring of step 0

Step 0 had tested its definitions on the 5 × 5 board coloured by
`c + 2l` (`colour5`). It is the same board.
-/

example : ∀ l c : Fin 5, classicalColour 5 l c = colour5 l c := by decide

/-! ## 3. Check by computation, without going through the theorem

`check` is the tool of step 0 that goes through all the pairs of
cells, like `colourings/verify.c`. It confirms the theorem for a few orders.
-/

example : check (classicalColour 7) = true := by decide +kernel
example : check (classicalColour 11) = true := by decide +kernel
example : check (classicalColour 13) = true := by decide +kernel
example : check (articleColour 7) = true := by decide +kernel
example : check (articleColour 11) = true := by decide +kernel
example : check (articleColour 13) = true := by decide +kernel

/-! ## 4. The theorem applied -/

example : Colourable 11 := colourable_coprime_to_6' 11 (by decide)
example : Colourable 25 := colourable_coprime_to_6' 25 (by decide)
example : Colourable 1001 := colourable_coprime_to_6' 1001 (by decide)

/-! ## 5. The formula is indeed rejected when n is even or a multiple of 3

First by computation (`check` answers "false"), then by statement 6.
-/

example : check (classicalColour 8) = false := by decide +kernel
example : check (classicalColour 9) = false := by decide +kernel
example : check (classicalColour 15) = false := by decide +kernel

example : ¬ IsColouring 9 9 (classicalColour 9) := by
  rw [classical_iff 9 (by decide)]; decide

example : ¬ IsColouring 10 10 (classicalColour 10) := by
  rw [classical_iff 10 (by decide)]; decide

end Queens
