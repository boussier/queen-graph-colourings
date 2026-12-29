/-
# Step 2 — The theorem applied: the 27 × 27 and 21 × 21 boards

A theorem whose hypotheses were never satisfied would be true,
but empty. This file shows that this is not the case.

1. The sequence read from the board of step 1 is admissible, in the exact sense
   of `Statement.lean`, and the board that the theorem builds from it is,
   cell for cell, that of `queens27.sol`.
2. The sequence `a21.txt` is admissible: the 21 × 21 board is colourable. Here
   Lean no longer looks at a board cell by cell: it checks the hypotheses
   for 21 numbers, and the theorem does the rest.
3. An arbitrary sequence is not admissible: the hypotheses are not
   always true either.
-/
import Step1_Board27.Board27
import Step2_Admissible.Theorem

namespace Queens

/-! ## 1. The 27 × 27 board -/

/-- The sequence a(0), …, a(26) of the board of step 1 (file `seq27.txt`). -/
def seq27 : List Nat :=
  [3, 21, 16, 22, 2, 11, 17, 8, 12, 19, 1, 6, 0, 13, 26, 20, 25, 7, 14, 18, 9, 15, 24, 4, 10, 5, 23]

/-- The sequence as a function: `a27 l` is the term of index `l`. -/
def a27 (l : Nat) : Nat := seq27.getD l 0

/-- The sequence of the 27 × 27 board is admissible, with W = 9 and n = 27.
Lean checks each of the hypotheses by computation. -/
theorem a27_admissible : Admissible 9 27 a27 where
  order := by decide
  W_odd := by decide
  W_min := by decide
  perm_lt := by decide
  perm_inj := by decide
  A1_a0 := by decide
  A1_a1 := by decide
  A1_sym := by decide
  A2 := by decide
  A3_collisions := by decide
  A3_excluded := by decide
  A4_one := by decide
  A4_two := by decide

/-- The theorem therefore gives again, by another route than step 1, that the
27 × 27 board is colourable. -/
theorem colourable_27_by_admissible : Colourable 27 :=
  colourable_of_admissible a27_admissible

/-- The board built by the theorem from `a27` is exactly that of
`queens27.sol`: in each of the 729 cells, the colour built is the
number of the table, the colour 0 being written 27 in the file. -/
theorem board_a27_is_that_of_step_1 :
    ∀ l c : Fin 27,
      (board 9 27 a27 (by decide) l c).val = (table27.getD l []).getD c 0 % 27 := by
  decide +kernel

/-! ## 2. The 21 × 21 board -/

/-- The sequence a(0), …, a(20) of the file `a21.txt`. -/
def seq21 : List Nat :=
  [2, 16, 13, 8, 3, 14, 20, 11, 5, 1, 10, 19, 15, 9, 0, 6, 17, 12, 7, 4, 18]

/-- The sequence as a function. -/
def a21 (l : Nat) : Nat := seq21.getD l 0

/-- The sequence `a21` is admissible, with W = 7 and n = 21. -/
theorem a21_admissible : Admissible 7 21 a21 where
  order := by decide
  W_odd := by decide
  W_min := by decide
  perm_lt := by decide
  perm_inj := by decide
  A1_a0 := by decide
  A1_a1 := by decide
  A1_sym := by decide
  A2 := by decide
  A3_collisions := by decide
  A3_excluded := by decide
  A4_one := by decide
  A4_two := by decide

/-- The 21 × 21 board is colourable. -/
theorem colourable_21 : Colourable 21 :=
  colourable_of_admissible a21_admissible

/-! ## 3. A sequence that is not admissible -/

/-- The sequence a(l) = l is not admissible for n = 27: a(0) = 3 would be needed. -/
example : ¬ Admissible 9 27 (fun l => l) :=
  fun h => absurd h.A1_a0 (by decide)

#print axioms colourable_21

end Queens
