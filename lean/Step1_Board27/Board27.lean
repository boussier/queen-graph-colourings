/-
# Step 1 — The 27 × 27 board is a colouring

Here Lean checks, by computation, that the board of the file `queens27.sol` is
a colouring of the 27 × 27 board with 27 colours, in the sense of step 0.

No theory is involved: this is the same verification as `colourings/verify.c`, but
carried out inside Lean, hence with the definition of step 0 and not with
a program written separately.
-/
import Step0_Definitions.Verification
import Step1_Board27.Table27

namespace Queens

/-! ## 1. The table is a 27 × 27 board, with colours from 1 to 27 -/

theorem table27_well_formed :
    table27.length = 27 ∧
    ∀ row ∈ table27, row.length = 27 ∧ ∀ v ∈ row, 1 ≤ v ∧ v ≤ 27 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`, decreased by 1 (the table numbers the colours from 1 to 27, Lean
from 0 to 26).

Technical details, without effect here: `getD` reads an entry, giving a default
value if we leave the table (this does not happen, the table is 27 × 27),
and `% 27` guarantees a result less than 27 (it already is). The theorem
`colour27_faithful` below confirms it.
-/
def colour27 (l c : Fin 27) : Fin 27 :=
  ⟨((table27.getD l []).getD c 1 - 1) % 27, Nat.mod_lt _ (by decide)⟩

/-- `colour27` gives back exactly the table: colour + 1 = number of the table. -/
theorem colour27_faithful :
    ∀ l c : Fin 27, (colour27 l c).val + 1 = (table27.getD l []).getD c 0 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens27.sol` is a colouring of the 27 × 27 board with 27 colours. -/
theorem board27_is_colouring : IsColouring 27 27 colour27 :=
  check_correct (by decide +kernel)

/-- The 27 × 27 board is colourable. -/
theorem colourable_27 : Colourable 27 :=
  ⟨colour27, board27_is_colouring⟩

/-! ## 4. Checks -/

/-- Same number of pairs of cells that attack each other as the one printed by `colourings/verify.c`. -/
theorem number_of_pairs_27 : numberOfPairs 27 = 31356 := by
  decide +kernel

/--
A damaged board is rejected. We copy into the cell `(0, 0)` the colour of its
neighbour `(0, 1)`: this is no longer a colouring.
-/
def colour27_damaged (l c : Fin 27) : Fin 27 :=
  if l = 0 ∧ c = 0 then colour27 0 1 else colour27 l c

theorem damaged_board_rejected : ¬ IsColouring 27 27 colour27_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests upon

The following command prints the axioms used. We expect only standard axioms
of Lean (`propext`, `Quot.sound`), and above all neither `sorryAx` (a proof
with holes) nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms colourable_27

end Queens
