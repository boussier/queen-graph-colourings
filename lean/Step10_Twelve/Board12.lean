/-
# Step 10 — The 12 × 12 board is a colouring

Lean checks here, by computation, that the board of the file `data/chv12.sol`
(a published colouring, from V. Chvátal's web page) is a colouring of the 12 × 12
board with 12 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step10_Twelve.Table12

namespace Queens

/-! ## 1. The table is an 12 × 12 board, with colours from 0 to 11 -/

theorem table12_well_formed :
    table12.length = 12 ∧
    ∀ row ∈ table12, row.length = 12 ∧ ∀ v ∈ row, v < 12 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry and returns a
default value if we leave the table (this does not happen, the table is 12 × 12),
and `% 12` guarantees a result less than 12 (it already is). The theorem
`colour12_faithful` below confirms this.
-/
def colour12 (l c : Fin 12) : Fin 12 :=
  ⟨((table12.getD l []).getD c 0) % 12, Nat.mod_lt _ (by decide)⟩

/-- `colour12` gives back exactly the table. (The default value is 99 here,
not 0 as in the definition: if a read left the table, the two sides would
differ.) -/
theorem colour12_faithful :
    ∀ l c : Fin 12, (colour12 l c).val = (table12.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `chv12.sol` is a colouring of the 12 × 12 board with 12 colours. -/
theorem board12_is_colouring : IsColouring 12 12 colour12 :=
  check_correct (by decide +kernel)

/-- The 12 × 12 board is colourable. -/
theorem colourable_12 : Colourable 12 :=
  ⟨colour12, board12_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_12 : numberOfPairs 12 = 12 * 11 * 59 / 3 := by
  decide +kernel

/--
A damaged board is rejected. We copy into the cell `(0, 0)` the colour of its
neighbour `(0, 1)`: it is no longer a colouring.
-/
def colour12_damaged (l c : Fin 12) : Fin 12 :=
  if l = 0 ∧ c = 0 then colour12 0 1 else colour12 l c

theorem damaged_board_rejected_12 : ¬ IsColouring 12 12 colour12_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

We expect only standard axioms of Lean (`propext`, `Quot.sound`), and above
all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool` (trust in
the compiler).
-/

#print axioms colourable_12

end Queens
