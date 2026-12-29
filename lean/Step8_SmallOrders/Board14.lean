/-
# Step 8 — The 14 × 14 board is a colouring

Here Lean checks, by computation, that the board of the file `queens14.sol` is
a colouring of the 14 × 14 board with 14 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step8_SmallOrders.Table14

namespace Queens

/-! ## 1. The table is a 14 × 14 board, colours from 0 to 13 -/

theorem table14_well_formed :
    table14.length = 14 ∧
    ∀ row ∈ table14, row.length = 14 ∧ ∀ v ∈ row, v < 14 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry, giving a default
value if one leaves the table (this does not happen, the table is 14 × 14),
and `% 14` guarantees a result less than 14 (it already is). The theorem
`colour14_faithful` below confirms it.
-/
def colour14 (l c : Fin 14) : Fin 14 :=
  ⟨((table14.getD l []).getD c 0) % 14, Nat.mod_lt _ (by decide)⟩

/-- `colour14` gives back exactly the table. (The default value is 99 here,
and not 0 as in the definition: if a read left the table, the two sides
would differ.) -/
theorem colour14_faithful :
    ∀ l c : Fin 14, (colour14 l c).val = (table14.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens14.sol` is a colouring of the 14 × 14 board with 14 colours. -/
theorem board14_is_colouring : IsColouring 14 14 colour14 :=
  check_correct (by decide +kernel)

/-- The 14 × 14 board is colourable. -/
theorem colourable_14 : Colourable 14 :=
  ⟨colour14, board14_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_14 : numberOfPairs 14 = 14 * 13 * 69 / 3 := by
  decide +kernel

/--
A damaged board is rejected. The colour of the neighbouring cell `(0, 1)` is
copied into the cell `(0, 0)`: this is no longer a colouring.
-/
def colour14_damaged (l c : Fin 14) : Fin 14 :=
  if l = 0 ∧ c = 0 then colour14 0 1 else colour14 l c

theorem damaged_board_rejected_14 : ¬ IsColouring 14 14 colour14_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

Only standard axioms of Lean are expected (`propext`, `Quot.sound`), and
above all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool`
(trust in the compiler).
-/

#print axioms colourable_14

end Queens
