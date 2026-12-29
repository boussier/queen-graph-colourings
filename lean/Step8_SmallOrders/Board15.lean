/-
# Step 8 — The 15 × 15 board is a colouring

Here Lean checks, by computation, that the board of the file `queens15.sol` is
a colouring of the 15 × 15 board with 15 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step8_SmallOrders.Table15

namespace Queens

/-! ## 1. The table is a 15 × 15 board, colours from 0 to 14 -/

theorem table15_well_formed :
    table15.length = 15 ∧
    ∀ row ∈ table15, row.length = 15 ∧ ∀ v ∈ row, v < 15 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry, giving a default
value if one leaves the table (this does not happen, the table is 15 × 15),
and `% 15` guarantees a result less than 15 (it already is). The theorem
`colour15_faithful` below confirms it.
-/
def colour15 (l c : Fin 15) : Fin 15 :=
  ⟨((table15.getD l []).getD c 0) % 15, Nat.mod_lt _ (by decide)⟩

/-- `colour15` gives back exactly the table. (The default value is 99 here,
and not 0 as in the definition: if a read left the table, the two sides
would differ.) -/
theorem colour15_faithful :
    ∀ l c : Fin 15, (colour15 l c).val = (table15.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens15.sol` is a colouring of the 15 × 15 board with 15 colours. -/
theorem board15_is_colouring : IsColouring 15 15 colour15 :=
  check_correct (by decide +kernel)

/-- The 15 × 15 board is colourable. -/
theorem colourable_15 : Colourable 15 :=
  ⟨colour15, board15_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_15 : numberOfPairs 15 = 15 * 14 * 74 / 3 := by
  decide +kernel

/--
A damaged board is rejected. The colour of the neighbouring cell `(0, 1)` is
copied into the cell `(0, 0)`: this is no longer a colouring.
-/
def colour15_damaged (l c : Fin 15) : Fin 15 :=
  if l = 0 ∧ c = 0 then colour15 0 1 else colour15 l c

theorem damaged_board_rejected_15 : ¬ IsColouring 15 15 colour15_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

Only standard axioms of Lean are expected (`propext`, `Quot.sound`), and
above all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool`
(trust in the compiler).
-/

#print axioms colourable_15

end Queens
