/-
# Step 8 — The 16 × 16 board is a colouring

Here Lean checks, by computation, that the board of the file `queens16.sol` is
a colouring of the 16 × 16 board with 16 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step8_SmallOrders.Table16

namespace Queens

/-! ## 1. The table is a 16 × 16 board, colours from 0 to 15 -/

theorem table16_well_formed :
    table16.length = 16 ∧
    ∀ row ∈ table16, row.length = 16 ∧ ∀ v ∈ row, v < 16 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry, giving a default
value if one leaves the table (this does not happen, the table is 16 × 16),
and `% 16` guarantees a result less than 16 (it already is). The theorem
`colour16_faithful` below confirms it.
-/
def colour16 (l c : Fin 16) : Fin 16 :=
  ⟨((table16.getD l []).getD c 0) % 16, Nat.mod_lt _ (by decide)⟩

/-- `colour16` gives back exactly the table. (The default value is 99 here,
and not 0 as in the definition: if a read left the table, the two sides
would differ.) -/
theorem colour16_faithful :
    ∀ l c : Fin 16, (colour16 l c).val = (table16.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens16.sol` is a colouring of the 16 × 16 board with 16 colours. -/
theorem board16_is_colouring : IsColouring 16 16 colour16 :=
  check_correct (by decide +kernel)

/-- The 16 × 16 board is colourable. -/
theorem colourable_16 : Colourable 16 :=
  ⟨colour16, board16_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_16 : numberOfPairs 16 = 16 * 15 * 79 / 3 := by
  decide +kernel

/--
A damaged board is rejected. The colour of the neighbouring cell `(0, 1)` is
copied into the cell `(0, 0)`: this is no longer a colouring.
-/
def colour16_damaged (l c : Fin 16) : Fin 16 :=
  if l = 0 ∧ c = 0 then colour16 0 1 else colour16 l c

theorem damaged_board_rejected_16 : ¬ IsColouring 16 16 colour16_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

Only standard axioms of Lean are expected (`propext`, `Quot.sound`), and
above all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool`
(trust in the compiler).
-/

#print axioms colourable_16

end Queens
