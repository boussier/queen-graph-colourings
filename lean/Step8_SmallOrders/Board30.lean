/-
# Step 8 — The 30 × 30 board is a colouring

Here Lean checks, by computation, that the board of the file `queens30.sol` is
a colouring of the 30 × 30 board with 30 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.

The original picture numbers the colours from 1 to 30; in `queens30.sol` the
colour 30 is written 0, the others are unchanged.
-/
import Step0_Definitions.Verification
import Step8_SmallOrders.Table30

namespace Queens

/-! ## 1. The table is a 30 × 30 board, colours from 0 to 29 -/

theorem table30_well_formed :
    table30.length = 30 ∧
    ∀ row ∈ table30, row.length = 30 ∧ ∀ v ∈ row, v < 30 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry, giving a default
value if one leaves the table (this does not happen, the table is 30 × 30),
and `% 30` guarantees a result less than 30 (it already is). The theorem
`colour30_faithful` below confirms it.
-/
def colour30 (l c : Fin 30) : Fin 30 :=
  ⟨((table30.getD l []).getD c 0) % 30, Nat.mod_lt _ (by decide)⟩

/-- `colour30` gives back exactly the table. (The default value is 99 here,
and not 0 as in the definition: if a read left the table, the two sides
would differ.) -/
theorem colour30_faithful :
    ∀ l c : Fin 30, (colour30 l c).val = (table30.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens30.sol` is a colouring of the 30 × 30 board with 30 colours. -/
theorem board30_is_colouring : IsColouring 30 30 colour30 :=
  check_correct (by decide +kernel)

/-- The 30 × 30 board is colourable. -/
theorem colourable_30 : Colourable 30 :=
  ⟨colour30, board30_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_30 : numberOfPairs 30 = 30 * 29 * 149 / 3 := by
  decide +kernel

/--
A damaged board is rejected. The colour of the neighbouring cell `(0, 1)` is
copied into the cell `(0, 0)`: this is no longer a colouring.
-/
def colour30_damaged (l c : Fin 30) : Fin 30 :=
  if l = 0 ∧ c = 0 then colour30 0 1 else colour30 l c

theorem damaged_board_rejected_30 : ¬ IsColouring 30 30 colour30_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

Only standard axioms of Lean are expected (`propext`, `Quot.sound`), and
above all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool`
(trust in the compiler).
-/

#print axioms colourable_30

end Queens
