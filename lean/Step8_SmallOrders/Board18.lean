/-
# Step 8 — The 18 × 18 board is a colouring

Here Lean checks, by computation, that the board of the file `queens18.sol` is
a colouring of the 18 × 18 board with 18 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step8_SmallOrders.Table18

namespace Queens

/-! ## 1. The table is a 18 × 18 board, colours from 0 to 17 -/

theorem table18_well_formed :
    table18.length = 18 ∧
    ∀ row ∈ table18, row.length = 18 ∧ ∀ v ∈ row, v < 18 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry, giving a default
value if one leaves the table (this does not happen, the table is 18 × 18),
and `% 18` guarantees a result less than 18 (it already is). The theorem
`colour18_faithful` below confirms it.
-/
def colour18 (l c : Fin 18) : Fin 18 :=
  ⟨((table18.getD l []).getD c 0) % 18, Nat.mod_lt _ (by decide)⟩

/-- `colour18` gives back exactly the table. (The default value is 99 here,
and not 0 as in the definition: if a read left the table, the two sides
would differ.) -/
theorem colour18_faithful :
    ∀ l c : Fin 18, (colour18 l c).val = (table18.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `queens18.sol` is a colouring of the 18 × 18 board with 18 colours. -/
theorem board18_is_colouring : IsColouring 18 18 colour18 :=
  check_correct (by decide +kernel)

/-- The 18 × 18 board is colourable. -/
theorem colourable_18 : Colourable 18 :=
  ⟨colour18, board18_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_18 : numberOfPairs 18 = 18 * 17 * 89 / 3 := by
  decide +kernel

/--
A damaged board is rejected. The colour of the neighbouring cell `(0, 1)` is
copied into the cell `(0, 0)`: this is no longer a colouring.
-/
def colour18_damaged (l c : Fin 18) : Fin 18 :=
  if l = 0 ∧ c = 0 then colour18 0 1 else colour18 l c

theorem damaged_board_rejected_18 : ¬ IsColouring 18 18 colour18_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

Only standard axioms of Lean are expected (`propext`, `Quot.sound`), and
above all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool`
(trust in the compiler).
-/

#print axioms colourable_18

end Queens
