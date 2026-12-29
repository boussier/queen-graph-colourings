/-
# Step 10 — The 24 × 24 board is a colouring

Lean checks here, by computation, that the board of the file `data/chv24.sol`
(a published colouring, from V. Chvátal's web page) is a colouring of the 24 × 24
board with 24 colours, in the sense of step 0.

No theory is involved: as for the 27 × 27 board of step 1, Lean goes through
all pairs of cells.
-/
import Step0_Definitions.Verification
import Step10_Twelve.Table24

namespace Queens

/-! ## 1. The table is an 24 × 24 board, with colours from 0 to 23 -/

theorem table24_well_formed :
    table24.length = 24 ∧
    ∀ row ∈ table24, row.length = 24 ∧ ∀ v ∈ row, v < 24 := by
  decide

/-! ## 2. The colour function -/

/--
Colour of the cell `(l, c)`: the number read in the table at row `l` and
column `c`.

Technical details, with no effect here: `getD` reads an entry and returns a
default value if we leave the table (this does not happen, the table is 24 × 24),
and `% 24` guarantees a result less than 24 (it already is). The theorem
`colour24_faithful` below confirms this.
-/
def colour24 (l c : Fin 24) : Fin 24 :=
  ⟨((table24.getD l []).getD c 0) % 24, Nat.mod_lt _ (by decide)⟩

/-- `colour24` gives back exactly the table. (The default value is 99 here,
not 0 as in the definition: if a read left the table, the two sides would
differ.) -/
theorem colour24_faithful :
    ∀ l c : Fin 24, (colour24 l c).val = (table24.getD l []).getD c 99 := by
  decide +kernel

/-! ## 3. The result -/

/-- The board of `chv24.sol` is a colouring of the 24 × 24 board with 24 colours. -/
theorem board24_is_colouring : IsColouring 24 24 colour24 :=
  check_correct (by decide +kernel)

/-- The 24 × 24 board is colourable. -/
theorem colourable_24 : Colourable 24 :=
  ⟨colour24, board24_is_colouring⟩

/-! ## 4. Checks -/

/-- The number of pairs of cells that attack each other is n(n−1)(5n−1)/3. -/
theorem number_of_pairs_24 : numberOfPairs 24 = 24 * 23 * 119 / 3 := by
  decide +kernel

/--
A damaged board is rejected. We copy into the cell `(0, 0)` the colour of its
neighbour `(0, 1)`: it is no longer a colouring.
-/
def colour24_damaged (l c : Fin 24) : Fin 24 :=
  if l = 0 ∧ c = 0 then colour24 0 1 else colour24 l c

theorem damaged_board_rejected_24 : ¬ IsColouring 24 24 colour24_damaged :=
  fun h => h 0 0 0 1 (by decide) (by decide)

/-! ## 5. What the result rests on

We expect only standard axioms of Lean (`propext`, `Quot.sound`), and above
all neither `sorryAx` (a proof with holes) nor `Lean.ofReduceBool` (trust in
the compiler).
-/

#print axioms colourable_24

end Queens
