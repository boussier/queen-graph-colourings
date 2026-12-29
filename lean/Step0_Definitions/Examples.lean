/-
# Step 0 — The definitions put to the test

A definition can be wrong without Lean complaining: it would then prove
true theorems, but about the wrong object. This file therefore tests the
definitions of `Colouring.lean` in cases where the answer is known.

Each `example` is a small theorem that Lean checks. If one of them were
false, the compilation would fail.
-/
import Step0_Definitions.Verification

namespace Queens

/-! ## 1. "Attacking each other" -/

-- Same row, same column, diagonal, antidiagonal.
example : attack 2 0 2 5 := by decide
example : attack 0 3 6 3 := by decide
example : attack 0 0 3 3 := by decide
example : attack 0 3 3 0 := by decide

-- A knight's move: the cells do not attack each other.
example : ¬ attack 0 0 1 2 := by decide

-- A cell does not attack itself.
example : ¬ attack 2 2 2 2 := by decide

/-! ### The count is right

There are 728 pairs of cells of the 8 × 8 chessboard that attack each other:
this is the known number of edges of the 8 × 8 queen graph. More generally there
are n(n−1)(5n−1)/3 of them for the n × n board. The definition gives these numbers.
-/

example : numberOfPairs 8 = 728 := by decide +kernel
example : numberOfPairs 5 = 5 * 4 * 24 / 3 := by decide +kernel
example : numberOfPairs 11 = 11 * 10 * 54 / 3 := by decide +kernel

/-! ## 2. A board that we know how to colour: 5 × 5

The colour of the cell `(l, c)` is `c + 2l` modulo 5: this is the classical
colouring of the orders that are multiples neither of 2 nor of 3.
-/

/-- The classical colouring of the 5 × 5 board. -/
def colour5 (l c : Fin 5) : Fin 5 := c + 2 * l

example : IsColouring 5 5 colour5 := by
  unfold IsColouring
  decide

example : Colourable 5 := ⟨colour5, by unfold IsColouring; decide⟩

/-! ## 3. A wrong colouring is indeed rejected

If all the cells have the same colour, this is not a colouring.
-/

example : ¬ IsColouring 5 5 (fun _ _ => 0) := by
  unfold IsColouring
  decide

/-! ## 4. Boards that we know cannot be coloured

In the 2 × 2 board, the four cells attack each other pairwise: 4 colours would
be needed, and only 2 are available. Same argument for the 3 × 3 board with the
2 × 2 square in the corner: 4 colours needed, 3 available.
-/

example : ¬ Colourable 2 := by
  intro ⟨f, h⟩
  -- three pairwise distinct colours among 2: impossible
  have impossible : ∀ x y z : Fin 2, ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z) := by decide
  exact impossible (f 0 0) (f 0 1) (f 1 0)
    ⟨h 0 0 0 1 (by decide), h 0 0 1 0 (by decide), h 0 1 1 0 (by decide)⟩

example : ¬ Colourable 3 := by
  intro ⟨f, h⟩
  -- four pairwise distinct colours among 3: impossible
  have impossible : ∀ x y z t : Fin 3,
      ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t) := by decide
  exact impossible (f 0 0) (f 0 1) (f 1 0) (f 1 1)
    ⟨h 0 0 0 1 (by decide), h 0 0 1 0 (by decide), h 0 0 1 1 (by decide),
     h 0 1 1 0 (by decide), h 0 1 1 1 (by decide), h 1 0 1 1 (by decide)⟩

end Queens
