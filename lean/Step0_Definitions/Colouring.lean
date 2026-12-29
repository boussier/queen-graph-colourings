/-
# Step 0 — The definitions

This is THE file to read closely: all the theorems of the following steps
speak about the objects defined here. If these definitions do say what we want,
then everything that Lean accepts afterwards is true in the intended sense.

This file imports nothing: it depends only on the kernel of Lean.

Conventions (the same as in the article):
- the board has `n` rows and `n` columns, numbered from `0` to `n − 1`;
- a cell is located by (row, column) = `(l, c)`;
- the colours are numbered from `0` to `k − 1`.
-/

namespace Queens

/--
The cells `(l, c)` and `(l', c')` **attack each other**: they are distinct, and
a queen placed on one of them attacks the other (same row, same column, same
diagonal or same antidiagonal).

The two diagonal conditions are written without subtraction, in order to stay
within the natural numbers:
- diagonal:     `c' − c = l' − l`,     that is, `l + c' = l' + c`;
- antidiagonal: `c' − c = −(l' − l)`,  that is, `l + c = l' + c'`.
-/
def attack (l c l' c' : Nat) : Prop :=
  (l ≠ l' ∨ c ≠ c') ∧        -- the two cells are distinct
  (l = l' ∨                   -- same row
   c = c' ∨                   -- same column
   l + c' = l' + c ∨          -- same diagonal
   l + c = l' + c')           -- same antidiagonal

/-- Whether two cells attack each other can be decided by computation. -/
instance (l c l' c' : Nat) : Decidable (attack l c l' c') := by
  unfold attack; infer_instance

/--
`f` is a **colouring** of the `n × n` board with `k` colours: `f l c` is the
colour of the cell `(l, c)`, and two cells that attack each other never have the
same colour.

(`Fin n` is the type of the integers from `0` to `n − 1`.)
-/
def IsColouring (n k : Nat) (f : Fin n → Fin n → Fin k) : Prop :=
  ∀ l c l' c' : Fin n, attack l c l' c' → f l c ≠ f l' c'

/--
The `n × n` board is **colourable**: it has a colouring with `n` colours.

This is the property that the whole project aims to establish, order by order.
(At least `n` colours are needed, since the `n` cells of a row attack each other
pairwise: `n` colours is therefore the minimum possible.)
-/
def Colourable (n : Nat) : Prop :=
  ∃ f : Fin n → Fin n → Fin n, IsColouring n n f

end Queens
