/-
# Step 2 — The statement: admissible sequences and construction of the board

This file copies into Lean Section 3 of the article: the hypotheses
(A1) to (A4) and the construction of the board. It contains no proof.

This is the file to read for this step: the theorem proved in
`Theorem.lean` is exactly about what is written here.

It imports only the definitions of step 0.

## How to read the formulas

Everything is written in the natural numbers, where subtraction stops at zero.
To stay faithful to the computations modulo n, we add n before subtracting:

| the article     | here                   | valid because     |
|-----------------|------------------------|-------------------|
| `[x]`           | `x % n`                |                   |
| `[a(l) − l]`    | `(a l + n - l) % n`    | `l < n`           |
| `[a(l) + l]`    | `(a l + l) % n`        |                   |
| `[c − a(l)]`    | `(c + n - a l) % n`    | `a l < n`         |
| `[a(0) − 1]`    | `(a 0 + n - 1) % n`    | `1 ≤ n`           |
-/
import Step0_Definitions.Colouring

namespace Queens

/-! ## 1. The hypotheses -/

/--
`a` is an **admissible sequence** for `n = 3W`.

`a` is a function from the integers to the integers; only its values at the
rows `0, …, n − 1` matter.
-/
structure Admissible (W n : Nat) (a : Nat → Nat) : Prop where
  /-- n = 3W -/
  order : n = 3 * W
  /-- W is odd -/
  W_odd : W % 2 = 1
  /-- W ≥ 3 -/
  W_min : 3 ≤ W
  /-- `a` is a permutation of {0, …, n−1}: its values are in {0, …, n−1}… -/
  perm_lt : ∀ l, l < n → a l < n
  /-- … and they are all distinct. -/
  perm_inj : ∀ l, l < n → ∀ l', l' < n → a l = a l' → l = l'
  /-- (A1) a(0) = (W−3)/2 -/
  A1_a0 : a 0 = (W - 3) / 2
  /-- (A1) a(1) = [a(0) + 2W] -/
  A1_a1 : a 1 = (a 0 + 2 * W) % n
  /-- (A1) a(n−1−l) = n−1−a(l) for all l -/
  A1_sym : ∀ l, l < n → a (n - 1 - l) = n - 1 - a l
  /-- (A2) l ↦ [a(l) − l] is a bijection: two distinct rows give
  two distinct values. -/
  A2 : ∀ l, l < n → ∀ l', l' < n → (a l + n - l) % n = (a l' + n - l') % n → l = l'
  /-- (A3) l ↦ [a(l) + l] takes the same value twice only for the
  rows 0 and n−2, and for the rows 1 and n−1. -/
  A3_collisions : ∀ l', l' < n → ∀ l, l < l' → (a l + l) % n = (a l' + l') % n →
    (l = 0 ∧ l' = n - 2) ∨ (l = 1 ∧ l' = n - 1)
  /-- (A3) the values [a(0)+1] and a(1) are never taken by [a(l) + l]. -/
  A3_excluded : ∀ l, l < n → (a l + l) % n ≠ (a 0 + 1) % n ∧ (a l + l) % n ≠ a 1
  /-- (A4) the row l where [a(l) − l] = a(1) satisfies l ≥ 2W+1 -/
  A4_one : ∀ l, l < n → (a l + n - l) % n = a 1 → 2 * W + 1 ≤ l
  /-- (A4) the row l where [a(l) − l] = [a(0) − 1] satisfies l ≥ 2W+2 -/
  A4_two : ∀ l, l < n → (a l + n - l) % n = (a 0 + n - 1) % n → 2 * W + 2 ≤ l

/-! ## 2. The construction -/

/-- The starting square: L(l, c) = [c − a(l)]. -/
def L (n : Nat) (a : Nat → Nat) (l c : Nat) : Nat := (c + n - a l) % n

/-- The columns of the top swap: C₁ = {W−1, 2W−1, 3W−1}. -/
def C1 (W c : Nat) : Prop := c = W - 1 ∨ c = 2 * W - 1 ∨ c = 3 * W - 1

/-- The columns of the bottom swap: C₂ = {0, W, 2W}. -/
def C2 (W c : Nat) : Prop := c = 0 ∨ c = W ∨ c = 2 * W

instance (W c : Nat) : Decidable (C1 W c) := by unfold C1; infer_instance
instance (W c : Nat) : Decidable (C2 W c) := by unfold C2; infer_instance

/--
The row of `L` from which the colour of the cell `(l, c)` of `L'` is taken.

It is `l` itself, except at the places of the two swaps:
- in a column of C₁, the rows 0 and 1 are swapped;
- in a column of C₂, the rows n−2 and n−1 are swapped.
-/
def sourceRow (W n l c : Nat) : Nat :=
  if C1 W c then
    if l = 0 then 1 else if l = 1 then 0 else l
  else if C2 W c then
    if l = n - 2 then n - 1 else if l = n - 1 then n - 2 else l
  else l

/-- The square after the two swaps: L′(l, c) = L(source row of (l, c), c). -/
def L' (W n : Nat) (a : Nat → Nat) (l c : Nat) : Nat :=
  L n a (sourceRow W n l c) c

/--
The board `L'` seen as an `n × n` board with `n` colours, in the sense of
step 0. (`hn : 0 < n` only serves to say that a remainder modulo `n` is
less than `n`.)
-/
def board (W n : Nat) (a : Nat → Nat) (hn : 0 < n) (l c : Fin n) : Fin n :=
  ⟨L' W n a l c, Nat.mod_lt _ hn⟩

end Queens
