/-
# Step 6 — The statement: Proposition D (multiples of 6)

This file transcribes into Lean Section 6.3 of the article: the
hypotheses (S1), (S2), (T1), (T2), (T3) and the construction of the board, with
two border rows on each side. It contains no proof.

This is the file to review for this step: the theorem proved in
`Theorem.lean` is exactly about what is written here.

It imports only the definitions of step 0.

## How to read the formulas

n = 6t. Rows 2 to n−3 are the "cyclic" rows; rows 0, 1,
n−2 and n−1 are the border rows. Everything is written in the natural numbers,
where subtraction stops at zero; to stay faithful to the computations modulo n,
we add n before subtracting:

| the article             | here                      |
|-------------------------|---------------------------|
| `n − 2 − a(i)` modulo n | `(2 * n - 2 - a i) % n`   |
| `δ(i) = a(i) − i`       | `(a i + n - i) % n`       |
| `σ(i) = a(i) + i`       | `(a i + i) % n`           |
| `−1`, `−2`, `−3`        | `6t − 1`, `6t − 2`, `6t − 3` |
| `c(i, j) = j − a(i)`    | `(c + n - a l) % n`       |
-/
import Step0_Definitions.Colouring

namespace Queens.Six

/-! ## 1. The hypotheses -/

/--
`a` satisfies the hypotheses of Proposition D for `n = 6t`.

`a` is a function from the integers to the integers; only its values on
rows `2, …, n − 3` matter. "`i` is a cyclic row" is written
`2 ≤ i` and `i ≤ n - 3`.
-/
structure HypD (t n : Nat) (a : Nat → Nat) : Prop where
  /-- n = 6t -/
  order : n = 6 * t
  /-- t ≥ 4 -/
  t_min : 4 ≤ t
  /-- the values of `a` lie in {0, …, n−1} -/
  values : ∀ i, 2 ≤ i → i ≤ n - 3 → a i < n
  /-- (S1) a(n−1−i) = n−2−a(i) -/
  S1 : ∀ i, 2 ≤ i → i ≤ n - 3 → a (n - 1 - i) = (2 * n - 2 - a i) % n
  /-- (S2) a is injective… -/
  S2_a : ∀ i, 2 ≤ i → i ≤ n - 3 → ∀ i', 2 ≤ i' → i' ≤ n - 3 → a i = a i' → i = i'
  /-- … so is δ… -/
  S2_delta : ∀ i, 2 ≤ i → i ≤ n - 3 → ∀ i', 2 ≤ i' → i' ≤ n - 3 →
    (a i + n - i) % n = (a i' + n - i') % n → i = i'
  /-- … and so is σ. -/
  S2_sigma : ∀ i, 2 ≤ i → i ≤ n - 3 → ∀ i', 2 ≤ i' → i' ≤ n - 3 →
    (a i + i) % n = (a i' + i') % n → i = i'
  /-- (T1) a omits t−1, 3t−1, 5t−1 and 6t−1 -/
  T1 : ∀ i, 2 ≤ i → i ≤ n - 3 →
    a i ≠ t - 1 ∧ a i ≠ 3 * t - 1 ∧ a i ≠ 5 * t - 1 ∧ a i ≠ 6 * t - 1
  /-- (T2) δ omits t+1, 3t−1, 3t and 5t−2 -/
  T2_delta : ∀ i, 2 ≤ i → i ≤ n - 3 →
    (a i + n - i) % n ≠ t + 1 ∧ (a i + n - i) % n ≠ 3 * t - 1 ∧
    (a i + n - i) % n ≠ 3 * t ∧ (a i + n - i) % n ≠ 5 * t - 2
  /-- (T2) σ omits 0, t−2, 5t−1 and 6t−3 -/
  T2_sigma : ∀ i, 2 ≤ i → i ≤ n - 3 →
    (a i + i) % n ≠ 0 ∧ (a i + i) % n ≠ t - 2 ∧
    (a i + i) % n ≠ 5 * t - 1 ∧ (a i + i) % n ≠ 6 * t - 3
  /-- (T3) the row i₁, where σ = 3t−1, satisfies i₁ ≥ 5t -/
  T3_1 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + i) % n = 3 * t - 1 → 5 * t ≤ i
  /-- (T3) the row i₂, where δ = 5t−1, satisfies i₂ ≥ 5t -/
  T3_2 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + n - i) % n = 5 * t - 1 → 5 * t ≤ i
  /-- (T3) the row i₃, where σ = 5t, satisfies i₃ ≥ 3t+1 -/
  T3_3 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + i) % n = 5 * t → 3 * t + 1 ≤ i
  /-- (T3) the row i₄, where δ = t−2, satisfies i₄ ≥ 5t+1 -/
  T3_4 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + n - i) % n = t - 2 → 5 * t + 1 ≤ i
  /-- (T3) the row i₅, where σ = t, satisfies i₅ ≥ 4t+1 -/
  T3_5 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + i) % n = t → 4 * t + 1 ≤ i
  /-- (T3) the row i₆, where δ = −2, satisfies i₆ ≥ 4t+1 -/
  T3_6 : ∀ i, 2 ≤ i → i ≤ n - 3 → (a i + n - i) % n = 6 * t - 2 → 4 * t + 1 ≤ i

/-! ## 2. The construction

The columns are divided into six blocks of t columns: column c is in
block `c / t`. In block m of a border row, the shift is ε·t − 1, where ε is
read in the table of the article, Section 6.3 (−1 is written 6t − 1 there,
that is, ε = 6):

| row   | block 0 | block 1 | block 2 | block 3 | block 4 | block 5 |
|-------|---------|---------|---------|---------|---------|---------|
| 0     | 3       | 5       | 3       | 5       | 3       | 5       |
| 1     | 5       | 1       | 5       | 1       | 6       | 6       |
| n − 2 | 6       | 6       | 6       | 6       | 5       | 1       |
| n − 1 | 1       | 3       | 1       | 3       | 1       | 3       |
-/

/-- The multiplier ε of block `m` of the border row `l`. -/
def eps (n l m : Nat) : Nat :=
  if l = 0 then (if m % 2 = 0 then 3 else 5)
  else if l = 1 then (if 4 ≤ m then 6 else if m % 2 = 0 then 5 else 1)
  else if l = n - 2 then (if m ≤ 3 then 6 else if m = 4 then 5 else 1)
  else (if m % 2 = 0 then 1 else 3)

/-- `l` is a border row. -/
def Border (n l : Nat) : Prop := l = 0 ∨ l = 1 ∨ l = n - 2 ∨ l = n - 1

instance (n l : Nat) : Decidable (Border n l) := by unfold Border; infer_instance

/-- The shift of the cell `(l, c)`: that of the block in a border row,
`a(l)` in a cyclic row. -/
def shift (t n : Nat) (a : Nat → Nat) (l c : Nat) : Nat :=
  if Border n l then eps n l (c / t) * t - 1 else a l

/-- The colour of the cell `(l, c)`: column minus shift, modulo n. -/
def colour (t n : Nat) (a : Nat → Nat) (l c : Nat) : Nat :=
  (c + n - shift t n a l c) % n

/--
The board seen as an `n × n` board in `n` colours, in the sense of step 0.
(`hn : 0 < n` is only used to say that a remainder modulo `n` is less
than `n`.)
-/
def board (t n : Nat) (a : Nat → Nat) (hn : 0 < n) (l c : Fin n) : Fin n :=
  ⟨colour t n a l c, Nat.mod_lt _ hn⟩

end Queens.Six
