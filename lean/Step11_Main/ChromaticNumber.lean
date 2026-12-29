/-
# Step 11 — The chromatic number of the queen graph

The *queen graph* Q_n has as vertices the n² cells of the n × n board; two
cells are joined when they attack each other (same row, same column or same
diagonal). Its *chromatic number* χ(Q_n) is the smallest number of
colours of a colouring.

This file relates the definition of step 0 (`Colourable`) to the notions of
Mathlib, the mathematical library of Lean (`SimpleGraph`,
`chromaticNumber`), which mathematicians who use Lean know:

- `colourable_iff`: `Colourable n` says exactly that Q_n can be coloured with n
  colours in the sense of Mathlib;
- `at_least_n`: χ(Q_n) ≥ n (the n cells of a row attack each other pairwise);
- `chi_eq_n_iff`: χ(Q_n) = n if and only if `Colourable n`.

This is a file to read: `queenGraph` is the definition of the graph.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Step0_Definitions.Colouring
import Step0_Definitions.Properties

namespace Queens

/-- The queen graph Q_n: the vertices are the cells (row, column),
two cells are joined when they attack each other (step 0). -/
def queenGraph (n : Nat) : SimpleGraph (Fin n × Fin n) where
  Adj p q := attack p.1 p.2 q.1 q.2
  symm := ⟨fun _ _ h => attack_symmetric h⟩
  loopless := ⟨fun _ h => h.1.elim (fun h' => h' rfl) (fun h' => h' rfl)⟩

/-- Whether two cells are joined can be decided by computation. -/
instance (n : Nat) : DecidableRel (queenGraph n).Adj :=
  fun p q => inferInstanceAs (Decidable (attack p.1 p.2 q.1 q.2))

/-! Checks of the definition, on the 8 × 8 board: two cells of the same
row, of the same column or of the same diagonal are joined; a knight's
move is not; a cell is not joined to itself. -/

example : (queenGraph 8).Adj (0, 0) (0, 7) := by decide
example : (queenGraph 8).Adj (0, 3) (7, 3) := by decide
example : (queenGraph 8).Adj (0, 0) (7, 7) := by decide
example : (queenGraph 8).Adj (0, 7) (7, 0) := by decide
example : ¬ (queenGraph 8).Adj (0, 0) (1, 2) := by decide
example : ¬ (queenGraph 8).Adj (3, 3) (3, 3) := by decide

/-- `Colourable n` (step 0) says exactly that the queen graph Q_n can be
coloured with n colours, in the sense of Mathlib. -/
theorem colourable_iff (n : Nat) : Colourable n ↔ (queenGraph n).Colorable n := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨SimpleGraph.Coloring.mk (fun p => f p.1 p.2) (fun {p q} h => hf p.1 p.2 q.1 q.2 h)⟩
  · rintro ⟨C⟩
    exact ⟨fun l c => C (l, c), fun l c l' c' h => C.valid (v := (l, c)) (w := (l', c')) h⟩

/-- At least n colours are needed: χ(Q_n) ≥ n. The n cells of the first row
attack each other pairwise. -/
theorem at_least_n (n : Nat) : (n : ℕ∞) ≤ (queenGraph n).chromaticNumber := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · refine SimpleGraph.le_chromaticNumber_of_pairwise_adj (ι := Fin n) (by simp)
      (fun c => (⟨0, hn⟩, c)) ?_
    intro c c' hcc
    exact ⟨Or.inr (fun e => hcc (Fin.ext e)), Or.inl rfl⟩

/-- **χ(Q_n) = n if and only if the n × n board is colourable with n
colours.** -/
theorem chi_eq_n_iff (n : Nat) :
    (queenGraph n).chromaticNumber = n ↔ Colourable n := by
  rw [colourable_iff, ← SimpleGraph.chromaticNumber_le_iff_colorable]
  exact ⟨fun h => h.le, fun h => le_antisymm h (at_least_n n)⟩

end Queens
