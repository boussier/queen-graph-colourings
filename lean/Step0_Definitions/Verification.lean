/-
# Step 0 — A tool: checking a colouring by computation

For a given board, the definition of `IsColouring` is checked by going through
all the pairs of cells. This file writes this review as a computation
(`check`, which answers true or false), and proves that if the computation
answers "true", then the board is indeed a colouring (`check_correct`).

Nothing here has to be taken on trust: `check_correct` is a theorem, which
Lean checks like the others.
-/
import Step0_Definitions.Colouring

namespace Queens

/--
Goes through all the pairs of cells `(l, c)`, `(l', c')` and answers `true`
if no pair of cells that attack each other has the same colour twice.

These are the same four loops as in `colourings/verify.c`.
-/
def check {n k : Nat} (f : Fin n → Fin n → Fin k) : Bool :=
  (List.finRange n).all fun l =>
  (List.finRange n).all fun c =>
  (List.finRange n).all fun l' =>
  (List.finRange n).all fun c' =>
    !(decide (attack l c l' c')) || decide (f l c ≠ f l' c')

/-- If `check f` answers `true`, then `f` is a colouring. -/
theorem check_correct {n k : Nat} {f : Fin n → Fin n → Fin k}
    (h : check f = true) : IsColouring n k f := by
  intro l c l' c' hv
  simp only [check, List.all_eq_true] at h
  have := h l (List.mem_finRange l) c (List.mem_finRange c)
    l' (List.mem_finRange l') c' (List.mem_finRange c')
  simpa [hv] using this

/--
Number of pairs of cells that attack each other in the `n × n` board. Each pair
is counted in both directions by the four loops, hence the division by 2.

Used only to check the definition of `attack` (see `Examples.lean`).
-/
def numberOfPairs (n : Nat) : Nat :=
  let total (g : Nat → Nat) : Nat := ((List.range n).map g).sum
  (total fun l => total fun c => total fun l' => total fun c' =>
    if attack l c l' c' then 1 else 0) / 2

end Queens
