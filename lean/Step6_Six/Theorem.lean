/-
# Step 6 — Proposition D

> Let n = 6t with t ≥ 4. If `a` satisfies (S1), (S2), (T1), (T2), (T3), the
> board constructed — cyclic rows in the middle, two border rows on each
> side — is a colouring of the n × n board with n colours.

This is Proposition D of the article, Section 6.3. The hypotheses and the
construction are in `Statement.lean`; "colouring" is the definition of
step 0.
-/
import Step6_Six.Proof

namespace Queens.Six

/-- Under the hypotheses of Proposition D, n > 0. -/
theorem HypD.n_pos {t n : Nat} {a : Nat → Nat} (hD : HypD t n a) : 0 < n := by
  have := hD.order; have := hD.t_min; omega

/-- **1. Proposition D.** The board constructed from `a` is a colouring
with `n` colours. -/
theorem proposition_D {t n : Nat} {a : Nat → Nat} (hD : HypD t n a) :
    IsColouring n n (board t n a hD.n_pos) := by
  intro l c l' c' hv hE
  exact without_conflict hD l.isLt c.isLt l'.isLt c'.isLt hv (congrArg Fin.val hE)

/-- **2. Corollary.** If there exists a map satisfying the hypotheses of
Proposition D for `n = 6t`, the `n × n` board is colourable. -/
theorem colourable_of_hypD {t n : Nat} {a : Nat → Nat} (hD : HypD t n a) : Colourable n :=
  ⟨board t n a hD.n_pos, proposition_D hD⟩

/-! ## What the result rests on

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms proposition_D

end Queens.Six
