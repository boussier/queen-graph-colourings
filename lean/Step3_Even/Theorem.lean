/-
# Step 3 — The theorem

> A suitable band of order n gives a colouring of the n × n board in
> n colours.

This is the proposition of Section 6 of the article (Proposition 6.3 of
the article). The hypotheses and the construction are in `Statement.lean`;
"colouring" is the definition of step 0.
-/
import Step3_Even.Proof

namespace Queens.EvenOrders

/-- A band has an order n > 0. -/
theorem Band.n_pos {n : Nat} {b : Nat → Nat} (hB : Band n b) : 0 < n := by
  have := hB.n_min; omega

/-- **1. Proposition.** If `b` is a band and `T` a valid choice of options,
the board constructed is a colouring in `n` colours. -/
theorem proposition_even {n : Nat} {b : Nat → Nat} {T : Nat → Bool}
    (hB : Band n b) (hT : ValidChoice n b T) :
    IsColouring n n (board n b T hB.n_pos) := by
  intro l c l' c' hv hE
  exact without_conflict hB hT l.isLt c.isLt l'.isLt c'.isLt hv (congrArg Fin.val hE)

/-- **2. A suitable band has a valid choice**: give option A to the
free classes, option B to the others. -/
theorem choice_of_suitable {n : Nat} {b : Nat → Nat} (h : Suitable n b) :
    ∃ T : Nat → Bool, ValidChoice n b T := by
  classical
  refine ⟨fun t => decide (FreeClass n b t), fun t ht => ⟨fun e => ?_, fun e => ?_⟩⟩
  · exact of_decide_eq_true e
  · have non : ¬ FreeClass n b t := of_decide_eq_false e
    rcases h.2 t ht with h1 | h1
    · exact absurd h1 non
    · exact h1

/-- **3. Corollary.** If there exists a suitable band of order `n`, the
`n × n` board is colourable. -/
theorem colourable_of_suitable {n : Nat} {b : Nat → Nat} (h : Suitable n b) :
    Colourable n := by
  obtain ⟨T, hT⟩ := choice_of_suitable h
  exact ⟨board n b T h.1.n_pos, proposition_even h.1 hT⟩

/-! ## Remark: the two columns that the band does not use

The article (Section 6) notes that, by (P1), the band uses all the columns except
h−1 and n−1. Here is the half that is needed: `b` never takes these two values,
and (P1) can be written without modulo.
-/

/-- b(n−1−l) + b(l) = n−2, and b(l) is neither n−1 nor h−1. -/
theorem Band.columns_free {n : Nat} {b : Nat → Nat} (hB : Band n b)
    {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ n - 2) :
    b (n - 1 - l) + b l = n - 2 ∧ b l ≠ n - 1 ∧ b l ≠ n / 2 - 1 :=
  hB.sym h1 h2

/-! ## What the result rests on

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (proof with holes) nor
`Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms proposition_even
#print axioms colourable_of_suitable

end Queens.EvenOrders
