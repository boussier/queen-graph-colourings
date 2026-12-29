/-
# Step 2 — The theorem

> If `a` is an admissible sequence for `n = 3W`, then the board `L'` built
> from `a` is a colouring of the `n × n` board with `n` colours.

This is the theorem of Section 3 of the article. The hypotheses and the
construction are in `Statement.lean`; "colouring" is the definition of
step 0.
-/
import Step2_Admissible.Assembly

namespace Queens

/-- **Theorem.** The board built from an admissible sequence is a
colouring with `n` colours. -/
theorem theorem_admissible {W n : Nat} {a : Nat → Nat} (h : Admissible W n a) :
    IsColouring n n (board W n a h.n_pos) := by
  intro l c l' c' hv hE
  exact h.without_conflict l.isLt c.isLt l'.isLt c'.isLt hv (congrArg Fin.val hE)

/-- **Corollary.** If there exists an admissible sequence for `n = 3W`, the
`n × n` board is colourable. -/
theorem colourable_of_admissible {W n : Nat} {a : Nat → Nat} (h : Admissible W n a) :
    Colourable n :=
  ⟨board W n a h.n_pos, theorem_admissible h⟩

/-! ## Remark about hypothesis (A3)

The article writes (A3) as follows: the value a(0) is taken twice by
[a(l) + l] (rows 0 and n−2), the value [a(1)+1] twice (rows 1 and n−1),
the values [a(0)+1] and a(1) never, and every other value exactly once.

`Statement.lean` asks for two things only: no repetition other than these two
pairs of rows (`A3_collisions`), and the two values never taken
(`A3_excluded`). The two theorems below show that the two
repetitions do occur: they follow from (A1). The statement in Lean therefore
says the same thing as that of the text.
-/

/-- The rows 0 and n−2 give the same value of [a(l) + l], namely a(0). -/
theorem Admissible.A3_repetition_0 {W n : Nat} {a : Nat → Nat} (h : Admissible W n a) :
    (a 0 + 0) % n = (a (n - 2) + (n - 2)) % n ∧ (a 0 + 0) % n = a 0 := by
  have := h.order; have := h.W_min; have := h.a_n2; have := h.W_eq
  exact ⟨mod_eq_of_case (by omega), Nat.mod_eq_of_lt (by omega)⟩

/-- The rows 1 and n−1 give the same value of [a(l) + l], namely [a(1)+1]. -/
theorem Admissible.A3_repetition_1 {W n : Nat} {a : Nat → Nat} (h : Admissible W n a) :
    (a 1 + 1) % n = (a (n - 1) + (n - 1)) % n := by
  have := h.order; have := h.W_min; have := h.a_n1; have := h.a1_eq
  exact mod_eq_of_case (by omega)

/-! ## What the result rests upon

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes) nor
`Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms theorem_admissible

end Queens
