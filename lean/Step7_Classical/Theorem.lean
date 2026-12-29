/-
# Step 7 — The theorem

> If `n` is a multiple of neither 2 nor 3, the classical formula `c + 2l`
> modulo `n` is a colouring of the `n × n` board in `n` colours.

This is the first case of the proof of the corollary of Section 5 of the article
and the reminder at the beginning of the article ("Background").

This is THE file to review, together with `Formula.lean`: six statements. They
involve only the two formulas of `Formula.lean` and the definitions of
step 0 (`IsColouring`, `Colourable`). The proofs are in
`Proof.lean`.

"n is a multiple of neither 2 nor 3" is written `n % 2 = 1` and `n % 3 ≠ 0`
(`n % 2` is the remainder of n modulo 2). Statement 4 says that this is the same
as "n is coprime to 6".
-/
import Step7_Classical.Proof

namespace Queens

/-- **1. Theorem.** If n is a multiple of neither 2 nor 3, the formula
`c + 2l` modulo n is a colouring of the n × n board in n colours. -/
theorem classical_is_colouring (n : Nat) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    IsColouring n n (classicalColour n) := by
  intro l c l' c' hv hE
  exact classical_without_conflict h2 h3 l.isLt c.isLt l'.isLt c'.isLt hv
    (congrArg Fin.val hE)

/-- **2. The formula of the article.** Under the same hypothesis, `c − 2l` modulo n
is also a colouring. -/
theorem article_is_colouring (n : Nat) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    IsColouring n n (articleColour n) := by
  intro l c l' c' hv hE
  exact article_without_conflict h2 h3 l.isLt c.isLt l'.isLt c'.isLt hv
    (congrArg Fin.val hE)

/-- **3. Corollary.** If n is a multiple of neither 2 nor 3, the n × n board
is colourable. -/
theorem colourable_coprime_to_6 (n : Nat) (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0) :
    Colourable n :=
  ⟨classicalColour n, classical_is_colouring n h2 h3⟩

/-- **4. "Coprime to 6".** The greatest common divisor of n and 6
equals 1 if and only if n is a multiple of neither 2 nor 3. -/
theorem coprime_to_6_iff (n : Nat) :
    Nat.gcd n 6 = 1 ↔ n % 2 = 1 ∧ n % 3 ≠ 0 :=
  gcd_6_iff n

/-- **5. The corollary, stated with "coprime to 6".** -/
theorem colourable_coprime_to_6' (n : Nat) (h : Nat.gcd n 6 = 1) :
    Colourable n :=
  have h' := (coprime_to_6_iff n).mp h
  colourable_coprime_to_6 n h'.1 h'.2

/-- **6. The hypothesis cannot be weakened.** For n ≥ 1, the formula
`c + 2l` is a colouring if and only if n is a multiple of neither 2 nor
3.

(This does not say that the other boards are not colourable: only
that this particular formula does not colour them.) -/
theorem classical_iff (n : Nat) (hn : 0 < n) :
    IsColouring n n (classicalColour n) ↔ n % 2 = 1 ∧ n % 3 ≠ 0 := by
  constructor
  · intro hC
    constructor
    · rcases Nat.mod_two_eq_zero_or_one n with h | h
      · exact absurd hC (classical_rejected_even hn h)
      · exact h
    · intro h
      exact classical_rejected_multiple_of_3 hn h hC
  · intro h
    exact classical_is_colouring n h.1 h.2

/-! ## What the result rests on

We expect only standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (proof with holes) nor
`Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms classical_is_colouring
#print axioms article_is_colouring
#print axioms colourable_coprime_to_6'
#print axioms classical_iff

end Queens
