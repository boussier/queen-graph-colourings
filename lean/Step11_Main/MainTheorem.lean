/-
# Step 11 — The main theorem

> The n × n board can be coloured with n colours if and only if n is not
> one of the seven numbers 2, 3, 4, 6, 8, 9, 10.
>
> In other words: χ(Q_n) = n if and only if n ∉ {2, 3, 4, 6, 8, 9, 10}.

This is Theorem 1.12 of the article. This file proves nothing new:
it brings together

- all orders from 11 on (`AllOrders.lean`);
- the orders 1, 5 and 7, by the classical formula (step 7);
- the seven exceptions (`Exceptions.lean`);
- the link with the chromatic number of Mathlib (`ChromaticNumber.lean`).

This is THE file to read for the overall result. The first statement
involves only `Colourable` (step 0); the second, the queen graph
`queenGraph` (`ChromaticNumber.lean`) and the chromatic number of
Mathlib.
-/
import Step7_Classical.Theorem
import Step11_Main.AllOrders
import Step11_Main.Exceptions
import Step11_Main.ChromaticNumber

namespace Queens

/-- The empty board (n = 0) is colourable: there is nothing to colour. -/
theorem colourable_0 : Colourable 0 :=
  ⟨fun l _ => l.elim0, fun l _ _ _ _ => l.elim0⟩

/-- **Main theorem.** The n × n board can be coloured with n colours if and
only if n is not one of the seven numbers 2, 3, 4, 6, 8, 9, 10. -/
theorem main_theorem (n : Nat) :
    Colourable n ↔ n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact not_colourable_2 h
    · exact not_colourable_3 h
    · exact not_colourable_4 h
    · exact not_colourable_6 h
    · exact not_colourable_8 h
    · exact not_colourable_9 h
    · exact not_colourable_10 h
  · rintro ⟨h2, h3, h4, h6, h8, h9, h10⟩
    by_cases h11 : 11 ≤ n
    · exact colourable_from_11 n h11
    · rcases (by omega : n = 0 ∨ n = 1 ∨ n = 5 ∨ n = 7) with rfl | rfl | rfl | rfl
      · exact colourable_0
      · exact colourable_coprime_to_6 1 (by decide) (by decide)
      · exact colourable_coprime_to_6 5 (by decide) (by decide)
      · exact colourable_coprime_to_6 7 (by decide) (by decide)

/-- **The same, with the chromatic number.** χ(Q_n) = n if and only if n
is not one of the seven numbers 2, 3, 4, 6, 8, 9, 10. -/
theorem chromatic_number_queen_graph (n : Nat) :
    (queenGraph n).chromaticNumber = n ↔
      n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 4 ∧ n ≠ 6 ∧ n ≠ 8 ∧ n ≠ 9 ∧ n ≠ 10 := by
  rw [chi_eq_n_iff, main_theorem]

/-- In particular: χ(Q_n) = n for every n ≥ 11. -/
theorem chi_eq_n_from_11 (n : Nat) (h11 : 11 ≤ n) :
    (queenGraph n).chromaticNumber = n :=
  (chi_eq_n_iff n).2 (colourable_from_11 n h11)

/-- And χ(Q_27) = 27, the case with which everything began. -/
theorem chi_27 : (queenGraph 27).chromaticNumber = 27 :=
  chi_eq_n_from_11 27 (by decide)

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms main_theorem
#print axioms chromatic_number_queen_graph
#print axioms chi_eq_n_from_11

end Queens
