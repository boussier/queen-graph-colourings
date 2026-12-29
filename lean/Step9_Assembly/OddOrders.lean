/-
# Step 9 — Assembly: the odd orders

> The n × n board can be coloured with n colours for every odd n, except 3
> and 9.

This is the corollary of the article, Section 5 ("every odd order from 5 on,
except 9"). It brings together three results already established:

- n coprime to 6: the classical formula (step 7);
- n = 15: a board checked cell by cell (step 8);
- n an odd multiple of 3, from 21 on: an admissible sequence exists
  (step 4) and gives a colouring (step 2).

This is THE file to read for the odd orders: three statements, which
involve only `Colourable` (step 0).
-/
import Step4_Odd.Theorem
import Step7_Classical.Theorem
import Step8_SmallOrders.Board15

namespace Queens

/-- **1. Theorem.** Every board of odd order, other than 3 and 9, is
colourable. -/
theorem colourable_odd (n : Nat) (h2 : n % 2 = 1) (h3 : n ≠ 3) (h9 : n ≠ 9) :
    Colourable n := by
  by_cases t : n % 3 = 0
  · -- n is a multiple of 3: it is 15, or else n ≥ 21
    by_cases q : n = 15
    · rw [q]; exact colourable_15
    · exact colourable_odd_multiple_of_3' n h2 t (by omega)
  · -- n is a multiple of neither 2 nor 3
    exact colourable_coprime_to_6 n h2 t

/-- **2. The corollary, as stated in the article, Section 5.** Every board of
odd order from 5 on, except 9, is colourable. -/
theorem corollary_odd (n : Nat) (h2 : n % 2 = 1) (h5 : 5 ≤ n) (h9 : n ≠ 9) :
    Colourable n :=
  colourable_odd n h2 (by omega) h9

/-- **3. The exception 3 is a genuine exception.** The 3 × 3 board is not
colourable: the four cells of the corner attack each other pairwise, and there
are only three colours. (Nothing of the kind is proved here for 9.) -/
theorem non_colourable_3 : ¬ Colourable 3 := by
  intro ⟨f, h⟩
  have impossible : ∀ x y z t : Fin 3,
      ¬ (x ≠ y ∧ x ≠ z ∧ x ≠ t ∧ y ≠ z ∧ y ≠ t ∧ z ≠ t) := by decide
  exact impossible (f 0 0) (f 0 1) (f 1 0) (f 1 1)
    ⟨h 0 0 0 1 (by decide), h 0 0 1 0 (by decide), h 0 0 1 1 (by decide),
     h 0 1 1 0 (by decide), h 0 1 1 1 (by decide), h 1 0 1 1 (by decide)⟩

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms colourable_odd

end Queens
