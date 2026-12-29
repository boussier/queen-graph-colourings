/-
# Step 2 — The proof, step by step

This file follows Section 3 of the article. Each "Step" of the text
becomes one or two lemmas here, in the same order.

Throughout the file, `h` is the hypothesis "`a` is an admissible sequence".
-/
import Step2_Admissible.LinearForm

namespace Queens
namespace Admissible

variable {W n : Nat} {a : Nat → Nat} (h : Admissible W n a)
include h

/-! ## Step 1 — L is a Latin square -/

/-- In a row of `L`, two cells of the same colour are the same cell. -/
theorem L_row {r c c' : Nat} (hr : r < n) (hc : c < n) (hc' : c' < n)
    (hE : L n a r c = L n a r c') : c = c' := by
  have := h.L_eq_case hr hc hr hc' hE
  omega

/-- In a column of `L`, two cells of the same colour are the same cell. -/
theorem L_column {r r' c : Nat} (hr : r < n) (hr' : r' < n) (hc : c < n)
    (hE : L n a r c = L n a r' c) : r = r' := by
  have := h.L_eq_case hr hc hr' hc hE
  have := h.perm_lt r hr; have := h.perm_lt r' hr'
  exact h.perm_inj r hr r' hr' (by omega)

/-! ## Step 2 — L has only four conflicts -/

/--
If two cells of `L` attack each other and have the same colour, it is one of the
four pairs of step 2 (written here in both directions):

    (0, n−2) and (n−2, 0)     (0, n−1) and (n−2, 1)
    (1, n−2) and (n−1, 0)     (1, n−1) and (n−1, 1)
-/
theorem step2 {l c l' c' : Nat} (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n)
    (hv : attack l c l' c') (hE : L n a l c = L n a l' c') :
    (l = 0 ∧ c = n - 2 ∧ l' = n - 2 ∧ c' = 0) ∨ (l = 0 ∧ c = n - 1 ∧ l' = n - 2 ∧ c' = 1) ∨
    (l = 1 ∧ c = n - 2 ∧ l' = n - 1 ∧ c' = 0) ∨ (l = 1 ∧ c = n - 1 ∧ l' = n - 1 ∧ c' = 1) ∨
    (l' = 0 ∧ c' = n - 2 ∧ l = n - 2 ∧ c = 0) ∨ (l' = 0 ∧ c' = n - 1 ∧ l = n - 2 ∧ c = 1) ∨
    (l' = 1 ∧ c' = n - 2 ∧ l = n - 1 ∧ c = 0) ∨ (l' = 1 ∧ c' = n - 1 ∧ l = n - 1 ∧ c = 1) := by
  have hcase := h.L_eq_case hl hc hl' hc' hE
  have := h.perm_lt l hl; have := h.perm_lt l' hl'
  have := h.order; have := h.W_min
  unfold attack at hv
  by_cases hll : l = l'
  · -- same row: impossible, L is a Latin square
    exfalso; subst hll; omega
  · -- distinct rows: a(l) ≠ a(l'), and (A2) forbids the diagonal
    have hinj : a l ≠ a l' := fun e => hll (h.perm_inj l hl l' hl' e)
    have hA2 := h.A2_lin hl hl' hll
    -- (A3): on the antidiagonal, only the rows (0, n−2) and (1, n−1)
    rcases Nat.lt_or_gt_of_ne hll with hlt | hlt
    · by_cases hd : a l + l = a l' + l' ∨ a l + l = a l' + l' + n ∨ a l + l + n = a l' + l'
      · have hcol : (c = n - 2 ∧ c' = 0) ∨ (c = n - 1 ∧ c' = 1) := by
          have := h.A3_lin hlt hl' hd; omega
        rcases h.A3_lin hlt hl' hd with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hcol with ⟨k, k'⟩ | ⟨k, k'⟩
        · exact Or.inl ⟨e, k, e', k'⟩
        · exact Or.inr (Or.inl ⟨e, k, e', k'⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e, k, e', k'⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, e', k'⟩)))
      · exfalso; omega
    · by_cases hd : a l' + l' = a l + l ∨ a l' + l' = a l + l + n ∨ a l' + l' + n = a l + l
      · have hcol : (c' = n - 2 ∧ c = 0) ∨ (c' = n - 1 ∧ c = 1) := by
          have := h.A3_lin hlt hl hd; omega
        rcases h.A3_lin hlt hl hd with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rcases hcol with ⟨k, k'⟩ | ⟨k, k'⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, e', k'⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, e', k'⟩)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨e, k, e', k'⟩))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨e, k, e', k'⟩))))))
      · exfalso; omega

/-! ## Step 3 — The swaps preserve the Latin square

The fact used: a(1) = a(0) + 2W, hence the rows 0 and 1 of `L` are
shifted by 2W columns with respect to each other. Likewise for the rows
n−2 and n−1.
-/

/-- A colour of row 0, column `c`, is found again in row 1 at column
`c + 2W` (modulo n). -/
theorem step3_high {c c' : Nat} (hc : c < n) (hc' : c' < n)
    (hE : L n a 0 c = L n a 1 c') : c' = c + 2 * W ∨ c' + W = c := by
  have := h.order; have := h.W_min; have := h.a1_eq
  have := h.L_eq_case (r := 0) (r' := 1) (by omega) hc (by omega) hc' hE
  omega

/-- A colour of row n−2, column `c`, is found again in row n−1 at
column `c + 2W` (modulo n). -/
theorem step3_low {c c' : Nat} (hc : c < n) (hc' : c' < n)
    (hE : L n a (n - 2) c = L n a (n - 1) c') : c' = c + 2 * W ∨ c' + W = c := by
  have := h.order; have := h.W_min; have := h.a_n2; have := h.a_n1
  have := h.L_eq_case (r := n - 2) (r' := n - 1) (by omega) hc (by omega) hc' hE
  omega

/-! ## Step 4 — The colours touched at the top and at the bottom are different -/

/-- K₁ and K₂ are disjoint: a cell of rows 0 or 1 in a column of C₁ never has
the colour of a cell of rows n−2 or n−1 in a column of C₂. -/
theorem step4 {r r' c c' : Nat} (hr : r = 0 ∨ r = 1) (hr' : r' = n - 2 ∨ r' = n - 1)
    (hC : C1 W c) (hC' : C2 W c') : L n a r c ≠ L n a r' c' := by
  intro hE
  have := h.order; have := h.W_min; have := h.W_eq
  have := h.a1_eq; have := h.a_n2; have := h.a_n1
  unfold C1 at hC; unfold C2 at hC'
  rcases hr with rfl | rfl <;> rcases hr' with rfl | rfl
  all_goals
    have := h.L_eq_case (by omega) (by omega) (by omega) (by omega) hE
    omega

/-! ## Step 5 — A colour touched by the top swap has no conflict any more

After the swap, the cell `(0, c)` with `c` in C₁ carries the colour
`L(1, c)`, and the cell `(1, c)` carries the colour `L(0, c)`. We compare them
with a cell `(l', c')` of a row `l' ≥ 2`, which carries the colour `L(l', c')`.
-/

/-- Item 3 of step 5: the cell `(0, c)`. -/
theorem step5_row0 {c l' c' : Nat} (hC : C1 W c) (h2 : 2 ≤ l') (hl' : l' < n)
    (hc' : c' < n) (hv : attack 0 c l' c') : L n a 1 c ≠ L n a l' c' := by
  intro hE
  have := h.order; have := h.W_min; have := h.W_eq; have := h.a1_eq
  have := h.perm_lt l' hl'
  unfold C1 at hC
  have hcase := h.L_eq_case (r := 1) (by omega) (by omega) hl' hc' hE
  have hinj : a 1 ≠ a l' := fun e => by
    have := h.perm_inj 1 (by omega) l' hl' e; omega
  have hA3 := h.A3_excluded_lin hl'
  unfold attack at hv
  by_cases hd : a l' = a 1 + l' ∨ a l' + n = a 1 + l'
  · have := h.A4_one_lin hl' hd; omega
  · omega

/-- Item 4 of step 5: the cell `(1, c)`. -/
theorem step5_row1 {c l' c' : Nat} (hC : C1 W c) (h2 : 2 ≤ l') (hl' : l' < n)
    (hc' : c' < n) (hv : attack 1 c l' c') : L n a 0 c ≠ L n a l' c' := by
  intro hE
  have := h.order; have := h.W_min; have := h.W_eq; have := h.a1_eq
  have := h.perm_lt l' hl'
  unfold C1 at hC
  have hcase := h.L_eq_case (r := 0) (by omega) (by omega) hl' hc' hE
  have hinj : a 0 ≠ a l' := fun e => by
    have := h.perm_inj 0 (by omega) l' hl' e; omega
  have hA3 := h.A3_excluded_lin hl'
  unfold attack at hv
  by_cases hd : a l' + 1 = a 0 + l' ∨ a l' + 1 + n = a 0 + l' ∨ a l' + 1 = a 0 + l' + n
  · have := h.A4_two_lin hl' hd; omega
  · omega

/-! ## Step 6 — The colours touched by the bottom swap

The article deduces this case from the previous one by the half-turn of the
board. Here we redo the computation directly: the symmetry (A1),
a(n−1−l) + a(l) = n−1, allows us to apply (A3) and (A4) to the row
`m = n−1−l'`, the image of `l'` under the half-turn. This is the same argument,
written without turning the board around.
-/

/-- The cell `(n−2, c)`, with `c` in C₂, which carries the colour `L(n−1, c)`. -/
theorem step6_row_n2 {c l' c' : Nat} (hC : C2 W c) (h2 : l' + 3 ≤ n)
    (hc' : c' < n) (hv : attack (n - 2) c l' c') : L n a (n - 1) c ≠ L n a l' c' := by
  intro hE
  have := h.order; have := h.W_min; have := h.W_eq; have := h.a1_eq; have := h.a_n1
  have hl' : l' < n := by omega
  have hm : n - 1 - l' < n := by omega
  have := h.perm_lt l' hl'; have := h.perm_lt _ hm; have := h.sym hl'
  unfold C2 at hC
  have hcase := h.L_eq_case (r := n - 1) (by omega) (by omega) hl' hc' hE
  have hinj : a (n - 1) ≠ a l' := fun e => by
    have := h.perm_inj (n - 1) (by omega) l' hl' e; omega
  have hA3 := h.A3_excluded_lin hm
  unfold attack at hv
  by_cases hd : a (n - 1 - l') + 1 = a 0 + (n - 1 - l') ∨
      a (n - 1 - l') + 1 + n = a 0 + (n - 1 - l') ∨ a (n - 1 - l') + 1 = a 0 + (n - 1 - l') + n
  · have := h.A4_two_lin hm hd; omega
  · omega

/-- The cell `(n−1, c)`, with `c` in C₂, which carries the colour `L(n−2, c)`. -/
theorem step6_row_n1 {c l' c' : Nat} (hC : C2 W c) (h2 : l' + 3 ≤ n)
    (hc' : c' < n) (hv : attack (n - 1) c l' c') : L n a (n - 2) c ≠ L n a l' c' := by
  intro hE
  have := h.order; have := h.W_min; have := h.W_eq; have := h.a1_eq; have := h.a_n2
  have hl' : l' < n := by omega
  have hm : n - 1 - l' < n := by omega
  have := h.perm_lt l' hl'; have := h.perm_lt _ hm; have := h.sym hl'
  unfold C2 at hC
  have hcase := h.L_eq_case (r := n - 2) (by omega) (by omega) hl' hc' hE
  have hinj : a (n - 2) ≠ a l' := fun e => by
    have := h.perm_inj (n - 2) (by omega) l' hl' e; omega
  have hA3 := h.A3_excluded_lin hm
  unfold attack at hv
  by_cases hd : a (n - 1 - l') = a 1 + (n - 1 - l') ∨ a (n - 1 - l') + n = a 1 + (n - 1 - l')
  · have := h.A4_one_lin hm hd; omega
  · omega

end Admissible
end Queens
