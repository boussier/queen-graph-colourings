/-
# Step 2 — The assembly

The lemmas of `Proof.lean` speak about the square `L`. This file deduces from
them the result about `L'`, the square after the two swaps: two cells of `L'`
that attack each other never have the same colour.

The method: each cell of `L'` is of one of five kinds (see
`sourceRow_cases`), and we go through the pairs of kinds.
-/
import Step0_Definitions.Properties
import Step2_Admissible.Proof

namespace Queens

/--
The five kinds of cells of `L'`:
- an **ordinary** cell, which the swaps do not touch;
- the cells `(0, c)` and `(1, c)` with `c` in C₁ (top swap);
- the cells `(n−2, c)` and `(n−1, c)` with `c` in C₂ (bottom swap).
-/
theorem sourceRow_cases {W : Nat} (hW : 3 ≤ W) (n l c : Nat) :
    (sourceRow W n l c = l ∧ ¬ (l ≤ 1 ∧ C1 W c) ∧ ¬ ((l = n - 2 ∨ l = n - 1) ∧ C2 W c)) ∨
    (l = 0 ∧ C1 W c ∧ sourceRow W n l c = 1) ∨
    (l = 1 ∧ C1 W c ∧ sourceRow W n l c = 0) ∨
    (l = n - 2 ∧ C2 W c ∧ sourceRow W n l c = n - 1) ∨
    (l = n - 1 ∧ C2 W c ∧ sourceRow W n l c = n - 2) := by
  -- a column is never both in C₁ and in C₂
  have disjoint : C1 W c → C2 W c → False := by
    intro h1 h2; unfold C1 at h1; unfold C2 at h2; omega
  unfold sourceRow
  by_cases h1 : C1 W c
  · rw [ite_eq_left h1]
    by_cases l0 : l = 0
    · rw [ite_eq_left l0]; exact Or.inr (Or.inl ⟨l0, h1, rfl⟩)
    · rw [ite_eq_right l0]
      by_cases l1 : l = 1
      · rw [ite_eq_left l1]; exact Or.inr (Or.inr (Or.inl ⟨l1, h1, rfl⟩))
      · rw [ite_eq_right l1]
        exact Or.inl ⟨rfl, fun hx => by omega, fun hx => disjoint h1 hx.2⟩
  · rw [ite_eq_right h1]
    by_cases h2 : C2 W c
    · rw [ite_eq_left h2]
      by_cases l0 : l = n - 2
      · rw [ite_eq_left l0]; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l0, h2, rfl⟩)))
      · rw [ite_eq_right l0]
        by_cases l1 : l = n - 1
        · rw [ite_eq_left l1]; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l1, h2, rfl⟩)))
        · rw [ite_eq_right l1]
          exact Or.inl ⟨rfl, fun hx => h1 hx.2, fun hx => by omega⟩
    · rw [ite_eq_right h2]
      exact Or.inl ⟨rfl, fun hx => h1 hx.2, fun hx => h2 hx.2⟩

namespace Admissible

variable {W n : Nat} {a : Nat → Nat} (h : Admissible W n a)
include h

/-- A column of C₁ is a column of the board. -/
theorem C1_lt {c : Nat} (hC : C1 W c) : c < n := by
  have := h.order; have := h.W_min; unfold C1 at hC; omega

/-- A column of C₂ is a column of the board. -/
theorem C2_lt {c : Nat} (hC : C2 W c) : c < n := by
  have := h.order; have := h.W_min; unfold C2 at hC; omega

/-! ## A cell touched by a swap, against any other cell -/

/-- The cell `(0, c)`, `c` in C₁ (it carries the colour `L(1, c)`). -/
theorem conflict_high0 {c l' c' : Nat} (hC : C1 W c) (hl' : l' < n) (hc' : c' < n)
    (hv : attack 0 c l' c') : L n a 1 c ≠ L' W n a l' c' := by
  have hc := h.C1_lt hC
  have := h.order; have := h.W_min
  unfold L'
  rcases sourceRow_cases h.W_min n l' c' with
    ⟨hs, hN1, hN2⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ <;> rw [hs]
  · -- ordinary cell
    by_cases h2 : 2 ≤ l'
    · exact h.step5_row0 hC h2 hl' hc' hv
    · intro hE
      have h01 : l' = 0 ∨ l' = 1 := by omega
      rcases h01 with rfl | rfl
      · have := h.step3_high hc' hc hE.symm
        unfold C1 at hC hN1; omega
      · have := h.L_row (r := 1) (by omega) hc hc' hE
        subst this; exact hN1 ⟨by omega, hC⟩
  · -- the other cell is (0, c'): same source row, hence same cell
    intro hE
    have := h.L_row (r := 1) (by omega) hc hc' hE
    unfold attack at hv; omega
  · -- the other cell is (1, c'): two columns of C₁ are never neighbours
    intro hE
    have := h.step3_high hc' hc hE.symm
    unfold attack at hv; unfold C1 at hC hC'; omega
  · exact h.step4 (Or.inr rfl) (Or.inr rfl) hC hC'
  · exact h.step4 (Or.inr rfl) (Or.inl rfl) hC hC'

/-- The cell `(1, c)`, `c` in C₁ (it carries the colour `L(0, c)`). -/
theorem conflict_high1 {c l' c' : Nat} (hC : C1 W c) (hl' : l' < n) (hc' : c' < n)
    (hv : attack 1 c l' c') : L n a 0 c ≠ L' W n a l' c' := by
  have hc := h.C1_lt hC
  have := h.order; have := h.W_min
  unfold L'
  rcases sourceRow_cases h.W_min n l' c' with
    ⟨hs, hN1, hN2⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ <;> rw [hs]
  · by_cases h2 : 2 ≤ l'
    · exact h.step5_row1 hC h2 hl' hc' hv
    · intro hE
      have h01 : l' = 0 ∨ l' = 1 := by omega
      rcases h01 with rfl | rfl
      · have := h.L_row (r := 0) (by omega) hc hc' hE
        subst this; exact hN1 ⟨by omega, hC⟩
      · have := h.step3_high hc hc' hE
        unfold C1 at hC hN1; omega
  · intro hE
    have := h.step3_high hc hc' hE
    unfold attack at hv; unfold C1 at hC hC'; omega
  · intro hE
    have := h.L_row (r := 0) (by omega) hc hc' hE
    unfold attack at hv; omega
  · exact h.step4 (Or.inl rfl) (Or.inr rfl) hC hC'
  · exact h.step4 (Or.inl rfl) (Or.inl rfl) hC hC'

/-- The cell `(n−2, c)`, `c` in C₂ (it carries the colour `L(n−1, c)`). -/
theorem conflict_low2 {c l' c' : Nat} (hC : C2 W c) (hl' : l' < n) (hc' : c' < n)
    (hv : attack (n - 2) c l' c') : L n a (n - 1) c ≠ L' W n a l' c' := by
  have hc := h.C2_lt hC
  have := h.order; have := h.W_min
  unfold L'
  rcases sourceRow_cases h.W_min n l' c' with
    ⟨hs, hN1, hN2⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ <;> rw [hs]
  · by_cases h2 : l' + 3 ≤ n
    · exact h.step6_row_n2 hC h2 hc' hv
    · intro hE
      have h01 : l' = n - 2 ∨ l' = n - 1 := by omega
      rcases h01 with rfl | rfl
      · have := h.step3_low hc' hc hE.symm
        unfold C2 at hC hN2; omega
      · have := h.L_row (r := n - 1) (by omega) hc hc' hE
        subst this; exact hN2 ⟨Or.inr rfl, hC⟩
  · exact (h.step4 (Or.inr rfl) (Or.inr rfl) hC' hC).symm
  · exact (h.step4 (Or.inl rfl) (Or.inr rfl) hC' hC).symm
  · intro hE
    have := h.L_row (r := n - 1) (by omega) hc hc' hE
    unfold attack at hv; omega
  · intro hE
    have := h.step3_low hc' hc hE.symm
    unfold attack at hv; unfold C2 at hC hC'; omega

/-- The cell `(n−1, c)`, `c` in C₂ (it carries the colour `L(n−2, c)`). -/
theorem conflict_low1 {c l' c' : Nat} (hC : C2 W c) (hl' : l' < n) (hc' : c' < n)
    (hv : attack (n - 1) c l' c') : L n a (n - 2) c ≠ L' W n a l' c' := by
  have hc := h.C2_lt hC
  have := h.order; have := h.W_min
  unfold L'
  rcases sourceRow_cases h.W_min n l' c' with
    ⟨hs, hN1, hN2⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ | ⟨rfl, hC', hs⟩ <;> rw [hs]
  · by_cases h2 : l' + 3 ≤ n
    · exact h.step6_row_n1 hC h2 hc' hv
    · intro hE
      have h01 : l' = n - 2 ∨ l' = n - 1 := by omega
      rcases h01 with rfl | rfl
      · have := h.L_row (r := n - 2) (by omega) hc hc' hE
        subst this; exact hN2 ⟨Or.inl rfl, hC⟩
      · have := h.step3_low hc hc' hE
        unfold C2 at hC hN2; omega
  · exact (h.step4 (Or.inr rfl) (Or.inl rfl) hC' hC).symm
  · exact (h.step4 (Or.inl rfl) (Or.inl rfl) hC' hC).symm
  · intro hE
    have := h.step3_low hc hc' hE
    unfold attack at hv; unfold C2 at hC hC'; omega
  · intro hE
    have := h.L_row (r := n - 2) (by omega) hc hc' hE
    unfold attack at hv; omega

/-! ## The result about L′ -/

/-- Two cells of `L'` that attack each other do not have the same colour. -/
theorem without_conflict {l c l' c' : Nat} (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n)
    (hv : attack l c l' c') : L' W n a l c ≠ L' W n a l' c' := by
  have := h.order; have := h.W_min
  have hv' := attack_symmetric hv
  -- kind of the first cell
  rcases sourceRow_cases h.W_min n l c with
    ⟨hs, hN1, hN2⟩ | ⟨rfl, hC, hs⟩ | ⟨rfl, hC, hs⟩ | ⟨rfl, hC, hs⟩ | ⟨rfl, hC, hs⟩
  · -- first cell ordinary: we look at the kind of the second one
    rcases sourceRow_cases h.W_min n l' c' with
      ⟨hs', hN1', hN2'⟩ | ⟨rfl, hC', hs'⟩ | ⟨rfl, hC', hs'⟩ | ⟨rfl, hC', hs'⟩ | ⟨rfl, hC', hs'⟩
    · -- two ordinary cells: step 2, the four conflicts of L all have
      -- a cell touched by a swap
      intro hE
      unfold L' at hE
      rw [hs, hs'] at hE
      have h4 := h.step2 hl hc hl' hc' hv hE
      unfold C1 at hN1 hN1'; unfold C2 at hN2 hN2'
      omega
    · intro hE; apply h.conflict_high0 hC' hl hc hv'
      rw [hE]; unfold L'; rw [hs']
    · intro hE; apply h.conflict_high1 hC' hl hc hv'
      rw [hE]; unfold L'; rw [hs']
    · intro hE; apply h.conflict_low2 hC' hl hc hv'
      rw [hE]; unfold L'; rw [hs']
    · intro hE; apply h.conflict_low1 hC' hl hc hv'
      rw [hE]; unfold L'; rw [hs']
  · have := h.conflict_high0 hC hl' hc' hv
    unfold L' at this ⊢; rw [hs]; exact this
  · have := h.conflict_high1 hC hl' hc' hv
    unfold L' at this ⊢; rw [hs]; exact this
  · have := h.conflict_low2 hC hl' hc' hv
    unfold L' at this ⊢; rw [hs]; exact this
  · have := h.conflict_low1 hC hl' hc' hv
    unfold L' at this ⊢; rw [hs]; exact this

end Admissible
end Queens
