/-
# Step 2 — Tools: getting rid of the "modulo n"

The hypotheses of `Statement.lean` are written with remainders modulo `n`. For
reasoning, it is more convenient to have them as ordinary equalities
between integers: "x and y have the same remainder modulo n" becomes
"x = y, or x = y + n, or y = x + n" (when x and y are less than 2n).

This file does this translation once and for all. Nothing in it needs to be
reviewed: these are lemmas, all proved.
-/
import Step2_Admissible.Statement

namespace Queens

/-! ## 1. Two lemmas about remainders -/

/-- Two integers less than 2n that have the same remainder modulo n are equal, or
differ by n. -/
theorem mod_eq_case {n x y : Nat} (hx : x < 2 * n) (hy : y < 2 * n)
    (h : x % n = y % n) : x = y ∨ x = y + n ∨ y = x + n := by
  have claim : ∀ z, z < 2 * n → (z % n = z ∧ z < n) ∨ z % n + n = z := by
    intro z hz
    rcases Nat.lt_or_ge z n with h1 | h1
    · exact Or.inl ⟨Nat.mod_eq_of_lt h1, h1⟩
    · right
      rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      omega
  rcases claim x hx with ⟨h1, _⟩ | h1 <;> rcases claim y hy with ⟨h2, _⟩ | h2 <;> omega

/-- Conversely: two integers that are equal, or that differ by n, have the same
remainder modulo n. -/
theorem mod_eq_of_case {n x y : Nat} (h : x = y ∨ x = y + n ∨ y = x + n) :
    x % n = y % n := by
  rcases h with h | h | h
  · rw [h]
  · rw [h, Nat.add_mod_right]
  · rw [h, Nat.add_mod_right]

/-! ## 2. The admissibility hypotheses, without modulo -/

namespace Admissible

variable {W n : Nat} {a : Nat → Nat} (h : Admissible W n a)
include h

theorem n_pos : 0 < n := by
  have := h.order; have := h.W_min; omega

/-- W = 2·a(0) + 3: this is (A1), a(0) = (W−3)/2, with W odd. -/
theorem W_eq : W = 2 * a 0 + 3 := by
  have := h.A1_a0; have := h.W_odd; have := h.W_min; omega

/-- a(1) = a(0) + 2W, without modulo. -/
theorem a1_eq : a 1 = a 0 + 2 * W := by
  have h1 := h.A1_a1
  have := h.W_eq; have := h.order
  rw [Nat.mod_eq_of_lt (by omega)] at h1
  exact h1

/-- a(n−2) = a(0) + 2. -/
theorem a_n2 : a (n - 2) = a 0 + 2 := by
  have := h.order; have := h.W_min; have := h.a1_eq; have := h.W_eq
  have h1 := h.A1_sym 1 (by omega)
  have e : n - 1 - 1 = n - 2 := by omega
  rw [e] at h1
  omega

/-- a(n−1) = a(0) + 2W + 2. -/
theorem a_n1 : a (n - 1) = a 0 + 2 * W + 2 := by
  have := h.order; have := h.W_min; have := h.W_eq
  have h1 := h.A1_sym 0 h.n_pos
  rw [Nat.sub_zero] at h1
  omega

/-- The symmetry (A1), in the form a(n−1−l) + a(l) = n−1. -/
theorem sym {l : Nat} (hl : l < n) : a (n - 1 - l) + a l = n - 1 := by
  have := h.A1_sym l hl; have := h.perm_lt l hl; omega

/-- (A2) without modulo. -/
theorem A2_lin {l l' : Nat} (hl : l < n) (hl' : l' < n) (hne : l ≠ l') :
    ¬ (a l + l' = a l' + l ∨ a l + l' = a l' + l + n ∨ a l + l' + n = a l' + l) := by
  intro hd
  apply hne
  apply h.A2 l hl l' hl'
  apply mod_eq_of_case
  have := h.perm_lt l hl; have := h.perm_lt l' hl'
  omega

/-- (A3), the collisions, without modulo. -/
theorem A3_lin {l l' : Nat} (hlt : l < l') (hl' : l' < n)
    (hd : a l + l = a l' + l' ∨ a l + l = a l' + l' + n ∨ a l + l + n = a l' + l') :
    (l = 0 ∧ l' = n - 2) ∨ (l = 1 ∧ l' = n - 1) :=
  h.A3_collisions l' hl' l hlt (mod_eq_of_case (by omega))

/-- (A3), the excluded values, without modulo. -/
theorem A3_excluded_lin {l : Nat} (hl : l < n) :
    a l + l ≠ a 0 + 1 ∧ a l + l ≠ a 0 + 1 + n ∧ a l + l ≠ a 1 ∧ a l + l ≠ a 1 + n := by
  have hx := h.A3_excluded l hl
  have := h.order; have := h.W_min
  have h1 : a 1 % n = a 1 := Nat.mod_eq_of_lt (h.perm_lt 1 (by omega))
  refine ⟨fun e => hx.1 (mod_eq_of_case (Or.inl e)),
    fun e => hx.1 (mod_eq_of_case (Or.inr (Or.inl e))), fun e => hx.2 ?_, fun e => hx.2 ?_⟩
  · rw [e, h1]
  · rw [e, Nat.add_mod_right, h1]

/-- (A4), first part, without modulo. -/
theorem A4_one_lin {l : Nat} (hl : l < n) (hd : a l = a 1 + l ∨ a l + n = a 1 + l) :
    2 * W + 1 ≤ l := by
  apply h.A4_one l hl
  have := h.order; have := h.W_min
  have h1 : a 1 % n = a 1 := Nat.mod_eq_of_lt (h.perm_lt 1 (by omega))
  rw [← h1]
  apply mod_eq_of_case
  omega

/-- (A4), second part, without modulo. -/
theorem A4_two_lin {l : Nat} (hl : l < n)
    (hd : a l + 1 = a 0 + l ∨ a l + 1 + n = a 0 + l ∨ a l + 1 = a 0 + l + n) :
    2 * W + 2 ≤ l := by
  apply h.A4_two l hl
  apply mod_eq_of_case
  have := h.n_pos
  omega

/-- Two cells of `L` of the same colour, without modulo. -/
theorem L_eq_case {r c r' c' : Nat} (hr : r < n) (hc : c < n) (hr' : r' < n) (hc' : c' < n)
    (hE : L n a r c = L n a r' c') :
    c + a r' = c' + a r ∨ c + a r' = c' + a r + n ∨ c + a r' + n = c' + a r := by
  have := h.perm_lt r hr; have := h.perm_lt r' hr'
  unfold L at hE
  have := mod_eq_case (by omega) (by omega) hE
  omega

end Admissible

end Queens
