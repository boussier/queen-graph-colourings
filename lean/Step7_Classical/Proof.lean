/-
# Step 7 — The proof

There is nothing to review here: these are lemmas, all proved. The statements to
review are in `Theorem.lean`.

The argument is the one made by hand. Take two cells that attack each other,
of the same colour, and let d = l′ − l. The difference of the two colours is a
multiple of n; but it equals

- c − c′   if the cells are in the same row;
- 2d       if they are in the same column;
- 3d or d  if they are on the same diagonal (for c + 2l; d or 3d for
  c − 2l).

Since |d| < n and |c − c′| < n, and since n is a multiple of neither 2 nor 3, this
forces d = 0 and c = c′: the two cells are the same, which is excluded.

This file uses only Lean itself (not Mathlib).
-/
import Step7_Classical.Formula

namespace Queens

/-! ## 1. Removing the "modulo n" -/

/-- Two integers less than 3n that have the same remainder modulo n are equal, or
differ by n, or differ by 2n. -/
theorem mod_eq_case3 {n x y : Nat} (hx : x < 3 * n) (hy : y < 3 * n)
    (h : x % n = y % n) :
    x = y ∨ x = y + n ∨ y = x + n ∨ x = y + 2 * n ∨ y = x + 2 * n := by
  have ex := Nat.div_add_mod x n
  have ey := Nat.div_add_mod y n
  have qx : x / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have qy : y / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  generalize x / n = q at ex qx
  generalize y / n = q' at ey qy
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  have hq' : q' = 0 ∨ q' = 1 ∨ q' = 2 := by omega
  rcases hq with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> omega

/-! ## 2. Two cells that attack each other do not have the same colour -/

/-- The formula c + 2l, on natural numbers. -/
theorem classical_without_conflict {n l c l' c' : Nat}
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n)
    (hv : attack l c l' c') :
    (c + 2 * l) % n ≠ (c' + 2 * l') % n := by
  intro hE
  have hcases := mod_eq_case3 (by omega) (by omega) hE
  unfold attack at hv
  omega

/-- The formula c − 2l, on natural numbers. -/
theorem article_without_conflict {n l c l' c' : Nat}
    (h2 : n % 2 = 1) (h3 : n % 3 ≠ 0)
    (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n)
    (hv : attack l c l' c') :
    (c + 2 * (n - l)) % n ≠ (c' + 2 * (n - l')) % n := by
  intro hE
  have hcases := mod_eq_case3 (by omega) (by omega) hE
  unfold attack at hv
  omega

/-! ## 3. Converse: when n is even or a multiple of 3, the formula fails -/

/-- If n is even, the cells (0, 0) and (n/2, 0), in the same column, both
have the colour 0. -/
theorem classical_rejected_even {n : Nat} (hn : 0 < n) (h : n % 2 = 0) :
    ¬ IsColouring n n (classicalColour n) := by
  intro hC
  have hm : n / 2 < n := by omega
  refine hC ⟨0, hn⟩ ⟨0, hn⟩ ⟨n / 2, hm⟩ ⟨0, hn⟩ ?_ ?_
  · show attack 0 0 (n / 2) 0
    unfold attack; omega
  · apply Fin.ext
    show (0 + 2 * 0) % n = (0 + 2 * (n / 2)) % n
    have e : 0 + 2 * (n / 2) = n := by omega
    rw [e, Nat.mod_self]
    exact Nat.zero_mod n

/-- If n is a multiple of 3, the cells (0, 0) and (n/3, n/3), on the same
diagonal, both have the colour 0. -/
theorem classical_rejected_multiple_of_3 {n : Nat} (hn : 0 < n) (h : n % 3 = 0) :
    ¬ IsColouring n n (classicalColour n) := by
  intro hC
  have hm : n / 3 < n := by omega
  refine hC ⟨0, hn⟩ ⟨0, hn⟩ ⟨n / 3, hm⟩ ⟨n / 3, hm⟩ ?_ ?_
  · show attack 0 0 (n / 3) (n / 3)
    unfold attack; omega
  · apply Fin.ext
    show (0 + 2 * 0) % n = (n / 3 + 2 * (n / 3)) % n
    have e : n / 3 + 2 * (n / 3) = n := by omega
    rw [e, Nat.mod_self]
    exact Nat.zero_mod n

/-! ## 4. "Coprime to 6" -/

/-- n is coprime to 6 if and only if it is a multiple of neither 2 nor
3. -/
theorem gcd_6_iff (n : Nat) :
    Nat.gcd n 6 = 1 ↔ n % 2 = 1 ∧ n % 3 ≠ 0 := by
  have table : ∀ r, r < 6 → (Nat.gcd r 6 = 1 ↔ r % 2 = 1 ∧ r % 3 ≠ 0) := by decide
  have e : Nat.gcd n 6 = Nat.gcd (n % 6) 6 := by
    rw [Nat.gcd_comm n 6, Nat.gcd_rec 6 n]
  have := table (n % 6) (Nat.mod_lt _ (by decide))
  rw [e]
  omega

end Queens
