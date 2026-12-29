/-
# Step 4 — Tools

Small arithmetic lemmas used by both cases, and two general facts about
admissible sequences. Nothing here needs to be reviewed: everything is proved.

From this step on, the proofs use Mathlib, the mathematical library of Lean
(for its computation tactics). The statements themselves remain those of
step 2.
-/
import Mathlib.Tactic
import Step2_Admissible.LinearForm

namespace Queens

/-! ## 1. Divisibility -/

/-- If m is odd and divides 2x, then m divides x. -/
theorem dvd_of_dvd_double {m x : Int} (hm : m % 2 = 1) (h : m ∣ 2 * x) : m ∣ x := by
  obtain ⟨c, hc⟩ : ∃ c, m = 2 * c + 1 := ⟨m / 2, by omega⟩
  have e : x = m * x - c * (2 * x) := by rw [hc]; ring
  rw [e]
  exact dvd_sub (dvd_mul_right _ _) (Dvd.dvd.mul_left h _)

/-- If m is not a multiple of 3 and divides 3x, then m divides x. -/
theorem dvd_of_dvd_triple {m x : Int} (hm : m % 3 ≠ 0) (h : m ∣ 3 * x) : m ∣ x := by
  rcases (by omega : m % 3 = 1 ∨ m % 3 = 2) with h1 | h2
  · obtain ⟨c, hc⟩ : ∃ c, m = 3 * c + 1 := ⟨m / 3, by omega⟩
    have e : x = m * x - c * (3 * x) := by rw [hc]; ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) (Dvd.dvd.mul_left h _)
  · obtain ⟨c, hc⟩ : ∃ c, m = 3 * c + 2 := ⟨m / 3, by omega⟩
    have e : x = (c + 1) * (3 * x) - m * x := by rw [hc]; ring
    rw [e]
    exact dvd_sub (Dvd.dvd.mul_left h _) (dvd_mul_right _ _)

/-- A multiple m·e of m lying strictly between m·a and m·b: a < e < b. -/
theorem bounded {m e x : Int} (h : x = m * e) (hm : 0 < m) {a b : Int}
    (h1 : m * a < x) (h2 : x < m * b) : a < e ∧ e < b := by
  rw [h] at h1 h2
  exact ⟨lt_of_mul_lt_mul_left h1 hm.le, lt_of_mul_lt_mul_left h2 hm.le⟩

/-- A multiple of m lying strictly between −m and m is zero. -/
theorem small_multiple {m e x : Int} (h : x = m * e) (h1 : -m < x) (h2 : x < m) : e = 0 := by
  have hm : 0 < m := by omega
  have := bounded h hm (a := -1) (b := 1) (by omega) (by omega)
  omega

/-- Cancelling a nonzero factor. -/
theorem simplify {m x y : Int} (hm : 0 < m) (h : m * x = m * y) : x = y :=
  mul_left_cancel₀ (by omega) h

/-! ## 2. Remainders -/

/-- Two natural numbers with the same remainder modulo n differ by a multiple of n. -/
theorem mod_eq_to_int {n x y : Nat} (h : x % n = y % n) : ∃ T : Int, (x : Int) - y = n * T := by
  have h1 : (n : Int) ∣ (y : Int) - x := Nat.modEq_iff_dvd.mp h
  obtain ⟨c, hc⟩ := h1
  exact ⟨-c, by linarith⟩

/-- If x = m·J + z with 0 ≤ z < m, then z is the remainder of x modulo m. -/
theorem mod_of_int {m x z : Nat} (hz : z < m) (J : Int) (h : (x : Int) = m * J + z) :
    x % m = z := by
  have h1 : (x : Int) % (m : Int) = z := by
    rw [h, Int.add_comm, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  exact_mod_cast h1

/-- If x = k·q + r with r < k, then r and q are the remainder and the quotient. -/
theorem div_mod_of {k x q r : Nat} (h : x = k * q + r) (hr : r < k) : x % k = r ∧ x / k = q := by
  subst h
  constructor
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]

/-! ## 3. Two general facts about admissible sequences -/

/--
(F2) of the article, Section 5. When (A1) holds, if [a(l) + l] never takes the
value [a(0) + 1], then it never takes the value a(1) either.
-/
theorem excluded_a1 {W n : Nat} {a : Nat → Nat} (order : n = 3 * W) (W_odd : W % 2 = 1)
    (W_min : 3 ≤ W) (perm_lt : ∀ l, l < n → a l < n) (A1_a0 : a 0 = (W - 3) / 2)
    (A1_a1 : a 1 = (a 0 + 2 * W) % n) (A1_sym : ∀ l, l < n → a (n - 1 - l) = n - 1 - a l)
    (ex : ∀ l, l < n → (a l + l) % n ≠ (a 0 + 1) % n) :
    ∀ l, l < n → (a l + l) % n ≠ a 1 := by
  intro l hl hE
  have hW : W = 2 * a 0 + 3 := by omega
  have h1 : a 1 = a 0 + 2 * W := by
    rw [A1_a1]; exact Nat.mod_eq_of_lt (by omega)
  have hal := perm_lt l hl
  have hs := A1_sym l hl
  have h1n : a 1 % n = a 1 := Nat.mod_eq_of_lt (by omega)
  rw [← h1n] at hE
  have hc := mod_eq_case (by omega) (by omega) hE
  apply ex (n - 1 - l) (by omega)
  apply mod_eq_of_case
  omega

/-- Proposition 0 of the article, Section 5, first half: there is no admissible
sequence for n = 9. -/
theorem no_admissible_9 : ¬ ∃ a : Nat → Nat, Admissible 3 9 a := by
  rintro ⟨a, h⟩
  have h0 := h.A1_a0
  have hs := h.A1_sym 0 (by omega)
  have := h.A2 0 (by omega) 8 (by omega) (by
    have e : (9 : Nat) - 1 - 0 = 8 := by omega
    rw [e] at hs
    rw [hs, h0])
  omega

/-- Proposition 0, second half: there is no admissible sequence for n = 15. -/
theorem no_admissible_15 : ¬ ∃ a : Nat → Nat, Admissible 5 15 a := by
  rintro ⟨a, h⟩
  have h0 := h.A1_a0
  have hs := h.A1_sym 7 (by omega)
  have h7 := h.perm_lt 7 (by omega)
  have e : (15 : Nat) - 1 - 7 = 7 := by omega
  rw [e] at hs
  have h77 : a 7 = 7 := by omega
  have := h.A4_two 7 (by omega) (by rw [h77, h0])
  omega

end Queens
