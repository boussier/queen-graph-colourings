/-
# Step 6 — The proof of Proposition D

This file follows the proof in Section 6.3 of the article. Nothing in it needs
to be reviewed: these are lemmas, all proved. The statements to review are in
`Statement.lean` and `Theorem.lean`.

It uses only Lean itself (not Mathlib), and two tools from step 3
to remove the "modulo n".
-/
import Step0_Definitions.Properties
import Step3_Even.Proof
import Step6_Six.Statement

namespace Queens.Six

open Queens.EvenOrders (rem_cases mod_eq_of_case)

/-! ## 0. The cyclic rows: (S1) without modulo, and the symmetric rows -/

namespace HypD

variable {t n : Nat} {a : Nat → Nat} (hD : HypD t n a)
include hD

/-- (S1) without modulo: a(n−1−i) + a(i) = n−2; and n−1−i is a cyclic
row. -/
theorem sym {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) :
    a (n - 1 - i) + a i = n - 2 ∧ 2 ≤ n - 1 - i ∧ n - 1 - i ≤ n - 3 := by
  have := hD.order; have := hD.t_min
  have hv := hD.values i h2 h3
  have hs := hD.S1 i h2 h3
  have h1 := (hD.T1 i h2 h3).2.2.2
  have r := rem_cases (n := n) (x := 2 * n - 2 - a i) (by omega)
  omega

/-- δ(n−1−i) = −1 − δ(i). -/
theorem delta_sym {i v w : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (hvw : v + w + 1 = n)
    (h : (a i + n - i) % n = v) : (a (n - 1 - i) + n - (n - 1 - i)) % n = w := by
  have := hD.order; have := hD.t_min
  have hv := hD.values i h2 h3
  have s := hD.sym h2 h3
  have r1 := rem_cases (n := n) (x := a i + n - i) (by omega)
  have r2 := rem_cases (n := n) (x := a (n - 1 - i) + n - (n - 1 - i)) (by omega)
  omega

/-- σ(n−1−i) = −3 − σ(i). -/
theorem sigma_sym {i v w : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3)
    (hvw : v + w + 3 = n ∨ v + w + 3 = 2 * n) (hw : w < n)
    (h : (a i + i) % n = v) : (a (n - 1 - i) + (n - 1 - i)) % n = w := by
  have := hD.order; have := hD.t_min
  have hv := hD.values i h2 h3
  have s := hD.sym h2 h3
  have r1 := rem_cases (n := n) (x := a i + i) (by omega)
  have r2 := rem_cases (n := n) (x := a (n - 1 - i) + (n - 1 - i)) (by omega)
  omega

/-! ### The six rows of (T3), seen from the other side

The article, Section 6.3: "δ takes the values t, 1, 5t + 1 on rows n−1−i₂,
n−1−i₆, n−1−i₄; σ takes the values 3t − 2, 5t − 3, t − 3 on rows n−1−i₁,
n−1−i₅, n−1−i₃."
-/

theorem T3s_2 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + n - i) % n = t) :
    i + 1 ≤ t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_2 _ s.2.1 s.2.2 (hD.delta_sym (w := 5 * t - 1) h2 h3 (by omega) h)
  omega

theorem T3s_6 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + n - i) % n = 1) :
    i + 2 ≤ 2 * t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_6 _ s.2.1 s.2.2 (hD.delta_sym (w := 6 * t - 2) h2 h3 (by omega) h)
  omega

theorem T3s_4 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + n - i) % n = 5 * t + 1) :
    i + 2 ≤ t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_4 _ s.2.1 s.2.2 (hD.delta_sym (w := t - 2) h2 h3 (by omega) h)
  omega

theorem T3s_1 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + i) % n = 3 * t - 2) :
    i + 1 ≤ t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_1 _ s.2.1 s.2.2
    (hD.sigma_sym (w := 3 * t - 1) h2 h3 (by omega) (by omega) h)
  omega

theorem T3s_5 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + i) % n = 5 * t - 3) :
    i + 2 ≤ 2 * t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_5 _ s.2.1 s.2.2
    (hD.sigma_sym (w := t) h2 h3 (by omega) (by omega) h)
  omega

theorem T3s_3 {i : Nat} (h2 : 2 ≤ i) (h3 : i ≤ n - 3) (h : (a i + i) % n = t - 3) :
    i + 2 ≤ 3 * t := by
  have := hD.order; have := hD.t_min
  have s := hD.sym h2 h3
  have := hD.T3_3 _ s.2.1 s.2.2
    (hD.sigma_sym (w := 5 * t) h2 h3 (by omega) (by omega) h)
  omega

/-! ## 1. Two cells of the cyclic rows -/

/-- Two cells of the cyclic rows that attack each other do not have the same
colour: this is (S2). -/
theorem cyc_cyc {l c l' c' : Nat} (h2 : 2 ≤ l) (h3 : l ≤ n - 3) (h2' : 2 ≤ l')
    (h3' : l' ≤ n - 3) (hc : c < n) (hc' : c' < n) (hv : attack l c l' c') :
    (c + n - a l) % n ≠ (c' + n - a l') % n := by
  intro hE
  have := hD.order; have := hD.t_min
  have hb := hD.values l h2 h3
  have hb' := hD.values l' h2' h3'
  have r := rem_cases (n := n) (x := c + n - a l) (by omega)
  have r' := rem_cases (n := n) (x := c' + n - a l') (by omega)
  have lin : c + a l' = c' + a l ∨ c + a l' = c' + a l + n ∨ c + a l' + n = c' + a l := by
    omega
  unfold attack at hv
  by_cases hll : l = l'
  · subst hll; omega
  · have i1 : a l ≠ a l' := fun e => hll (hD.S2_a l h2 h3 l' h2' h3' e)
    have i2 := fun e => hll (hD.S2_delta l h2 h3 l' h2' h3' e)
    have i3 := fun e => hll (hD.S2_sigma l h2 h3 l' h2' h3' e)
    rcases hv.2 with e | e | e | e
    · exact hll e
    · apply i1; omega
    · apply i2; apply mod_eq_of_case; omega
    · apply i3; apply mod_eq_of_case; omega

end HypD

/-! ## 2. The border rows -/

/-- The shift of a border cell, together with the columns where it is used:
this is the table of Section 6.3 of the article, read by value of the offset. -/
theorem border_offset {t n : Nat} (a : Nat → Nat) (hn : n = 6 * t) (ht : 4 ≤ t) {l c : Nat}
    (hl : Border n l) (hc : c < n) :
    (l = 0 ∧ shift t n a l c = 3 * t - 1 ∧ c + 1 ≤ 5 * t) ∨
    (l = 0 ∧ shift t n a l c = 5 * t - 1 ∧ t ≤ c) ∨
    (l = 1 ∧ shift t n a l c = 5 * t - 1 ∧ c + 1 ≤ 3 * t) ∨
    (l = 1 ∧ shift t n a l c = t - 1 ∧ t ≤ c ∧ c + 1 ≤ 4 * t) ∨
    (l = 1 ∧ shift t n a l c = 6 * t - 1 ∧ 4 * t ≤ c) ∨
    (l = n - 2 ∧ shift t n a l c = 6 * t - 1 ∧ c + 1 ≤ 4 * t) ∨
    (l = n - 2 ∧ shift t n a l c = 5 * t - 1 ∧ 4 * t ≤ c ∧ c + 1 ≤ 5 * t) ∨
    (l = n - 2 ∧ shift t n a l c = t - 1 ∧ 5 * t ≤ c) ∨
    (l = n - 1 ∧ shift t n a l c = t - 1 ∧ c + 1 ≤ 5 * t) ∨
    (l = n - 1 ∧ shift t n a l c = 3 * t - 1 ∧ t ≤ c) := by
  have hm : c / t < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hj := Nat.div_add_mod c t
  have hy := Nat.mod_lt c (by omega : 0 < t)
  have e1 : n - 2 ≠ 0 := by omega
  have e2 : n - 2 ≠ 1 := by omega
  have e3 : n - 1 ≠ 0 := by omega
  have e4 : n - 1 ≠ 1 := by omega
  have e5 : n - 1 ≠ n - 2 := by omega
  have e6 : (1 : Nat) ≠ n - 2 := by omega
  have e7 : (1 : Nat) ≠ n - 1 := by omega
  have e8 : (0 : Nat) ≠ n - 2 := by omega
  have e9 : (0 : Nat) ≠ n - 1 := by omega
  have e10 : n - 2 ≠ n - 1 := by omega
  unfold shift
  simp only [hl, ↓reduceIte]
  generalize c / t = m at *
  have hm6 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hl with rfl | rfl | rfl | rfl <;>
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eps, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10] <;> omega

/-! ## 3. A border cell and a cell of a cyclic row -/

/-- A cell (r, x) of shift e and a cell (i, c′) of shift v, of the same
colour, that attack each other: same column (v = e), same diagonal
(v − i ≡ e − r) or same antidiagonal (v + i ≡ e + r). -/
theorem three_directions {n r x e i c' v : Nat} (hr : r < n) (hi : i < n) (hx : x < n)
    (he : e < n) (hn : 0 < n) (hc' : c' < n) (hv : v < n) (hri : r ≠ i)
    (hE : (x + n - e) % n = (c' + n - v) % n) (hV : attack r x i c') :
    v = e ∨ (r + c' = i + x ∧ (v + n - i) % n = (e + n - r) % n) ∨
    (r + x = i + c' ∧ (v + i) % n = (e + r) % n) := by
  have r1 := rem_cases (n := n) (x := x + n - e) (by omega)
  have r2 := rem_cases (n := n) (x := c' + n - v) (by omega)
  have lin : x + v = c' + e ∨ x + v = c' + e + n ∨ x + v + n = c' + e := by omega
  unfold attack at hV
  rcases hV.2 with h | h | h | h
  · exact absurd h hri
  · left; omega
  · right; left; exact ⟨h, mod_eq_of_case (by omega)⟩
  · right; right; exact ⟨h, mod_eq_of_case (by omega)⟩

/-! The ten cases of the proof in Section 6.3 of the article: four border
rows, two or three offsets per row. In each one, the column is excluded by
(T1), the diagonal and the antidiagonal by (T2) or by (T3). -/

namespace HypD

variable {t n : Nat} {a : Nat → Nat} (hD : HypD t n a)
include hD

theorem bc_1 {l c i c' : Nat} (l0 : l = 0) (b : c + 1 ≤ 5 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (3 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 3 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 3 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T2_delta i h2 h3
    omega
  · have F := hD.T3_1 i h2 h3 (by omega)
    omega

theorem bc_2 {l c i c' : Nat} (l0 : l = 0) (b : t ≤ c) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (5 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 5 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 5 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3_2 i h2 h3 (by omega)
    omega
  · have F := hD.T2_sigma i h2 h3
    omega

theorem bc_3 {l c i c' : Nat} (l0 : l = 1) (b : c + 1 ≤ 3 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (5 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 5 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 5 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T2_delta i h2 h3
    omega
  · have F := hD.T3_3 i h2 h3 (by omega)
    omega

theorem bc_4 {l c i c' : Nat} (l0 : l = 1) (b : t ≤ c ∧ c + 1 ≤ 4 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3_4 i h2 h3 (by omega)
    omega
  · have F := hD.T3_5 i h2 h3 (by omega)
    omega

theorem bc_5 {l c i c' : Nat} (l0 : l = 1) (b : 4 * t ≤ c) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (6 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 6 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 6 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3_6 i h2 h3 (by omega)
    omega
  · have F := hD.T2_sigma i h2 h3
    omega

theorem bc_6 {l c i c' : Nat} (l0 : l = n - 2) (b : c + 1 ≤ 4 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (6 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 6 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 6 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3s_6 h2 h3 (by omega)
    omega
  · have F := hD.T2_sigma i h2 h3
    omega

theorem bc_7 {l c i c' : Nat} (l0 : l = n - 2) (b : 4 * t ≤ c ∧ c + 1 ≤ 5 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (5 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 5 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 5 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3s_4 h2 h3 (by omega)
    omega
  · have F := hD.T3s_5 h2 h3 (by omega)
    omega

theorem bc_8 {l c i c' : Nat} (l0 : l = n - 2) (b : 5 * t ≤ c) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T2_delta i h2 h3
    omega
  · have F := hD.T3s_3 h2 h3 (by omega)
    omega

theorem bc_9 {l c i c' : Nat} (l0 : l = n - 1) (b : c + 1 ≤ 5 * t) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T3s_2 h2 h3 (by omega)
    omega
  · have F := hD.T2_sigma i h2 h3
    omega

theorem bc_10 {l c i c' : Nat} (l0 : l = n - 1) (b : t ≤ c) (hc : c < n) (h2 : 2 ≤ i)
    (h3 : i ≤ n - 3) (hc' : c' < n) (hV : attack l c i c')
    (hE : (c + n - (3 * t - 1)) % n = (c' + n - a i) % n) : False := by
  have hn := hD.order; have ht := hD.t_min
  have hv := hD.values i h2 h3
  have rd := rem_cases (n := n) (x := 3 * t - 1 + n - l) (by omega)
  have rs := rem_cases (n := n) (x := 3 * t - 1 + l) (by omega)
  rcases three_directions (by omega) (by omega) hc (by omega) (by omega) hc' hv (by omega)
    hE hV with g | ⟨g, h⟩ | ⟨g, h⟩
  · have T1 := hD.T1 i h2 h3
    omega
  · have F := hD.T2_delta i h2 h3
    omega
  · have F := hD.T3s_1 h2 h3 (by omega)
    omega

/-- A border cell and a cell of a cyclic row that attack each other do not
have the same colour. -/
theorem border_cyc {l c i c' : Nat} (hl : Border n l) (hc : c < n) (h2 : 2 ≤ i) (h3 : i ≤ n - 3)
    (hc' : c' < n) (hV : attack l c i c') :
    colour t n a l c ≠ (c' + n - a i) % n := by
  intro hE
  unfold colour at hE
  rcases border_offset a hD.order hD.t_min hl hc with ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩ |
    ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩ | ⟨l0, e, b⟩
  · rw [e] at hE; exact hD.bc_1 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_2 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_3 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_4 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_5 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_6 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_7 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_8 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_9 l0 b hc h2 h3 hc' hV hE
  · rw [e] at hE; exact hD.bc_10 l0 b hc h2 h3 hc' hV hE

end HypD

/-! ## 4. Two cells of the border rows

The table of the ε, by rank of border row (0, 1, 2, 3 for rows 0, 1,
n−2, n−1), and the table of the "colour blocks" μ = m − ε modulo 6: in
block m of the row of rank r, one sees the colours μt + 1, …, μt + t.
-/

def epsI (r m : Nat) : Nat :=
  if r = 0 then (if m % 2 = 0 then 3 else 5)
  else if r = 1 then (if 4 ≤ m then 6 else if m % 2 = 0 then 5 else 1)
  else if r = 2 then (if m ≤ 3 then 6 else if m = 4 then 5 else 1)
  else (if m % 2 = 0 then 1 else 3)

def mu (r m : Nat) : Nat := (m + 6 - epsI r m) % 6

/-- Each row of the table of the μ is a permutation: a border row
contains each colour once. -/
theorem table_row : ∀ r, r < 4 → ∀ m, m < 6 → ∀ m', m' < 6 → mu r m = mu r m' → m = m' := by
  decide

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
/-- In two different border rows, a given colour block is not
in the same block of columns. -/
theorem table_column : ∀ r, r < 4 → ∀ r', r' < 4 → r ≠ r' → ∀ m, m < 6 → ∀ m', m' < 6 →
    mu r m = mu r' m' → m ≠ m' := by
  have claim : ∀ r, r < 4 → ∀ r', r' < 4 → ∀ m, m < 6 → ∀ m', m' < 6 →
      (r ≠ r' → mu r m = mu r' m' → m ≠ m') := by decide
  intro r h r' h' hne m hm m' hm'
  exact claim r h r' h' m hm m' hm' hne

/-- `r` is the rank of the border row `l`. -/
def Rank (n l r : Nat) : Prop :=
  (r = 0 ∧ l = 0) ∨ (r = 1 ∧ l = 1) ∨ (r = 2 ∧ l = n - 2) ∨ (r = 3 ∧ l = n - 1)

theorem rank_of_border {n l : Nat} (hl : Border n l) : ∃ r, r < 4 ∧ Rank n l r := by
  unfold Border at hl
  unfold Rank
  rcases hl with h | h | h | h
  · exact ⟨0, by omega, by omega⟩
  · exact ⟨1, by omega, by omega⟩
  · exact ⟨2, by omega, by omega⟩
  · exact ⟨3, by omega, by omega⟩

/-- The colour of a border cell: in block m, at position y, it is
μ·t + y + 1. -/
theorem border_colour {t n : Nat} (a : Nat → Nat) (hn : n = 6 * t) (ht : 4 ≤ t) {l c r : Nat}
    (hr : Rank n l r) (hc : c < n) :
    ∃ m y, m < 6 ∧ y < t ∧ c = t * m + y ∧ colour t n a l c = (t * mu r m + y + 1) % n := by
  have hl : Border n l := by unfold Rank at hr; unfold Border; omega
  have hm : c / t < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hj := Nat.div_add_mod c t
  have hy := Nat.mod_lt c (by omega : 0 < t)
  have e1 : n - 2 ≠ 0 := by omega
  have e2 : n - 2 ≠ 1 := by omega
  have e3 : n - 1 ≠ 0 := by omega
  have e4 : n - 1 ≠ 1 := by omega
  have e5 : n - 1 ≠ n - 2 := by omega
  refine ⟨c / t, c % t, hm, hy, hj.symm, ?_⟩
  unfold colour shift
  simp only [hl, ↓reduceIte]
  generalize c / t = m at *
  have hm6 : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  unfold Rank at hr
  rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hm6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [eps, mu, epsI, e1, e2, e3, e4, e5] <;>
    (apply mod_eq_of_case; omega)

/-- Two equal colours μt + y + 1: same colour block, same position. -/
theorem unique_block {t n μ y μ' y' : Nat} (hn : n = 6 * t) (ht : 0 < t) (hμ : μ < 6)
    (hμ' : μ' < 6) (hy : y < t) (hy' : y' < t)
    (h : (t * μ + y + 1) % n = (t * μ' + y' + 1) % n) : μ = μ' ∧ y = y' := by
  have b1 := Nat.mul_le_mul_left t (by omega : μ ≤ 5)
  have b2 := Nat.mul_le_mul_left t (by omega : μ' ≤ 5)
  have r1 := rem_cases (n := n) (x := t * μ + y + 1) (by omega)
  have r2 := rem_cases (n := n) (x := t * μ' + y' + 1) (by omega)
  have c6 : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 ∨ μ = 4 ∨ μ = 5 := by omega
  have c6' : μ' = 0 ∨ μ' = 1 ∨ μ' = 2 ∨ μ' = 3 ∨ μ' = 4 ∨ μ' = 5 := by omega
  rcases c6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases c6' with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- The distance between two border rows (1, 6t − 3, 6t − 2 or 6t − 1) is
not a multiple of t. This is the only place where t ≥ 4 is used. -/
theorem not_multiple {t D k : Nat} (ht : 4 ≤ t)
    (hD : D = 1 ∨ D + 3 = 6 * t ∨ D + 2 = 6 * t ∨ D + 1 = 6 * t) (h : D = t * k) : False := by
  have hk : k ≤ 6 := by
    by_cases c : 7 ≤ k
    · have := Nat.mul_le_mul_left t c; omega
    · omega
  have c7 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases c7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Two border rows of different ranks are at distance 1, n − 3, n − 2
or n − 1. -/
theorem distance_borders {n l l' r r' : Nat} (hn : 24 ≤ n) (hr : Rank n l r) (hr' : Rank n l' r')
    (h : r ≠ r') :
    ∃ D, (D = 1 ∨ D + 3 = n ∨ D + 2 = n ∨ D + 1 = n) ∧ (l' = l + D ∨ l = l' + D) := by
  unfold Rank at hr hr'
  rcases Nat.lt_or_ge l l' with g | g
  · exact ⟨l' - l, by omega, by omega⟩
  · exact ⟨l - l', by omega, by omega⟩

/-- Two cells of the border rows that attack each other do not have the same colour. -/
theorem border_border {t n : Nat} (a : Nat → Nat) (hn : n = 6 * t) (ht : 4 ≤ t) {l c l' c' : Nat}
    (hl : Border n l) (hl' : Border n l') (hc : c < n) (hc' : c' < n)
    (hV : attack l c l' c') : colour t n a l c ≠ colour t n a l' c' := by
  intro hE
  obtain ⟨r, r4, hr⟩ := rank_of_border hl
  obtain ⟨r', r4', hr'⟩ := rank_of_border hl'
  obtain ⟨m, y, m6, yt, ec, k1⟩ := border_colour a hn ht hr hc
  obtain ⟨m', y', m6', yt', ec', k1'⟩ := border_colour a hn ht hr' hc'
  rw [k1, k1'] at hE
  obtain ⟨eμ, ey⟩ := unique_block hn (by omega) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) yt yt' hE
  subst ey
  by_cases hrr : r = r'
  · -- same border row: same block, hence same cell
    subst hrr
    have em := table_row r r4 m m6 m' m6' eμ
    have ell : l = l' := by unfold Rank at hr hr'; omega
    have ecc : c = c' := by rw [ec, ec', em]
    unfold attack at hV
    omega
  · -- two different border rows
    have hm := table_column r r4 r' r4' hrr m m6 m' m6' eμ
    have hcc : c ≠ c' := by
      intro e
      apply hm
      have e' : t * m = t * m' := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) e'
    obtain ⟨D, hD, hlD⟩ := distance_borders (by omega) hr hr' hrr
    unfold attack at hV
    have hcD : c = c' + D ∨ c' = c + D := by omega
    have hD' : D = 1 ∨ D + 3 = 6 * t ∨ D + 2 = 6 * t ∨ D + 1 = 6 * t := by omega
    rcases hcD with h | h
    · exact not_multiple ht hD' (k := m - m') (by rw [Nat.mul_sub]; omega)
    · exact not_multiple ht hD' (k := m' - m) (by rw [Nat.mul_sub]; omega)

/-! ## 5. Assembly -/

/-- In a cyclic row, the colour is c − a(l). -/
theorem colour_cyc {t n : Nat} {a : Nat → Nat} {l : Nat} (h : ¬ Border n l) (c : Nat) :
    colour t n a l c = (c + n - a l) % n := by
  unfold colour shift
  simp only [h, ↓reduceIte]

/-- Two cells of the board that attack each other do not have the same colour. -/
theorem without_conflict {t n : Nat} {a : Nat → Nat} (hD : HypD t n a) {l c l' c' : Nat}
    (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n) (hV : attack l c l' c') :
    colour t n a l c ≠ colour t n a l' c' := by
  have hn := hD.order; have ht := hD.t_min
  have hV' := attack_symmetric hV
  have cyc : ∀ x, x < n → ¬ Border n x → 2 ≤ x ∧ x ≤ n - 3 := by
    intro x hx hb; unfold Border at hb; omega
  by_cases b : Border n l <;> by_cases b' : Border n l'
  · exact border_border a hn ht b b' hc hc' hV
  · rw [colour_cyc b']
    exact hD.border_cyc b hc (cyc l' hl' b').1 (cyc l' hl' b').2 hc' hV
  · rw [colour_cyc b]
    exact (hD.border_cyc b' hc' (cyc l hl b).1 (cyc l hl b).2 hc hV').symm
  · rw [colour_cyc b, colour_cyc b']
    exact hD.cyc_cyc (cyc l hl b).1 (cyc l hl b).2 (cyc l' hl' b').1 (cyc l' hl' b').2 hc hc' hV

end Queens.Six
