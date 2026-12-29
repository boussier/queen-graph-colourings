/-
# Step 3 — The proof

This file follows the proof of Section 6 of the article. There is nothing
to review here: these are lemmas, all proved. The statements to review are
in `Statement.lean` and `Theorem.lean`.

It uses only Lean itself (not Mathlib).
-/
import Step0_Definitions.Properties
import Step3_Even.Statement

namespace Queens.EvenOrders

/-! ## 0. Tools: removing the "modulo n" -/

/-- The remainder modulo n of an integer less than 3n: it is the integer itself,
or it minus n, or it minus 2n. -/
theorem rem_cases {n x : Nat} (hx : x < 3 * n) :
    x % n < n ∧ (x = x % n ∨ x = x % n + n ∨ x = x % n + 2 * n) := by
  have hn : 0 < n := by omega
  have e := Nat.div_add_mod x n
  have hq : x / n < 3 := Nat.div_lt_of_lt_mul (by omega)
  have r := Nat.mod_lt x hn
  generalize x / n = q at e hq
  have hq' : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hq' with rfl | rfl | rfl <;> omega

/-- Two integers that are equal, or that differ by n, have the same remainder modulo n. -/
theorem mod_eq_of_case {n x y : Nat} (h : x = y ∨ x = y + n ∨ y = x + n) :
    x % n = y % n := by
  rcases h with h | h | h
  · rw [h]
  · rw [h, Nat.add_mod_right]
  · rw [h, Nat.add_mod_right]

/-- If x + y + 1 is a multiple of n, the remainders of x and of y modulo n are
"mirror images": their sum is n − 1. -/
theorem mirror_column {n x y : Nat} (hx : x < 3 * n) (hy : y < 3 * n)
    (h : x + y + 1 = n ∨ x + y + 1 = 2 * n ∨ x + y + 1 = 3 * n ∨
      x + y + 1 = 4 * n ∨ x + y + 1 = 5 * n) :
    x % n = n - 1 - y % n := by
  have rx := rem_cases hx
  have ry := rem_cases hy
  omega

/-- The half-turn of the board, (l, c) ↦ (n−1−l, n−1−c), preserves
"attacking each other". -/
theorem half_turn {n l c l' c' : Nat} (hl : l < n) (hc : c < n) (hl' : l' < n)
    (hc' : c' < n) (hv : attack l c l' c') :
    attack (n - 1 - l) (n - 1 - c) (n - 1 - l') (n - 1 - c') := by
  unfold attack at *
  omega

/-! ## 1. The three kinds of rows -/

section Colour

variable {n : Nat} {b : Nat → Nat} {T : Nat → Bool}

theorem colour_high (c : Nat) :
    colour n b T 0 c
      = (if T ((c + 1) % (n / 2)) then c + 1 else c + 1 + n / 2) % n := by
  simp [colour]

theorem colour_low (hn : 2 ≤ n) (c : Nat) :
    colour n b T (n - 1) c
      = (if T ((c + 1) % (n / 2)) then c + 1 + n / 2 else c + 1) % n := by
  have h0 : n - 1 ≠ 0 := by omega
  simp [colour, h0]

theorem colour_band {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ n - 2) (hn : 2 ≤ n) (c : Nat) :
    colour n b T l c = (c + n - b l) % n := by
  have h0 : l ≠ 0 := by omega
  have h3 : l ≠ n - 1 := by omega
  simp [colour, h0, h3]

/-- n/2 divides n, when n is even. -/
theorem half_divides (hp : n % 2 = 0) : n / 2 ∣ n := ⟨2, by omega⟩

/--
A cell of row 0, of colour k, is one of the two cells that the
construction provides for k: the cell (0, [k−1]) if the class of k takes
option A, the cell (0, [k+h−1]) if it takes option B.
-/
theorem high_case (hp : n % 2 = 0) (hn : 4 ≤ n) {c k : Nat} (hc : c < n)
    (hk : colour n b T 0 c = k) :
    k < n ∧
    ((T (k % (n / 2)) = true ∧ c = (k + n - 1) % n) ∨
     (T (k % (n / 2)) = false ∧ c = (k + n / 2 - 1) % n)) := by
  rw [colour_high] at hk
  have hd := half_divides hp
  cases hT : T ((c + 1) % (n / 2))
  · -- option B
    rw [hT] at hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    have r := rem_cases (n := n) (x := c + 1 + n / 2) (by omega)
    have cl : k % (n / 2) = (c + 1) % (n / 2) := by
      rw [← hk, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]
    have r' := rem_cases (n := n) (x := k + n / 2 - 1) (by omega)
    refine ⟨by omega, Or.inr ⟨by rw [cl]; exact hT, by omega⟩⟩
  · -- option A
    rw [hT] at hk
    simp only [↓reduceIte] at hk
    have r := rem_cases (n := n) (x := c + 1) (by omega)
    have cl : k % (n / 2) = (c + 1) % (n / 2) := by
      rw [← hk, Nat.mod_mod_of_dvd _ hd]
    have r' := rem_cases (n := n) (x := k + n - 1) (by omega)
    refine ⟨by omega, Or.inl ⟨by rw [cl]; exact hT, by omega⟩⟩

/-- Likewise for row n−1: the cell (n−1, [k+h−1]) with option A, the
cell (n−1, [k−1]) with option B. -/
theorem low_case (hp : n % 2 = 0) (hn : 4 ≤ n) {c k : Nat} (hc : c < n)
    (hk : colour n b T (n - 1) c = k) :
    k < n ∧
    ((T (k % (n / 2)) = true ∧ c = (k + n / 2 - 1) % n) ∨
     (T (k % (n / 2)) = false ∧ c = (k + n - 1) % n)) := by
  rw [colour_low (by omega)] at hk
  have hd := half_divides hp
  cases hT : T ((c + 1) % (n / 2))
  · -- option B
    rw [hT] at hk
    simp only [Bool.false_eq_true, ↓reduceIte] at hk
    have r := rem_cases (n := n) (x := c + 1) (by omega)
    have cl : k % (n / 2) = (c + 1) % (n / 2) := by
      rw [← hk, Nat.mod_mod_of_dvd _ hd]
    have r' := rem_cases (n := n) (x := k + n - 1) (by omega)
    refine ⟨by omega, Or.inr ⟨by rw [cl]; exact hT, by omega⟩⟩
  · -- option A
    rw [hT] at hk
    simp only [↓reduceIte] at hk
    have r := rem_cases (n := n) (x := c + 1 + n / 2) (by omega)
    have cl : k % (n / 2) = (c + 1) % (n / 2) := by
      rw [← hk, Nat.mod_mod_of_dvd _ hd, Nat.add_mod_right]
    have r' := rem_cases (n := n) (x := k + n / 2 - 1) (by omega)
    refine ⟨by omega, Or.inl ⟨by rw [cl]; exact hT, by omega⟩⟩

end Colour

/-! ## 2. Rows and columns; the border cells among themselves -/

section Borders

variable {n : Nat} {b : Nat → Nat} {T : Nat → Bool}

/-- In row 0, two distinct cells do not have the same colour. -/
theorem high_high (hp : n % 2 = 0) (hn : 4 ≤ n) {c c' : Nat} (hc : c < n)
    (hc' : c' < n) (hne : c ≠ c') :
    colour n b T 0 c ≠ colour n b T 0 c' := by
  intro hE
  have h1 := high_case (T := T) (b := b) hp hn hc rfl
  have h2 := high_case (T := T) (b := b) hp hn hc' hE.symm
  rcases h1.2 with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;> rcases h2.2 with ⟨t2, e2⟩ | ⟨t2, e2⟩
  · exact hne (e1.trans e2.symm)
  · rw [t1] at t2; cases t2
  · rw [t1] at t2; cases t2
  · exact hne (e1.trans e2.symm)

/-- Likewise in row n−1. -/
theorem low_low (hp : n % 2 = 0) (hn : 4 ≤ n) {c c' : Nat} (hc : c < n)
    (hc' : c' < n) (hne : c ≠ c') :
    colour n b T (n - 1) c ≠ colour n b T (n - 1) c' := by
  intro hE
  have h1 := low_case (T := T) (b := b) hp hn hc rfl
  have h2 := low_case (T := T) (b := b) hp hn hc' hE.symm
  rcases h1.2 with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;> rcases h2.2 with ⟨t2, e2⟩ | ⟨t2, e2⟩
  · exact hne (e1.trans e2.symm)
  · rw [t1] at t2; cases t2
  · rw [t1] at t2; cases t2
  · exact hne (e1.trans e2.symm)

/-- Between the two border cells of a colour: their columns differ
by h and their rows by n−1, so they do not attack each other. -/
theorem high_low (hp : n % 2 = 0) (hn : 4 ≤ n) {c c' : Nat} (hc : c < n)
    (hc' : c' < n) (hv : attack 0 c (n - 1) c') :
    colour n b T 0 c ≠ colour n b T (n - 1) c' := by
  intro hE
  have h1 := high_case (T := T) (b := b) hp hn hc rfl
  have h2 := low_case (T := T) (b := b) hp hn hc' hE.symm
  have hk := h1.1
  generalize colour n b T 0 c = k at h1 h2 hk
  have rA := rem_cases (n := n) (x := k + n - 1) (by omega)
  have rB := rem_cases (n := n) (x := k + n / 2 - 1) (by omega)
  unfold attack at hv
  rcases h1.2 with ⟨t1, e1⟩ | ⟨t1, e1⟩ <;> rcases h2.2 with ⟨t2, e2⟩ | ⟨t2, e2⟩
  · omega
  · rw [t1] at t2; cases t2
  · rw [t1] at t2; cases t2
  · omega

end Borders

/-! ## 3. Inside the band -/

namespace Band

variable {n : Nat} {b : Nat → Nat} (hB : Band n b)
include hB

/-- Row n−1−l is again a row of the band. -/
theorem row_sym {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ n - 2) :
    1 ≤ n - 1 - l ∧ n - 1 - l ≤ n - 2 := by
  have := hB.n_min; omega

/--
(P1) without modulo: b(n−1−l) + b(l) = n−2. Moreover b takes neither the value
n−1 nor the value h−1: these are the two values "equal to their own
associated value" of the article.
-/
theorem sym {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ n - 2) :
    b (n - 1 - l) + b l = n - 2 ∧ b l ≠ n - 1 ∧ b l ≠ n / 2 - 1 := by
  have hn := hB.n_min; have hp := hB.even
  have hv := hB.values l h1 h2
  have hs := hB.B1 l h1 h2
  have r := rem_cases (n := n) (x := 2 * n - 2 - b l) (by omega)
  have hl := hB.row_sym h1 h2
  have inj : b (n - 1 - l) ≠ b l := by
    intro e
    have := hB.B2_b _ hl.1 hl.2 _ h1 h2 e
    omega
  omega

/-- Two cells of the band that attack each other do not have the same colour: this is
(P2). -/
theorem band_band {l c l' c' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ n - 2)
    (h1' : 1 ≤ l') (h2' : l' ≤ n - 2) (hc : c < n) (hc' : c' < n)
    (hv : attack l c l' c') :
    (c + n - b l) % n ≠ (c' + n - b l') % n := by
  intro hE
  have hn := hB.n_min
  have hb := hB.values l h1 h2
  have hb' := hB.values l' h1' h2'
  have r := rem_cases (n := n) (x := c + n - b l) (by omega)
  have r' := rem_cases (n := n) (x := c' + n - b l') (by omega)
  have lin : c + b l' = c' + b l ∨ c + b l' = c' + b l + n ∨ c + b l' + n = c' + b l := by
    omega
  unfold attack at hv
  by_cases hll : l = l'
  · subst hll; omega
  · have i1 : b l ≠ b l' := fun e => hll (hB.B2_b l h1 h2 l' h1' h2' e)
    have i2 := fun e => hll (hB.B2_delta l h1 h2 l' h1' h2' e)
    have i3 := fun e => hll (hB.B2_sigma l h1 h2 l' h1' h2' e)
    rcases hv.2 with e | e | e | e
    · exact hll e
    · apply i1; omega
    · apply i2; apply mod_eq_of_case; omega
    · apply i3; apply mod_eq_of_case; omega

end Band

/-! ## 4. Between a border cell and the band -/

/-- The colour `i` is free **with option B**: its border cells are
then (0, [i+h−1]) and (n−1, [i−1]). -/
def FreeB (n : Nat) (b : Nat → Nat) (i : Nat) : Prop :=
  ∀ l, 1 ≤ l → l ≤ n - 2 →
    ¬ attack 0 ((i + n / 2 - 1) % n) l ((b l + i) % n) ∧
    ¬ attack (n - 1) ((i + n - 1) % n) l ((b l + i) % n)

section BorderBand

variable {n : Nat} {b : Nat → Nat} {T : Nat → Bool}

/-- If the class of the colour k is free, the colour k is free. -/
theorem free_of_class {k : Nat} (hk : k < n) (hp : n % 2 = 0)
    (hC : FreeClass n b (k % (n / 2))) : Free n b k := by
  by_cases h : k < n / 2
  · have e : k % (n / 2) = k := Nat.mod_eq_of_lt h
    rw [e] at hC; exact hC.1
  · have e : k % (n / 2) = k - n / 2 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at hC
    have e' : k - n / 2 + n / 2 = k := by omega
    have := hC.2
    rw [e'] at this; exact this

/--
**The half-turn.** If the colour 1−k is free (with option A), then the
colour k is free with option B.

This is the argument of the article: the half-turn (l, c) ↦ (n−1−l, n−1−c) sends, by
(P1), the colour k of the band to the colour 1−k, and option B of k to
option A of 1−k.
-/
theorem freeB_of_free (hB : Band n b) {k : Nat} (hk : k < n)
    (hL : Free n b ((1 + n - k) % n)) : FreeB n b k := by
  intro l h1 h2
  have hn := hB.n_min; have hp := hB.even
  have hl := hB.row_sym h1 h2
  have hs := hB.sym h1 h2
  have hv := hB.values l h1 h2
  have hv' := hB.values _ hl.1 hl.2
  have hL' := hL (n - 1 - l) hl.1 hl.2
  have pos : 0 < n := by omega
  -- the colour j = 1 − k
  have rj := rem_cases (n := n) (x := 1 + n - k) (by omega)
  generalize (1 + n - k) % n = j at hL' rj
  -- the half-turn exchanges the columns of k and those of j
  have e1 : (j + n - 1) % n = n - 1 - (k + n - 1) % n :=
    mirror_column (by omega) (by omega) (by omega)
  have e2 : (j + n / 2 - 1) % n = n - 1 - (k + n / 2 - 1) % n :=
    mirror_column (by omega) (by omega) (by omega)
  have e3 : (b (n - 1 - l) + j) % n = n - 1 - (b l + k) % n :=
    mirror_column (by omega) (by omega) (by omega)
  have b4 : (k + n - 1) % n < n := Nat.mod_lt _ pos
  have b5 : (k + n / 2 - 1) % n < n := Nat.mod_lt _ pos
  have b6 : (b l + k) % n < n := Nat.mod_lt _ pos
  rw [e1, e2, e3] at hL'
  constructor
  · intro hv0
    have := half_turn (n := n) (by omega) b5 (by omega) b6 hv0
    rw [Nat.sub_zero] at this
    exact hL'.2 this
  · intro hv0
    have := half_turn (n := n) (by omega) b4 (by omega) b6 hv0
    have e0 : n - 1 - (n - 1) = 0 := by omega
    rw [e0] at this
    exact hL'.1 this

/-- The class of the colour 1−k is the associated class of the class of k. -/
theorem associated_class (hp : n % 2 = 0) {k : Nat} (hk : k < n) :
    ((1 + n - k) % n) % (n / 2) = associated n (k % (n / 2)) := by
  unfold associated
  rw [Nat.mod_mod_of_dvd _ (half_divides hp)]
  by_cases h : k < n / 2
  · have e : k % (n / 2) = k := Nat.mod_eq_of_lt h
    have e' : 1 + n - k = n / 2 + 1 - k + n / 2 := by omega
    rw [e, e', Nat.add_mod_right]
  · have e : k % (n / 2) = k - n / 2 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e' : 1 + n - k = n / 2 + 1 - (k - n / 2) := by omega
    rw [e, e']

/-- With a valid choice, each colour is free for the option that it
takes. -/
theorem free_by_choice (hB : Band n b) (hT : ValidChoice n b T) {k : Nat}
    (hk : k < n) :
    (T (k % (n / 2)) = true → Free n b k) ∧
    (T (k % (n / 2)) = false → FreeB n b k) := by
  have hn := hB.n_min; have hp := hB.even
  have ht := hT (k % (n / 2)) (Nat.mod_lt _ (by omega))
  refine ⟨fun h => free_of_class hk hp (ht.1 h), fun h => ?_⟩
  have hC := ht.2 h
  rw [← associated_class hp hk] at hC
  exact freeB_of_free hB hk
    (free_of_class (Nat.mod_lt _ (by omega)) hp hC)

/-- A cell of row 0 and a cell of the band that attack each other do not have the
same colour. -/
theorem high_band (hB : Band n b) (hT : ValidChoice n b T) {c l c' : Nat}
    (h1 : 1 ≤ l) (h2 : l ≤ n - 2) (hc : c < n) (hc' : c' < n)
    (hv : attack 0 c l c') :
    colour n b T 0 c ≠ (c' + n - b l) % n := by
  intro hE
  have hn := hB.n_min; have hp := hB.even
  have hb := hB.values l h1 h2
  have hcase := high_case (T := T) (b := b) hp hn hc rfl
  have hk := hcase.1
  generalize colour n b T 0 c = k at hE hcase hk
  have hfree := free_by_choice hB hT hk
  -- the column of the colour k in row l of the band is c'
  have r := rem_cases (n := n) (x := c' + n - b l) (by omega)
  have r' := rem_cases (n := n) (x := b l + k) (by omega)
  have ec : (b l + k) % n = c' := by omega
  rcases hcase.2 with ⟨t, e⟩ | ⟨t, e⟩
  · have := (hfree.1 t l h1 h2).1
    rw [ec, ← e] at this
    exact this hv
  · have := (hfree.2 t l h1 h2).1
    rw [ec, ← e] at this
    exact this hv

/-- Likewise for row n−1. -/
theorem low_band (hB : Band n b) (hT : ValidChoice n b T) {c l c' : Nat}
    (h1 : 1 ≤ l) (h2 : l ≤ n - 2) (hc : c < n) (hc' : c' < n)
    (hv : attack (n - 1) c l c') :
    colour n b T (n - 1) c ≠ (c' + n - b l) % n := by
  intro hE
  have hn := hB.n_min; have hp := hB.even
  have hb := hB.values l h1 h2
  have hcase := low_case (T := T) (b := b) hp hn hc rfl
  have hk := hcase.1
  generalize colour n b T (n - 1) c = k at hE hcase hk
  have hfree := free_by_choice hB hT hk
  have r := rem_cases (n := n) (x := c' + n - b l) (by omega)
  have r' := rem_cases (n := n) (x := b l + k) (by omega)
  have ec : (b l + k) % n = c' := by omega
  rcases hcase.2 with ⟨t, e⟩ | ⟨t, e⟩
  · have := (hfree.1 t l h1 h2).2
    rw [ec, ← e] at this
    exact this hv
  · have := (hfree.2 t l h1 h2).2
    rw [ec, ← e] at this
    exact this hv

end BorderBand

/-! ## 5. Assembly -/

/-- Two cells of the board that attack each other do not have the same colour. -/
theorem without_conflict {n : Nat} {b : Nat → Nat} {T : Nat → Bool}
    (hB : Band n b) (hT : ValidChoice n b T) {l c l' c' : Nat}
    (hl : l < n) (hc : c < n) (hl' : l' < n) (hc' : c' < n)
    (hv : attack l c l' c') :
    colour n b T l c ≠ colour n b T l' c' := by
  have hn := hB.n_min; have hp := hB.even
  have hv' := attack_symmetric hv
  have distinct : l = l' → c ≠ c' := by
    intro e; unfold attack at hv; omega
  -- three kinds of rows: 0, n−1, or a row of the band
  have kinds : ∀ x, x < n → x = 0 ∨ x = n - 1 ∨ (1 ≤ x ∧ x ≤ n - 2) := by
    intro x hx; omega
  rcases kinds l hl with rfl | rfl | ⟨a1, a2⟩ <;>
    rcases kinds l' hl' with rfl | rfl | ⟨a1', a2'⟩
  · exact high_high hp hn hc hc' (distinct rfl)
  · exact high_low hp hn hc hc' hv
  · rw [colour_band a1' a2' (by omega)]
    exact high_band hB hT a1' a2' hc hc' hv
  · exact (high_low hp hn hc' hc hv').symm
  · exact low_low hp hn hc hc' (distinct rfl)
  · rw [colour_band a1' a2' (by omega)]
    exact low_band hB hT a1' a2' hc hc' hv
  · rw [colour_band a1 a2 (by omega)]
    exact (high_band hB hT a1 a2 hc' hc hv').symm
  · rw [colour_band a1 a2 (by omega)]
    exact (low_band hB hT a1 a2 hc' hc hv').symm
  · rw [colour_band a1 a2 (by omega), colour_band a1' a2' (by omega)]
    exact hB.band_band a1 a2 a1' a2' hc hc' hv

end Queens.EvenOrders
