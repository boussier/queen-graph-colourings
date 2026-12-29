/-
# Step 4, case 2 — Lemmas 4 and 5: a good pattern gives an admissible sequence

The useful direction of Lemma 5 of the article, Section 5: if the pattern Φ
satisfies (P1′) to (P6′), then its sequence is admissible.

Lemma 4 ("collisions are local") is proved in the direction that is
needed: two rows in collision have their sites in collision.
-/
import Step4_Odd.Case2.Pattern

namespace Queens.Case2

variable {k : Nat} {Φ : Pattern}

/-! ## The sequence of the pattern -/

theorem seq_lt (hk : 0 < k) (l : Nat) : seq k Φ l < 9 * k := by
  unfold seq
  have h := Int.emod_lt_of_pos (raw k Φ l) (by omega : (0 : Int) < 9 * (k : Int))
  have h0 := Int.emod_nonneg (raw k Φ l) (by omega : (9 * (k : Int)) ≠ 0)
  omega

theorem seq_spec (hk : 0 < k) (l : Nat) :
    ∃ T : Int, (seq k Φ l : Int) = raw k Φ l + 9 * ((k : Int) * T) := by
  refine ⟨-(raw k Φ l / (9 * (k : Int))), ?_⟩
  unfold seq
  have h0 := Int.emod_nonneg (raw k Φ l) (by omega : (9 * (k : Int)) ≠ 0)
  rw [Int.toNat_of_nonneg h0, Int.emod_def]
  ring

/-- To show that a(l) = x, it suffices that x be between 0 and n−1 and congruent to
the raw value modulo n. -/
theorem seq_eq {l x : Nat} (hx : x < 9 * k) (T : Int)
    (h : raw k Φ l = x + 9 * ((k : Int) * T)) : seq k Φ l = x := by
  unfold seq
  have e : (x : Int) + 9 * ((k : Int) * T) = x + T * (9 * (k : Int)) := by ring
  rw [h, e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
  exact Int.toNat_natCast x

/-- Every row has a site, and the sequence is read there on the pattern. -/
theorem form (hk : 0 < k) {l : Nat} (hl : l < 9 * k) :
    ∃ y v, ∃ T : Int, l % k = y ∧ l / k = v ∧ y < k ∧ v < 9 ∧ l = k * v + y ∧
      (l : Int) = (k : Int) * v + y ∧
      (seq k Φ l : Int) = 3 * (ys k : Int) + 2 * Φ.w y v + 3 * ((k : Int) * Φ.t y v)
        - 2 * ((k : Int) * v + y) + 9 * ((k : Int) * T) := by
  obtain ⟨T, hT⟩ := seq_spec (Φ := Φ) hk l
  have hlv : l = k * (l / k) + l % k := (Nat.div_add_mod l k).symm
  have hlI : (l : Int) = (k : Int) * (l / k : Nat) + (l % k : Nat) := by exact_mod_cast hlv
  refine ⟨l % k, l / k, T, rfl, rfl, Nat.mod_lt _ hk, Nat.div_lt_of_lt_mul (by omega), hlv, hlI, ?_⟩
  rw [hT]
  unfold raw
  linarith

/-! ## Lemma 4: collisions are local -/

theorem lemma4_a (hk2 : k % 2 = 1) (hk5 : 5 ≤ k) (hB : Good k Φ) {y v y' v' : Nat}
    (hy : y < k) (hv : v < 9) (hy' : y' < k) (hv' : v' < 9) (T : Int)
    (h : 2 * Φ.w y v + 3 * ((k : Int) * Φ.t y v) - 2 * ((k : Int) * v + y)
        - (2 * Φ.w y' v' + 3 * ((k : Int) * Φ.t y' v') - 2 * ((k : Int) * v' + y'))
        = 9 * ((k : Int) * T)) :
    colA k Φ y v y' v' := by
  have hb := (hB.values y hy v hv).1
  have hb' := (hB.values y' hy' v' hv').1
  have h1 : (k : Int) ∣ 2 * ((y : Int) - y' - (Φ.w y v - Φ.w y' v')) :=
    ⟨3 * (Φ.t y v - Φ.t y' v') - 2 * ((v : Int) - v') - 9 * T, by linarith⟩
  obtain ⟨e, he⟩ := dvd_of_dvd_double (by omega) h1
  have hk0 : (0 : Int) < k := by omega
  have hee := bounded he hk0 (a := -2) (b := 2) (by omega) (by omega)
  have h3 : (k : Int) * (3 * (Φ.t y v - Φ.t y' v') - 2 * ((v : Int) - v') - 9 * T)
      = (k : Int) * (2 * e) := by linarith
  have h4 := simplify hk0 h3
  unfold colA
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

theorem lemma4_d (hB : Good k Φ) {y v y' v' : Nat}
    (hy : y < k) (hv : v < 9) (hy' : y' < k) (hv' : v' < 9) (T : Int)
    (h : 2 * Φ.w y v + 3 * ((k : Int) * Φ.t y v) - 3 * ((k : Int) * v + y)
        - (2 * Φ.w y' v' + 3 * ((k : Int) * Φ.t y' v') - 3 * ((k : Int) * v' + y'))
        = 9 * ((k : Int) * T)) :
    colD Φ y v y' v' := by
  have hb := (hB.values y hy v hv).1
  have hb' := (hB.values y' hy' v' hv').1
  have h1 : 2 * (Φ.w y v - Φ.w y' v') =
      3 * (((y : Int) - y') + (k : Int) * v - (k : Int) * v' - (k : Int) * Φ.t y v
        + (k : Int) * Φ.t y' v' + 3 * ((k : Int) * T)) := by linarith
  have hd : Φ.w y v - Φ.w y' v' = 0 := by omega
  have h2 : (y : Int) - y' = (k : Int) * ((Φ.t y v - Φ.t y' v') - ((v : Int) - v') - 3 * T) := by
    linarith
  have h3 := small_multiple h2 (by omega) (by omega)
  rw [h3, mul_zero] at h2
  unfold colD
  exact ⟨by omega, by omega, by omega⟩

theorem lemma4_s (hk5 : 5 ≤ k) (hB : Good k Φ) {y v y' v' : Nat}
    (hy : y < k) (hv : v < 9) (hy' : y' < k) (hv' : v' < 9) (T : Int)
    (h : 2 * Φ.w y v + 3 * ((k : Int) * Φ.t y v) - ((k : Int) * v + y)
        - (2 * Φ.w y' v' + 3 * ((k : Int) * Φ.t y' v') - ((k : Int) * v' + y'))
        = 9 * ((k : Int) * T)) :
    colS k Φ y v y' v' := by
  have hb := (hB.values y hy v hv).1
  have hb' := (hB.values y' hy' v' hv').1
  obtain ⟨e, hE⟩ : ∃ e, e = 3 * (Φ.t y v - Φ.t y' v') - ((v : Int) - v') - 9 * T := ⟨_, rfl⟩
  have he : (y : Int) - y' - 2 * (Φ.w y v - Φ.w y' v') = (k : Int) * e := by
    rw [hE]; linarith
  have hk0 : (0 : Int) < k := by omega
  have hee := bounded he hk0 (a := -2) (b := 2) (by omega) (by omega)
  unfold colS
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-! ## Lemma 5: (P1′) to (P6′) imply (A1) to (A4) -/

theorem admissible_of_good (hk2 : k % 2 = 1) (hk5 : 5 ≤ k) (hB : Good k Φ) :
    Admissible (3 * k) (9 * k) (seq k Φ) := by
  have hk0 : 0 < k := by omega
  have hys : k = 2 * ys k + 1 := by unfold ys; omega
  have hysI : (k : Int) = 2 * (ys k : Int) + 1 := by omega
  have e9 : ∀ U : Int, ((9 * k : Nat) : Int) * U = 9 * ((k : Int) * U) := by
    intro U; push_cast; ring
  -- (A1): a(0) and a(1)
  have ha0 : seq k Φ 0 = 3 * ys k := by
    apply seq_eq (by omega) 0
    unfold raw
    rw [Nat.zero_mod, Nat.zero_div, hB.P1.1, hB.P1.2.1]
    push_cast; ring
  have ha1 : seq k Φ 1 = 3 * ys k + 6 * k := by
    apply seq_eq (by omega) 0
    unfold raw
    rw [Nat.mod_eq_of_lt (by omega : 1 < k), Nat.div_eq_of_lt (by omega : 1 < k),
      hB.P1.2.2.1, hB.P1.2.2.2]
    push_cast; ring
  have A1_a0 : seq k Φ 0 = (3 * k - 3) / 2 := by rw [ha0]; omega
  have A1_a1 : seq k Φ 1 = (seq k Φ 0 + 2 * (3 * k)) % (9 * k) := by
    rw [ha1, ha0, Nat.mod_eq_of_lt (show 3 * ys k + 2 * (3 * k) < 9 * k by omega)]
    omega
  -- (A1): the symmetry
  have A1_sym : ∀ l, l < 9 * k → seq k Φ (9 * k - 1 - l) = 9 * k - 1 - seq k Φ l := by
    intro l hl
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    have hP := hB.P2 y hyk v hv9
    have hkv : k * v ≤ k * 8 := Nat.mul_le_mul_left k (by omega)
    have hl2 : 9 * k - 1 - l = k * (8 - v) + (k - 1 - y) := by
      rw [Nat.mul_sub]; omega
    obtain ⟨hy2, hv2⟩ := div_mod_of hl2 (by omega)
    have hlt := seq_lt (Φ := Φ) hk0 l
    apply seq_eq (by omega) (T - 2)
    unfold raw
    rw [hy2, hv2, hP.1, hP.2]
    have c1 : ((9 * k - 1 - l : Nat) : Int) = 9 * (k : Int) - 1 - l := by omega
    have c2 : ((9 * k - 1 - seq k Φ l : Nat) : Int) = 9 * (k : Int) - 1 - seq k Φ l := by
      omega
    rw [c1, c2, hT]
    linarith
  -- (A2): a is injective
  have perm_inj : ∀ l, l < 9 * k → ∀ l', l' < 9 * k → seq k Φ l = seq k Φ l' → l = l' := by
    intro l hl l' hl' hE
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    obtain ⟨y', v', T', hy', hv', hyk', hv9', hlv', hlI', hT'⟩ := form (Φ := Φ) hk0 hl'
    rw [hE] at hT
    have hcol := lemma4_a hk2 hk5 hB hyk hv9 hyk' hv9' (T' - T) (by linarith)
    obtain ⟨rfl, rfl⟩ := hB.P3a y hyk v hv9 y' hyk' v' hv9' hcol
    omega
  -- (A2): a(l) − l is injective
  have A2 : ∀ l, l < 9 * k → ∀ l', l' < 9 * k →
      (seq k Φ l + 9 * k - l) % (9 * k) = (seq k Φ l' + 9 * k - l') % (9 * k) → l = l' := by
    intro l hl l' hl' hE
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    obtain ⟨y', v', T', hy', hv', hyk', hv9', hlv', hlI', hT'⟩ := form (Φ := Φ) hk0 hl'
    obtain ⟨U, hU⟩ := mod_eq_to_int hE
    rw [e9] at hU
    have hU' : (seq k Φ l : Int) - l - (seq k Φ l' - l') = 9 * ((k : Int) * U) := by omega
    have hcol := lemma4_d hB hyk hv9 hyk' hv9' (U + T' - T) (by linarith)
    obtain ⟨rfl, rfl⟩ := hB.P3d y hyk v hv9 y' hyk' v' hv9' hcol
    omega
  -- (A3): the collisions of a(l) + l
  have A3_collisions : ∀ l', l' < 9 * k → ∀ l, l < l' →
      (seq k Φ l + l) % (9 * k) = (seq k Φ l' + l') % (9 * k) →
      (l = 0 ∧ l' = 9 * k - 2) ∨ (l = 1 ∧ l' = 9 * k - 1) := by
    intro l' hl' l hlt hE
    have hl : l < 9 * k := by omega
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    obtain ⟨y', v', T', hy', hv', hyk', hv9', hlv', hlI', hT'⟩ := form (Φ := Φ) hk0 hl'
    obtain ⟨U, hU⟩ := mod_eq_to_int hE
    rw [e9] at hU
    have hU' : (seq k Φ l : Int) + l - (seq k Φ l' + l') = 9 * ((k : Int) * U) := by omega
    have hcol := lemma4_s hk5 hB hyk hv9 hyk' hv9' (U + T' - T) (by linarith)
    rcases hB.P4 y hyk v hv9 y' hyk' v' hv9' hcol with h | h | h | h | h
    · obtain ⟨rfl, rfl⟩ := h; omega
    · obtain ⟨rfl, rfl, h3, rfl⟩ := h; left; omega
    · obtain ⟨rfl, rfl, h3, rfl⟩ := h; omega
    · obtain ⟨rfl, rfl, h3, rfl⟩ := h; right; omega
    · obtain ⟨rfl, rfl, h3, rfl⟩ := h; omega
  -- (A3): the value a(0) + 1 is not taken
  have ex : ∀ l, l < 9 * k →
      (seq k Φ l + l) % (9 * k) ≠ (seq k Φ 0 + 1) % (9 * k) := by
    intro l hl hE
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    obtain ⟨U, hU⟩ := mod_eq_to_int hE
    rw [e9, ha0] at hU
    have hU' : (seq k Φ l : Int) + l - (3 * (ys k : Int) + 1) = 9 * ((k : Int) * U) := by omega
    obtain ⟨e, hE2⟩ : ∃ e, e = 3 * Φ.t y v - (v : Int) - 9 * (U - T) := ⟨_, rfl⟩
    have he : (y : Int) - 2 * Φ.w y v + 1 = (k : Int) * e := by rw [hE2]; linarith
    have hb := (hB.values y hyk v hv9).1
    have hee := bounded he (by omega) (a := -1) (b := 2) (by omega) (by omega)
    apply hB.P5 y hyk v hv9
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
  -- (A4)
  have A4_one : ∀ l, l < 9 * k → (seq k Φ l + 9 * k - l) % (9 * k) = seq k Φ 1 →
      2 * (3 * k) + 1 ≤ l := by
    intro l hl hE
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    have h1n : (3 * ys k + 6 * k) % (9 * k) = 3 * ys k + 6 * k := Nat.mod_eq_of_lt (by omega)
    rw [ha1, ← h1n] at hE
    obtain ⟨U, hU⟩ := mod_eq_to_int hE
    rw [e9] at hU
    have hU' : (seq k Φ l : Int) - l - (3 * (ys k : Int) + 6 * k)
        = 9 * ((k : Int) * U) - 9 * k := by omega
    have h1 : 2 * Φ.w y v =
        3 * ((k : Int) * v + y - k - (k : Int) * Φ.t y v + 3 * ((k : Int) * U)
          - 3 * ((k : Int) * T)) := by linarith
    have hb := (hB.values y hyk v hv9).1
    have hw : Φ.w y v = 0 := by omega
    have h2 : (y : Int) = (k : Int) * (Φ.t y v - v + 1 - 3 * (U - T)) := by linarith
    have h3 := small_multiple h2 (by omega) (by omega)
    rw [h3, mul_zero] at h2
    have hy0 : y = 0 := by omega
    subst hy0
    by_contra hcon
    have hv7 : v < 7 := by
      by_contra h7
      have : k * 7 ≤ k * v := Nat.mul_le_mul_left k (by omega)
      omega
    exact hB.P6a v hv7 ⟨hw, by omega⟩
  have A4_two : ∀ l, l < 9 * k →
      (seq k Φ l + 9 * k - l) % (9 * k) = (seq k Φ 0 + 9 * k - 1) % (9 * k) →
      2 * (3 * k) + 2 ≤ l := by
    intro l hl hE
    obtain ⟨y, v, T, hy, hv, hyk, hv9, hlv, hlI, hT⟩ := form (Φ := Φ) hk0 hl
    rw [ha0] at hE
    obtain ⟨U, hU⟩ := mod_eq_to_int hE
    rw [e9] at hU
    have hU' : (seq k Φ l : Int) - l - (3 * (ys k : Int) - 1) = 9 * ((k : Int) * U) := by
      omega
    have h1 : 2 * Φ.w y v + 1 =
        3 * ((k : Int) * v + y - (k : Int) * Φ.t y v + 3 * ((k : Int) * U)
          - 3 * ((k : Int) * T)) := by linarith
    have hb := (hB.values y hyk v hv9).1
    have hw : Φ.w y v = 1 := by omega
    have h2 : (y : Int) - 1 = (k : Int) * (Φ.t y v - v - 3 * (U - T)) := by linarith
    have h3 := small_multiple h2 (by omega) (by omega)
    rw [h3, mul_zero] at h2
    have hy1 : y = 1 := by omega
    subst hy1
    by_contra hcon
    have hv7 : v < 7 := by
      by_contra h7
      have : k * 7 ≤ k * v := Nat.mul_le_mul_left k (by omega)
      omega
    exact hB.P6b v hv7 ⟨hw, by omega⟩
  exact
    { order := by omega
      W_odd := by omega
      W_min := by omega
      perm_lt := fun l _ => seq_lt hk0 l
      perm_inj := perm_inj
      A1_a0 := A1_a0
      A1_a1 := A1_a1
      A1_sym := A1_sym
      A2 := A2
      A3_collisions := A3_collisions
      A3_excluded := fun l hl => ⟨ex l hl,
        excluded_a1 (by omega) (by omega) (by omega) (fun l _ => seq_lt hk0 l) A1_a0 A1_a1
          A1_sym ex l hl⟩
      A4_one := A4_one
      A4_two := A4_two }

end Queens.Case2
