/-
# Step 4, case 1 — Lemmas 1 and 2: a good pattern gives an admissible sequence

The useful direction of Lemma 2 of the article, Section 5: if the pattern Φ
satisfies (P1) to (P6), then its sequence is admissible.

Lemma 1 ("collisions are local") is proved in the direction that is
needed: two rows in collision have their sites in collision.
-/
import Step4_Odd.Case1.Pattern

namespace Queens.Case1

variable {m : Nat} {Φ : Pattern}

/-! ## The sequence of the pattern -/

/-- The sequence of the pattern is between 0 and n−1, has the right remainder
modulo 3 and the right remainder modulo m. -/
theorem seq_spec (hm : 0 < m) (h3 : m % 3 ≠ 0) (l : Nat)
    (hal : Φ.al (3 * l % m) (l % 3) = 0 ∨ Φ.al (3 * l % m) (l % 3) = 1 ∨
      Φ.al (3 * l % m) (l % 3) = 2) :
    seq m Φ l < 3 * m ∧ (seq m Φ l : Int) % 3 = Φ.al (3 * l % m) (l % 3) ∧
    ∃ T : Int, (seq m Φ l : Int) =
      (zs m : Int) + 2 * Φ.w (3 * l % m) (l % 3) - 2 * (l : Int) + (m : Int) * T := by
  have hmI : (0 : Int) < m := by omega
  have hu0 : 0 ≤ restM m Φ l := Int.emod_nonneg _ (by omega)
  have hu1 : restM m Φ l < m := Int.emod_lt_of_pos _ hmI
  obtain ⟨q, hq⟩ : ∃ q : Int, restM m Φ l =
      (zs m : Int) + 2 * Φ.w (3 * l % m) (l % 3) - 2 * (l : Int) - (m : Int) * q :=
    ⟨_, Int.emod_def _ _⟩
  unfold seq
  generalize restM m Φ l = u at *
  split_ifs with c1 c2
  · have e : ((u.toNat : Nat) : Int) = u := Int.toNat_of_nonneg hu0
    exact ⟨by omega, by omega, -q, by rw [e]; linarith⟩
  · have e : (((u + m).toNat : Nat) : Int) = u + m := Int.toNat_of_nonneg (by omega)
    exact ⟨by omega, by omega, 1 - q, by rw [e]; linarith⟩
  · have e : (((u + 2 * m).toNat : Nat) : Int) = u + 2 * m := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_, 2 - q, by rw [e]; linarith⟩
    rw [e]
    rcases (by omega : u % 3 = 0 ∨ u % 3 = 1 ∨ u % 3 = 2) with hu | hu | hu <;>
      rcases (by omega : (m : Int) % 3 = 1 ∨ (m : Int) % 3 = 2) with hm' | hm' <;> omega

/-- To show that a(l) = x, it suffices that x be between 0 and n−1 and that it have
the two right remainders. -/
theorem seq_eq (hm : 0 < m) (h3 : m % 3 ≠ 0) {l x z r : Nat} (hz : 3 * l % m = z)
    (hr : l % 3 = r) (hal : Φ.al z r = 0 ∨ Φ.al z r = 1 ∨ Φ.al z r = 2) (hx : x < 3 * m)
    (hx3 : (x : Int) % 3 = Φ.al z r) (T : Int)
    (hxT : (x : Int) = (zs m : Int) + 2 * Φ.w z r - 2 * (l : Int) + (m : Int) * T) :
    seq m Φ l = x := by
  subst hz hr
  obtain ⟨h1, h2, T', h4⟩ := seq_spec hm h3 l hal
  obtain ⟨c, hc⟩ : ∃ c, c = T' - T := ⟨_, rfl⟩
  have hd : (seq m Φ l : Int) - x = (m : Int) * c := by rw [hc]; linarith
  have hee := bounded hd (by omega) (a := -3) (b := 3) (by omega) (by omega)
  rcases (by omega : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2) with
    rfl | rfl | rfl | rfl | rfl <;> omega

/-- Two rows with the same site are equal. -/
theorem site_inj (h3 : m % 3 ≠ 0) {l l' z : Nat} {j j' : Int} (hl : l < 3 * m)
    (hl' : l' < 3 * m) (h : 3 * (l : Int) = (m : Int) * j + z)
    (h' : 3 * (l' : Int) = (m : Int) * j' + z) (hr : l % 3 = l' % 3) : l = l' := by
  have h1 : (m : Int) ∣ 3 * ((l : Int) - l') := ⟨j - j', by linarith⟩
  obtain ⟨c, hc⟩ := dvd_of_dvd_triple (by omega) h1
  have hee := bounded hc (by omega) (a := -3) (b := 3) (by omega) (by omega)
  rcases (by omega : c = -2 ∨ c = -1 ∨ c = 0 ∨ c = 1 ∨ c = 2) with
    rfl | rfl | rfl | rfl | rfl <;> omega

/-! ## Lemma 1: collisions are local -/

/-- Two abscissae z, z′ between 0 and m−1 such that z − z′ − D is a multiple of
m, with |D| ≤ p ≤ 12: then z − z′ equals D, D + m or D − m, and the two
abscissae are at distance at most p modulo m. -/
theorem three_cases (hm13 : 13 ≤ m) (p : Nat) {z z' : Nat} {D e : Int} (hz : z < m)
    (hz' : z' < m) (hp : p ≤ 12) (hD : -(p : Int) ≤ D ∧ D ≤ p)
    (h : (z : Int) - z' - D = (m : Int) * e) :
    ((z : Int) = z' + D ∨ (z : Int) = z' + D + m ∨ (z : Int) + m = z' + D) ∧
    Near m p z z' := by
  have hee := bounded h (by omega) (a := -2) (b := 2) (by omega) (by omega)
  unfold Near
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl <;> omega

/-! ## Lemma 2: (P1) to (P6) imply (A1) to (A4) -/

theorem e3 (m : Nat) (U : Int) : ((3 * m : Nat) : Int) * U = 3 * ((m : Int) * U) := by
  push_cast; ring

/-- Every row has a site, and the sequence is read there on the pattern. -/
theorem form (hm3 : m % 3 ≠ 0) (hB : Good m Φ) {l : Nat} (hl : l < 3 * m) :
    ∃ z, ∃ j T : Int, 3 * l % m = z ∧ z < m ∧
      3 * (l : Int) = (m : Int) * j + z ∧
      (Φ.w z (l % 3) = -1 ∨ Φ.w z (l % 3) = 0 ∨ Φ.w z (l % 3) = 1) ∧
      (Φ.al z (l % 3) = 0 ∨ Φ.al z (l % 3) = 1 ∨ Φ.al z (l % 3) = 2) ∧
      seq m Φ l < 3 * m ∧ (seq m Φ l : Int) % 3 = Φ.al z (l % 3) ∧
      (seq m Φ l : Int) = (zs m : Int) + 2 * Φ.w z (l % 3) - 2 * (l : Int) + (m : Int) * T := by
  have hm0 : 0 < m := by omega
  have hz : 3 * l % m < m := Nat.mod_lt _ hm0
  have hv := hB.values (3 * l % m) hz (l % 3) (by omega)
  obtain ⟨s1, s2, T, s3⟩ := seq_spec hm0 hm3 l hv.2
  obtain ⟨j, hj⟩ : ∃ j : Nat, 3 * l = m * j + 3 * l % m :=
    ⟨3 * l / m, (Nat.div_add_mod _ _).symm⟩
  generalize 3 * l % m = z at *
  exact ⟨z, (j : Int), T, rfl, hz, by exact_mod_cast hj, hv.1, hv.2, s1, s2, s3⟩

/-- (A1): a(0) = c0. -/
theorem seq_zero (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    seq m Φ 0 = zs m := by
  have hm0 : 0 < m := by omega
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  have hv := (hB.values 0 hm0 0 (by omega)).2
  have p := hB.P1
  exact seq_eq hm0 hm3 (z := 0) (r := 0) (by simp) rfl hv (by omega) (by omega) 0 (by omega)

/-- (A1): a(1) = c0 + 2m. -/
theorem seq_one (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    seq m Φ 1 = zs m + 2 * m := by
  have hm0 : 0 < m := by omega
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  have hv := (hB.values 3 (by omega) 1 (by omega)).2
  have p := hB.P1
  exact seq_eq hm0 hm3 (z := 3) (r := 1)
    (by rw [Nat.mul_one]; exact Nat.mod_eq_of_lt (by omega)) rfl hv
    (by omega) (by omega) 2 (by omega)

/-- (A1): the symmetry. -/
theorem symmetry (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m → seq m Φ (3 * m - 1 - l) = 3 * m - 1 - seq m Φ l := by
  intro l hl
  have hm0 : 0 < m := by omega
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  have hr2 : (3 * m - 1 - l) % 3 = 2 - l % 3 := by omega
  have eT : (m : Int) * (8 - T) = 8 * m - m * T := by ring
  by_cases hc : z + 3 ≤ m
  · have hP := hB.P2 z hz (l % 3) (by omega) (m - 3 - z) (by omega) (Or.inl (by omega))
    have ej : (m : Int) * (8 - j) = 8 * m - m * j := by ring
    have hz2 : 3 * (3 * m - 1 - l) % m = m - 3 - z :=
      mod_of_int (by omega) (8 - j) (by omega)
    exact seq_eq hm0 hm3 hz2 hr2 (by omega) (by omega) (by omega) (8 - T) (by omega)
  · have hP := hB.P2 z hz (l % 3) (by omega) (2 * m - 3 - z) (by omega) (Or.inr (by omega))
    have ej : (m : Int) * (7 - j) = 7 * m - m * j := by ring
    have hz2 : 3 * (3 * m - 1 - l) % m = 2 * m - 3 - z :=
      mod_of_int (by omega) (7 - j) (by omega)
    exact seq_eq hm0 hm3 hz2 hr2 (by omega) (by omega) (by omega) (8 - T) (by omega)

/-- (A2): a is injective. -/
theorem inj_a (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m → ∀ l', l' < 3 * m → seq m Φ l = seq m Φ l' → l = l' := by
  intro l hl l' hl' hE
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  obtain ⟨z', j', T', hzz', hz', hj', hw', hal', s1', s2', s3'⟩ := form hm3 hB hl'
  rw [hE] at s2 s3
  have h1 : (m : Int) ∣ 2 * ((l : Int) - l' - (Φ.w z (l % 3) - Φ.w z' (l' % 3))) :=
    ⟨T - T', by linarith⟩
  obtain ⟨c, hc⟩ := dvd_of_dvd_double (by omega) h1
  obtain ⟨h3c, hpr⟩ := three_cases hm13 6 hz hz'
    (D := 3 * (Φ.w z (l % 3) - Φ.w z' (l' % 3))) (by omega) (by omega) (e := 3 * c - j + j') (by linarith)
  have hcol : colA m Φ z (l % 3) z' (l' % 3) := ⟨h3c, by omega⟩
  obtain ⟨rfl, hr⟩ := hB.P3a z hz (l % 3) (by omega) z' hz' hpr (l' % 3) (by omega) hcol
  exact site_inj hm3 hl hl' hj hj' hr

/-- (A2): a(l) − l is injective. -/
theorem inj_delta (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m → ∀ l', l' < 3 * m →
      (seq m Φ l + 3 * m - l) % (3 * m) = (seq m Φ l' + 3 * m - l') % (3 * m) → l = l' := by
  intro l hl l' hl' hE
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  obtain ⟨z', j', T', hzz', hz', hj', hw', hal', s1', s2', s3'⟩ := form hm3 hB hl'
  obtain ⟨U, hU⟩ := mod_eq_to_int hE
  rw [e3] at hU
  have hU' : (seq m Φ l : Int) - l - (seq m Φ l' - l') = 3 * ((m : Int) * U) := by omega
  obtain ⟨h3c, hpr⟩ := three_cases hm13 4 hz hz'
    (D := 2 * (Φ.w z (l % 3) - Φ.w z' (l' % 3))) (by omega) (by omega) (e := T - T' - 3 * U - j + j') (by linarith)
  have hcol : colD m Φ z (l % 3) z' (l' % 3) := ⟨h3c, by omega⟩
  obtain ⟨rfl, hr⟩ := hB.P3d z hz (l % 3) (by omega) z' hz' hpr (l' % 3) (by omega) hcol
  exact site_inj hm3 hl hl' hj hj' hr

/-- (A3): the collisions of a(l) + l. -/
theorem collisions_sigma (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l', l' < 3 * m → ∀ l, l < l' →
      (seq m Φ l + l) % (3 * m) = (seq m Φ l' + l') % (3 * m) →
      (l = 0 ∧ l' = 3 * m - 2) ∨ (l = 1 ∧ l' = 3 * m - 1) := by
  intro l' hl' l hlt hE
  have hl : l < 3 * m := by omega
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  obtain ⟨z', j', T', hzz', hz', hj', hw', hal', s1', s2', s3'⟩ := form hm3 hB hl'
  obtain ⟨U, hU⟩ := mod_eq_to_int hE
  rw [e3] at hU
  have hU' : (seq m Φ l : Int) + l - (seq m Φ l' + l') = 3 * ((m : Int) * U) := by omega
  obtain ⟨h3c, hpr⟩ := three_cases hm13 12 hz hz'
    (D := 6 * (Φ.w z (l % 3) - Φ.w z' (l' % 3))) (by omega) (by omega) (e := 3 * (T - T' - 3 * U) - j + j') (by linarith)
  have hcol : colS m Φ z (l % 3) z' (l' % 3) := ⟨h3c, by omega⟩
  have hP := hB.P4 z hz (l % 3) (by omega) z' hz' hpr (l' % 3) (by omega) hcol
  clear hcol h3c hU hU' hE s1 s2 s3 s1' s2' s3' hw hw' hal hal' hzz hzz'
  rcases hP with h | h | h | h | h
  · obtain ⟨rfl, hr⟩ := h
    have := site_inj hm3 hl hl' hj hj' hr
    omega
  · obtain ⟨rfl, hr, h6, hr'⟩ := h
    have a := site_inj hm3 hl (l' := 0) (by omega) hj (j' := 0) (by omega) (by omega)
    have b := site_inj hm3 hl' (l' := 3 * m - 2) (by omega) hj' (j' := 8) (by omega) (by omega)
    left; omega
  · obtain ⟨rfl, hr, h6, hr'⟩ := h
    have a := site_inj hm3 hl' (l' := 0) (by omega) hj' (j' := 0) (by omega) (by omega)
    omega
  · obtain ⟨rfl, hr, h6, hr'⟩ := h
    have a := site_inj hm3 hl (l' := 1) (by omega) hj (j' := 0) (by omega) (by omega)
    have b := site_inj hm3 hl' (l' := 3 * m - 1) (by omega) hj' (j' := 8) (by omega) (by omega)
    right; omega
  · obtain ⟨rfl, hr, h6, hr'⟩ := h
    have a := site_inj hm3 hl' (l' := 1) (by omega) hj' (j' := 0) (by omega) (by omega)
    have b := site_inj hm3 hl (l' := 3 * m - 1) (by omega) hj (j' := 8) (by omega) (by omega)
    omega

/-- (A3): the value a(0) + 1 is not taken by a(l) + l. -/
theorem excluded (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m → (seq m Φ l + l) % (3 * m) ≠ (seq m Φ 0 + 1) % (3 * m) := by
  intro l hl hE
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  obtain ⟨U, hU⟩ := mod_eq_to_int hE
  rw [e3, seq_zero hm2 hm3 hm13 hB] at hU
  have hU' : (seq m Φ l : Int) + l - ((zs m : Int) + 1) = 3 * ((m : Int) * U) := by omega
  obtain ⟨e, he⟩ : ∃ e, e = 3 * (T - 3 * U) - j := ⟨_, rfl⟩
  have h2 : (z : Int) - 6 * Φ.w z (l % 3) + 3 = (m : Int) * e := by rw [he]; linarith
  have hee := bounded h2 (by omega) (a := -1) (b := 2) (by omega) (by omega)
  apply hB.P5 z hz (l % 3) (by omega)
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

/-- (A4), first row. -/
theorem A4_one (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m → (seq m Φ l + 3 * m - l) % (3 * m) = seq m Φ 1 → 2 * m + 1 ≤ l := by
  intro l hl hE
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  have h1n : (zs m + 2 * m) % (3 * m) = zs m + 2 * m := Nat.mod_eq_of_lt (by omega)
  rw [seq_one hm2 hm3 hm13 hB, ← h1n] at hE
  obtain ⟨U, hU⟩ := mod_eq_to_int hE
  rw [e3] at hU
  have hU' : (seq m Φ l : Int) - l - ((zs m : Int) + 2 * m)
      = 3 * ((m : Int) * U) - 3 * m := by omega
  obtain ⟨e, he⟩ : ∃ e, e = T + 1 - 3 * U - j := ⟨_, rfl⟩
  have h2 : (z : Int) - 2 * Φ.w z (l % 3) = (m : Int) * e := by rw [he]; linarith
  have hee := bounded h2 (by omega) (a := -1) (b := 2) (by omega) (by omega)
  subst hzz
  apply hB.P6a l hl
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

/-- (A4), second row. -/
theorem A4_two (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    ∀ l, l < 3 * m →
      (seq m Φ l + 3 * m - l) % (3 * m) = (seq m Φ 0 + 3 * m - 1) % (3 * m) →
      2 * m + 2 ≤ l := by
  intro l hl hE
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
  rw [seq_zero hm2 hm3 hm13 hB] at hE
  obtain ⟨U, hU⟩ := mod_eq_to_int hE
  rw [e3] at hU
  have hU' : (seq m Φ l : Int) - l - ((zs m : Int) - 1) = 3 * ((m : Int) * U) := by omega
  obtain ⟨e, he⟩ : ∃ e, e = T - 3 * U - j := ⟨_, rfl⟩
  have h2 : (z : Int) - 2 * Φ.w z (l % 3) - 1 = (m : Int) * e := by rw [he]; linarith
  have hee := bounded h2 (by omega) (a := -1) (b := 2) (by omega) (by omega)
  subst hzz
  apply hB.P6b l hl
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact ⟨Or.inl (by omega), by omega⟩
  · exact ⟨Or.inr (by omega), by omega⟩

/-- **Lemma 2** (useful direction). The sequence of a good pattern is admissible. -/
theorem admissible_of_good (hm2 : m % 2 = 1) (hm3 : m % 3 ≠ 0) (hm13 : 13 ≤ m) (hB : Good m Φ) :
    Admissible m (3 * m) (seq m Φ) := by
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  have ha0 := seq_zero hm2 hm3 hm13 hB
  have ha1 := seq_one hm2 hm3 hm13 hB
  have lt : ∀ l, l < 3 * m → seq m Φ l < 3 * m := by
    intro l hl
    obtain ⟨z, j, T, hzz, hz, hj, hw, hal, s1, s2, s3⟩ := form hm3 hB hl
    exact s1
  have A1_a0 : seq m Φ 0 = (m - 3) / 2 := by rw [ha0]; rfl
  have A1_a1 : seq m Φ 1 = (seq m Φ 0 + 2 * m) % (3 * m) := by
    rw [ha1, ha0, Nat.mod_eq_of_lt (show zs m + 2 * m < 3 * m by omega)]
  have ex := excluded hm2 hm3 hm13 hB
  have sym := symmetry hm2 hm3 hm13 hB
  exact
    { order := rfl
      W_odd := hm2
      W_min := by omega
      perm_lt := lt
      perm_inj := inj_a hm2 hm3 hm13 hB
      A1_a0 := A1_a0
      A1_a1 := A1_a1
      A1_sym := sym
      A2 := inj_delta hm3 hm13 hB
      A3_collisions := collisions_sigma hm3 hm13 hB
      A3_excluded := fun l hl => ⟨ex l hl,
        excluded_a1 rfl hm2 (by omega) lt A1_a0 A1_a1 sym ex l hl⟩
      A4_one := A4_one hm2 hm3 hm13 hB
      A4_two := A4_two hm2 hm3 hm13 hB }

end Queens.Case1
