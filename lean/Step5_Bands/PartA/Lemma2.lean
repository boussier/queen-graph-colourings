/-
# Step 5, part A — Lemmas A1 and A2: a good pattern gives a suitable band

Useful direction of Lemma A2 of the article (Section 7): if the pattern Φ
satisfies (R1) to (R4), then its band is a band of type I or II, hence
suitable (Lemma S).

Lemma A1 (“collisions are local”) is proved in the direction that is
needed: two rows in collision have their sites in collision.
-/
import Step5_Bands.Tools
import Step5_Bands.PartA.Pattern

namespace Queens.EvenOrders.A

variable {M : Nat} {Φ : Pattern} {I : Bool}

/-! ## The band of the pattern -/

/-- The third of x modulo N is between 0 and N−1, and its triple is x modulo N. -/
theorem third_spec {N : Int} (x : Int) (hN : 0 < N) (h3 : N % 3 ≠ 0) :
    0 ≤ third N x ∧ third N x < N ∧
    (3 * third N x = x % N ∨ 3 * third N x = x % N + N ∨ 3 * third N x = x % N + 2 * N) := by
  have h0 : 0 ≤ x % N := Int.emod_nonneg _ (by omega)
  have h1 : x % N < N := Int.emod_lt_of_pos _ hN
  unfold third
  generalize x % N = X at *
  split_ifs with c1 c2
  · omega
  · omega
  · rcases (by omega : X % 3 = 1 ∨ X % 3 = 2) with hu | hu <;>
      rcases (by omega : N % 3 = 1 ∨ N % 3 = 2) with hm | hm <;> omega

/-- The band of the pattern is between 0 and n−1, and 3(b(l) + 1) ≡ l − ω + 2Mθ. -/
theorem band_spec (hM : 0 < M) (h3 : M % 3 ≠ 0) (l : Nat) :
    band M Φ l < 4 * M ∧
    ∃ T : Int, 3 * ((band M Φ l : Int) + 1) = raw M Φ l + 4 * ((M : Int) * T) := by
  have hN : (0 : Int) < 4 * (M : Int) := by omega
  obtain ⟨y0, y1, y3⟩ := third_spec (raw M Φ l) hN (by omega)
  obtain ⟨q, hq⟩ : ∃ q : Int, raw M Φ l % (4 * (M : Int)) = raw M Φ l - 4 * ((M : Int) * q) :=
    ⟨raw M Φ l / (4 * (M : Int)), by rw [Int.emod_def]; ring⟩
  have hX0 : 0 ≤ raw M Φ l % (4 * (M : Int)) := Int.emod_nonneg _ (by omega)
  unfold band
  generalize third (4 * (M : Int)) (raw M Φ l) = Y at *
  generalize raw M Φ l % (4 * (M : Int)) = X at *
  generalize raw M Φ l = B at *
  by_cases hY : Y = 0
  · have e0 : Y + 4 * (M : Int) - 1 = 4 * (M : Int) - 1 := by rw [hY]; ring
    have e1 : (Y + 4 * (M : Int) - 1) % (4 * (M : Int)) = 4 * (M : Int) - 1 := by
      rw [e0]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e1]
    have e2 : (((4 * (M : Int) - 1).toNat : Nat) : Int) = 4 * (M : Int) - 1 :=
      Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    rw [e2]
    rcases y3 with y | y | y
    · exact ⟨3 - q, by linarith⟩
    · exfalso; omega
    · exfalso; omega
  · have e1 : (Y + 4 * (M : Int) - 1) % (4 * (M : Int)) = Y - 1 := by
      have : Y + 4 * (M : Int) - 1 = Y - 1 + 4 * (M : Int) := by ring
      rw [this, Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [e1]
    have e2 : (((Y - 1).toNat : Nat) : Int) = Y - 1 := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    rw [e2]
    rcases y3 with y | y | y
    · exact ⟨-q, by linarith⟩
    · exact ⟨1 - q, by linarith⟩
    · exact ⟨2 - q, by linarith⟩

/-- Every row of the band has a site, and the band is read there from the pattern. -/
theorem form (hM : 0 < M) (h3 : M % 3 ≠ 0) (hB : Good M Φ I) {l : Nat} (h1 : 1 ≤ l)
    (h2 : l ≤ 4 * M - 2) :
    ∃ z u : Nat, ∃ T : Int, 2 * l % M = z ∧ 2 * l / M = u ∧ z < M ∧ u < 8 ∧
      2 * l = M * u + z ∧ 2 * (l : Int) = (M : Int) * u + z ∧
      (-2 ≤ Φ.w z u ∧ Φ.w z u ≤ 1) ∧ (0 ≤ Φ.t z u ∧ Φ.t z u ≤ 1) ∧ band M Φ l < 4 * M ∧
      3 * ((band M Φ l : Int) + 1)
        = (l : Int) - Φ.w z u + 2 * ((M : Int) * Φ.t z u) + 4 * ((M : Int) * T) := by
  have hz : 2 * l % M < M := Nat.mod_lt _ hM
  have hu : 2 * l / M < 8 := Nat.div_lt_of_lt_mul (by omega)
  have hv := hB.values l (by omega) h1
  obtain ⟨s1, T, s3⟩ := band_spec (Φ := Φ) hM h3 l
  have hj : 2 * l = M * (2 * l / M) + 2 * l % M := (Nat.div_add_mod _ _).symm
  unfold raw at s3
  generalize 2 * l % M = z at *
  generalize 2 * l / M = u at *
  exact ⟨z, u, T, rfl, rfl, hz, hu, hj, by exact_mod_cast hj, by omega, by omega, s1, s3⟩

/-- Parity: 2l = M·u + z. -/
theorem parity {l z u : Nat} (hu : u < 8) (h : 2 * l = M * u + z) :
    (u % 2 = 0 → z % 2 = 0) ∧ (u % 2 = 1 → (z + M) % 2 = 0) := by
  interval_cases u <;> omega

/-! ## Lemma A1: two rows in collision have their sites in collision -/

section Injectivity

variable (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ I)
include hM h3 hB

/-- (B2): b is injective. -/
theorem inj_b {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 4 * M - 2) (hE : band M Φ l = band M Φ l') : l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u8', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) h3 hB h1' h2'
  have hEZ : (band M Φ l : Int) = band M Φ l' := by exact_mod_cast hE
  obtain ⟨e, he⟩ : ∃ e : Int, e = 8 * (T' - T) - ((u : Int) - u')
      - 4 * (Φ.t z u - Φ.t z' u') := ⟨_, rfl⟩
  have key : (z : Int) - z' - 2 * (Φ.w z u - Φ.w z' u') = (M : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  have R := hB.R2b l (by omega) h1 l' (by omega) h1'
  rw [hz, hu, hz', hu'] at R
  apply R
  · unfold Near
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl <;> omega
  · unfold colB
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- (B2): δ is injective. -/
theorem inj_delta {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 4 * M - 2)
    (hE : (band M Φ l + 4 * M - l) % (4 * M) = (band M Φ l' + 4 * M - l') % (4 * M)) :
    l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u8', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) h3 hB h1' h2'
  obtain ⟨K, hK⟩ := delta_int (by omega) (by omega) hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -((u : Int) - u') + 2 * (Φ.t z u - Φ.t z' u')
      + 4 * (T - T') - 12 * K := ⟨_, rfl⟩
  have key : (z : Int) - z' + (Φ.w z u - Φ.w z' u') = (M : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  have R := hB.R2d l (by omega) h1 l' (by omega) h1'
  rw [hz, hu, hz', hu'] at R
  apply R
  · unfold Near
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl <;> omega
  · unfold colD
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- (B2): σ is injective. -/
theorem inj_sigma {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 4 * M - 2)
    (hE : (band M Φ l + l) % (4 * M) = (band M Φ l' + l') % (4 * M)) : l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u8', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) h3 hB h1' h2'
  obtain ⟨K, hK⟩ := sigma_int hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -((u : Int) - u') - (Φ.t z u - Φ.t z' u')
      - 2 * (T - T') + 6 * K := ⟨_, rfl⟩
  have key : 2 * ((z : Int) - z') - (Φ.w z u - Φ.w z' u') = (2 * (M : Int)) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  have R := hB.R2s l (by omega) h1 l' (by omega) h1'
  rw [hz, hu, hz', hu'] at R
  apply R
  · unfold Near
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl <;> omega
  · unfold colS
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)

/-- (B1): b(n−1−l) = [n−2−b(l)], by (R1). -/
theorem symmetry {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2) :
    band M Φ (4 * M - 1 - l) = (2 * (4 * M) - 2 - band M Φ l) % (4 * M) := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u8', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (l := 4 * M - 1 - l) (by omega) h3 hB (by omega) (by omega)
  have R := hB.R1 l (by omega) h1
  rw [hz, hu, hz', hu'] at R
  have cl : ((4 * M - 1 - l : Nat) : Int) = 4 * (M : Int) - 1 - l := by omega
  rw [cl, R.1, R.2] at s3'
  have d : (4 * (M : Int)) ∣ 3 * ((band M Φ (4 * M - 1 - l) : Int) + band M Φ l + 2) :=
    ⟨1 + Φ.t z u + T + T', by linarith⟩
  obtain ⟨c, hc⟩ := dvd_of_dvd_triple (by omega) d
  have hee := bounded hc (by omega) (a := 0) (b := 3) (by omega) (by omega)
  have r := rem_cases (n := 4 * M) (x := 2 * (4 * M) - 2 - band M Φ l) (by omega)
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> omega

end Injectivity

/-! ## Lemma A2: the four rows are sites A, B, C, D -/

section FourRows

variable (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ I)
include hM h3 hB

/-- A row with δ = −1 is a site A. -/
theorem row_A {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2)
    (hE : (band M Φ l + 4 * M - l) % (4 * M) = 4 * M - 1) :
    SiteA Φ (2 * l % M) (2 * l / M) := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) (by omega) hE
  have cv : ((4 * M - 1 : Nat) : Int) = 4 * (M : Int) - 1 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) + 2 * Φ.t z u + 4 * T - 12 * (K + 1) := ⟨_, rfl⟩
  have key : (z : Int) + Φ.w z u = (M : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  have par := parity u8 hj
  unfold SiteA
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · refine ⟨?_, by omega⟩
    have : u % 2 = 0 := by omega
    have := par.1 this
    omega
  · exfalso
    have : u % 2 = 1 := by omega
    have := par.2 this
    omega

/-- A row with δ = h is a site D. -/
theorem row_D {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2)
    (hE : (band M Φ l + 4 * M - l) % (4 * M) = 4 * M / 2) :
    SiteD M Φ (2 * l % M) (2 * l / M) := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) (by omega) hE
  have cv : ((4 * M / 2 : Nat) : Int) = 2 * (M : Int) := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) + 2 * Φ.t z u + 4 * T - 6 - 12 * K := ⟨_, rfl⟩
  have key : (z : Int) + Φ.w z u + 3 = (M : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := 0) (b := 2) (by omega) (by omega)
  have par := parity u8 hj
  unfold SiteD
  obtain rfl : e = 1 := by omega
  have : u % 2 = 1 := by omega
  have := par.2 this
  exact ⟨by omega, by omega⟩

/-- A row with σ = −1 is a site C. -/
theorem row_C {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2)
    (hE : (band M Φ l + l) % (4 * M) = 4 * M - 1) :
    SiteC M Φ (2 * l % M) (2 * l / M) := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val (by omega) hE
  have cv : ((4 * M - 1 : Nat) : Int) = 4 * (M : Int) - 1 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - Φ.t z u - 2 * T + 6 * (K + 1) := ⟨_, rfl⟩
  have key : 2 * (z : Int) - Φ.w z u = (2 * (M : Int)) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  unfold SiteC
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- A row with σ = h − 2 is a site B. -/
theorem row_B {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 4 * M - 2)
    (hE : (band M Φ l + l) % (4 * M) = 4 * M / 2 - 2) :
    SiteB M Φ (2 * l % M) (2 * l / M) := by
  obtain ⟨z, u, T, hz, hu, zM, u8, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) h3 hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val (by omega) hE
  have cv : ((4 * M / 2 - 2 : Nat) : Int) = 2 * (M : Int) - 2 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - Φ.t z u - 2 * T + 3 + 6 * K := ⟨_, rfl⟩
  have key : 2 * (z : Int) - Φ.w z u + 3 = (2 * (M : Int)) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := 0) (b := 2) (by omega) (by omega)
  unfold SiteB
  obtain rfl : e = 1 := by omega
  exact ⟨by omega, by omega⟩

end FourRows

/-- A high site is in the last quarter: 2l ≥ 3h. -/
theorem high_row {l : Nat} (h : High (2 * l / M)) : 3 * (4 * M / 2) ≤ 2 * l := by
  unfold High at h
  have hj : 2 * l = M * (2 * l / M) + 2 * l % M := (Nat.div_add_mod _ _).symm
  have := Nat.mul_le_mul_left M h
  omega

/-- A low site is in the first quarter: 2l + 2 ≤ h. -/
theorem low_row {l : Nat} (hM : 2 ≤ M) (h : Low M (2 * l % M) (2 * l / M)) :
    2 * l + 2 ≤ 4 * M / 2 := by
  unfold Low at h
  have hj : 2 * l = M * (2 * l / M) + 2 * l % M := (Nat.div_add_mod _ _).symm
  have hz : 2 * l % M < M := Nat.mod_lt _ (by omega)
  rcases h with h | ⟨h, h'⟩
  · rw [h] at hj; omega
  · rw [h] at hj; omega

/-! ## Conclusion -/

/-- The band of a good pattern is a band. -/
theorem band_of_good (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ I) :
    Band (4 * M) (band M Φ) where
  even := by omega
  n_min := by omega
  values := fun l _ _ => (band_spec (by omega) h3 l).1
  B1 := fun l h1 h2 => symmetry hM h3 hB h1 h2
  B2_b := fun l h1 h2 l' h1' h2' hE => inj_b hM h3 hB h1 h2 h1' h2' hE
  B2_delta := fun l h1 h2 l' h1' h2' hE => inj_delta hM h3 hB h1 h2 h1' h2' hE
  B2_sigma := fun l h1 h2 l' h1' h2' hE => inj_sigma hM h3 hB h1 h2 h1' h2' hE

/-- A good pattern of type I gives a band of type I. -/
theorem typeI_of_good (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ true) :
    TypeI (4 * M) (band M Φ) where
  not_A := fun l h1 h2 hE => by
    have := (hB.sA l (by omega) h1 (row_A hM h3 hB h1 h2 hE)).1
    cases this
  not_B := fun l h1 h2 hE => by
    have := (hB.sB l (by omega) h1 (row_B hM h3 hB h1 h2 hE)).1
    cases this
  C_high := fun l h1 h2 hE =>
    high_row (hB.sC l (by omega) h1 (row_C hM h3 hB h1 h2 hE)).2
  D_low := fun l h1 h2 hE =>
    low_row (by omega) (hB.sD l (by omega) h1 (row_D hM h3 hB h1 h2 hE)).2

/-- A good pattern of type II gives a band of type II. -/
theorem typeII_of_good (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ false) :
    TypeII (4 * M) (band M Φ) where
  not_C := fun l h1 h2 hE => by
    have := (hB.sC l (by omega) h1 (row_C hM h3 hB h1 h2 hE)).1
    cases this
  not_D := fun l h1 h2 hE => by
    have := (hB.sD l (by omega) h1 (row_D hM h3 hB h1 h2 hE)).1
    cases this
  A_high := fun l h1 h2 hE =>
    high_row (hB.sA l (by omega) h1 (row_A hM h3 hB h1 h2 hE)).2
  B_low := fun l h1 h2 hE =>
    low_row (by omega) (hB.sB l (by omega) h1 (row_B hM h3 hB h1 h2 hE)).2

/-- **Lemma A2, useful direction.** The band of a good pattern is suitable. -/
theorem suitable_of_good (hM : 13 ≤ M) (h3 : M % 3 ≠ 0) (hB : Good M Φ I) :
    Suitable (4 * M) (band M Φ) := by
  apply lemma_S (band_of_good hM h3 hB)
  cases I
  · exact Or.inr (typeII_of_good hM h3 hB)
  · exact Or.inl (typeI_of_good hM h3 hB)

end Queens.EvenOrders.A
