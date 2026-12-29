/-
# Step 5, part B — Lemmas B1 and B2: a good pattern gives a suitable band

Useful direction of Lemma B2 of the article (Section 7): if the pattern Φ
satisfies (R1) to (R4), then its band is a band of type I or II, hence
suitable (Lemma S).

Lemma B1 (“collisions are local”) is proved in the direction that is
needed: two rows in collision have their sites in collision.
-/
import Step5_Bands.Tools
import Step5_Bands.PartB.Pattern

namespace Queens.EvenOrders.B

variable {m : Nat} {Φ : Pattern} {I : Bool}

/-! ## The band of the pattern -/

/-- The band of the pattern is between 0 and n−1, and b(l) ≡ 2(l − ω) − 1 + mθ. -/
theorem band_spec (hm : 0 < m) (l : Nat) :
    band m Φ l < 2 * m ∧
    ∃ T : Int, (band m Φ l : Int) = raw m Φ l + 2 * ((m : Int) * T) := by
  have hN : (0 : Int) < 2 * (m : Int) := by omega
  have h0 : 0 ≤ raw m Φ l % (2 * (m : Int)) := Int.emod_nonneg _ (by omega)
  have h1 : raw m Φ l % (2 * (m : Int)) < 2 * (m : Int) := Int.emod_lt_of_pos _ hN
  obtain ⟨q, hq⟩ : ∃ q : Int, raw m Φ l % (2 * (m : Int)) = raw m Φ l - 2 * ((m : Int) * q) :=
    ⟨raw m Φ l / (2 * (m : Int)), by rw [Int.emod_def]; ring⟩
  unfold band
  generalize raw m Φ l % (2 * (m : Int)) = X at *
  have e : ((X.toNat : Nat) : Int) = X := Int.toNat_of_nonneg h0
  exact ⟨by omega, -q, by rw [e]; linarith⟩

/-- Every row of the band has a site, and the band is read there from the pattern. -/
theorem form (hm : 0 < m) (hB : Good m Φ I) {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2) :
    ∃ z u : Nat, ∃ T : Int, 3 * l % m = z ∧ 3 * l / m = u ∧ z < m ∧ u < 6 ∧
      3 * l = m * u + z ∧ 3 * (l : Int) = (m : Int) * u + z ∧
      (-3 ≤ Φ.w z u ∧ Φ.w z u ≤ 2) ∧ (0 ≤ Φ.t z u ∧ Φ.t z u ≤ 1) ∧ band m Φ l < 2 * m ∧
      (band m Φ l : Int)
        = 2 * ((l : Int) - Φ.w z u) - 1 + (m : Int) * Φ.t z u + 2 * ((m : Int) * T) := by
  have hz : 3 * l % m < m := Nat.mod_lt _ hm
  have hu : 3 * l / m < 6 := Nat.div_lt_of_lt_mul (by omega)
  have hv := hB.values l (by omega) h1
  obtain ⟨s1, T, s3⟩ := band_spec (Φ := Φ) hm l
  have hj : 3 * l = m * (3 * l / m) + 3 * l % m := (Nat.div_add_mod _ _).symm
  unfold raw at s3
  generalize 3 * l % m = z at *
  generalize 3 * l / m = u at *
  exact ⟨z, u, T, rfl, rfl, hz, hu, hj, by exact_mod_cast hj, hv.1, by omega, s1, s3⟩

/-! ## Lemma B1: two rows in collision have their sites in collision -/

section Injectivity

variable (hm : 37 ≤ m) (h2m : m % 2 = 1) (hB : Good m Φ I)
include hm h2m hB

/-- (B2): b is injective. -/
theorem inj_b {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 2 * m - 2) (hE : band m Φ l = band m Φ l') : l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u6', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) hB h1' h2'
  have hEZ : (band m Φ l : Int) = band m Φ l' := by exact_mod_cast hE
  -- m is odd: the two bits are equal
  have hΘ : Φ.t z u = Φ.t z' u' := by
    rcases (by omega : Φ.t z u = 0 ∨ Φ.t z u = 1) with a | a <;>
      rcases (by omega : Φ.t z' u' = 0 ∨ Φ.t z' u' = 1) with a' | a' <;>
      rw [a] at s3 ⊢ <;> rw [a'] at s3' ⊢ <;> omega
  have s3'' := s3'
  rw [← hΘ] at s3''
  obtain ⟨e, he⟩ : ∃ e : Int, e = -((u : Int) - u') - 3 * (T - T') := ⟨_, rfl⟩
  have key : (z : Int) - z' - 3 * (Φ.w z u - Φ.w z' u') = (m : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  have R := hB.R2b l (by omega) h1 l' (by omega) h1'
  rw [hz, hu, hz', hu'] at R
  apply R
  · unfold Near
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl <;> omega
  · unfold colB
    rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
    · exact Or.inl ⟨by omega, hΘ, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, hΘ, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, hΘ, by omega⟩)

/-- (B2): δ is injective. -/
theorem inj_delta {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 2 * m - 2)
    (hE : (band m Φ l + 2 * m - l) % (2 * m) = (band m Φ l' + 2 * m - l') % (2 * m)) :
    l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u6', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) hB h1' h2'
  obtain ⟨K, hK⟩ := delta_int (by omega) (by omega) hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -((u : Int) - u') - 3 * (Φ.t z u - Φ.t z' u')
      - 6 * (T - T' - K) := ⟨_, rfl⟩
  have key : (z : Int) - z' - 6 * (Φ.w z u - Φ.w z' u') = (m : Int) * e := by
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
theorem inj_sigma {l l' : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2) (h1' : 1 ≤ l')
    (h2' : l' ≤ 2 * m - 2)
    (hE : (band m Φ l + l) % (2 * m) = (band m Φ l' + l') % (2 * m)) : l = l' := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u6', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (by omega) hB h1' h2'
  obtain ⟨K, hK⟩ := sigma_int hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -((u : Int) - u') - (Φ.t z u - Φ.t z' u')
      - 2 * (T - T' - K) := ⟨_, rfl⟩
  have key : (z : Int) - z' - 2 * (Φ.w z u - Φ.w z' u') = (m : Int) * e := by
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
theorem symmetry {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2) :
    band m Φ (2 * m - 1 - l) = (2 * (2 * m) - 2 - band m Φ l) % (2 * m) := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  obtain ⟨z', u', T', hz', hu', zM', u6', hj', hjZ', hw', ht', s1', s3'⟩ :=
    form (l := 2 * m - 1 - l) (by omega) hB (by omega) (by omega)
  have R := hB.R1 l (by omega) h1
  rw [hz, hu, hz', hu'] at R
  have cl : ((2 * m - 1 - l : Nat) : Int) = 2 * (m : Int) - 1 - l := by omega
  rw [cl, R.1, R.2] at s3'
  obtain ⟨c, hcd⟩ : ∃ c : Int, c = 2 + Φ.t z u + T + T' := ⟨_, rfl⟩
  have hc : (band m Φ (2 * m - 1 - l) : Int) + band m Φ l + 2 = (2 * (m : Int)) * c := by
    rw [hcd]; linarith
  have hee := bounded hc (by omega) (a := 0) (b := 3) (by omega) (by omega)
  have r := rem_cases (n := 2 * m) (x := 2 * (2 * m) - 2 - band m Φ l) (by omega)
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> omega

end Injectivity

/-! ## Lemma B2: the four rows are sites A, B, C, D -/

section FourRows

variable (hm : 37 ≤ m) (hB : Good m Φ I)
include hm hB

/-- A row with δ = −1 is a site A. -/
theorem row_A {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2)
    (hE : (band m Φ l + 2 * m - l) % (2 * m) = 2 * m - 1) :
    SiteA m Φ (3 * l % m) (3 * l / m) := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) (by omega) hE
  have cv : ((2 * m - 1 : Nat) : Int) = 2 * (m : Int) - 1 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - 3 * Φ.t z u - 6 * T + 6 * (K + 1) := ⟨_, rfl⟩
  have key : (z : Int) - 6 * Φ.w z u = (m : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  unfold SiteA
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- A row with δ = h is a site D. -/
theorem row_D {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2)
    (hE : (band m Φ l + 2 * m - l) % (2 * m) = 2 * m / 2) :
    SiteD m Φ (3 * l % m) (3 * l / m) := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) (by omega) hE
  have cv : ((2 * m / 2 : Nat) : Int) = (m : Int) := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - 3 * Φ.t z u - 6 * T + 3 + 6 * K := ⟨_, rfl⟩
  have key : (z : Int) - 6 * Φ.w z u - 3 = (m : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  unfold SiteD
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- A row with σ = −1 is a site C. -/
theorem row_C {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2)
    (hE : (band m Φ l + l) % (2 * m) = 2 * m - 1) :
    SiteC m Φ (3 * l % m) (3 * l / m) := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val (by omega) hE
  have cv : ((2 * m - 1 : Nat) : Int) = 2 * (m : Int) - 1 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - Φ.t z u - 2 * T + 2 * (K + 1) := ⟨_, rfl⟩
  have key : (z : Int) - 2 * Φ.w z u = (m : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  unfold SiteC
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- A row with σ = h − 2 is a site B. -/
theorem row_B {l : Nat} (h1 : 1 ≤ l) (h2 : l ≤ 2 * m - 2)
    (hE : (band m Φ l + l) % (2 * m) = 2 * m / 2 - 2) :
    SiteB m Φ (3 * l % m) (3 * l / m) := by
  obtain ⟨z, u, T, hz, hu, zM, u6, hj, hjZ, hw, ht, s1, s3⟩ := form (by omega) hB h1 h2
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val (by omega) hE
  have cv : ((2 * m / 2 - 2 : Nat) : Int) = (m : Int) - 2 := by omega
  rw [cv] at hK
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = -(u : Int) - Φ.t z u - 2 * T + 1 + 2 * K := ⟨_, rfl⟩
  have key : (z : Int) - 2 * Φ.w z u + 1 = (m : Int) * e := by rw [he]; linarith
  have hee := bounded key (by omega) (a := -1) (b := 2) (by omega) (by omega)
  unfold SiteB
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end FourRows

/-- A high site is in the last quarter: 2l ≥ 3h. -/
theorem high_row {l : Nat} (hm : 37 ≤ m) (h : High m (3 * l % m) (3 * l / m)) :
    3 * (2 * m / 2) ≤ 2 * l := by
  unfold High at h
  have hj : 3 * l = m * (3 * l / m) + 3 * l % m := (Nat.div_add_mod _ _).symm
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h'] at hj; omega
  · have := Nat.mul_le_mul_left m h'
    omega

/-- A low site is in the first quarter: 2l + 2 ≤ h. -/
theorem low_row {l : Nat} (hm : 37 ≤ m) (h : Low m (3 * l % m) (3 * l / m)) :
    2 * l + 2 ≤ 2 * m / 2 := by
  unfold Low at h
  have hj : 3 * l = m * (3 * l / m) + 3 * l % m := (Nat.div_add_mod _ _).symm
  have hz : 3 * l % m < m := Nat.mod_lt _ (by omega)
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · have := Nat.mul_le_mul_left m h'
    omega
  · rw [h'] at hj; omega

/-! ## Conclusion -/

/-- The band of a good pattern is a band. -/
theorem band_of_good (hm : 37 ≤ m) (h2m : m % 2 = 1) (hB : Good m Φ I) :
    Band (2 * m) (band m Φ) where
  even := by omega
  n_min := by omega
  values := fun l _ _ => (band_spec (by omega) l).1
  B1 := fun l h1 h2 => symmetry hm h2m hB h1 h2
  B2_b := fun l h1 h2 l' h1' h2' hE => inj_b hm h2m hB h1 h2 h1' h2' hE
  B2_delta := fun l h1 h2 l' h1' h2' hE => inj_delta hm h2m hB h1 h2 h1' h2' hE
  B2_sigma := fun l h1 h2 l' h1' h2' hE => inj_sigma hm h2m hB h1 h2 h1' h2' hE

/-- A good pattern of type I gives a band of type I. -/
theorem typeI_of_good (hm : 37 ≤ m) (hB : Good m Φ true) : TypeI (2 * m) (band m Φ) where
  not_A := fun l h1 h2 hE => by
    have := (hB.sA l (by omega) h1 (row_A hm hB h1 h2 hE)).1
    cases this
  not_B := fun l h1 h2 hE => by
    have := (hB.sB l (by omega) h1 (row_B hm hB h1 h2 hE)).1
    cases this
  C_high := fun l h1 h2 hE =>
    high_row hm (hB.sC l (by omega) h1 (row_C hm hB h1 h2 hE)).2
  D_low := fun l h1 h2 hE =>
    low_row hm (hB.sD l (by omega) h1 (row_D hm hB h1 h2 hE)).2

/-- A good pattern of type II gives a band of type II. -/
theorem typeII_of_good (hm : 37 ≤ m) (hB : Good m Φ false) : TypeII (2 * m) (band m Φ) where
  not_C := fun l h1 h2 hE => by
    have := (hB.sC l (by omega) h1 (row_C hm hB h1 h2 hE)).1
    cases this
  not_D := fun l h1 h2 hE => by
    have := (hB.sD l (by omega) h1 (row_D hm hB h1 h2 hE)).1
    cases this
  A_high := fun l h1 h2 hE =>
    high_row hm (hB.sA l (by omega) h1 (row_A hm hB h1 h2 hE)).2
  B_low := fun l h1 h2 hE =>
    low_row hm (hB.sB l (by omega) h1 (row_B hm hB h1 h2 hE)).2

/-- **Lemma B2, useful direction.** The band of a good pattern is suitable. -/
theorem suitable_of_good (hm : 37 ≤ m) (h2m : m % 2 = 1) (hB : Good m Φ I) :
    Suitable (2 * m) (band m Φ) := by
  apply lemma_S (band_of_good hm h2m hB)
  cases I
  · exact Or.inr (typeII_of_good hm hB)
  · exact Or.inl (typeI_of_good hm hB)

end Queens.EvenOrders.B
