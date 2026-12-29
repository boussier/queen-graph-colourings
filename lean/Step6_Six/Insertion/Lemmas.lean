/-
# Step 6, insertion theorem — Lemmas 1 to 3: reading the map off the pattern

For the map of a pattern, each condition of Proposition D is read
off the pattern, and conversely:

- two rows have the same value of a, of δ or of σ if and only if their
  sites are in conflict (Lemmas 1 and 2 of the article);
- (S1) is equivalent to a symmetry of the pattern;
- a row takes a special value e·t + f if and only if its site
  has a precise form, near the seam (Lemma 3).

Unlike steps 4 and 5, both directions are proved: the insertion
theorem uses them to pass from the small order to the large one.

Nothing here needs to be reviewed.
-/
import Step3_Even.Proof
import Step5_Bands.Tools
import Step6_Six.Insertion.Pattern

namespace Queens.Six.Ins

open Queens.EvenOrders (delta_int sigma_int delta_val sigma_val rem_cases)

variable {t : Nat} {Φ : Pattern}

/-! ## Tools -/

/-- Two natural numbers that differ by a multiple of n have the same remainder. -/
theorem mod_eq_of_int {n x y : Nat} (K : Int) (h : (x : Int) - y = n * K) : x % n = y % n := by
  show Nat.ModEq n x y
  exact Nat.modEq_iff_dvd.mpr ⟨-K, by linarith⟩

/-- A multiple of 18, multiplied by t. -/
theorem div18 {x : Int} (h : x % 18 = 0) (t : Int) : ∃ m : Int, t * x = t * (18 * m) := by
  have e : x = 18 * (x / 18) := by omega
  exact ⟨x / 18, by rw [← e]⟩

/-- A multiple of 6, multiplied by t. -/
theorem div6 {x : Int} (h : x % 6 = 0) (t : Int) : ∃ m : Int, t * x = t * (6 * m) := by
  have e : x = 6 * (x / 6) := by omega
  exact ⟨x / 6, by rw [← e]⟩

/-- The map of the pattern lies between 0 and n−1, and a(l) ≡ −2l + c + t·J. -/
theorem app_spec (ht : 0 < t) (l : Nat) :
    app t Φ l < 6 * t ∧
    ∃ U : Int, (app t Φ l : Int) = raw t Φ l + 6 * ((t : Int) * U) := by
  have hN : (0 : Int) < 6 * (t : Int) := by omega
  have h0 : 0 ≤ raw t Φ l % (6 * (t : Int)) := Int.emod_nonneg _ (by omega)
  have h1 : raw t Φ l % (6 * (t : Int)) < 6 * (t : Int) := Int.emod_lt_of_pos _ hN
  obtain ⟨q, hq⟩ : ∃ q : Int, raw t Φ l % (6 * (t : Int)) = raw t Φ l - 6 * ((t : Int) * q) :=
    ⟨raw t Φ l / (6 * (t : Int)), by rw [Int.emod_def]; ring⟩
  unfold app
  generalize raw t Φ l % (6 * (t : Int)) = X at *
  have e : ((X.toNat : Nat) : Int) = X := Int.toNat_of_nonneg h0
  exact ⟨by omega, -q, by rw [e]; linarith⟩

/-- Every cyclic row has a site, and there the map is read off the pattern. -/
theorem form (ht : 0 < t) (V : Values t Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 6 * t - 3) :
    ∃ z u : Nat, ∃ U : Int, 3 * l % t = z ∧ 3 * l / t = u ∧ z < t ∧ u < 18 ∧
      3 * l = t * u + z ∧ 3 * (l : Int) = (t : Int) * u + z ∧
      (-5 ≤ Φ.c z u ∧ Φ.c z u ≤ 1 ∧ Φ.c z u % 2 = 1) ∧ (0 ≤ Φ.J z u ∧ Φ.J z u ≤ 5) ∧
      app t Φ l < 6 * t ∧
      (app t Φ l : Int) = -2 * (l : Int) + Φ.c z u + (t : Int) * Φ.J z u + 6 * ((t : Int) * U) := by
  have hz : 3 * l % t < t := Nat.mod_lt _ ht
  have hu : 3 * l / t < 18 := Nat.div_lt_of_lt_mul (by omega)
  have hv := V l (by omega) h2
  obtain ⟨s1, U, s3⟩ := app_spec (Φ := Φ) ht l
  have hj : 3 * l = t * (3 * l / t) + 3 * l % t := (Nat.div_add_mod _ _).symm
  unfold raw at s3
  generalize 3 * l % t = z at *
  generalize 3 * l / t = u at *
  exact ⟨z, u, U, rfl, rfl, hz, hu, hj, by exact_mod_cast hj, hv.1, hv.2, s1, s3⟩

/-! ## Lemmas 1 and 2: the conflicts -/

section Conflicts

variable (ht : 19 ≤ t) (ht2 : t % 2 = 1) (V : Values t Φ) {l l' : Nat}
  (h2 : 2 ≤ l) (h3 : l ≤ 6 * t - 3) (h2' : 2 ≤ l') (h3' : l' ≤ 6 * t - 3)
include ht V h2 h3 h2' h3'

include ht2 in
/-- Two rows with the same value of a have their sites in conflict. -/
theorem conflict_a (hE : app t Φ l = app t Φ l') :
    colA t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  have hEZ : (app t Φ l : Int) = app t Φ l' := by exact_mod_cast hE
  obtain ⟨e, he⟩ : ∃ e : Int, e = 2 * ((u : Int) - u') - 3 * (Φ.J z u - Φ.J z' u')
      - 18 * (U - U') := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - Φ.c z' u') - 2 * ((z : Int) - z') = (t : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -4) (b := 4) (by omega) (by omega)
  unfold colA
  rcases (by omega : e = 0 ∨ e = 2 ∨ e = -2 ∨ e = 1 ∨ e = -1 ∨ e = 3 ∨ e = -3) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
  all_goals exfalso; omega

/-- Converse: two rows whose sites are in conflict for a have the same
value of a. -/
theorem conflict_a_back
    (hC : colA t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t)) :
    app t Φ l = app t Φ l' := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colA at hC
  have fin : ∀ K : Int, (app t Φ l : Int) - app t Φ l' = (6 * (t : Int)) * K →
      app t Φ l = app t Φ l' := by
    intro K hK
    have h0 := small_multiple hK (by omega) (by omega)
    rw [h0] at hK
    omega
  rcases hC with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · obtain ⟨m, hm'⟩ := div18 c1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 c1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 c1 (t : Int)
    exact fin (U - U' - m) (by linarith)

/-- Two rows with the same value of δ have their sites in conflict. -/
theorem conflict_d
    (hE : (app t Φ l + 6 * t - l) % (6 * t) = (app t Φ l' + 6 * t - l') % (6 * t)) :
    colD t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  obtain ⟨K, hK⟩ := delta_int (by omega) (by omega) hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = ((u : Int) - u') - (Φ.J z u - Φ.J z' u')
      - 6 * (U - U' - K) := ⟨_, rfl⟩
  have key : (Φ.c z u - Φ.c z' u') - ((z : Int) - z') = (t : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  unfold colD
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Converse for δ. -/
theorem conflict_d_back
    (hC : colD t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t)) :
    (app t Φ l + 6 * t - l) % (6 * t) = (app t Φ l' + 6 * t - l') % (6 * t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colD at hC
  have c1 : ((app t Φ l + 6 * t - l : Nat) : Int) = app t Φ l + 6 * (t : Int) - l := by omega
  have c2 : ((app t Φ l' + 6 * t - l' : Nat) : Int) = app t Φ l' + 6 * (t : Int) - l' := by
    omega
  have fin : ∀ K : Int, (app t Φ l : Int) - l - (app t Φ l' - l') = (6 * (t : Int)) * K →
      (app t Φ l + 6 * t - l) % (6 * t) = (app t Φ l' + 6 * t - l') % (6 * t) := by
    intro K hK
    apply mod_eq_of_int K
    rw [c1, c2]; push_cast; linarith
  rcases hC with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := div6 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div6 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div6 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)

/-- Two rows with the same value of σ have their sites in conflict. -/
theorem conflict_s
    (hE : (app t Φ l + l) % (6 * t) = (app t Φ l' + l') % (6 * t)) :
    colS t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  obtain ⟨K, hK⟩ := sigma_int hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = ((u : Int) - u') - 3 * (Φ.J z u - Φ.J z' u')
      - 18 * (U - U' - K) := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - Φ.c z' u') - ((z : Int) - z') = (t : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  unfold colS
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Converse for σ. -/
theorem conflict_s_back
    (hC : colS t Φ (3 * l % t) (3 * l / t) (3 * l' % t) (3 * l' / t)) :
    (app t Φ l + l) % (6 * t) = (app t Φ l' + l') % (6 * t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colS at hC
  have fin : ∀ K : Int, (app t Φ l : Int) + l - (app t Φ l' + l') = (6 * (t : Int)) * K →
      (app t Φ l + l) % (6 * t) = (app t Φ l' + l') % (6 * t) := by
    intro K hK
    apply mod_eq_of_int K
    push_cast; linarith
  rcases hC with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - U' - m) (by linarith)

end Conflicts

/-! ## The symmetry (S1) -/

section Symmetry

variable (ht : 19 ≤ t) (V : Values t Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 6 * t - 3)
include ht V h2 h3

/-- If the pattern takes the value (−4 − c, −J) at the site of row n−1−l, then
(S1) holds at l. -/
theorem sym_before
    (hR : Φ.c (3 * (6 * t - 1 - l) % t) (3 * (6 * t - 1 - l) / t)
        = -4 - Φ.c (3 * l % t) (3 * l / t) ∧
      (Φ.J (3 * l % t) (3 * l / t)
        + Φ.J (3 * (6 * t - 1 - l) % t) (3 * (6 * t - 1 - l) / t)) % 6 = 0) :
    app t Φ (6 * t - 1 - l) = (2 * (6 * t) - 2 - app t Φ l) % (6 * t) := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (l := 6 * t - 1 - l) (by omega) V (by omega) (by omega)
  rw [hz, hu, hz', hu'] at hR
  have cl : ((6 * t - 1 - l : Nat) : Int) = 6 * (t : Int) - 1 - l := by omega
  rw [cl] at s3'
  obtain ⟨m, hm'⟩ := div6 hR.2 (t : Int)
  obtain ⟨c, hcd⟩ : ∃ c : Int, c = -2 + m + U + U' := ⟨_, rfl⟩
  have hc2 : (app t Φ (6 * t - 1 - l) : Int) + app t Φ l + 2 = (6 * (t : Int)) * c := by
    rw [hcd]; linarith [hR.1]
  have hee := bounded hc2 (by omega) (a := 0) (b := 3) (by omega) (by omega)
  have r := rem_cases (n := 6 * t) (x := 2 * (6 * t) - 2 - app t Φ l) (by omega)
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> omega

/-- Converse: if a(n−1−l) + a(l) = n − 2, the pattern takes the value
(−4 − c, −J) at the site of row n−1−l. -/
theorem sym_back (hs : app t Φ (6 * t - 1 - l) + app t Φ l = 6 * t - 2) :
    Φ.c (3 * (6 * t - 1 - l) % t) (3 * (6 * t - 1 - l) / t)
        = -4 - Φ.c (3 * l % t) (3 * l / t) ∧
      (Φ.J (3 * l % t) (3 * l / t)
        + Φ.J (3 * (6 * t - 1 - l) % t) (3 * (6 * t - 1 - l) / t)) % 6 = 0 := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u18', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (l := 6 * t - 1 - l) (by omega) V (by omega) (by omega)
  rw [hz, hu, hz', hu']
  have cl : ((6 * t - 1 - l : Nat) : Int) = 6 * (t : Int) - 1 - l := by omega
  rw [cl] at s3'
  have hsZ : (app t Φ (6 * t - 1 - l) : Int) + app t Φ l = 6 * (t : Int) - 2 := by omega
  obtain ⟨g, hg⟩ : ∃ g : Int, g = 18 - (Φ.J z u + Φ.J z' u') - 6 * (U + U') := ⟨_, rfl⟩
  have key : Φ.c z u + Φ.c z' u' + 4 = (t : Int) * g := by rw [hg]; linarith
  have h0 := small_multiple key (by omega) (by omega)
  rw [h0] at key
  exact ⟨by omega, by omega⟩

end Symmetry

/-! ## Lemma 3: the special values -/

section Special

variable (ht : 19 ≤ t) (V : Values t Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 6 * t - 3)
include ht V h2 h3

/-- A row where a = e·t − 1 has a site of the form `specA`. -/
theorem spec_a (ht2 : t % 2 = 1) {e : Int} {v : Nat} (hv : (v : Int) = e * t - 1)
    (hE : app t Φ l = v) : specA t Φ (3 * l % t) (3 * l / t) e := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  have hEZ : (app t Φ l : Int) = v := by exact_mod_cast hE
  obtain ⟨g, hg⟩ : ∃ g : Int, g = 2 * (u : Int) - 3 * (Φ.J z u - e) - 18 * U := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u + 1) - 2 * (z : Int) = (t : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -3) (b := 1) (by omega) (by omega)
  unfold specA
  rcases (by omega : g = 0 ∨ g = -2 ∨ g = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exfalso; omega

/-- Converse. -/
theorem spec_a_back {e : Int} {v : Nat} (hvn : v < 6 * t) (hv : (v : Int) = e * t - 1)
    (hS : specA t Φ (3 * l % t) (3 * l / t) e) : app t Φ l = v := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specA at hS
  have fin : ∀ K : Int, (app t Φ l : Int) - v = (6 * (t : Int)) * K → app t Φ l = v := by
    intro K hK
    have h0 := small_multiple hK (by omega) (by omega)
    rw [h0] at hK
    omega
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - m) (by linarith)

/-- A row where δ = e·t + f has a site of the form `specD`. -/
theorem spec_d {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v : Nat} (hvn : v < 6 * t)
    (hv : (v : Int) = e * t + f) (hE : (app t Φ l + 6 * t - l) % (6 * t) = v) :
    specD t Φ (3 * l % t) (3 * l / t) e f := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) hvn hE
  push_cast at hK
  obtain ⟨g, hg⟩ : ∃ g : Int, g = (u : Int) - (Φ.J z u - e) - 6 * (U - K) := ⟨_, rfl⟩
  have key : (Φ.c z u - f) - (z : Int) = (t : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 1) (by omega) (by omega)
  unfold specD
  rcases (by omega : g = 0 ∨ g = -1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Converse. -/
theorem spec_d_back {e f : Int} {v : Nat} (hvn : v < 6 * t) (hv : (v : Int) = e * t + f)
    (hS : specD t Φ (3 * l % t) (3 * l / t) e f) :
    (app t Φ l + 6 * t - l) % (6 * t) = v := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specD at hS
  have c1 : ((app t Φ l + 6 * t - l : Nat) : Int) = app t Φ l + 6 * (t : Int) - l := by omega
  have fin : ∀ K : Int, (app t Φ l : Int) - l - v = (6 * (t : Int)) * K →
      (app t Φ l + 6 * t - l) % (6 * t) = v := by
    intro K hK
    apply mod_of_int hvn (K + 1)
    rw [c1]; push_cast; linarith
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := div6 k1 (t : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div6 k1 (t : Int)
    exact fin (U - m) (by linarith)

/-- A row where σ = e·t + f has a site of the form `specS`. -/
theorem spec_s {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v : Nat} (hvn : v < 6 * t)
    (hv : (v : Int) = e * t + f) (hE : (app t Φ l + l) % (6 * t) = v) :
    specS t Φ (3 * l % t) (3 * l / t) e f := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val hvn hE
  push_cast at hK
  obtain ⟨g, hg⟩ : ∃ g : Int, g = (u : Int) - 3 * (Φ.J z u - e) - 18 * (U - K) := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - f) - (z : Int) = (t : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 1) (by omega) (by omega)
  unfold specS
  rcases (by omega : g = 0 ∨ g = -1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Converse. -/
theorem spec_s_back {e f : Int} {v : Nat} (hvn : v < 6 * t) (hv : (v : Int) = e * t + f)
    (hS : specS t Φ (3 * l % t) (3 * l / t) e f) : (app t Φ l + l) % (6 * t) = v := by
  obtain ⟨z, u, U, hz, hu, zt, u18, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specS at hS
  have fin : ∀ K : Int, (app t Φ l : Int) + l - v = (6 * (t : Int)) * K →
      (app t Φ l + l) % (6 * t) = v := by
    intro K hK
    apply mod_of_int hvn K
    push_cast; linarith
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := div18 k1 (t : Int)
    exact fin (U - m) (by linarith)

end Special

end Queens.Six.Ins
