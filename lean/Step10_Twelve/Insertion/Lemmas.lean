/-
# Step 10, insertion theorem for t even — Lemmas 1 to 3

For the map of a pattern, each condition of Proposition D is read
on the pattern, and conversely:

- two rows have the same value of a, of δ or of σ if and only if their
  sites are in conflict (Lemmas 1 and 2 of the article);
- (S1) is equivalent to a symmetry of the pattern;
- a row takes a special value e·t + f if and only if its site
  has a precise form, near the seam (Lemma 3).

Here t = 2τ and n = 12τ. The proofs follow those of step 6
(`Step6_Six/Insertion/Lemmas.lean`), with the congruences of the even case.

There is nothing to review here.
-/
import Step3_Even.Proof
import Step5_Bands.Tools
import Step6_Six.Insertion.Lemmas
import Step10_Twelve.Insertion.Pattern

namespace Queens.Six.EvenT

open Queens.EvenOrders (delta_int sigma_int delta_val sigma_val rem_cases)
open Queens.Six.Ins (Pattern insertPeriod mod_eq_of_int)

variable {τ : Nat} {Φ : Pattern}

/-! ## Tools -/

/-- A multiple of k, multiplied by τ. -/
theorem divk (k : Int) {x : Int} (h : x % k = 0) (τ : Int) :
    ∃ m : Int, τ * x = τ * (k * m) := by
  have e : x = k * (x / k) := by
    have := Int.emod_add_mul_ediv x k
    rw [h] at this
    linarith
  exact ⟨x / k, by rw [← e]⟩

/-- The map of the pattern lies between 0 and n−1, and a(l) ≡ −2l + c + 2τ·J. -/
theorem app_spec (ht : 0 < τ) (l : Nat) :
    app τ Φ l < 12 * τ ∧
    ∃ U : Int, (app τ Φ l : Int) = raw τ Φ l + 12 * ((τ : Int) * U) := by
  have hN : (0 : Int) < 12 * (τ : Int) := by omega
  have h0 : 0 ≤ raw τ Φ l % (12 * (τ : Int)) := Int.emod_nonneg _ (by omega)
  have h1 : raw τ Φ l % (12 * (τ : Int)) < 12 * (τ : Int) := Int.emod_lt_of_pos _ hN
  obtain ⟨q, hq⟩ : ∃ q : Int,
      raw τ Φ l % (12 * (τ : Int)) = raw τ Φ l - 12 * ((τ : Int) * q) :=
    ⟨raw τ Φ l / (12 * (τ : Int)), by rw [Int.emod_def]; ring⟩
  unfold app
  generalize raw τ Φ l % (12 * (τ : Int)) = X at *
  have e : ((X.toNat : Nat) : Int) = X := Int.toNat_of_nonneg h0
  exact ⟨by omega, -q, by rw [e]; linarith⟩

/-- Every cyclic row has a site, and there the map is read on the pattern. -/
theorem form (ht : 0 < τ) (V : Values τ Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 12 * τ - 3) :
    ∃ z u : Nat, ∃ U : Int, 3 * l % τ = z ∧ 3 * l / τ = u ∧ z < τ ∧ u < 36 ∧
      3 * l = τ * u + z ∧ 3 * (l : Int) = (τ : Int) * u + z ∧
      (-5 ≤ Φ.c z u ∧ Φ.c z u ≤ 1) ∧ (0 ≤ Φ.J z u ∧ Φ.J z u ≤ 5) ∧
      app τ Φ l < 12 * τ ∧
      (app τ Φ l : Int) = -2 * (l : Int) + Φ.c z u + 2 * ((τ : Int) * Φ.J z u)
        + 12 * ((τ : Int) * U) := by
  have hz : 3 * l % τ < τ := Nat.mod_lt _ ht
  have hu : 3 * l / τ < 36 := Nat.div_lt_of_lt_mul (by omega)
  have hv := V l (by omega) h2
  obtain ⟨s1, U, s3⟩ := app_spec (Φ := Φ) ht l
  have hj : 3 * l = τ * (3 * l / τ) + 3 * l % τ := (Nat.div_add_mod _ _).symm
  unfold raw at s3
  generalize 3 * l % τ = z at *
  generalize 3 * l / τ = u at *
  exact ⟨z, u, U, rfl, rfl, hz, hu, hj, by exact_mod_cast hj, hv.1, hv.2, s1, s3⟩

/-! ## Lemmas 1 and 2: the conflicts -/

section Conflicts

variable (ht : 19 ≤ τ) (V : Values τ Φ) {l l' : Nat}
  (h2 : 2 ≤ l) (h3 : l ≤ 12 * τ - 3) (h2' : 2 ≤ l') (h3' : l' ≤ 12 * τ - 3)
include ht V h2 h3 h2' h3'

/-- Two rows with the same value of a have their sites in conflict. -/
theorem conflict_a (hE : app τ Φ l = app τ Φ l') :
    colA τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  have hEZ : (app τ Φ l : Int) = app τ Φ l' := by exact_mod_cast hE
  obtain ⟨e, he⟩ : ∃ e : Int, e = 2 * ((u : Int) - u') - 6 * (Φ.J z u - Φ.J z' u')
      - 36 * (U - U') := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - Φ.c z' u') - 2 * ((z : Int) - z') = (τ : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -3) (b := 3) (by omega) (by omega)
  unfold colA
  rcases (by omega : e = 0 ∨ e = 2 ∨ e = -2) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Converse: two rows whose sites are in conflict for a have the same
value of a. -/
theorem conflict_a_back
    (hC : colA τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ)) :
    app τ Φ l = app τ Φ l' := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colA at hC
  have fin : ∀ K : Int, (app τ Φ l : Int) - app τ Φ l' = (12 * (τ : Int)) * K →
      app τ Φ l = app τ Φ l' := by
    intro K hK
    have h0 := small_multiple hK (by omega) (by omega)
    rw [h0] at hK
    omega
  rcases hC with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · obtain ⟨m, hm'⟩ := divk 18 c1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 18 c1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 18 c1 (τ : Int)
    exact fin (U - U' - m) (by linarith)

/-- Two rows with the same value of δ have their sites in conflict. -/
theorem conflict_d
    (hE : (app τ Φ l + 12 * τ - l) % (12 * τ) = (app τ Φ l' + 12 * τ - l') % (12 * τ)) :
    colD τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  obtain ⟨K, hK⟩ := delta_int (by omega) (by omega) hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = ((u : Int) - u') - 2 * (Φ.J z u - Φ.J z' u')
      - 12 * (U - U' - K) := ⟨_, rfl⟩
  have key : (Φ.c z u - Φ.c z' u') - ((z : Int) - z') = (τ : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  unfold colD
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Converse for δ. -/
theorem conflict_d_back
    (hC : colD τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ)) :
    (app τ Φ l + 12 * τ - l) % (12 * τ) = (app τ Φ l' + 12 * τ - l') % (12 * τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colD at hC
  have c1 : ((app τ Φ l + 12 * τ - l : Nat) : Int) = app τ Φ l + 12 * (τ : Int) - l := by omega
  have c2 : ((app τ Φ l' + 12 * τ - l' : Nat) : Int) = app τ Φ l' + 12 * (τ : Int) - l' := by
    omega
  have fin : ∀ K : Int, (app τ Φ l : Int) - l - (app τ Φ l' - l') = (12 * (τ : Int)) * K →
      (app τ Φ l + 12 * τ - l) % (12 * τ) = (app τ Φ l' + 12 * τ - l') % (12 * τ) := by
    intro K hK
    apply mod_eq_of_int K
    rw [c1, c2]; push_cast; linarith
  rcases hC with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := divk 12 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 12 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 12 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)

/-- Two rows with the same value of σ have their sites in conflict. -/
theorem conflict_s
    (hE : (app τ Φ l + l) % (12 * τ) = (app τ Φ l' + l') % (12 * τ)) :
    colS τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu']
  obtain ⟨K, hK⟩ := sigma_int hE
  push_cast at hK
  obtain ⟨e, he⟩ : ∃ e : Int, e = ((u : Int) - u') - 6 * (Φ.J z u - Φ.J z' u')
      - 36 * (U - U' - K) := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - Φ.c z' u') - ((z : Int) - z') = (τ : Int) * e := by
    rw [he]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 2) (by omega) (by omega)
  unfold colS
  rcases (by omega : e = 0 ∨ e = 1 ∨ e = -1) with rfl | rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- Converse for σ. -/
theorem conflict_s_back
    (hC : colS τ Φ (3 * l % τ) (3 * l / τ) (3 * l' % τ) (3 * l' / τ)) :
    (app τ Φ l + l) % (12 * τ) = (app τ Φ l' + l') % (12 * τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (by omega) V h2' h3'
  rw [hz, hu, hz', hu'] at hC
  unfold colS at hC
  have fin : ∀ K : Int, (app τ Φ l : Int) + l - (app τ Φ l' + l') = (12 * (τ : Int)) * K →
      (app τ Φ l + l) % (12 * τ) = (app τ Φ l' + l') % (12 * τ) := by
    intro K hK
    apply mod_eq_of_int K
    push_cast; linarith
  rcases hC with ⟨e1, k1⟩ | ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := divk 36 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 36 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 36 k1 (τ : Int)
    exact fin (U - U' - m) (by linarith)

end Conflicts

/-! ## The symmetry (S1) -/

section Symmetry

variable (ht : 19 ≤ τ) (V : Values τ Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 12 * τ - 3)
include ht V h2 h3

/-- If the pattern is (−4 − c, −J) at the site of row n−1−l, then (S1)
holds at l. -/
theorem sym_before
    (hR : Φ.c (3 * (12 * τ - 1 - l) % τ) (3 * (12 * τ - 1 - l) / τ)
        = -4 - Φ.c (3 * l % τ) (3 * l / τ) ∧
      (Φ.J (3 * l % τ) (3 * l / τ)
        + Φ.J (3 * (12 * τ - 1 - l) % τ) (3 * (12 * τ - 1 - l) / τ)) % 6 = 0) :
    app τ Φ (12 * τ - 1 - l) = (2 * (12 * τ) - 2 - app τ Φ l) % (12 * τ) := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (l := 12 * τ - 1 - l) (by omega) V (by omega) (by omega)
  rw [hz, hu, hz', hu'] at hR
  have cl : ((12 * τ - 1 - l : Nat) : Int) = 12 * (τ : Int) - 1 - l := by omega
  rw [cl] at s3'
  obtain ⟨m, hm'⟩ := divk 6 hR.2 (τ : Int)
  obtain ⟨c, hcd⟩ : ∃ c : Int, c = -2 + m + U + U' := ⟨_, rfl⟩
  have hc2 : (app τ Φ (12 * τ - 1 - l) : Int) + app τ Φ l + 2 = (12 * (τ : Int)) * c := by
    rw [hcd]; linarith [hR.1]
  have hee := bounded hc2 (by omega) (a := 0) (b := 3) (by omega) (by omega)
  have r := rem_cases (n := 12 * τ) (x := 2 * (12 * τ) - 2 - app τ Φ l) (by omega)
  rcases (by omega : c = 1 ∨ c = 2) with rfl | rfl <;> omega

/-- Converse: if a(n−1−l) + a(l) = n − 2, the pattern is (−4 − c, −J) at
the site of row n−1−l. -/
theorem sym_back (hs : app τ Φ (12 * τ - 1 - l) + app τ Φ l = 12 * τ - 2) :
    Φ.c (3 * (12 * τ - 1 - l) % τ) (3 * (12 * τ - 1 - l) / τ)
        = -4 - Φ.c (3 * l % τ) (3 * l / τ) ∧
      (Φ.J (3 * l % τ) (3 * l / τ)
        + Φ.J (3 * (12 * τ - 1 - l) % τ) (3 * (12 * τ - 1 - l) / τ)) % 6 = 0 := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  obtain ⟨z', u', U', hz', hu', zt', u36', hj', hjZ', hc', hJ', s1', s3'⟩ :=
    form (l := 12 * τ - 1 - l) (by omega) V (by omega) (by omega)
  rw [hz, hu, hz', hu']
  have cl : ((12 * τ - 1 - l : Nat) : Int) = 12 * (τ : Int) - 1 - l := by omega
  rw [cl] at s3'
  have hsZ : (app τ Φ (12 * τ - 1 - l) : Int) + app τ Φ l = 12 * (τ : Int) - 2 := by omega
  obtain ⟨g, hg⟩ : ∃ g : Int, g = 36 - 2 * (Φ.J z u + Φ.J z' u') - 12 * (U + U') := ⟨_, rfl⟩
  have key : Φ.c z u + Φ.c z' u' + 4 = (τ : Int) * g := by rw [hg]; linarith
  have h0 := small_multiple key (by omega) (by omega)
  rw [h0] at key
  exact ⟨by omega, by omega⟩

end Symmetry

/-! ## Lemma 3: the special values -/

section Special

variable (ht : 19 ≤ τ) (V : Values τ Φ) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 12 * τ - 3)
include ht V h2 h3

/-- A row where a = e·t − 1 has a site of the form `specA`. -/
theorem spec_a {e : Int} {v : Nat} (hv : (v : Int) = e * (2 * (τ : Int)) - 1)
    (hE : app τ Φ l = v) : specA τ Φ (3 * l % τ) (3 * l / τ) e := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  have hEZ : (app τ Φ l : Int) = v := by exact_mod_cast hE
  obtain ⟨g, hg⟩ : ∃ g : Int, g = 2 * (u : Int) - 6 * (Φ.J z u - e) - 36 * U := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u + 1) - 2 * (z : Int) = (τ : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -3) (b := 1) (by omega) (by omega)
  unfold specA
  rcases (by omega : g = 0 ∨ g = -2) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Converse. -/
theorem spec_a_back {e : Int} {v : Nat} (hvn : v < 12 * τ)
    (hv : (v : Int) = e * (2 * (τ : Int)) - 1)
    (hS : specA τ Φ (3 * l % τ) (3 * l / τ) e) : app τ Φ l = v := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specA at hS
  have fin : ∀ K : Int, (app τ Φ l : Int) - v = (12 * (τ : Int)) * K → app τ Φ l = v := by
    intro K hK
    have h0 := small_multiple hK (by omega) (by omega)
    rw [h0] at hK
    omega
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := divk 18 k1 (τ : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 18 k1 (τ : Int)
    exact fin (U - m) (by linarith)

/-- A row where δ = e·t + f has a site of the form `specD`. -/
theorem spec_d {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v : Nat} (hvn : v < 12 * τ)
    (hv : (v : Int) = e * (2 * (τ : Int)) + f)
    (hE : (app τ Φ l + 12 * τ - l) % (12 * τ) = v) :
    specD τ Φ (3 * l % τ) (3 * l / τ) e f := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  obtain ⟨K, hK⟩ := delta_val (by omega) hvn hE
  push_cast at hK
  obtain ⟨g, hg⟩ : ∃ g : Int, g = (u : Int) - 2 * (Φ.J z u - e) - 12 * (U - K) := ⟨_, rfl⟩
  have key : (Φ.c z u - f) - (z : Int) = (τ : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 1) (by omega) (by omega)
  unfold specD
  rcases (by omega : g = 0 ∨ g = -1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Converse. -/
theorem spec_d_back {e f : Int} {v : Nat} (hvn : v < 12 * τ)
    (hv : (v : Int) = e * (2 * (τ : Int)) + f)
    (hS : specD τ Φ (3 * l % τ) (3 * l / τ) e f) :
    (app τ Φ l + 12 * τ - l) % (12 * τ) = v := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specD at hS
  have c1 : ((app τ Φ l + 12 * τ - l : Nat) : Int) = app τ Φ l + 12 * (τ : Int) - l := by omega
  have fin : ∀ K : Int, (app τ Φ l : Int) - l - v = (12 * (τ : Int)) * K →
      (app τ Φ l + 12 * τ - l) % (12 * τ) = v := by
    intro K hK
    apply mod_of_int hvn (K + 1)
    rw [c1]; push_cast; linarith
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := divk 12 k1 (τ : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 12 k1 (τ : Int)
    exact fin (U - m) (by linarith)

/-- A row where σ = e·t + f has a site of the form `specS`. -/
theorem spec_s {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v : Nat} (hvn : v < 12 * τ)
    (hv : (v : Int) = e * (2 * (τ : Int)) + f) (hE : (app τ Φ l + l) % (12 * τ) = v) :
    specS τ Φ (3 * l % τ) (3 * l / τ) e f := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu]
  obtain ⟨K, hK⟩ := sigma_val hvn hE
  push_cast at hK
  obtain ⟨g, hg⟩ : ∃ g : Int, g = (u : Int) - 6 * (Φ.J z u - e) - 36 * (U - K) := ⟨_, rfl⟩
  have key : 3 * (Φ.c z u - f) - (z : Int) = (τ : Int) * g := by rw [hg]; linarith
  have hee := bounded key (by omega) (a := -2) (b := 1) (by omega) (by omega)
  unfold specS
  rcases (by omega : g = 0 ∨ g = -1) with rfl | rfl
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- Converse. -/
theorem spec_s_back {e f : Int} {v : Nat} (hvn : v < 12 * τ)
    (hv : (v : Int) = e * (2 * (τ : Int)) + f)
    (hS : specS τ Φ (3 * l % τ) (3 * l / τ) e f) : (app τ Φ l + l) % (12 * τ) = v := by
  obtain ⟨z, u, U, hz, hu, zt, u36, hj, hjZ, hc, hJ, s1, s3⟩ := form (by omega) V h2 h3
  rw [hz, hu] at hS
  unfold specS at hS
  have fin : ∀ K : Int, (app τ Φ l : Int) + l - v = (12 * (τ : Int)) * K →
      (app τ Φ l + l) % (12 * τ) = v := by
    intro K hK
    apply mod_of_int hvn K
    push_cast; linarith
  rcases hS with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨m, hm'⟩ := divk 36 k1 (τ : Int)
    exact fin (U - m) (by linarith)
  · obtain ⟨m, hm'⟩ := divk 36 k1 (τ : Int)
    exact fin (U - m) (by linarith)

end Special

end Queens.Six.EvenT
