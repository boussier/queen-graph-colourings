/-
# Step 5, part A — Theorem A3: insertion of a period

If Φ is a base band for M (a good pattern, of period 6 in the middle), then
`insertPeriod a Φ` is one for M + 6. By repeating this, we obtain a base band
for M + 6s, for every s.

The article inserts s periods at once; here a single one is inserted, and the
operation is repeated. The method is that of the article: a row l of the large
band, of site (z, u), corresponds to a row l0 of the small one, with the same
u, where the pattern is read

- “on the left”, in the same column z, when z ≤ M − 2 − a (then l0 = l − 3u);
- “on the right”, in column z − 6, when z ≥ a + 6 (then l0 = l − 3u − 3).

Between the two, the two readings coincide: this is the periodicity.
-/
import Step5_Bands.PartA.Lemma2

namespace Queens.EvenOrders.A

variable {M a : Nat} {Φ : Pattern} {I : Bool}

/-! ## The two readings of the extended pattern -/

/-- On the left (z ≤ M − 2 − a), the extended pattern is Φ. -/
theorem on_left (hB : Base M Φ I a) {z u : Nat} (hz : z + a + 2 ≤ M) (hu : u < 8) :
    (insertPeriod a Φ).w z u = Φ.w z u ∧ (insertPeriod a Φ).t z u = Φ.t z u := by
  by_cases hc : z ≤ a + 5
  · simp only [insertPeriod, hc, ↓reduceIte, and_self]
  · have p := hB.period (z - 6) (by omega) (by omega) (by omega) u hu
    have e : z - 6 + 6 = z := by omega
    rw [e] at p
    simp only [insertPeriod, hc, ↓reduceIte]
    exact ⟨p.1.symm, p.2.symm⟩

/-- On the right (z ≥ a + 6), the extended pattern is Φ shifted by 6. -/
theorem on_right {z u : Nat} (hz : a + 6 ≤ z) :
    (insertPeriod a Φ).w z u = Φ.w (z - 6) u ∧ (insertPeriod a Φ).t z u = Φ.t (z - 6) u := by
  have hc : ¬ z ≤ a + 5 := by omega
  simp only [insertPeriod, hc, ↓reduceIte, and_self]

/-- The site of a row. -/
theorem site_of {N l : Nat} (hN : 0 < N) (hl : l < 4 * N) :
    ∃ z u, 2 * l % N = z ∧ 2 * l / N = u ∧ z < N ∧ u < 8 ∧ 2 * l = N * u + z :=
  ⟨_, _, rfl, rfl, Nat.mod_lt _ hN, Nat.div_lt_of_lt_mul (by omega),
    (Nat.div_add_mod _ _).symm⟩

/-- Reading on the left: the row l0 = l − 3u of the small band has the site
(z, u). -/
theorem readL (hB : Base M Φ I a) {l z u : Nat} (h1 : 1 ≤ l)
    (hj : 2 * l = (M + 6) * u + z) (hu : u < 8) (hz : z + a + 2 ≤ M) :
    ∃ l0, 1 ≤ l0 ∧ l0 ≤ 4 * M - 2 ∧ l0 + 3 * u = l ∧ 2 * l0 = M * u + z ∧
      2 * l0 % M = z ∧ 2 * l0 / M = u ∧
      (insertPeriod a Φ).w z u = Φ.w z u ∧ (insertPeriod a Φ).t z u = Φ.t z u := by
  have ha := hB.a_min; have hL := hB.wide
  have g := on_left hB hz hu
  have e : 2 * (l - 3 * u) = M * u + z := by interval_cases u <;> omega
  have b : 1 ≤ l - 3 * u ∧ l - 3 * u ≤ 4 * M - 2 ∧ l - 3 * u + 3 * u = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - 3 * u, b.1, b.2.1, b.2.2, e, m1, m2, g.1, g.2⟩

/-- Reading on the right: the row l0 = l − 3u − 3 of the small band has the
site (z − 6, u). -/
theorem readR (hB : Base M Φ I a) {l z u : Nat} (h2 : l ≤ 4 * (M + 6) - 2)
    (hj : 2 * l = (M + 6) * u + z) (hu : u < 8) (hzN : z < M + 6) (hz : a + 6 ≤ z) :
    ∃ l0, 1 ≤ l0 ∧ l0 ≤ 4 * M - 2 ∧ l0 + 3 * u + 3 = l ∧ 2 * l0 = M * u + (z - 6) ∧
      2 * l0 % M = z - 6 ∧ 2 * l0 / M = u ∧
      (insertPeriod a Φ).w z u = Φ.w (z - 6) u ∧ (insertPeriod a Φ).t z u = Φ.t (z - 6) u := by
  have ha := hB.a_min; have hL := hB.wide
  have d := on_right (Φ := Φ) (u := u) hz
  have e : 2 * (l - 3 * u - 3) = M * u + (z - 6) := by interval_cases u <;> omega
  have b : 1 ≤ l - 3 * u - 3 ∧ l - 3 * u - 3 ≤ 4 * M - 2 ∧ l - 3 * u - 3 + 3 * u + 3 = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - 3 * u - 3, b.1, b.2.1, b.2.2, e, m1, m2, d.1, d.2⟩

/-! ## The conditions pass from Φ to the extended pattern -/

theorem values_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    ((insertPeriod a Φ).w (2 * l % (M + 6)) (2 * l / (M + 6)) = -2 ∨
     (insertPeriod a Φ).w (2 * l % (M + 6)) (2 * l / (M + 6)) = -1 ∨
     (insertPeriod a Φ).w (2 * l % (M + 6)) (2 * l / (M + 6)) = 0 ∨
     (insertPeriod a Φ).w (2 * l % (M + 6)) (2 * l / (M + 6)) = 1) ∧
    ((insertPeriod a Φ).t (2 * l % (M + 6)) (2 * l / (M + 6)) = 0 ∨
     (insertPeriod a Φ).t (2 * l % (M + 6)) (2 * l / (M + 6)) = 1) := by
  intro l hl h1
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c : z + a + 2 ≤ M
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 c
    have V := hB.good.values l0 (by omega) a1
    rw [m1, m2] at V
    rw [gw, gt]; exact V
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN (by omega)
    have V := hB.good.values l0 (by omega) a1
    rw [m1, m2] at V
    rw [dw, dt]; exact V

/-- (R1), step 3 of the proof in the article. -/
theorem R1_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    (insertPeriod a Φ).w (2 * (4 * (M + 6) - 1 - l) % (M + 6)) (2 * (4 * (M + 6) - 1 - l) / (M + 6))
      = -1 - (insertPeriod a Φ).w (2 * l % (M + 6)) (2 * l / (M + 6)) ∧
    (insertPeriod a Φ).t (2 * (4 * (M + 6) - 1 - l) % (M + 6)) (2 * (4 * (M + 6) - 1 - l) / (M + 6))
      = (insertPeriod a Φ).t (2 * l % (M + 6)) (2 * l / (M + 6)) := by
  intro l hl h1
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c1 : z + a + 2 ≤ M
  · -- l is read on the left, the symmetric row on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 c1
    obtain ⟨s1, s2⟩ := div_mod_of (x := 2 * (4 * (M + 6) - 1 - l)) (k := M + 6)
      (q := 7 - u) (r := M + 4 - z) (by interval_cases u <;> omega) (by omega)
    obtain ⟨t1, t2⟩ := div_mod_of (x := 2 * (4 * M - 1 - l0)) (k := M)
      (q := 7 - u) (r := M - 2 - z) (by interval_cases u <;> omega) (by omega)
    have R := hB.good.R1 l0 (by omega) a1
    rw [t1, t2, m1, m2] at R
    have d := on_right (Φ := Φ) (a := a) (z := M + 4 - z) (u := 7 - u) (by omega)
    have ez : M + 4 - z - 6 = M - 2 - z := by omega
    rw [ez] at d
    rw [s1, s2, d.1, d.2, gw, gt]
    exact R
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN (by omega)
    have R := hB.good.R1 l0 (by omega) a1
    by_cases c2 : z ≤ M + 4
    · -- l is read on the right, the symmetric row on the left
      obtain ⟨s1, s2⟩ := div_mod_of (x := 2 * (4 * (M + 6) - 1 - l)) (k := M + 6)
        (q := 7 - u) (r := M + 4 - z) (by interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 2 * (4 * M - 1 - l0)) (k := M)
        (q := 7 - u) (r := M + 4 - z) (by interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have g := on_left hB (z := M + 4 - z) (u := 7 - u) (by omega) (by omega)
      rw [s1, s2, g.1, g.2, dw, dt]
      exact R
    · -- the last column, z = M + 5: both rows are read on the right
      obtain rfl : z = M + 5 := by omega
      obtain ⟨s1, s2⟩ := div_mod_of (x := 2 * (4 * (M + 6) - 1 - l)) (k := M + 6)
        (q := 6 - u) (r := M + 5) (by interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 2 * (4 * M - 1 - l0)) (k := M)
        (q := 6 - u) (r := M - 1) (by interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have d := on_right (Φ := Φ) (a := a) (z := M + 5) (u := 6 - u) (by omega)
      have ez : M + 5 - 6 = M - 1 := by omega
      rw [ez] at d R dw dt
      rw [s1, s2, d.1, d.2, dw, dt]
      exact R

/-- (R2), step 2 of the proof in the article: no b-collision. -/
theorem R2b_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    ∀ l', l' < 4 * (M + 6) - 1 → 1 ≤ l' →
    Near (M + 6) 6 (2 * l % (M + 6)) (2 * l' % (M + 6)) →
    colB (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6))
      (2 * l' % (M + 6)) (2 * l' / (M + 6)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u8', hj'⟩ :=
    site_of (N := M + 6) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw : -2 ≤ (insertPeriod a Φ).w z u ∧ (insertPeriod a Φ).w z u ≤ 1 := by omega
  have bw' : -2 ≤ (insertPeriod a Φ).w z' u' ∧ (insertPeriod a Φ).w z' u' ≤ 1 := by omega
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colB at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 2 ≤ M ∧ z' + a + 2 ≤ M
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
      have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colB M Φ z u z' u' := by
        unfold colB; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 6 ≤ z ∧ a + 6 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u8' zN' gz.2
      have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colB M Φ (z - 6) u (z' - 6) u' := by
        unfold colB; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 2 ≤ M ∧ a + 6 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u8' zN' g.2
    have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colB M Φ z u (z' - 6) u' := by
      unfold colB; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 6 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 6 ≤ z ∧ z' + a + 2 ≤ M := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
    have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colB M Φ (z - 6) u z' u' := by
      unfold colB; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 6 = z' := m1.symm.trans m1'
    omega

/-- (R2), step 2 of the proof in the article: no δ-collision. -/
theorem R2d_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    ∀ l', l' < 4 * (M + 6) - 1 → 1 ≤ l' →
    Near (M + 6) 3 (2 * l % (M + 6)) (2 * l' % (M + 6)) →
    colD (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6))
      (2 * l' % (M + 6)) (2 * l' / (M + 6)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u8', hj'⟩ :=
    site_of (N := M + 6) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw : -2 ≤ (insertPeriod a Φ).w z u ∧ (insertPeriod a Φ).w z u ≤ 1 := by omega
  have bw' : -2 ≤ (insertPeriod a Φ).w z' u' ∧ (insertPeriod a Φ).w z' u' ≤ 1 := by omega
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colD at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 2 ≤ M ∧ z' + a + 2 ≤ M
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
      have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colD M Φ z u z' u' := by
        unfold colD; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 6 ≤ z ∧ a + 6 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u8' zN' gz.2
      have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colD M Φ (z - 6) u (z' - 6) u' := by
        unfold colD; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 2 ≤ M ∧ a + 6 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u8' zN' g.2
    have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colD M Φ z u (z' - 6) u' := by
      unfold colD; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 6 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 6 ≤ z ∧ z' + a + 2 ≤ M := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
    have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colD M Φ (z - 6) u z' u' := by
      unfold colD; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 6 = z' := m1.symm.trans m1'
    omega

/-- (R2), step 2 of the proof in the article: no σ-collision. -/
theorem R2s_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    ∀ l', l' < 4 * (M + 6) - 1 → 1 ≤ l' →
    Near (M + 6) 2 (2 * l % (M + 6)) (2 * l' % (M + 6)) →
    colS (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6))
      (2 * l' % (M + 6)) (2 * l' / (M + 6)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u8', hj'⟩ :=
    site_of (N := M + 6) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw : -2 ≤ (insertPeriod a Φ).w z u ∧ (insertPeriod a Φ).w z u ≤ 1 := by omega
  have bw' : -2 ≤ (insertPeriod a Φ).w z' u' ∧ (insertPeriod a Φ).w z' u' ≤ 1 := by omega
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colS at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 2 ≤ M ∧ z' + a + 2 ≤ M
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
      have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colS M Φ z u z' u' := by
        unfold colS; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 6 ≤ z ∧ a + 6 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u8' zN' gz.2
      have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colS M Φ (z - 6) u (z' - 6) u' := by
        unfold colS; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 2 ≤ M ∧ a + 6 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u8' zN' g.2
    have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colS M Φ z u (z' - 6) u' := by
      unfold colS; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 6 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 6 ≤ z ∧ z' + a + 2 ≤ M := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u8' g.2
    have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colS M Φ (z - 6) u z' u' := by
      unfold colS; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 6 = z' := m1.symm.trans m1'
    omega

/-! ### Step 4 of the article: the sites A, B, C, D

They are in columns 0 and 2 (read on the left) or M − 4, M − 2, M − 1
(read on the right).
-/

theorem sA_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    SiteA (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6)) →
    I = false ∧ High (2 * l / (M + 6)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu] at hS
  rw [hu]
  unfold SiteA at hS
  obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 (by omega)
  have R := hB.good.sA l0 (by omega) a1
  rw [m1, m2] at R
  apply R
  unfold SiteA
  rw [← gw, ← gt]
  exact hS

theorem sB_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    SiteB (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6)) →
    I = false ∧ Low (M + 6) (2 * l % (M + 6)) (2 * l / (M + 6)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu] at hS ⊢
  unfold SiteB at hS
  obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN (by omega)
  have R := hB.good.sB l0 (by omega) a1
  rw [m1, m2] at R
  have S0 : SiteB M Φ (z - 6) u := by
    unfold SiteB; rw [← dw, ← dt]; omega
  have r := R S0
  unfold Low at r ⊢
  exact ⟨r.1, by omega⟩

theorem sC_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    SiteC (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6)) →
    I = true ∧ High (2 * l / (M + 6)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu] at hS
  rw [hu]
  unfold SiteC at hS
  by_cases c : z = 0
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u8 (by omega)
    have R := hB.good.sC l0 (by omega) a1
    rw [m1, m2] at R
    apply R
    unfold SiteC
    rw [← gw, ← gt]
    omega
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN (by omega)
    have R := hB.good.sC l0 (by omega) a1
    rw [m1, m2] at R
    apply R
    unfold SiteC
    rw [← dw, ← dt]
    omega

theorem sD_insert (hB : Base M Φ I a) : ∀ l, l < 4 * (M + 6) - 1 → 1 ≤ l →
    SiteD (M + 6) (insertPeriod a Φ) (2 * l % (M + 6)) (2 * l / (M + 6)) →
    I = true ∧ Low (M + 6) (2 * l % (M + 6)) (2 * l / (M + 6)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u8, hj⟩ := site_of (N := M + 6) (l := l) (by omega) (by omega)
  rw [hz, hu] at hS ⊢
  unfold SiteD at hS
  obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u8 zN (by omega)
  have R := hB.good.sD l0 (by omega) a1
  rw [m1, m2] at R
  have S0 : SiteD M Φ (z - 6) u := by
    unfold SiteD; rw [← dw, ← dt]; omega
  have r := R S0
  unfold Low at r ⊢
  exact ⟨r.1, by omega⟩

/-! ## The insertion theorem -/

/-- **Theorem A3, for one period.** Inserting a period into a base band for
M gives one for M + 6. -/
theorem base_insert (hB : Base M Φ I a) : Base (M + 6) (insertPeriod a Φ) I a where
  non_multiple_of_3 := by have := hB.non_multiple_of_3; omega
  a_min := hB.a_min
  wide := by have := hB.wide; omega
  good :=
    { values := values_insert hB
      R1 := R1_insert hB
      R2b := R2b_insert hB
      R2d := R2d_insert hB
      R2s := R2s_insert hB
      sA := sA_insert hB
      sB := sB_insert hB
      sC := sC_insert hB
      sD := sD_insert hB }
  period := by
    intro z hz h1 h2 u hu
    have d := on_right (Φ := Φ) (a := a) (z := z + 6) (u := u) (by omega)
    have g := on_left hB (z := z) (u := u) (by omega) hu
    have e : z + 6 - 6 = z := by omega
    rw [e] at d
    rw [d.1, d.2, g.1, g.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem A3.** A base band for M gives one for M + 6s, for every s. -/
theorem iterated_base (hB : Base M Φ I a) : ∀ s : Nat, ∃ Ψ, Base (M + 6 * s) Ψ I a := by
  intro s
  induction s with
  | zero => exact ⟨Φ, hB⟩
  | succ s ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    have e : M + 6 * (s + 1) = M + 6 * s + 6 := by omega
    rw [e]
    exact ⟨insertPeriod a Ψ, base_insert hΨ⟩

/-- The band of a base band is suitable. -/
theorem suitable_of_base (hB : Base M Φ I a) : Suitable (4 * M) (band M Φ) :=
  suitable_of_good (by have := hB.wide; omega) hB.non_multiple_of_3 hB.good

end Queens.EvenOrders.A
