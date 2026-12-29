/-
# Step 5, part B — Theorem B3: insertion of a period

If Φ is a base band for m (a good pattern, of period 12 in the middle), then
`insertPeriod a Φ` is one for m + 12. By repeating this, we obtain a base band
for m + 12s, for every s.

Same method as in part A: a row l of the large band, of site (z, u),
corresponds to a row l0 of the small one, with the same u, where the pattern
is read

- “on the left”, in the same column z, when z ≤ m − 3 − a (then l0 = l − 4u);
- “on the right”, in column z − 12, when z ≥ a + 12 (then l0 = l − 4u − 4).
-/
import Step5_Bands.PartB.Lemma2

namespace Queens.EvenOrders.B

variable {m a : Nat} {Φ : Pattern} {I : Bool}

/-! ## The two readings of the extended pattern -/

/-- On the left (z ≤ m − 3 − a), the extended pattern is Φ. -/
theorem on_left (hB : Base m Φ I a) {z u : Nat} (hz : z + a + 3 ≤ m) (hu : u < 6) :
    (insertPeriod a Φ).w z u = Φ.w z u ∧ (insertPeriod a Φ).t z u = Φ.t z u := by
  by_cases hc : z ≤ a + 11
  · simp only [insertPeriod, hc, ↓reduceIte, and_self]
  · have p := hB.period (z - 12) (by omega) (by omega) (by omega) u hu
    have e : z - 12 + 12 = z := by omega
    rw [e] at p
    simp only [insertPeriod, hc, ↓reduceIte]
    exact ⟨p.1.symm, p.2.symm⟩

/-- On the right (z ≥ a + 12), the extended pattern is Φ shifted by 12. -/
theorem on_right {z u : Nat} (hz : a + 12 ≤ z) :
    (insertPeriod a Φ).w z u = Φ.w (z - 12) u ∧ (insertPeriod a Φ).t z u = Φ.t (z - 12) u := by
  have hc : ¬ z ≤ a + 11 := by omega
  simp only [insertPeriod, hc, ↓reduceIte, and_self]

/-- The site of a row. -/
theorem site_of {N l : Nat} (hN : 0 < N) (hl : l < 2 * N) :
    ∃ z u, 3 * l % N = z ∧ 3 * l / N = u ∧ z < N ∧ u < 6 ∧ 3 * l = N * u + z :=
  ⟨_, _, rfl, rfl, Nat.mod_lt _ hN, Nat.div_lt_of_lt_mul (by omega),
    (Nat.div_add_mod _ _).symm⟩

/-- Reading on the left: the row l0 = l − 4u of the small band has the site
(z, u). -/
theorem readL (hB : Base m Φ I a) {l z u : Nat} (h1 : 1 ≤ l)
    (hj : 3 * l = (m + 12) * u + z) (hu : u < 6) (hz : z + a + 3 ≤ m) :
    ∃ l0, 1 ≤ l0 ∧ l0 ≤ 2 * m - 2 ∧ l0 + 4 * u = l ∧ 3 * l0 = m * u + z ∧
      3 * l0 % m = z ∧ 3 * l0 / m = u ∧
      (insertPeriod a Φ).w z u = Φ.w z u ∧ (insertPeriod a Φ).t z u = Φ.t z u := by
  have ha := hB.a_min; have hL := hB.wide
  have g := on_left hB hz hu
  have e : 3 * (l - 4 * u) = m * u + z := by interval_cases u <;> omega
  have b : 1 ≤ l - 4 * u ∧ l - 4 * u ≤ 2 * m - 2 ∧ l - 4 * u + 4 * u = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - 4 * u, b.1, b.2.1, b.2.2, e, m1, m2, g.1, g.2⟩

/-- Reading on the right: the row l0 = l − 4u − 4 of the small band has the
site (z − 12, u). -/
theorem readR (hB : Base m Φ I a) {l z u : Nat} (h2 : l ≤ 2 * (m + 12) - 2)
    (hj : 3 * l = (m + 12) * u + z) (hu : u < 6) (hzN : z < m + 12) (hz : a + 12 ≤ z) :
    ∃ l0, 1 ≤ l0 ∧ l0 ≤ 2 * m - 2 ∧ l0 + 4 * u + 4 = l ∧ 3 * l0 = m * u + (z - 12) ∧
      3 * l0 % m = z - 12 ∧ 3 * l0 / m = u ∧
      (insertPeriod a Φ).w z u = Φ.w (z - 12) u ∧ (insertPeriod a Φ).t z u = Φ.t (z - 12) u := by
  have ha := hB.a_min; have hL := hB.wide
  have d := on_right (Φ := Φ) (u := u) hz
  have e : 3 * (l - 4 * u - 4) = m * u + (z - 12) := by interval_cases u <;> omega
  have b : 1 ≤ l - 4 * u - 4 ∧ l - 4 * u - 4 ≤ 2 * m - 2 ∧ l - 4 * u - 4 + 4 * u + 4 = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - 4 * u - 4, b.1, b.2.1, b.2.2, e, m1, m2, d.1, d.2⟩

/-! ## The conditions pass from Φ to the extended pattern -/

theorem values_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    (-3 ≤ (insertPeriod a Φ).w (3 * l % (m + 12)) (3 * l / (m + 12)) ∧
     (insertPeriod a Φ).w (3 * l % (m + 12)) (3 * l / (m + 12)) ≤ 2) ∧
    ((insertPeriod a Φ).t (3 * l % (m + 12)) (3 * l / (m + 12)) = 0 ∨
     (insertPeriod a Φ).t (3 * l % (m + 12)) (3 * l / (m + 12)) = 1) := by
  intro l hl h1
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c : z + a + 3 ≤ m
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 c
    have V := hB.good.values l0 (by omega) a1
    rw [m1, m2] at V
    rw [gw, gt]; exact V
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have V := hB.good.values l0 (by omega) a1
    rw [m1, m2] at V
    rw [dw, dt]; exact V

/-- (R1), step 3 of the proof in the article. -/
theorem R1_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    (insertPeriod a Φ).w (3 * (2 * (m + 12) - 1 - l) % (m + 12)) (3 * (2 * (m + 12) - 1 - l) / (m + 12))
      = -1 - (insertPeriod a Φ).w (3 * l % (m + 12)) (3 * l / (m + 12)) ∧
    (insertPeriod a Φ).t (3 * (2 * (m + 12) - 1 - l) % (m + 12)) (3 * (2 * (m + 12) - 1 - l) / (m + 12))
      = (insertPeriod a Φ).t (3 * l % (m + 12)) (3 * l / (m + 12)) := by
  intro l hl h1
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c1 : z + a + 3 ≤ m
  · -- l is read on the left, the symmetric row on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 c1
    obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (2 * (m + 12) - 1 - l)) (k := m + 12)
      (q := 5 - u) (r := m + 9 - z) (by interval_cases u <;> omega) (by omega)
    obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (2 * m - 1 - l0)) (k := m)
      (q := 5 - u) (r := m - 3 - z) (by interval_cases u <;> omega) (by omega)
    have R := hB.good.R1 l0 (by omega) a1
    rw [t1, t2, m1, m2] at R
    have d := on_right (Φ := Φ) (a := a) (z := m + 9 - z) (u := 5 - u) (by omega)
    have ez : m + 9 - z - 12 = m - 3 - z := by omega
    rw [ez] at d
    rw [s1, s2, d.1, d.2, gw, gt]
    exact R
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have R := hB.good.R1 l0 (by omega) a1
    by_cases c2 : z ≤ m + 9
    · -- l is read on the right, the symmetric row on the left
      obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (2 * (m + 12) - 1 - l)) (k := m + 12)
        (q := 5 - u) (r := m + 9 - z) (by interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (2 * m - 1 - l0)) (k := m)
        (q := 5 - u) (r := m + 9 - z) (by interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have g := on_left hB (z := m + 9 - z) (u := 5 - u) (by omega) (by omega)
      rw [s1, s2, g.1, g.2, dw, dt]
      exact R
    · -- the last two columns: both rows are read on the right
      obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (2 * (m + 12) - 1 - l)) (k := m + 12)
        (q := 4 - u) (r := 2 * m + 21 - z) (by interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (2 * m - 1 - l0)) (k := m)
        (q := 4 - u) (r := 2 * m + 9 - z) (by interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have d := on_right (Φ := Φ) (a := a) (z := 2 * m + 21 - z) (u := 4 - u) (by omega)
      have ez : 2 * m + 21 - z - 12 = 2 * m + 9 - z := by omega
      rw [ez] at d
      rw [s1, s2, d.1, d.2, dw, dt]
      exact R

/-- (R2), step 2 of the proof in the article: no b-collision. -/
theorem R2b_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    ∀ l', l' < 2 * (m + 12) - 1 → 1 ≤ l' →
    Near (m + 12) 15 (3 * l % (m + 12)) (3 * l' % (m + 12)) →
    colB (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12))
      (3 * l' % (m + 12)) (3 * l' / (m + 12)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u6', hj'⟩ :=
    site_of (N := m + 12) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw := V.1
  have bw' := V'.1
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colB at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 3 ≤ m ∧ z' + a + 3 ≤ m
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
      have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colB m Φ z u z' u' := by
        unfold colB; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 12 ≤ z ∧ a + 12 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u6' zN' gz.2
      have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colB m Φ (z - 12) u (z' - 12) u' := by
        unfold colB; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ m ∧ a + 12 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u6' zN' g.2
    have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colB m Φ z u (z' - 12) u' := by
      unfold colB; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 12 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 12 ≤ z ∧ z' + a + 3 ≤ m := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
    have R := hB.good.R2b l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colB m Φ (z - 12) u z' u' := by
      unfold colB; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 12 = z' := m1.symm.trans m1'
    omega

/-- (R2), step 2 of the proof in the article: no δ-collision. -/
theorem R2d_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    ∀ l', l' < 2 * (m + 12) - 1 → 1 ≤ l' →
    Near (m + 12) 30 (3 * l % (m + 12)) (3 * l' % (m + 12)) →
    colD (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12))
      (3 * l' % (m + 12)) (3 * l' / (m + 12)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u6', hj'⟩ :=
    site_of (N := m + 12) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw := V.1
  have bw' := V'.1
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colD at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 3 ≤ m ∧ z' + a + 3 ≤ m
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
      have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colD m Φ z u z' u' := by
        unfold colD; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 12 ≤ z ∧ a + 12 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u6' zN' gz.2
      have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colD m Φ (z - 12) u (z' - 12) u' := by
        unfold colD; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ m ∧ a + 12 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u6' zN' g.2
    have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colD m Φ z u (z' - 12) u' := by
      unfold colD; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 12 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 12 ≤ z ∧ z' + a + 3 ≤ m := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
    have R := hB.good.R2d l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colD m Φ (z - 12) u z' u' := by
      unfold colD; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 12 = z' := m1.symm.trans m1'
    omega

/-- (R2), step 2 of the proof in the article: no σ-collision. -/
theorem R2s_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    ∀ l', l' < 2 * (m + 12) - 1 → 1 ≤ l' →
    Near (m + 12) 10 (3 * l % (m + 12)) (3 * l' % (m + 12)) →
    colS (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12))
      (3 * l' % (m + 12)) (3 * l' / (m + 12)) → l = l' := by
  intro l hl h1 l' hl' h1' _ hcol
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u6', hj'⟩ :=
    site_of (N := m + 12) (l := l') (by omega) (by omega)
  have V := values_insert hB l hl h1
  have V' := values_insert hB l' hl' h1'
  rw [hz, hu] at V
  rw [hz', hu'] at V'
  have bw := V.1
  have bw' := V'.1
  clear V V'
  rw [hz, hu, hz', hu'] at hcol
  unfold colS at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- c = 0: the two columns are close to each other
    by_cases g : z + a + 3 ≤ m ∧ z' + a + 3 ≤ m
    · -- both are read on the left
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
      have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colS m Φ z u z' u' := by
        unfold colS; rw [← gw, ← gt, ← gw', ← gt']
        exact Or.inl ⟨e1, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
    · -- both are read on the right
      have gz : a + 12 ≤ z ∧ a + 12 ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
        readR hB (by omega) hj' u6' zN' gz.2
      have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
      rw [m1, m2, m1', m2'] at R
      have col : colS m Φ (z - 12) u (z' - 12) u' := by
        unfold colS; rw [← dw, ← dt, ← dw', ← dt']
        exact Or.inl ⟨by omega, c1⟩
      have e := R (by unfold Near; omega) col
      subst e
      have : u = u' := m2.symm.trans m2'
      omega
  · -- c = 1: across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ m ∧ a + 12 ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dw', dt'⟩ :=
      readR hB (by omega) hj' u6' zN' g.2
    have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colS m Φ z u (z' - 12) u' := by
      unfold colS; rw [← gw, ← gt, ← dw', ← dt']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z = z' - 12 := m1.symm.trans m1'
    omega
  · -- c = −1: across the seam, z on the right and z′ on the left
    have g : a + 12 ≤ z ∧ z' + a + 3 ≤ m := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gw', gt'⟩ := readL hB h1' hj' u6' g.2
    have R := hB.good.R2s l0 (by omega) a1 l0' (by omega) a1'
    rw [m1, m2, m1', m2'] at R
    have col : colS m Φ (z - 12) u z' u' := by
      unfold colS; rw [← dw, ← dt, ← gw', ← gt']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have e := R (by unfold Near; omega) col
    subst e
    exfalso
    have : z - 12 = z' := m1.symm.trans m1'
    omega

/-! ### Step 4 of the article: the sites A, B, C, D

They are in columns 0 to 15 (read on the left) or m − 18 to m − 1 (read on
the right).
-/

theorem sA_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    SiteA (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12)) →
    I = false ∧ High (m + 12) (3 * l % (m + 12)) (3 * l / (m + 12)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  have V := values_insert hB l hl h1
  rw [hz, hu] at V
  have bw := V.1
  clear V
  rw [hz, hu] at hS ⊢
  unfold SiteA at hS
  by_cases c : z ≤ 15
  · -- columns 0 to 15: reading on the left
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 (by omega)
    have R := hB.good.sA l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteA m Φ z u := by
      unfold SiteA; rw [← gw, ← gt]; omega
    have r := R S0
    unfold High at r ⊢
    exact ⟨r.1, by omega⟩
  · -- columns m − 18 to m − 1: reading on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have R := hB.good.sA l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteA m Φ (z - 12) u := by
      unfold SiteA; rw [← dw, ← dt]; omega
    have r := R S0
    unfold High at r ⊢
    exact ⟨r.1, by omega⟩

theorem sB_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    SiteB (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12)) →
    I = false ∧ Low (m + 12) (3 * l % (m + 12)) (3 * l / (m + 12)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  have V := values_insert hB l hl h1
  rw [hz, hu] at V
  have bw := V.1
  clear V
  rw [hz, hu] at hS ⊢
  unfold SiteB at hS
  by_cases c : z ≤ 15
  · -- columns 0 to 15: reading on the left
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 (by omega)
    have R := hB.good.sB l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteB m Φ z u := by
      unfold SiteB; rw [← gw, ← gt]; omega
    have r := R S0
    unfold Low at r ⊢
    exact ⟨r.1, by omega⟩
  · -- columns m − 18 to m − 1: reading on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have R := hB.good.sB l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteB m Φ (z - 12) u := by
      unfold SiteB; rw [← dw, ← dt]; omega
    have r := R S0
    unfold Low at r ⊢
    exact ⟨r.1, by omega⟩

theorem sC_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    SiteC (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12)) →
    I = true ∧ High (m + 12) (3 * l % (m + 12)) (3 * l / (m + 12)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  have V := values_insert hB l hl h1
  rw [hz, hu] at V
  have bw := V.1
  clear V
  rw [hz, hu] at hS ⊢
  unfold SiteC at hS
  by_cases c : z ≤ 15
  · -- columns 0 to 15: reading on the left
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 (by omega)
    have R := hB.good.sC l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteC m Φ z u := by
      unfold SiteC; rw [← gw, ← gt]; omega
    have r := R S0
    unfold High at r ⊢
    exact ⟨r.1, by omega⟩
  · -- columns m − 18 to m − 1: reading on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have R := hB.good.sC l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteC m Φ (z - 12) u := by
      unfold SiteC; rw [← dw, ← dt]; omega
    have r := R S0
    unfold High at r ⊢
    exact ⟨r.1, by omega⟩

theorem sD_insert (hB : Base m Φ I a) : ∀ l, l < 2 * (m + 12) - 1 → 1 ≤ l →
    SiteD (m + 12) (insertPeriod a Φ) (3 * l % (m + 12)) (3 * l / (m + 12)) →
    I = true ∧ Low (m + 12) (3 * l % (m + 12)) (3 * l / (m + 12)) := by
  intro l hl h1 hS
  have ha := hB.a_min; have hL := hB.wide
  obtain ⟨z, u, hz, hu, zN, u6, hj⟩ := site_of (N := m + 12) (l := l) (by omega) (by omega)
  have V := values_insert hB l hl h1
  rw [hz, hu] at V
  have bw := V.1
  clear V
  rw [hz, hu] at hS ⊢
  unfold SiteD at hS
  by_cases c : z ≤ 15
  · -- columns 0 to 15: reading on the left
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gw, gt⟩ := readL hB h1 hj u6 (by omega)
    have R := hB.good.sD l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteD m Φ z u := by
      unfold SiteD; rw [← gw, ← gt]; omega
    have r := R S0
    unfold Low at r ⊢
    exact ⟨r.1, by omega⟩
  · -- columns m − 18 to m − 1: reading on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dw, dt⟩ := readR hB (by omega) hj u6 zN (by omega)
    have R := hB.good.sD l0 (by omega) a1
    rw [m1, m2] at R
    have S0 : SiteD m Φ (z - 12) u := by
      unfold SiteD; rw [← dw, ← dt]; omega
    have r := R S0
    unfold Low at r ⊢
    exact ⟨r.1, by omega⟩

/-! ## The insertion theorem -/

/-- **Theorem B3, for one period.** Inserting a period into a base band for
m gives one for m + 12. -/
theorem base_insert (hB : Base m Φ I a) : Base (m + 12) (insertPeriod a Φ) I a where
  odd := by have := hB.odd; omega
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
    have d := on_right (Φ := Φ) (a := a) (z := z + 12) (u := u) (by omega)
    have g := on_left hB (z := z) (u := u) (by omega) hu
    have e : z + 12 - 12 = z := by omega
    rw [e] at d
    rw [d.1, d.2, g.1, g.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem B3.** A base band for m gives one for m + 12s, for every s. -/
theorem iterated_base (hB : Base m Φ I a) : ∀ s : Nat, ∃ Ψ, Base (m + 12 * s) Ψ I a := by
  intro s
  induction s with
  | zero => exact ⟨Φ, hB⟩
  | succ s ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    have e : m + 12 * (s + 1) = m + 12 * s + 12 := by omega
    rw [e]
    exact ⟨insertPeriod a Ψ, base_insert hΨ⟩

/-- The band of a base band is suitable. -/
theorem suitable_of_base (hB : Base m Φ I a) : Suitable (2 * m) (band m Φ) :=
  suitable_of_good (by have := hB.wide; omega) hB.odd hB.good

end Queens.EvenOrders.B
