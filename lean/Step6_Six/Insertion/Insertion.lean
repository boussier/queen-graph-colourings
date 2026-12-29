/-
# Step 6 — Theorem I: insertion of a period

If Φ is an insertion base for t (its map satisfies the hypotheses
of Proposition D, and its middle has period q), then `insertPeriod a q Φ` is
one for t + q. By repeating this, we obtain a base for t + q·s, for
every s.

The method is that of steps 4 and 5. A row l of the large map,
with site (z, λ), corresponds to a row l0 of the small one, with the same λ,
where the pattern is read

- "on the left", in the same column z, when z ≤ t − 3 − a (then
  l0 = l − (q/3)·λ);
- "on the right", in column z − q, when z ≥ a + q (then
  l0 = l − (q/3)·λ − q/3).

Each hypothesis of Proposition D then passes from the small map to
the large one in three stages: it is read off the large pattern (`Lemmas.lean`,
direct implication), the condition is carried over to the small pattern, and
it is read back on the small map (`Lemmas.lean`, converse), where the
hypothesis holds.
-/
import Step6_Six.Theorem
import Step6_Six.Insertion.Lemmas

namespace Queens.Six.Ins

variable {t a q : Nat} {Φ : Pattern}

/-! ## The two readings of the extended pattern -/

/-- On the left (z ≤ t − 3 − a), the extended pattern is Φ. -/
theorem on_left (hB : Base t Φ a q) {z u : Nat} (hz : z + a + 3 ≤ t) (hu : u < 18) :
    (insertPeriod a q Φ).c z u = Φ.c z u ∧ (insertPeriod a q Φ).J z u = Φ.J z u := by
  have hq := hB.stride_pos
  by_cases hc : z ≤ a + q - 1
  · simp only [insertPeriod, hc, ↓reduceIte, and_self]
  · have p := hB.period (z - q) (by omega) (by omega) (by omega) u hu
    have e : z - q + q = z := by omega
    rw [e] at p
    simp only [insertPeriod, hc, ↓reduceIte]
    exact ⟨p.1.symm, p.2.symm⟩

/-- On the right (z ≥ a + q), the extended pattern is Φ shifted by q. -/
theorem on_right (hq : 0 < q) {z u : Nat} (hz : a + q ≤ z) :
    (insertPeriod a q Φ).c z u = Φ.c (z - q) u ∧ (insertPeriod a q Φ).J z u = Φ.J (z - q) u := by
  have hc : ¬ z ≤ a + q - 1 := by omega
  simp only [insertPeriod, hc, ↓reduceIte, and_self]

/-- The site of a row. -/
theorem site_of {N l : Nat} (hN : 0 < N) (hl : l < 6 * N) :
    ∃ z u, 3 * l % N = z ∧ 3 * l / N = u ∧ z < N ∧ u < 18 ∧ 3 * l = N * u + z :=
  ⟨_, _, rfl, rfl, Nat.mod_lt _ hN, Nat.div_lt_of_lt_mul (by omega),
    (Nat.div_add_mod _ _).symm⟩

/-- Reading on the left: the row l0 = l − p·λ of the small map has the
site (z, λ). -/
theorem readL (hB : Base t Φ a q) {p l z u : Nat} (hp : q = 3 * p) (h2 : 2 ≤ l)
    (hj : 3 * l = (t + q) * u + z) (hu : u < 18) (hz : z + a + 3 ≤ t) :
    ∃ l0, 2 ≤ l0 ∧ l0 ≤ 6 * t - 3 ∧ l0 + p * u = l ∧ 3 * l0 = t * u + z ∧
      3 * l0 % t = z ∧ 3 * l0 / t = u ∧
      (insertPeriod a q Φ).c z u = Φ.c z u ∧ (insertPeriod a q Φ).J z u = Φ.J z u := by
  have hL := hB.wide; have ha := hB.a_min
  have g := on_left hB hz hu
  subst hp
  have e : 3 * (l - p * u) = t * u + z := by interval_cases u <;> omega
  have b : 2 ≤ l - p * u ∧ l - p * u ≤ 6 * t - 3 ∧ l - p * u + p * u = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - p * u, b.1, b.2.1, b.2.2, e, m1, m2, g.1, g.2⟩

/-- Reading on the right: the row l0 = l − p·λ − p of the small map has
the site (z − q, λ). -/
theorem readR (hB : Base t Φ a q) {p l z u : Nat} (hp : q = 3 * p)
    (h3 : l ≤ 6 * (t + q) - 3) (hj : 3 * l = (t + q) * u + z) (hu : u < 18)
    (hzN : z < t + q) (hz : a + q ≤ z) :
    ∃ l0, 2 ≤ l0 ∧ l0 ≤ 6 * t - 3 ∧ l0 + p * u + p = l ∧ 3 * l0 = t * u + (z - q) ∧
      3 * l0 % t = z - q ∧ 3 * l0 / t = u ∧
      (insertPeriod a q Φ).c z u = Φ.c (z - q) u ∧ (insertPeriod a q Φ).J z u = Φ.J (z - q) u := by
  have hL := hB.wide; have ha := hB.a_min
  have d := on_right (Φ := Φ) (a := a) hB.stride_pos (u := u) hz
  subst hp
  have e : 3 * (l - p * u - p) = t * u + (z - 3 * p) := by interval_cases u <;> omega
  have b : 2 ≤ l - p * u - p ∧ l - p * u - p ≤ 6 * t - 3 ∧ l - p * u - p + p * u + p = l := by
    interval_cases u <;> omega
  obtain ⟨m1, m2⟩ := div_mod_of e (by omega)
  exact ⟨l - p * u - p, b.1, b.2.1, b.2.2, e, m1, m2, d.1, d.2⟩

/-- The stride q is three times an integer. -/
theorem third_of_stride (hB : Base t Φ a q) : ∃ p, q = 3 * p :=
  ⟨q / 3, by have := hB.stride; omega⟩

/-! ## The values of the extended pattern -/

theorem values_insert (hB : Base t Φ a q) : Values (t + q) (insertPeriod a q Φ) := by
  intro l hl h2
  have hL := hB.wide; have ha := hB.a_min
  obtain ⟨p, hp⟩ := third_of_stride hB
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c : z + a + 3 ≤ t
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 c
    have W := hB.values l0 (by omega) a1
    rw [m1, m2] at W
    rw [gc, gJ]; exact W
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp (by omega) hj u18 zN (by omega)
    have W := hB.values l0 (by omega) a1
    rw [m1, m2] at W
    rw [dc, dJ]; exact W

/-! ## (S1) -/

theorem S1_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    app (t + q) (insertPeriod a q Φ) (6 * (t + q) - 1 - l)
      = (2 * (6 * (t + q)) - 2 - app (t + q) (insertPeriod a q Φ) l) % (6 * (t + q)) := by
  intro l h2 h3
  have hL := hB.wide; have ha := hB.a_min
  apply sym_before (by omega) (values_insert hB) h2 h3
  obtain ⟨p, hp⟩ := third_of_stride hB
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  rw [hz, hu]
  by_cases c1 : z + a + 3 ≤ t
  · -- l is read on the left, the symmetric row on the right
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 c1
    obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (6 * (t + q) - 1 - l)) (k := t + q)
      (q := 17 - u) (r := t + q - 3 - z) (by subst hp; interval_cases u <;> omega) (by omega)
    obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (6 * t - 1 - l0)) (k := t)
      (q := 17 - u) (r := t - 3 - z) (by interval_cases u <;> omega) (by omega)
    have R := sym_back (by omega) hB.values a1 a2 (hB.hyp.sym a1 a2).1
    rw [t1, t2, m1, m2] at R
    have d := on_right (Φ := Φ) (a := a) hB.stride_pos (z := t + q - 3 - z) (u := 17 - u) (by omega)
    have ez : t + q - 3 - z - q = t - 3 - z := by omega
    rw [ez] at d
    rw [s1, s2, d.1, d.2, gc, gJ]
    exact R
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN (by omega)
    have R := sym_back (by omega) hB.values a1 a2 (hB.hyp.sym a1 a2).1
    by_cases c2 : z + 3 ≤ t + q
    · -- l is read on the right, the symmetric row on the left
      obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (6 * (t + q) - 1 - l)) (k := t + q)
        (q := 17 - u) (r := t + q - 3 - z) (by subst hp; interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (6 * t - 1 - l0)) (k := t)
        (q := 17 - u) (r := t + q - 3 - z) (by subst hp; interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have g := on_left hB (z := t + q - 3 - z) (u := 17 - u) (by omega) (by omega)
      rw [s1, s2, g.1, g.2, dc, dJ]
      exact R
    · -- the last two columns: both rows are read on the right
      obtain ⟨s1, s2⟩ := div_mod_of (x := 3 * (6 * (t + q) - 1 - l)) (k := t + q)
        (q := 16 - u) (r := 2 * (t + q) - 3 - z)
        (by subst hp; interval_cases u <;> omega) (by omega)
      obtain ⟨t1, t2⟩ := div_mod_of (x := 3 * (6 * t - 1 - l0)) (k := t)
        (q := 16 - u) (r := 2 * t + q - 3 - z)
        (by subst hp; interval_cases u <;> omega) (by omega)
      rw [t1, t2, m1, m2] at R
      have d := on_right (Φ := Φ) (a := a) hB.stride_pos (z := 2 * (t + q) - 3 - z) (u := 16 - u)
        (by omega)
      have ez : 2 * (t + q) - 3 - z - q = 2 * t + q - 3 - z := by omega
      rw [ez] at d
      rw [s1, s2, d.1, d.2, dc, dJ]
      exact R

/-! ## (S2): a, δ and σ remain injective -/

theorem S2a_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    ∀ l', 2 ≤ l' → l' ≤ 6 * (t + q) - 3 →
    app (t + q) (insertPeriod a q Φ) l = app (t + q) (insertPeriod a q Φ) l' → l = l' := by
  intro l h2 h3 l' h2' h3' hE
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have hcol := conflict_a (by omega) (by omega) V' h2 h3 h2' h3' hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u18', hj'⟩ :=
    site_of (N := t + q) (l := l') (by omega) (by omega)
  have W := V' l (by omega) h2
  have W' := V' l' (by omega) h2'
  rw [hz, hu] at W
  rw [hz', hu'] at W'
  have bc := W.1
  have bc' := W'.1
  clear W W'
  rw [hz, hu, hz', hu'] at hcol
  unfold colA at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- the two columns are neighbours
    by_cases g : z + a + 3 ≤ t ∧ z' + a + 3 ≤ t
    · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
      have col : colA t Φ z u z' u' := by
        unfold colA; rw [← gc, ← gJ, ← gc', ← gJ']
        exact Or.inl ⟨e1, c1⟩
      have E := conflict_a_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_a l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
    · have gz : a + q ≤ z ∧ a + q ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
        readR hB hp h3' hj' u18' zN' gz.2
      have col : colA t Φ (z - q) u (z' - q) u' := by
        unfold colA; rw [← dc, ← dJ, ← dc', ← dJ']
        exact Or.inl ⟨by omega, c1⟩
      have E := conflict_a_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_a l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
  · -- across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ t ∧ a + q ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
      readR hB hp h3' hj' u18' zN' g.2
    have col : colA t Φ z u (z' - q) u' := by
      unfold colA; rw [← gc, ← gJ, ← dc', ← dJ']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have E := conflict_a_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_a l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z = z' - q := m1.symm.trans m1'
    omega
  · -- across the seam, z on the right and z′ on the left
    have g : a + q ≤ z ∧ z' + a + 3 ≤ t := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
    have col : colA t Φ (z - q) u z' u' := by
      unfold colA; rw [← dc, ← dJ, ← gc', ← gJ']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have E := conflict_a_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_a l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z - q = z' := m1.symm.trans m1'
    omega

theorem S2d_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    ∀ l', 2 ≤ l' → l' ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q))
      = (app (t + q) (insertPeriod a q Φ) l' + 6 * (t + q) - l') % (6 * (t + q)) → l = l' := by
  intro l h2 h3 l' h2' h3' hE
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have hcol := conflict_d (by omega) V' h2 h3 h2' h3' hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u18', hj'⟩ :=
    site_of (N := t + q) (l := l') (by omega) (by omega)
  have W := V' l (by omega) h2
  have W' := V' l' (by omega) h2'
  rw [hz, hu] at W
  rw [hz', hu'] at W'
  have bc := W.1
  have bc' := W'.1
  clear W W'
  rw [hz, hu, hz', hu'] at hcol
  unfold colD at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- the two columns are neighbours
    by_cases g : z + a + 3 ≤ t ∧ z' + a + 3 ≤ t
    · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
      have col : colD t Φ z u z' u' := by
        unfold colD; rw [← gc, ← gJ, ← gc', ← gJ']
        exact Or.inl ⟨e1, c1⟩
      have E := conflict_d_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_delta l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
    · have gz : a + q ≤ z ∧ a + q ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
        readR hB hp h3' hj' u18' zN' gz.2
      have col : colD t Φ (z - q) u (z' - q) u' := by
        unfold colD; rw [← dc, ← dJ, ← dc', ← dJ']
        exact Or.inl ⟨by omega, c1⟩
      have E := conflict_d_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_delta l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
  · -- across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ t ∧ a + q ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
      readR hB hp h3' hj' u18' zN' g.2
    have col : colD t Φ z u (z' - q) u' := by
      unfold colD; rw [← gc, ← gJ, ← dc', ← dJ']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have E := conflict_d_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_delta l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z = z' - q := m1.symm.trans m1'
    omega
  · -- across the seam, z on the right and z′ on the left
    have g : a + q ≤ z ∧ z' + a + 3 ≤ t := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
    have col : colD t Φ (z - q) u z' u' := by
      unfold colD; rw [← dc, ← dJ, ← gc', ← gJ']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have E := conflict_d_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_delta l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z - q = z' := m1.symm.trans m1'
    omega

theorem S2s_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    ∀ l', 2 ≤ l' → l' ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q))
      = (app (t + q) (insertPeriod a q Φ) l' + l') % (6 * (t + q)) → l = l' := by
  intro l h2 h3 l' h2' h3' hE
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have hcol := conflict_s (by omega) V' h2 h3 h2' h3' hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  obtain ⟨z', u', hz', hu', zN', u18', hj'⟩ :=
    site_of (N := t + q) (l := l') (by omega) (by omega)
  have W := V' l (by omega) h2
  have W' := V' l' (by omega) h2'
  rw [hz, hu] at W
  rw [hz', hu'] at W'
  have bc := W.1
  have bc' := W'.1
  clear W W'
  rw [hz, hu, hz', hu'] at hcol
  unfold colS at hcol
  rcases hcol with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩
  · -- the two columns are neighbours
    by_cases g : z + a + 3 ≤ t ∧ z' + a + 3 ≤ t
    · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
      have col : colS t Φ z u z' u' := by
        unfold colS; rw [← gc, ← gJ, ← gc', ← gJ']
        exact Or.inl ⟨e1, c1⟩
      have E := conflict_s_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_sigma l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
    · have gz : a + q ≤ z ∧ a + q ≤ z' := by omega
      obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN gz.1
      obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
        readR hB hp h3' hj' u18' zN' gz.2
      have col : colS t Φ (z - q) u (z' - q) u' := by
        unfold colS; rw [← dc, ← dJ, ← dc', ← dJ']
        exact Or.inl ⟨by omega, c1⟩
      have E := conflict_s_back (by omega) hB.values a1 a2 a1' a2'
        (by rw [m1, m2, m1', m2']; exact col)
      have e := hB.hyp.S2_sigma l0 a1 a2 l0' a1' a2' E
      subst e
      have : u = u' := m2.symm.trans m2'
      subst this
      omega
  · -- across the seam, z on the left and z′ on the right
    have g : z + a + 3 ≤ t ∧ a + q ≤ z' := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', dc', dJ'⟩ :=
      readR hB hp h3' hj' u18' zN' g.2
    have col : colS t Φ z u (z' - q) u' := by
      unfold colS; rw [← gc, ← gJ, ← dc', ← dJ']
      exact Or.inr (Or.inl ⟨by omega, c1⟩)
    have E := conflict_s_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_sigma l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z = z' - q := m1.symm.trans m1'
    omega
  · -- across the seam, z on the right and z′ on the left
    have g : a + q ≤ z ∧ z' + a + 3 ≤ t := by omega
    obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN g.1
    obtain ⟨l0', a1', a2', a3', e0', m1', m2', gc', gJ'⟩ := readL hB hp h2' hj' u18' g.2
    have col : colS t Φ (z - q) u z' u' := by
      unfold colS; rw [← dc, ← dJ, ← gc', ← gJ']
      exact Or.inr (Or.inr ⟨by omega, c1⟩)
    have E := conflict_s_back (by omega) hB.values a1 a2 a1' a2'
      (by rw [m1, m2, m1', m2']; exact col)
    have e := hB.hyp.S2_sigma l0 a1 a2 l0' a1' a2' E
    subst e
    exfalso
    have : z - q = z' := m1.symm.trans m1'
    omega

/-! ## The special values: (T1), (T2), (T3)

A row of the large map that takes a value e·(t + q) + f is
near the seam (Lemma 3); the corresponding row of the small one takes the
value e·t + f. The two rows have the same λ, and their columns satisfy
z0 ≤ z: this is enough to carry over the inequalities of (T3) (Lemma 4 of
the article).
-/

/-- Special values of a. -/
theorem a_special (hB : Base t Φ a q) {e : Int} {v v0 : Nat}
    (hv : (v : Int) = e * ((t + q : Nat) : Int) - 1) (hv0n : v0 < 6 * t)
    (hv0 : (v0 : Int) = e * (t : Int) - 1) {l : Nat} (h2 : 2 ≤ l) (h3 : l ≤ 6 * (t + q) - 3)
    (hE : app (t + q) (insertPeriod a q Φ) l = v) :
    ∃ l0, 2 ≤ l0 ∧ l0 ≤ 6 * t - 3 ∧ app t Φ l0 = v0 := by
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have S := spec_a (by omega) V' h2 h3 (by omega) hv hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  have W := V' l (by omega) h2
  rw [hz, hu] at W
  have bc := W.1
  clear W
  rw [hz, hu] at S
  unfold specA at S
  rcases S with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 (by omega)
    have S0 : specA t Φ z u e := by
      unfold specA; rw [← gc, ← gJ]; exact Or.inl ⟨e1, k1⟩
    exact ⟨l0, a1, a2, spec_a_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0)⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN (by omega)
    have S0 : specA t Φ (z - q) u e := by
      unfold specA; rw [← dc, ← dJ]; exact Or.inr ⟨by omega, k1⟩
    exact ⟨l0, a1, a2, spec_a_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0)⟩

/-- Special values of δ. -/
theorem d_special (hB : Base t Φ a q) {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v v0 : Nat}
    (hvn : v < 6 * (t + q)) (hv : (v : Int) = e * ((t + q : Nat) : Int) + f)
    (hv0n : v0 < 6 * t) (hv0 : (v0 : Int) = e * (t : Int) + f) {l : Nat} (h2 : 2 ≤ l)
    (h3 : l ≤ 6 * (t + q) - 3)
    (hE : (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) = v) :
    ∃ l0 u z z0, 2 ≤ l0 ∧ l0 ≤ 6 * t - 3 ∧ (app t Φ l0 + 6 * t - l0) % (6 * t) = v0 ∧
      u < 18 ∧ 3 * l = (t + q) * u + z ∧ 3 * l0 = t * u + z0 ∧ z0 ≤ z ∧ z0 < t := by
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have S := spec_d (by omega) V' h2 h3 hf hvn hv hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  have W := V' l (by omega) h2
  rw [hz, hu] at W
  have bc := W.1
  clear W
  rw [hz, hu] at S
  unfold specD at S
  rcases S with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 (by omega)
    have S0 : specD t Φ z u e f := by
      unfold specD; rw [← gc, ← gJ]; exact Or.inl ⟨e1, k1⟩
    exact ⟨l0, u, z, z, a1, a2, spec_d_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0), u18, hj, e0, by omega, by omega⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN (by omega)
    have S0 : specD t Φ (z - q) u e f := by
      unfold specD; rw [← dc, ← dJ]; exact Or.inr ⟨by omega, k1⟩
    exact ⟨l0, u, z, z - q, a1, a2, spec_d_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0), u18, hj, e0, by omega, by omega⟩

/-- Special values of σ. -/
theorem s_special (hB : Base t Φ a q) {e f : Int} (hf : -3 ≤ f ∧ f ≤ 1) {v v0 : Nat}
    (hvn : v < 6 * (t + q)) (hv : (v : Int) = e * ((t + q : Nat) : Int) + f)
    (hv0n : v0 < 6 * t) (hv0 : (v0 : Int) = e * (t : Int) + f) {l : Nat} (h2 : 2 ≤ l)
    (h3 : l ≤ 6 * (t + q) - 3)
    (hE : (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) = v) :
    ∃ l0 u z z0, 2 ≤ l0 ∧ l0 ≤ 6 * t - 3 ∧ (app t Φ l0 + l0) % (6 * t) = v0 ∧
      u < 18 ∧ 3 * l = (t + q) * u + z ∧ 3 * l0 = t * u + z0 ∧ z0 ≤ z ∧ z0 < t := by
  have hL := hB.wide; have ha := hB.a_min; have ht2 := hB.odd; have hq6 := hB.stride
  have V' := values_insert hB
  obtain ⟨p, hp⟩ := third_of_stride hB
  have S := spec_s (by omega) V' h2 h3 hf hvn hv hE
  obtain ⟨z, u, hz, hu, zN, u18, hj⟩ := site_of (N := t + q) (l := l) (by omega) (by omega)
  have W := V' l (by omega) h2
  rw [hz, hu] at W
  have bc := W.1
  clear W
  rw [hz, hu] at S
  unfold specS at S
  rcases S with ⟨e1, k1⟩ | ⟨e1, k1⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, gc, gJ⟩ := readL hB hp h2 hj u18 (by omega)
    have S0 : specS t Φ z u e f := by
      unfold specS; rw [← gc, ← gJ]; exact Or.inl ⟨e1, k1⟩
    exact ⟨l0, u, z, z, a1, a2, spec_s_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0), u18, hj, e0, by omega, by omega⟩
  · obtain ⟨l0, a1, a2, a3, e0, m1, m2, dc, dJ⟩ := readR hB hp h3 hj u18 zN (by omega)
    have S0 : specS t Φ (z - q) u e f := by
      unfold specS; rw [← dc, ← dJ]; exact Or.inr ⟨by omega, k1⟩
    exact ⟨l0, u, z, z - q, a1, a2, spec_s_back (by omega) hB.values a1 a2 hv0n hv0
      (by rw [m1, m2]; exact S0), u18, hj, e0, by omega, by omega⟩

theorem T1_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    app (t + q) (insertPeriod a q Φ) l ≠ t + q - 1 ∧ app (t + q) (insertPeriod a q Φ) l ≠ 3 * (t + q) - 1 ∧
    app (t + q) (insertPeriod a q Φ) l ≠ 5 * (t + q) - 1 ∧
    app (t + q) (insertPeriod a q Φ) l ≠ 6 * (t + q) - 1 := by
  intro l h2 h3
  have hL := hB.wide
  refine ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨l0, b2, b3, hE0⟩ := a_special hB (e := 1) (v0 := t - 1) (by omega) (by omega)
      (by omega) h2 h3 hE
    exact (hB.hyp.T1 l0 b2 b3).1 hE0
  · obtain ⟨l0, b2, b3, hE0⟩ := a_special hB (e := 3) (v0 := 3 * t - 1) (by omega) (by omega)
      (by omega) h2 h3 hE
    exact (hB.hyp.T1 l0 b2 b3).2.1 hE0
  · obtain ⟨l0, b2, b3, hE0⟩ := a_special hB (e := 5) (v0 := 5 * t - 1) (by omega) (by omega)
      (by omega) h2 h3 hE
    exact (hB.hyp.T1 l0 b2 b3).2.2.1 hE0
  · obtain ⟨l0, b2, b3, hE0⟩ := a_special hB (e := 6) (v0 := 6 * t - 1) (by omega) (by omega)
      (by omega) h2 h3 hE
    exact (hB.hyp.T1 l0 b2 b3).2.2.2 hE0

theorem T2d_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) ≠ t + q + 1 ∧
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) ≠ 3 * (t + q) - 1 ∧
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) ≠ 3 * (t + q) ∧
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) ≠ 5 * (t + q) - 2 := by
  intro l h2 h3
  have hL := hB.wide
  refine ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := d_special hB (e := 1) (f := 1) (v0 := t + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_delta l0 b2 b3).1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := d_special hB (e := 3) (f := -1) (v0 := 3 * t - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_delta l0 b2 b3).2.1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := d_special hB (e := 3) (f := 0) (v0 := 3 * t)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_delta l0 b2 b3).2.2.1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := d_special hB (e := 5) (f := -2) (v0 := 5 * t - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_delta l0 b2 b3).2.2.2 hE0

theorem T2s_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) ≠ 0 ∧
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) ≠ t + q - 2 ∧
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) ≠ 5 * (t + q) - 1 ∧
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) ≠ 6 * (t + q) - 3 := by
  intro l h2 h3
  have hL := hB.wide
  refine ⟨fun hE => ?_, fun hE => ?_, fun hE => ?_, fun hE => ?_⟩
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := s_special hB (e := 0) (f := 0) (v0 := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_sigma l0 b2 b3).1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := s_special hB (e := 1) (f := -2) (v0 := t - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_sigma l0 b2 b3).2.1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := s_special hB (e := 5) (f := -1) (v0 := 5 * t - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_sigma l0 b2 b3).2.2.1 hE0
  · obtain ⟨l0, u, z, z0, b2, b3, hE0, _⟩ := s_special hB (e := 6) (f := -3) (v0 := 6 * t - 3)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
    exact (hB.hyp.T2_sigma l0 b2 b3).2.2.2 hE0

theorem T3_1_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) = 3 * (t + q) - 1 → 5 * (t + q) ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    s_special hB (e := 3) (f := -1) (v0 := 3 * t - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_1 l0 b2 b3 hE0
  interval_cases u <;> omega

theorem T3_2_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) = 5 * (t + q) - 1 → 5 * (t + q) ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    d_special hB (e := 5) (f := -1) (v0 := 5 * t - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_2 l0 b2 b3 hE0
  interval_cases u <;> omega

theorem T3_3_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) = 5 * (t + q) → 3 * (t + q) + 1 ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    s_special hB (e := 5) (f := 0) (v0 := 5 * t)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_3 l0 b2 b3 hE0
  interval_cases u <;> omega

theorem T3_4_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) = t + q - 2 → 5 * (t + q) + 1 ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    d_special hB (e := 1) (f := -2) (v0 := t - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_4 l0 b2 b3 hE0
  interval_cases u <;> omega

theorem T3_5_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + l) % (6 * (t + q)) = t + q → 4 * (t + q) + 1 ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    s_special hB (e := 1) (f := 0) (v0 := t)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_5 l0 b2 b3 hE0
  interval_cases u <;> omega

theorem T3_6_insert (hB : Base t Φ a q) : ∀ l, 2 ≤ l → l ≤ 6 * (t + q) - 3 →
    (app (t + q) (insertPeriod a q Φ) l + 6 * (t + q) - l) % (6 * (t + q)) = 6 * (t + q) - 2 → 4 * (t + q) + 1 ≤ l := by
  intro l h2 h3 hE
  have hL := hB.wide
  obtain ⟨l0, u, z, z0, b2, b3, hE0, u18, hj, hj0, hzz, hz0⟩ :=
    d_special hB (e := 6) (f := -2) (v0 := 6 * t - 2)
      (by omega) (by omega) (by omega) (by omega) (by omega) h2 h3 hE
  have F := hB.hyp.T3_6 l0 b2 b3 hE0
  interval_cases u <;> omega

/-! ## The insertion theorem -/

/-- **Theorem I, for one period.** Inserting a period into an insertion
base for t gives one for t + q. -/
theorem base_insert (hB : Base t Φ a q) : Base (t + q) (insertPeriod a q Φ) a q where
  odd := by have := hB.odd; have := hB.stride; omega
  stride := hB.stride
  stride_pos := hB.stride_pos
  a_min := hB.a_min
  wide := by have := hB.wide; omega
  values := values_insert hB
  hyp :=
    { order := rfl
      t_min := by have := hB.wide; omega
      values := fun l _ _ => (app_spec (by have := hB.wide; omega) l).1
      S1 := S1_insert hB
      S2_a := S2a_insert hB
      S2_delta := S2d_insert hB
      S2_sigma := S2s_insert hB
      T1 := T1_insert hB
      T2_delta := T2d_insert hB
      T2_sigma := T2s_insert hB
      T3_1 := T3_1_insert hB
      T3_2 := T3_2_insert hB
      T3_3 := T3_3_insert hB
      T3_4 := T3_4_insert hB
      T3_5 := T3_5_insert hB
      T3_6 := T3_6_insert hB }
  period := by
    intro z hz h1 h2 u hu
    have hq := hB.stride_pos
    have d := on_right (Φ := Φ) (a := a) hq (z := z + q) (u := u) (by omega)
    have g := on_left hB (z := z) (u := u) (by omega) hu
    have e : z + q - q = z := by omega
    rw [e] at d
    rw [d.1, d.2, g.1, g.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem I.** An insertion base for t gives one for t + q·s,
for every s. -/
theorem iterated_base (hB : Base t Φ a q) : ∀ s : Nat, ∃ Ψ, Base (t + q * s) Ψ a q := by
  intro s
  induction s with
  | zero => exact ⟨Φ, hB⟩
  | succ s ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    have e : t + q * (s + 1) = t + q * s + q := by rw [Nat.mul_succ]; omega
    rw [e]
    exact ⟨insertPeriod a q Ψ, base_insert hΨ⟩

/-- The map of an insertion base gives a colouring: the 6t × 6t board
is colourable. -/
theorem colourable_of_base (hB : Base t Φ a q) : Colourable (6 * t) :=
  colourable_of_hypD hB.hyp

end Queens.Six.Ins
