/-
# Step 4, case 1 — Theorem 1: the insertion of periods

If Φ is a base sequence for m, the pattern obtained by inserting eighteen
columns in the middle is a base sequence for m + 18. By repeating, we obtain
a good pattern for m + 18s, whatever s is.

Difference in form from the article, Section 5: the text inserts s periods at once
and describes the result in three ways; here we insert one period at a time and
start again, which amounts to the same thing. Lemma 3 ("the third of the board")
is replaced by a direct computation, in the proof of (P6): the row of the site
(t mod m, r) with 3i = t + j·m becomes the row i + 6j when m becomes m + 18.
-/
import Step4_Odd.Case1.Lemma2

namespace Queens.Case1

variable {m : Nat} {Φ : Pattern}

/-- To the left of z* + 15, the pattern has not changed. -/
theorem on_left {z : Nat} (r : Nat) (h : z ≤ zs m + 15) :
    (insertPeriod m Φ).w z r = Φ.w z r ∧ (insertPeriod m Φ).al z r = Φ.al z r := by
  simp only [insertPeriod, h, ↓reduceIte, and_self]

/-- To the right of z* + 3, the pattern is shifted by 18 (thanks to the period). -/
theorem on_right (hB : Base m Φ) {z r : Nat} (hz : z < m + 18) (hr : r < 3) (h : zs m + 3 ≤ z) :
    (insertPeriod m Φ).w z r = Φ.w (z - 18) r ∧ (insertPeriod m Φ).al z r = Φ.al (z - 18) r := by
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  by_cases hc : z ≤ zs m + 15
  · have hp := hB.period (z - 18) (by omega) r hr (by omega) (by omega)
    have e : z - 18 + 18 = z := by omega
    rw [e] at hp
    simp only [insertPeriod, hc, ↓reduceIte]
    exact ⟨hp.1, hp.2⟩
  · simp only [insertPeriod, hc, ↓reduceIte, and_self]

/-- The offsets and the remainders of the extended pattern have the right values. -/
theorem values_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 →
    ((insertPeriod m Φ).w z r = -1 ∨ (insertPeriod m Φ).w z r = 0 ∨ (insertPeriod m Φ).w z r = 1) ∧
    ((insertPeriod m Φ).al z r = 0 ∨ (insertPeriod m Φ).al z r = 1 ∨ (insertPeriod m Φ).al z r = 2) := by
  intro z hz r hr
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  by_cases hc : z ≤ zs m + 15
  · rw [(on_left r hc).1, (on_left r hc).2]
    exact hB.good.values z (by omega) r hr
  · rw [(on_right hB hz hr (by omega)).1, (on_right hB hz hr (by omega)).2]
    exact hB.good.values (z - 18) (by omega) r hr

/--
The heart of the proof: two columns of the extended pattern that may be in
collision are read in Φ, with the same gap between them.

If they are at most twelve columns apart, they come from
two columns of Φ shifted by the same quantity s (0 or 18).
-/
theorem window (hB : Base m Φ) {z z' r r' : Nat} (hz : z < m + 18) (hz' : z' < m + 18)
    (hr : r < 3) (hr' : r' < 3) (hp : z ≤ z' + 12) (hp' : z' ≤ z + 12) :
    ∃ s, (s = 0 ∨ s = 18) ∧ s ≤ z ∧ s ≤ z' ∧ z - s < m ∧ z' - s < m ∧
      (insertPeriod m Φ).w z r = Φ.w (z - s) r ∧ (insertPeriod m Φ).al z r = Φ.al (z - s) r ∧
      (insertPeriod m Φ).w z' r' = Φ.w (z' - s) r' ∧ (insertPeriod m Φ).al z' r' = Φ.al (z' - s) r' := by
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  by_cases hc : z ≤ zs m + 15 ∧ z' ≤ zs m + 15
  · exact ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega,
      (on_left r hc.1).1, (on_left r hc.1).2, (on_left r' hc.2).1, (on_left r' hc.2).2⟩
  · have h1 := on_right hB hz hr (by omega)
    have h2 := on_right hB hz' hr' (by omega)
    exact ⟨18, Or.inr rfl, by omega, by omega, by omega, by omega, h1.1, h1.2, h2.1, h2.2⟩

/-- If one is among the first twelve columns and the other among the last
twelve, the first has not moved and the second is shifted by 18. -/
theorem borders (hB : Base m Φ) {z z' r r' : Nat} (hz' : z' < m + 18)
    (hr' : r' < 3) (h3 : z ≤ 11) (hk : m + 6 ≤ z') :
    (insertPeriod m Φ).w z r = Φ.w z r ∧ (insertPeriod m Φ).al z r = Φ.al z r ∧
    (insertPeriod m Φ).w z' r' = Φ.w (z' - 18) r' ∧ (insertPeriod m Φ).al z' r' = Φ.al (z' - 18) r' := by
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  have h1 := on_left (m := m) (Φ := Φ) r (show z ≤ zs m + 15 by omega)
  have h2 := on_right hB hz' hr' (by omega)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-! ## Conditions (P1) to (P6) for the extended pattern -/

theorem P1_insert (hB : Base m Φ) :
    (insertPeriod m Φ).w 0 0 = 0 ∧ ((insertPeriod m Φ).al 0 0 + ((m + 18 : Nat) : Int)) % 3 = 0 ∧
    (insertPeriod m Φ).w 3 1 = 1 ∧ ((insertPeriod m Φ).al 3 1 - ((m + 18 : Nat) : Int)) % 3 = 0 := by
  have a := on_left (m := m) (Φ := Φ) (z := 0) 0 (by omega)
  have b := on_left (m := m) (Φ := Φ) (z := 3) 1 (by omega)
  have p := hB.good.P1
  rw [a.1, a.2, b.1, b.2]
  exact ⟨p.1, by omega, p.2.2.1, by omega⟩

theorem P2_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 → ∀ z', z' < m + 18 →
    Mirror (m + 18) z z' →
    (insertPeriod m Φ).w z' (2 - r) = -(insertPeriod m Φ).w z r ∧
    (insertPeriod m Φ).al z' (2 - r) = 2 - (insertPeriod m Φ).al z r := by
  intro z hz r hr z' hz' hM
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  rcases hM with hM | hM
  · by_cases hc : z ≤ zs m + 15
    · have a := on_left (m := m) (Φ := Φ) r hc
      have b := on_right hB hz' (r := 2 - r) (by omega) (by omega)
      rw [a.1, a.2, b.1, b.2]
      exact hB.good.P2 z (by omega) r hr (z' - 18) (by omega) (Or.inl (by omega))
    · have a := on_right hB hz hr (by omega)
      have b := on_left (m := m) (Φ := Φ) (z := z') (2 - r) (by omega)
      rw [a.1, a.2, b.1, b.2]
      exact hB.good.P2 (z - 18) (by omega) r hr z' (by omega) (Or.inl (by omega))
  · have a := on_right hB hz hr (by omega)
    have b := on_right hB hz' (r := 2 - r) (by omega) (by omega)
    rw [a.1, a.2, b.1, b.2]
    exact hB.good.P2 (z - 18) (by omega) r hr (z' - 18) (by omega) (Or.inr (by omega))

theorem P3a_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 → ∀ z', z' < m + 18 →
    Near (m + 18) 6 z z' → ∀ r', r' < 3 →
    colA (m + 18) (insertPeriod m Φ) z r z' r' → z = z' ∧ r = r' := by
  intro z hz r hr z' hz' _ r' hr' hcol
  have h41 := hB.m_min
  have hb := (values_insert hB z hz r hr).1
  have hb' := (values_insert hB z' hz' r' hr').1
  obtain ⟨c1 | c1 | c1, c2⟩ := hcol
  · obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
      window hB hz hz' hr hr' (by omega) (by omega)
    have := hB.good.P3a (z - s) s3 r hr (z' - s) s4 (by unfold Near; omega) r' hr'
      ⟨Or.inl (by omega), by omega⟩
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z') (r := r') hz hr (by omega) (by omega)
    have := hB.good.P3a (z - 18) (by omega) r hr z' (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inl (by omega)), by omega⟩
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z) (r := r) hz' hr' (by omega) (by omega)
    have := hB.good.P3a z (by omega) r hr (z' - 18) (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inr (by omega)), by omega⟩
    omega

theorem P3d_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 → ∀ z', z' < m + 18 →
    Near (m + 18) 4 z z' → ∀ r', r' < 3 →
    colD (m + 18) (insertPeriod m Φ) z r z' r' → z = z' ∧ r = r' := by
  intro z hz r hr z' hz' _ r' hr' hcol
  have h41 := hB.m_min
  have hb := (values_insert hB z hz r hr).1
  have hb' := (values_insert hB z' hz' r' hr').1
  obtain ⟨c1 | c1 | c1, c2⟩ := hcol
  · obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
      window hB hz hz' hr hr' (by omega) (by omega)
    have := hB.good.P3d (z - s) s3 r hr (z' - s) s4 (by unfold Near; omega) r' hr'
      ⟨Or.inl (by omega), by omega⟩
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z') (r := r') hz hr (by omega) (by omega)
    have := hB.good.P3d (z - 18) (by omega) r hr z' (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inl (by omega)), by omega⟩
    omega
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z) (r := r) hz' hr' (by omega) (by omega)
    have := hB.good.P3d z (by omega) r hr (z' - 18) (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inr (by omega)), by omega⟩
    omega

theorem P4_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 → ∀ z', z' < m + 18 →
    Near (m + 18) 12 z z' → ∀ r', r' < 3 →
    colS (m + 18) (insertPeriod m Φ) z r z' r' → Allowed (m + 18) z r z' r' := by
  intro z hz r hr z' hz' _ r' hr' hcol
  have h41 := hB.m_min
  have hb := (values_insert hB z hz r hr).1
  have hb' := (values_insert hB z' hz' r' hr').1
  obtain ⟨c1 | c1 | c1, c2⟩ := hcol
  · obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
      window hB hz hz' hr hr' (by omega) (by omega)
    have := hB.good.P4 (z - s) s3 r hr (z' - s) s4 (by unfold Near; omega) r' hr'
      ⟨Or.inl (by omega), by omega⟩
    rcases this with h | h | h | h | h
    · exact Or.inl (by omega)
    all_goals (exfalso; omega)
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z') (r := r') hz hr (by omega) (by omega)
    have := hB.good.P4 (z - 18) (by omega) r hr z' (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inl (by omega)), by omega⟩
    rcases this with h | h | h | h | h
    · exfalso; omega
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
  · obtain ⟨e1, e2, e3, e4⟩ := borders hB (z := z) (r := r) hz' hr' (by omega) (by omega)
    have := hB.good.P4 z (by omega) r hr (z' - 18) (by omega) (by unfold Near; omega)
      r' hr'
      ⟨Or.inr (Or.inr (by omega)), by omega⟩
    rcases this with h | h | h | h | h
    · exfalso; omega
    · exact Or.inr (Or.inl (by omega))
    · exfalso; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exfalso; omega

theorem P5_insert (hB : Base m Φ) : ∀ z, z < m + 18 → ∀ r, r < 3 →
    ¬ (((z : Int) = 6 * (insertPeriod m Φ).w z r - 3 ∨
        (z : Int) = 6 * (insertPeriod m Φ).w z r - 3 + ((m + 18 : Nat) : Int)) ∧
       ((insertPeriod m Φ).al z r + (r : Int) + ((m + 18 : Nat) : Int) - 1) % 3 = 0) := by
  intro z hz r hr hcon
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  have hb := (values_insert hB z hz r hr).1
  obtain ⟨c1 | c1, c2⟩ := hcon
  · have a := on_left (m := m) (Φ := Φ) (z := z) r (by omega)
    exact hB.good.P5 z (by omega) r hr ⟨Or.inl (by omega), by omega⟩
  · have a := on_right hB hz hr (by omega)
    exact hB.good.P5 (z - 18) (by omega) r hr ⟨Or.inr (by omega), by omega⟩

theorem P6a_insert (hB : Base m Φ) : ∀ l, l < 3 * (m + 18) →
    (((3 * l % (m + 18) : Nat) : Int) = 2 * (insertPeriod m Φ).w (3 * l % (m + 18)) (l % 3) ∨
     ((3 * l % (m + 18) : Nat) : Int)
       = 2 * (insertPeriod m Φ).w (3 * l % (m + 18)) (l % 3) + ((m + 18 : Nat) : Int)) ∧
    ((insertPeriod m Φ).al (3 * l % (m + 18)) (l % 3) - ((l % 3 : Nat) : Int)
       - ((m + 18 : Nat) : Int)) % 3 = 0 → 2 * (m + 18) + 1 ≤ l := by
  intro l hl hcond
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  have hz : 3 * l % (m + 18) < m + 18 := Nat.mod_lt _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j : Nat, 3 * l = (m + 18) * j + 3 * l % (m + 18) :=
    ⟨3 * l / (m + 18), (Nat.div_add_mod _ _).symm⟩
  generalize 3 * l % (m + 18) = z at *
  have hb := (values_insert hB z hz (l % 3) (by omega)).1
  have hj9 : j < 9 := by
    have : (m + 18) * j < (m + 18) * 9 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [Nat.add_mul] at hj
  have hmj : m * j ≤ m * 8 := Nat.mul_le_mul_left m (by omega)
  obtain ⟨c1 | c1, c2⟩ := hcond
  · have a := on_left (m := m) (Φ := Φ) (z := z) (l % 3) (by omega)
    have hl2 : 3 * (l - 6 * j) = m * j + z := by omega
    have hz2 := (div_mod_of hl2 (by omega)).1
    have hr2 : (l - 6 * j) % 3 = l % 3 := by omega
    have p := hB.good.P6a (l - 6 * j) (by omega)
      (by rw [hz2, hr2]; exact ⟨Or.inl (by omega), by omega⟩)
    interval_cases j <;> omega
  · have a := on_right hB hz (r := l % 3) (by omega) (by omega)
    have hl2 : 3 * (l - 6 * j - 6) = m * j + (z - 18) := by omega
    have hz2 := (div_mod_of hl2 (by omega)).1
    have hr2 : (l - 6 * j - 6) % 3 = l % 3 := by omega
    have p := hB.good.P6a (l - 6 * j - 6) (by omega)
      (by rw [hz2, hr2]; exact ⟨Or.inr (by omega), by omega⟩)
    interval_cases j <;> omega

theorem P6b_insert (hB : Base m Φ) : ∀ l, l < 3 * (m + 18) →
    (((3 * l % (m + 18) : Nat) : Int) = 2 * (insertPeriod m Φ).w (3 * l % (m + 18)) (l % 3) + 1 ∨
     ((3 * l % (m + 18) : Nat) : Int)
       = 2 * (insertPeriod m Φ).w (3 * l % (m + 18)) (l % 3) + 1 + ((m + 18 : Nat) : Int)) ∧
    ((insertPeriod m Φ).al (3 * l % (m + 18)) (l % 3) - ((l % 3 : Nat) : Int)
       + ((m + 18 : Nat) : Int) + 1) % 3 = 0 → 2 * (m + 18) + 2 ≤ l := by
  intro l hl hcond
  have h41 := hB.m_min
  have hzs : m = 2 * zs m + 3 := by have := hB.odd; unfold zs; omega
  have hz : 3 * l % (m + 18) < m + 18 := Nat.mod_lt _ (by omega)
  obtain ⟨j, hj⟩ : ∃ j : Nat, 3 * l = (m + 18) * j + 3 * l % (m + 18) :=
    ⟨3 * l / (m + 18), (Nat.div_add_mod _ _).symm⟩
  generalize 3 * l % (m + 18) = z at *
  have hb := (values_insert hB z hz (l % 3) (by omega)).1
  have hj9 : j < 9 := by
    have : (m + 18) * j < (m + 18) * 9 := by omega
    exact Nat.lt_of_mul_lt_mul_left this
  rw [Nat.add_mul] at hj
  have hmj : m * j ≤ m * 8 := Nat.mul_le_mul_left m (by omega)
  obtain ⟨c1 | c1, c2⟩ := hcond
  · have a := on_left (m := m) (Φ := Φ) (z := z) (l % 3) (by omega)
    have hl2 : 3 * (l - 6 * j) = m * j + z := by omega
    have hz2 := (div_mod_of hl2 (by omega)).1
    have hr2 : (l - 6 * j) % 3 = l % 3 := by omega
    have p := hB.good.P6b (l - 6 * j) (by omega)
      (by rw [hz2, hr2]; exact ⟨Or.inl (by omega), by omega⟩)
    interval_cases j <;> omega
  · have a := on_right hB hz (r := l % 3) (by omega) (by omega)
    have hl2 : 3 * (l - 6 * j - 6) = m * j + (z - 18) := by omega
    have hz2 := (div_mod_of hl2 (by omega)).1
    have hr2 : (l - 6 * j - 6) % 3 = l % 3 := by omega
    have p := hB.good.P6b (l - 6 * j - 6) (by omega)
      (by rw [hz2, hr2]; exact ⟨Or.inr (by omega), by omega⟩)
    interval_cases j <;> omega

/-! ## The theorem -/

/-- **Theorem 1, for one period.** -/
theorem base_insert (hB : Base m Φ) : Base (m + 18) (insertPeriod m Φ) := by
  have h41 := hB.m_min
  have h2 := hB.odd
  have h3 := hB.coprime_to_3
  have hzs : m = 2 * zs m + 3 := by unfold zs; omega
  have hzs' : zs (m + 18) = zs m + 9 := by unfold zs; omega
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · exact
      { values := values_insert hB
        P1 := P1_insert hB
        P2 := P2_insert hB
        P3a := P3a_insert hB
        P3d := P3d_insert hB
        P4 := P4_insert hB
        P5 := P5_insert hB
        P6a := P6a_insert hB
        P6b := P6b_insert hB }
  · intro z hz r hr h1 h2
    rw [hzs'] at h1 h2
    have a := on_right hB (z := z + 18) (r := r) (by omega) hr (by omega)
    have b := on_left (m := m) (Φ := Φ) (z := z) r (by omega)
    have e : z + 18 - 18 = z := by omega
    rw [e] at a
    rw [a.1, a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem 1.** By inserting s periods, we obtain a base sequence for
m + 18s. -/
theorem iterated_base (hB : Base m Φ) : ∀ s : Nat, ∃ Ψ, Base (m + 18 * s) Ψ := by
  intro s
  induction s with
  | zero => exact ⟨Φ, hB⟩
  | succ s ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    have e : m + 18 * (s + 1) = m + 18 * s + 18 := by omega
    rw [e]
    exact ⟨insertPeriod (m + 18 * s) Ψ, base_insert hΨ⟩

/-- A base sequence gives an admissible sequence. -/
theorem admissible_of_base (hB : Base m Φ) : Admissible m (3 * m) (seq m Φ) :=
  admissible_of_good hB.odd hB.coprime_to_3 (by have := hB.m_min; omega) hB.good

end Queens.Case1
