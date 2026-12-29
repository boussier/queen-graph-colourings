/-
# Step 4, case 2 — Theorem 2: the insertion of periods

If Φ is a base sequence for k, the pattern obtained by inserting four columns
in the middle is a base sequence for k + 4. By repeating, we obtain a good
pattern for k + 4s, whatever s is.

Difference in form from the article, Section 5: the text inserts s periods at once
and describes the result in three ways; here we insert one period at a time and
start again, which amounts to the same thing.
-/
import Step4_Odd.Case2.Lemma5

namespace Queens.Case2

variable {k : Nat} {Φ : Pattern}

/-- To the left of y* + 4, the pattern has not changed. -/
theorem on_left {y : Nat} (v : Nat) (h : y ≤ ys k + 4) :
    (insertPeriod k Φ).w y v = Φ.w y v ∧ (insertPeriod k Φ).t y v = Φ.t y v := by
  simp only [insertPeriod, h, ↓reduceIte, and_self]

/-- To the right of y*, the pattern is shifted by 4 (thanks to the period). -/
theorem on_right (hB : Base k Φ) {y v : Nat} (hy : y < k + 4) (hv : v < 9) (h : ys k ≤ y) :
    (insertPeriod k Φ).w y v = Φ.w (y - 4) v ∧ (insertPeriod k Φ).t y v = Φ.t (y - 4) v := by
  have h11 := hB.k_min
  have hys : k = 2 * ys k + 1 := by have := hB.odd; unfold ys; omega
  by_cases hc : y ≤ ys k + 4
  · have hp := hB.period (y - 4) (by omega) v hv (by omega) (by omega)
    have e : y - 4 + 4 = y := by omega
    rw [e] at hp
    simp only [insertPeriod, hc, ↓reduceIte]
    exact ⟨hp.1, hp.2⟩
  · simp only [insertPeriod, hc, ↓reduceIte, and_self]

/-- The offsets and the remainders of the extended pattern have the right values. -/
theorem values_insert (hB : Base k Φ) : ∀ y, y < k + 4 → ∀ v, v < 9 →
    ((insertPeriod k Φ).w y v = -1 ∨ (insertPeriod k Φ).w y v = 0 ∨ (insertPeriod k Φ).w y v = 1) ∧
    ((insertPeriod k Φ).t y v = 0 ∨ (insertPeriod k Φ).t y v = 1 ∨ (insertPeriod k Φ).t y v = 2) := by
  intro y hy v hv
  have h11 := hB.k_min
  have hys : k = 2 * ys k + 1 := by have := hB.odd; unfold ys; omega
  by_cases hc : y ≤ ys k + 4
  · rw [(on_left v hc).1, (on_left v hc).2]
    exact hB.good.values y (by omega) v hv
  · rw [(on_right hB hy hv (by omega)).1, (on_right hB hy hv (by omega)).2]
    exact hB.good.values (y - 4) (by omega) v hv

/--
The heart of the proof: two columns of the extended pattern that may be in
collision are read in Φ, with the same gap between them.

- if they are at most four columns apart, they come from
  two columns of Φ shifted by the same quantity s (0 or 4);
- if one is among the first four and the other among the last four,
  the first has not moved and the second is shifted by 4.
-/
theorem window (hB : Base k Φ) {y y' v v' : Nat} (hy : y < k + 4) (hy' : y' < k + 4)
    (hv : v < 9) (hv' : v' < 9) (hp : y ≤ y' + 4) (hp' : y' ≤ y + 4) :
    ∃ s, (s = 0 ∨ s = 4) ∧ s ≤ y ∧ s ≤ y' ∧ y - s < k ∧ y' - s < k ∧
      (insertPeriod k Φ).w y v = Φ.w (y - s) v ∧ (insertPeriod k Φ).t y v = Φ.t (y - s) v ∧
      (insertPeriod k Φ).w y' v' = Φ.w (y' - s) v' ∧ (insertPeriod k Φ).t y' v' = Φ.t (y' - s) v' := by
  have h11 := hB.k_min
  have hys : k = 2 * ys k + 1 := by have := hB.odd; unfold ys; omega
  by_cases hc : y ≤ ys k + 4 ∧ y' ≤ ys k + 4
  · exact ⟨0, Or.inl rfl, by omega, by omega, by omega, by omega,
      (on_left v hc.1).1, (on_left v hc.1).2, (on_left v' hc.2).1, (on_left v' hc.2).2⟩
  · have h1 := on_right hB hy hv (by omega)
    have h2 := on_right hB hy' hv' (by omega)
    exact ⟨4, Or.inr rfl, by omega, by omega, by omega, by omega, h1.1, h1.2, h2.1, h2.2⟩

theorem borders (hB : Base k Φ) {y y' v v' : Nat} (hy' : y' < k + 4)
    (hv' : v' < 9) (h3 : y ≤ 3) (hk : k ≤ y') :
    (insertPeriod k Φ).w y v = Φ.w y v ∧ (insertPeriod k Φ).t y v = Φ.t y v ∧
    (insertPeriod k Φ).w y' v' = Φ.w (y' - 4) v' ∧ (insertPeriod k Φ).t y' v' = Φ.t (y' - 4) v' := by
  have h11 := hB.k_min
  have hys : k = 2 * ys k + 1 := by have := hB.odd; unfold ys; omega
  have h1 := on_left (k := k) (Φ := Φ) v (show y ≤ ys k + 4 by omega)
  have h2 := on_right hB hy' hv' (by omega)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- **Theorem 2, for one period.** -/
theorem base_insert (hB : Base k Φ) : Base (k + 4) (insertPeriod k Φ) := by
  have h11 := hB.k_min
  have h2 := hB.odd
  have hys : k = 2 * ys k + 1 := by unfold ys; omega
  have hys' : ys (k + 4) = ys k + 2 := by unfold ys; omega
  have hval := values_insert hB
  refine ⟨by omega, by omega, ?_, ?_⟩
  · refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- (P1′)
    · have a := on_left (k := k) (Φ := Φ) (y := 0) 0 (by omega)
      have b := on_left (k := k) (Φ := Φ) (y := 1) 0 (by omega)
      have p := hB.good.P1
      rw [a.1, a.2, b.1, b.2]
      exact p
    -- (P2′)
    · intro y hy v hv
      by_cases hc : y ≤ ys k + 4
      · have a := on_left (k := k) (Φ := Φ) v hc
        have b := on_right hB (y := k + 4 - 1 - y) (v := 8 - v) (by omega) (by omega) (by omega)
        have e : k + 4 - 1 - y - 4 = k - 1 - y := by omega
        rw [e] at b
        rw [a.1, a.2, b.1, b.2]
        exact hB.good.P2 y (by omega) v hv
      · have a := on_right hB hy hv (by omega)
        have b := on_left (k := k) (Φ := Φ) (y := k + 4 - 1 - y) (8 - v) (by omega)
        have p := hB.good.P2 (y - 4) (by omega) v hv
        have e : k - 1 - (y - 4) = k + 4 - 1 - y := by omega
        rw [e] at p
        rw [a.1, a.2, b.1, b.2]
        exact p
    -- (P3′), a-collisions
    · intro y hy v hv y' hy' v' hv' hcol
      have hb := (hval y hy v hv).1
      have hb' := (hval y' hy' v' hv').1
      unfold colA at hcol
      rcases hcol with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
          window hB hy hy' hv hv' (by omega) (by omega)
        have := hB.good.P3a (y - s) s3 v hv (y' - s) s4 v' hv'
          (by unfold colA; exact Or.inl ⟨by omega, by omega⟩)
        omega
      · obtain ⟨e1, e2, e3, e4⟩ := borders hB (y := y') (v := v') hy hv (by omega) (by omega)
        have := hB.good.P3a (y - 4) (by omega) v hv y' (by omega) v' hv'
          (by unfold colA; exact Or.inr (Or.inl ⟨by omega, by omega⟩))
        omega
      · obtain ⟨e1, e2, e3, e4⟩ := borders hB (y := y) (v := v) hy' hv' (by omega) (by omega)
        have := hB.good.P3a y (by omega) v hv (y' - 4) (by omega) v' hv'
          (by unfold colA; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        omega
    -- (P3′), δ-collisions
    · intro y hy v hv y' hy' v' hv' hcol
      unfold colD at hcol
      obtain ⟨c1, c2, c3⟩ := hcol
      obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
        window hB hy hy' hv hv' (by omega) (by omega)
      have := hB.good.P3d (y - s) s3 v hv (y' - s) s4 v' hv'
        (by unfold colD; exact ⟨by omega, by omega, by omega⟩)
      omega
    -- (P4′), σ-collisions
    · intro y hy v hv y' hy' v' hv' hcol
      have hb := (hval y hy v hv).1
      have hb' := (hval y' hy' v' hv').1
      unfold colS at hcol
      rcases hcol with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩
      · obtain ⟨s, hs, s1, s2, s3, s4, e1, e2, e3, e4⟩ :=
          window hB hy hy' hv hv' (by omega) (by omega)
        have := hB.good.P4 (y - s) s3 v hv (y' - s) s4 v' hv'
          (by unfold colS; exact Or.inl ⟨by omega, by omega⟩)
        rcases this with h | h | h | h | h
        · exact Or.inl (by omega)
        all_goals (exfalso; omega)
      · obtain ⟨e1, e2, e3, e4⟩ := borders hB (y := y') (v := v') hy hv (by omega) (by omega)
        have := hB.good.P4 (y - 4) (by omega) v hv y' (by omega) v' hv'
          (by unfold colS; exact Or.inr (Or.inl ⟨by omega, by omega⟩))
        rcases this with h | h | h | h | h
        · exfalso; omega
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · obtain ⟨e1, e2, e3, e4⟩ := borders hB (y := y) (v := v) hy' hv' (by omega) (by omega)
        have := hB.good.P4 y (by omega) v hv (y' - 4) (by omega) v' hv'
          (by unfold colS; exact Or.inr (Or.inr ⟨by omega, by omega⟩))
        rcases this with h | h | h | h | h
        · exfalso; omega
        · exact Or.inr (Or.inl (by omega))
        · exfalso; omega
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
        · exfalso; omega
    -- (P5′)
    · intro y hy v hv hcon
      have hb := (hval y hy v hv).1
      rcases hcon with ⟨c1, c2⟩ | ⟨c1, c2⟩
      · have a := on_left (k := k) (Φ := Φ) (y := y) v (by omega)
        exact hB.good.P5 y (by omega) v hv (Or.inl ⟨by omega, by omega⟩)
      · have a := on_right hB hy hv (by omega)
        exact hB.good.P5 (y - 4) (by omega) v hv (Or.inr ⟨by omega, by omega⟩)
    -- (P6′)
    · intro v hv hcon
      have a := on_left (k := k) (Φ := Φ) (y := 0) v (by omega)
      exact hB.good.P6a v hv ⟨by omega, by omega⟩
    · intro v hv hcon
      have a := on_left (k := k) (Φ := Φ) (y := 1) v (by omega)
      exact hB.good.P6b v hv ⟨by omega, by omega⟩
  -- the period
  · intro y hy v hv h1 h2
    rw [hys'] at h1 h2
    have a := on_right hB (y := y + 4) (v := v) (by omega) hv (by omega)
    have b := on_left (k := k) (Φ := Φ) (y := y) v (by omega)
    have e : y + 4 - 4 = y := by omega
    rw [e] at a
    rw [a.1, a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩

/-- **Theorem 2.** By inserting s periods, we obtain a base sequence for
k + 4s. -/
theorem iterated_base (hB : Base k Φ) : ∀ s : Nat, ∃ Ψ, Base (k + 4 * s) Ψ := by
  intro s
  induction s with
  | zero => exact ⟨Φ, hB⟩
  | succ s ih =>
    obtain ⟨Ψ, hΨ⟩ := ih
    have e : k + 4 * (s + 1) = k + 4 * s + 4 := by omega
    rw [e]
    exact ⟨insertPeriod (k + 4 * s) Ψ, base_insert hΨ⟩

/-- A base sequence gives an admissible sequence. -/
theorem admissible_of_base (hB : Base k Φ) : Admissible (3 * k) (9 * k) (seq k Φ) :=
  admissible_of_good hB.odd (by have := hB.k_min; omega) hB.good

end Queens.Case2
