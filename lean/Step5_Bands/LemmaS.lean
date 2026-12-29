/-
# Step 5 — Lemma S: when a band is suitable

The article, Section 7.1 (Lemma 7.1). For a band b, write δ(l) = b(l) − l and
σ(l) = b(l) + l. Everything depends on four rows, when they exist:

    δ(i_A) = −1,    σ(i_B) = h − 2,    σ(i_C) = −1,    δ(i_D) = h.

- **Type I**: i_A and i_B do not exist, 2·i_C ≥ 3h and 2·i_D + 2 ≤ h.
- **Type II**: i_C and i_D do not exist, 2·i_A ≥ 3h and 2·i_B + 2 ≤ h.

Lemma S says that a band is suitable if and only if it is of type I or of
type II. Only the useful direction is proved here: a band of type I or II is
suitable.

The two definitions `TypeI` and `TypeII` have to be reviewed; the rest is
proved. This file uses only Lean itself (not Mathlib).
-/
import Step3_Even.Proof

namespace Queens.EvenOrders

/-- The band `b` is **of type I**. (`−1` modulo n is written `n - 1`.) -/
structure TypeI (n : Nat) (b : Nat → Nat) : Prop where
  /-- no row with δ = −1 -/
  not_A : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n ≠ n - 1
  /-- no row with σ = h − 2 -/
  not_B : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n ≠ n / 2 - 2
  /-- a row with σ = −1 is in the last quarter: 2l ≥ 3h -/
  C_high : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n = n - 1 → 3 * (n / 2) ≤ 2 * l
  /-- a row with δ = h is in the first quarter: 2l + 2 ≤ h -/
  D_low : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n = n / 2 → 2 * l + 2 ≤ n / 2

/-- The band `b` is **of type II**. -/
structure TypeII (n : Nat) (b : Nat → Nat) : Prop where
  /-- no row with σ = −1 -/
  not_C : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n ≠ n - 1
  /-- no row with δ = h -/
  not_D : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n ≠ n / 2
  /-- a row with δ = −1 is in the last quarter: 2l ≥ 3h -/
  A_high : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n = n - 1 → 3 * (n / 2) ≤ 2 * l
  /-- a row with σ = h − 2 is in the first quarter: 2l + 2 ≤ h -/
  B_low : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n = n / 2 - 2 → 2 * l + 2 ≤ n / 2

variable {n : Nat} {b : Nat → Nat}

/--
The beginning of the proof of Lemma S: colour k is free as soon as, with
x = [k−1] and y = [k+h−1],

- (A) a row with δ = −1 satisfies x + l ≥ n;
- (C) a row with σ = −1 satisfies x ≤ l − 1;
- (D) a row with δ = h satisfies y ≤ n − 2 − l;
- (B) a row with σ = h − 2 satisfies y ≥ l + 1.
-/
theorem free_suffices (hB : Band n b) {k : Nat} (hk : k < n)
    (cA : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n = n - 1 → n ≤ (k + n - 1) % n + l)
    (cC : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n = n - 1 → (k + n - 1) % n + 1 ≤ l)
    (cD : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + n - l) % n = n / 2 →
      (k + n / 2 - 1) % n + l + 2 ≤ n)
    (cB : ∀ l, 1 ≤ l → l ≤ n - 2 → (b l + l) % n = n / 2 - 2 →
      l + 1 ≤ (k + n / 2 - 1) % n) :
    Free n b k := by
  intro l h1 h2
  have hn := hB.n_min; have hp := hB.even
  have hv := hB.values l h1 h2
  have hs := hB.sym h1 h2
  have rc := rem_cases (n := n) (x := b l + k) (by omega)
  have bc := rc.1
  constructor
  · -- the cell (0, x)
    have rx := rem_cases (n := n) (x := k + n - 1) (by omega)
    have cA' := cA l h1 h2
    have cC' := cC l h1 h2
    generalize (k + n - 1) % n = x at rx cA' cC' ⊢
    generalize (b l + k) % n = c at rc bc ⊢
    intro hV
    unfold attack at hV
    rcases hV.2 with e | e | e | e
    · omega
    · omega
    · have rd := rem_cases (n := n) (x := b l + n - l) (by omega)
      have := cA' (by omega)
      omega
    · have rs := rem_cases (n := n) (x := b l + l) (by omega)
      have := cC' (by omega)
      omega
  · -- the cell (n−1, y)
    have ry := rem_cases (n := n) (x := k + n / 2 - 1) (by omega)
    have cD' := cD l h1 h2
    have cB' := cB l h1 h2
    generalize (k + n / 2 - 1) % n = y at ry cD' cB' ⊢
    generalize (b l + k) % n = c at rc bc ⊢
    intro hV
    unfold attack at hV
    rcases hV.2 with e | e | e | e
    · omega
    · omega
    · have rd := rem_cases (n := n) (x := b l + n - l) (by omega)
      have := cD' (by omega)
      omega
    · have rs := rem_cases (n := n) (x := b l + l) (by omega)
      have := cB' (by omega)
      omega

/-- Type I: the classes t with 1 ≤ t and 2t ≤ h + 1 are free. -/
theorem free_class_I (hB : Band n b) (hI : TypeI n b) {t : Nat} (h1 : 1 ≤ t)
    (h2 : 2 * t ≤ n / 2 + 1) (ht : t < n / 2) : FreeClass n b t := by
  have hn := hB.n_min; have hp := hB.even
  have r1 := rem_cases (n := n) (x := t + n - 1) (by omega)
  have r2 := rem_cases (n := n) (x := t + n / 2 - 1) (by omega)
  have r3 := rem_cases (n := n) (x := t + n / 2 + n - 1) (by omega)
  have r4 := rem_cases (n := n) (x := t + n / 2 + n / 2 - 1) (by omega)
  constructor
  · refine free_suffices hB (by omega) ?_ ?_ ?_ ?_
    · intro l a1 a2 e; exact absurd e (hI.not_A l a1 a2)
    · intro l a1 a2 e; have := hI.C_high l a1 a2 e; omega
    · intro l a1 a2 e; have := hI.D_low l a1 a2 e; omega
    · intro l a1 a2 e; exact absurd e (hI.not_B l a1 a2)
  · refine free_suffices hB (by omega) ?_ ?_ ?_ ?_
    · intro l a1 a2 e; exact absurd e (hI.not_A l a1 a2)
    · intro l a1 a2 e; have := hI.C_high l a1 a2 e; omega
    · intro l a1 a2 e; have := hI.D_low l a1 a2 e; omega
    · intro l a1 a2 e; exact absurd e (hI.not_B l a1 a2)

/-- Type II: the class 0 and the classes t with 2t ≥ h + 1 are free. -/
theorem free_class_II (hB : Band n b) (hII : TypeII n b) {t : Nat}
    (h2 : t = 0 ∨ n / 2 + 1 ≤ 2 * t) (ht : t < n / 2) : FreeClass n b t := by
  have hn := hB.n_min; have hp := hB.even
  have r1 := rem_cases (n := n) (x := t + n - 1) (by omega)
  have r2 := rem_cases (n := n) (x := t + n / 2 - 1) (by omega)
  have r3 := rem_cases (n := n) (x := t + n / 2 + n - 1) (by omega)
  have r4 := rem_cases (n := n) (x := t + n / 2 + n / 2 - 1) (by omega)
  constructor
  · refine free_suffices hB (by omega) ?_ ?_ ?_ ?_
    · intro l a1 a2 e; have := hII.A_high l a1 a2 e; omega
    · intro l a1 a2 e; exact absurd e (hII.not_C l a1 a2)
    · intro l a1 a2 e; exact absurd e (hII.not_D l a1 a2)
    · intro l a1 a2 e; have := hII.B_low l a1 a2 e; omega
  · refine free_suffices hB (by omega) ?_ ?_ ?_ ?_
    · intro l a1 a2 e; have := hII.A_high l a1 a2 e; omega
    · intro l a1 a2 e; exact absurd e (hII.not_C l a1 a2)
    · intro l a1 a2 e; exact absurd e (hII.not_D l a1 a2)
    · intro l a1 a2 e; have := hII.B_low l a1 a2 e; omega

/-- **Lemma S, useful direction.** A band of type I or of type II is
suitable. -/
theorem lemma_S (hB : Band n b) (h : TypeI n b ∨ TypeII n b) : Suitable n b := by
  have hn := hB.n_min; have hp := hB.even
  refine ⟨hB, fun t ht => ?_⟩
  have ra := rem_cases (n := n / 2) (x := n / 2 + 1 - t) (by omega)
  rcases h with hI | hII
  · by_cases c : 1 ≤ t ∧ 2 * t ≤ n / 2 + 1
    · exact Or.inl (free_class_I hB hI c.1 c.2 ht)
    · right
      unfold associated
      exact free_class_I hB hI (by omega) (by omega) ra.1
  · by_cases c : t = 0 ∨ n / 2 + 1 ≤ 2 * t
    · exact Or.inl (free_class_II hB hII c ht)
    · right
      unfold associated
      exact free_class_II hB hII (by omega) ra.1

/-! ## Checking the type by computation -/

instance (n : Nat) (b : Nat → Nat) : Decidable (TypeI n b) :=
  decidable_of_iff
    ((∀ l, l < n - 1 → 1 ≤ l → (b l + n - l) % n ≠ n - 1) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + l) % n ≠ n / 2 - 2) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + l) % n = n - 1 → 3 * (n / 2) ≤ 2 * l) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + n - l) % n = n / 2 → 2 * l + 2 ≤ n / 2))
    ⟨fun ⟨a, b', c, d⟩ =>
       ⟨fun l h1 h2 => a l (by omega) h1, fun l h1 h2 => b' l (by omega) h1,
        fun l h1 h2 => c l (by omega) h1, fun l h1 h2 => d l (by omega) h1⟩,
     fun h =>
       ⟨fun l h2 h1 => h.not_A l h1 (by omega), fun l h2 h1 => h.not_B l h1 (by omega),
        fun l h2 h1 => h.C_high l h1 (by omega), fun l h2 h1 => h.D_low l h1 (by omega)⟩⟩

instance (n : Nat) (b : Nat → Nat) : Decidable (TypeII n b) :=
  decidable_of_iff
    ((∀ l, l < n - 1 → 1 ≤ l → (b l + l) % n ≠ n - 1) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + n - l) % n ≠ n / 2) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + n - l) % n = n - 1 → 3 * (n / 2) ≤ 2 * l) ∧
     (∀ l, l < n - 1 → 1 ≤ l → (b l + l) % n = n / 2 - 2 → 2 * l + 2 ≤ n / 2))
    ⟨fun ⟨a, b', c, d⟩ =>
       ⟨fun l h1 h2 => a l (by omega) h1, fun l h1 h2 => b' l (by omega) h1,
        fun l h1 h2 => c l (by omega) h1, fun l h1 h2 => d l (by omega) h1⟩,
     fun h =>
       ⟨fun l h2 h1 => h.not_C l h1 (by omega), fun l h2 h1 => h.not_D l h1 (by omega),
        fun l h2 h1 => h.A_high l h1 (by omega), fun l h2 h1 => h.B_low l h1 (by omega)⟩⟩

end Queens.EvenOrders
