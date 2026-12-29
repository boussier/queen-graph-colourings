/-
# Step 6 — A tool: checking the hypotheses by computation

For a given map, the hypotheses of `Statement.lean` are checked by
going through a finite number of rows. This file tells Lean how to do
it (`Decidable`). Nothing in it needs to be reviewed: it contains neither a
new definition nor a statement.
-/
import Step6_Six.Statement

namespace Queens.Six

set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
instance (t n : Nat) (a : Nat → Nat) : Decidable (HypD t n a) :=
  decidable_of_iff
    (n = 6 * t ∧ 4 ≤ t ∧
     (∀ i, i < n - 2 → 2 ≤ i → a i < n) ∧
     (∀ i, i < n - 2 → 2 ≤ i → a (n - 1 - i) = (2 * n - 2 - a i) % n) ∧
     (∀ i, i < n - 2 → 2 ≤ i → ∀ i', i' < n - 2 → 2 ≤ i' → a i = a i' → i = i') ∧
     (∀ i, i < n - 2 → 2 ≤ i → ∀ i', i' < n - 2 → 2 ≤ i' →
        (a i + n - i) % n = (a i' + n - i') % n → i = i') ∧
     (∀ i, i < n - 2 → 2 ≤ i → ∀ i', i' < n - 2 → 2 ≤ i' →
        (a i + i) % n = (a i' + i') % n → i = i') ∧
     (∀ i, i < n - 2 → 2 ≤ i →
        a i ≠ t - 1 ∧ a i ≠ 3 * t - 1 ∧ a i ≠ 5 * t - 1 ∧ a i ≠ 6 * t - 1) ∧
     (∀ i, i < n - 2 → 2 ≤ i →
        (a i + n - i) % n ≠ t + 1 ∧ (a i + n - i) % n ≠ 3 * t - 1 ∧
        (a i + n - i) % n ≠ 3 * t ∧ (a i + n - i) % n ≠ 5 * t - 2) ∧
     (∀ i, i < n - 2 → 2 ≤ i →
        (a i + i) % n ≠ 0 ∧ (a i + i) % n ≠ t - 2 ∧
        (a i + i) % n ≠ 5 * t - 1 ∧ (a i + i) % n ≠ 6 * t - 3) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + i) % n = 3 * t - 1 → 5 * t ≤ i) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + n - i) % n = 5 * t - 1 → 5 * t ≤ i) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + i) % n = 5 * t → 3 * t + 1 ≤ i) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + n - i) % n = t - 2 → 5 * t + 1 ≤ i) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + i) % n = t → 4 * t + 1 ≤ i) ∧
     (∀ i, i < n - 2 → 2 ≤ i → (a i + n - i) % n = 6 * t - 2 → 4 * t + 1 ≤ i))
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ =>
       ⟨h1, h2, fun i a b => h3 i (by omega) a, fun i a b => h4 i (by omega) a,
        fun i a b i' a' b' => h5 i (by omega) a i' (by omega) a',
        fun i a b i' a' b' => h6 i (by omega) a i' (by omega) a',
        fun i a b i' a' b' => h7 i (by omega) a i' (by omega) a',
        fun i a b => h8 i (by omega) a, fun i a b => h9 i (by omega) a,
        fun i a b => h10 i (by omega) a, fun i a b => h11 i (by omega) a,
        fun i a b => h12 i (by omega) a, fun i a b => h13 i (by omega) a,
        fun i a b => h14 i (by omega) a, fun i a b => h15 i (by omega) a,
        fun i a b => h16 i (by omega) a⟩,
     fun h =>
       ⟨h.order, h.t_min, fun i b a => h.values i a (by omega),
        fun i b a => h.S1 i a (by omega),
        fun i b a i' b' a' => h.S2_a i a (by omega) i' a' (by omega),
        fun i b a i' b' a' => h.S2_delta i a (by omega) i' a' (by omega),
        fun i b a i' b' a' => h.S2_sigma i a (by omega) i' a' (by omega),
        fun i b a => h.T1 i a (by omega), fun i b a => h.T2_delta i a (by omega),
        fun i b a => h.T2_sigma i a (by omega), fun i b a => h.T3_1 i a (by omega),
        fun i b a => h.T3_2 i a (by omega), fun i b a => h.T3_3 i a (by omega),
        fun i b a => h.T3_4 i a (by omega), fun i b a => h.T3_5 i a (by omega),
        fun i b a => h.T3_6 i a (by omega)⟩⟩

end Queens.Six
