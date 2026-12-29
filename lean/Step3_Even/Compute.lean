/-
# Step 3 — A tool: checking a band by computation

For a given band, all the conditions of `Statement.lean` are checked by
going through a finite number of rows and colours. This file tells
Lean how to do it (`Decidable`). There is nothing to review here: it contains
neither a new definition nor a statement.
-/
import Step3_Even.Statement

namespace Queens.EvenOrders

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2048 in
instance (n : Nat) (b : Nat → Nat) : Decidable (Band n b) :=
  decidable_of_iff
    (n % 2 = 0 ∧ 4 ≤ n ∧
     (∀ l, l < n - 1 → 1 ≤ l → b l < n) ∧
     (∀ l, l < n - 1 → 1 ≤ l → b (n - 1 - l) = (2 * n - 2 - b l) % n) ∧
     (∀ l, l < n - 1 → 1 ≤ l → ∀ l', l' < n - 1 → 1 ≤ l' → b l = b l' → l = l') ∧
     (∀ l, l < n - 1 → 1 ≤ l → ∀ l', l' < n - 1 → 1 ≤ l' →
        (b l + n - l) % n = (b l' + n - l') % n → l = l') ∧
     (∀ l, l < n - 1 → 1 ≤ l → ∀ l', l' < n - 1 → 1 ≤ l' →
        (b l + l) % n = (b l' + l') % n → l = l'))
    ⟨fun ⟨p, m, v, s, i1, i2, i3⟩ =>
       ⟨p, m, fun l h1 h2 => v l (by omega) h1, fun l h1 h2 => s l (by omega) h1,
        fun l h1 h2 l' h1' h2' => i1 l (by omega) h1 l' (by omega) h1',
        fun l h1 h2 l' h1' h2' => i2 l (by omega) h1 l' (by omega) h1',
        fun l h1 h2 l' h1' h2' => i3 l (by omega) h1 l' (by omega) h1'⟩,
     fun h =>
       ⟨h.even, h.n_min, fun l h2 h1 => h.values l h1 (by omega),
        fun l h2 h1 => h.B1 l h1 (by omega),
        fun l h2 h1 l' h2' h1' => h.B2_b l h1 (by omega) l' h1' (by omega),
        fun l h2 h1 l' h2' h1' => h.B2_delta l h1 (by omega) l' h1' (by omega),
        fun l h2 h1 l' h2' h1' => h.B2_sigma l h1 (by omega) l' h1' (by omega)⟩⟩

instance (n : Nat) (b : Nat → Nat) (i : Nat) : Decidable (Free n b i) :=
  decidable_of_iff
    (∀ l, l < n - 1 → 1 ≤ l →
      ¬ attack 0 ((i + n - 1) % n) l ((b l + i) % n) ∧
      ¬ attack (n - 1) ((i + n / 2 - 1) % n) l ((b l + i) % n))
    ⟨fun h l h1 h2 => h l (by omega) h1, fun h l h2 h1 => h l h1 (by omega)⟩

instance (n : Nat) (b : Nat → Nat) (t : Nat) : Decidable (FreeClass n b t) := by
  unfold FreeClass; infer_instance

instance (n : Nat) (b : Nat → Nat) : Decidable (Suitable n b) := by
  unfold Suitable; infer_instance

instance (n : Nat) (b : Nat → Nat) (T : Nat → Bool) : Decidable (ValidChoice n b T) := by
  unfold ValidChoice; infer_instance

end Queens.EvenOrders
