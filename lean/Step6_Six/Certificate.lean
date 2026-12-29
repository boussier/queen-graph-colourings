/-
# Step 6 — Checking the hypotheses of Proposition D quickly

Checking directly that a, δ and σ are injective requires comparing all
pairs of rows. For large orders, we proceed differently: we supply,
alongside the map a, three "inverse" tables (which row
takes the value v?), and Lean checks row by row that each table does lead
back to the starting row. Injectivity follows.

The inverse tables do not have to be trusted: if they were wrong, the
check would fail. `hypD_of_certificate` is a theorem.

Nothing here needs to be reviewed.
-/
import Step6_Six.Statement

namespace Queens.Six

/-- `a`, with the inverse tables `iA`, `iD`, `iS` of a, δ and σ, passes the
row-by-row check. -/
structure Certificate (t n : Nat) (a iA iD iS : Nat → Nat) : Prop where
  order : n = 6 * t
  t_min : 4 ≤ t
  rows : ∀ i, i < n - 2 → 2 ≤ i →
    (a i < n ∧ iA (a i) = i ∧ iD ((a i + n - i) % n) = i ∧ iS ((a i + i) % n) = i) ∧
    a (n - 1 - i) = (2 * n - 2 - a i) % n ∧
    (a i ≠ t - 1 ∧ a i ≠ 3 * t - 1 ∧ a i ≠ 5 * t - 1 ∧ a i ≠ 6 * t - 1) ∧
    ((a i + n - i) % n ≠ t + 1 ∧ (a i + n - i) % n ≠ 3 * t - 1 ∧
     (a i + n - i) % n ≠ 3 * t ∧ (a i + n - i) % n ≠ 5 * t - 2) ∧
    ((a i + i) % n ≠ 0 ∧ (a i + i) % n ≠ t - 2 ∧
     (a i + i) % n ≠ 5 * t - 1 ∧ (a i + i) % n ≠ 6 * t - 3) ∧
    ((a i + i) % n = 3 * t - 1 → 5 * t ≤ i) ∧
    ((a i + n - i) % n = 5 * t - 1 → 5 * t ≤ i) ∧
    ((a i + i) % n = 5 * t → 3 * t + 1 ≤ i) ∧
    ((a i + n - i) % n = t - 2 → 5 * t + 1 ≤ i) ∧
    ((a i + i) % n = t → 4 * t + 1 ≤ i) ∧
    ((a i + n - i) % n = 6 * t - 2 → 4 * t + 1 ≤ i)

set_option synthInstance.maxHeartbeats 800000 in
set_option synthInstance.maxSize 4096 in
instance (t n : Nat) (a iA iD iS : Nat → Nat) : Decidable (Certificate t n a iA iD iS) :=
  decidable_of_iff (_ ∧ _ ∧ _)
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun h => ⟨h.order, h.t_min, h.rows⟩⟩

/-- A map that passes the check satisfies the hypotheses of
Proposition D. -/
theorem hypD_of_certificate {t n : Nat} {a iA iD iS : Nat → Nat}
    (h : Certificate t n a iA iD iS) : HypD t n a where
  order := h.order
  t_min := h.t_min
  values := fun i a2 a3 => (h.rows i (by omega) a2).1.1
  S1 := fun i a2 a3 => (h.rows i (by omega) a2).2.1
  S2_a := fun i a2 a3 i' a2' a3' e => by
    have x := (h.rows i (by omega) a2).1.2.1
    have x' := (h.rows i' (by omega) a2').1.2.1
    rw [e] at x
    exact x.symm.trans x'
  S2_delta := fun i a2 a3 i' a2' a3' e => by
    have x := (h.rows i (by omega) a2).1.2.2.1
    have x' := (h.rows i' (by omega) a2').1.2.2.1
    rw [e] at x
    exact x.symm.trans x'
  S2_sigma := fun i a2 a3 i' a2' a3' e => by
    have x := (h.rows i (by omega) a2).1.2.2.2
    have x' := (h.rows i' (by omega) a2').1.2.2.2
    rw [e] at x
    exact x.symm.trans x'
  T1 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.1
  T2_delta := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.1
  T2_sigma := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.1
  T3_1 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.1
  T3_2 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.2.1
  T3_3 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.2.2.1
  T3_4 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.2.2.2.1
  T3_5 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.2.2.2.2.1
  T3_6 := fun i a2 a3 => (h.rows i (by omega) a2).2.2.2.2.2.2.2.2.2.2

/-- A list a(2), …, a(n−3) seen as a function. -/
def seqOf (s : List Nat) (i : Nat) : Nat := s.getD (i - 2) 0

/-- An inverse table seen as a function. -/
def tableOf (s : List Nat) (v : Nat) : Nat := s.getD v 0

end Queens.Six
