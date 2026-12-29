/-
# Step 5 — Theorem P

> For every even integer n ≥ 20 that is not a multiple of 3, there is a
> suitable band of order n.

This is Theorem P of the article, Section 7. Together with the proposition of
step 3 (a suitable band gives a colouring), it gives:

> The n × n board can be coloured with n colours for every even n that is not
> a multiple of 3, from 20 on.

This is THE file to review for this step: two statements. They involve only
`Suitable` (reviewed in step 3) and `Colourable` (reviewed in step 0). None of
the definitions introduced for the proof — patterns, sites, collisions,
types I and II — appears in them.
-/
import Step3_Even.Theorem
import Step5_Bands.SmallOrders
import Step5_Bands.PartA.Bases
import Step5_Bands.PartB.Bases

namespace Queens.EvenOrders

/-- **1. Theorem P.** For every even n that is not a multiple of 3, from 20 on,
there is a suitable band of order n. -/
theorem theorem_P (n : Nat) (h2 : n % 2 = 0) (h3 : n % 3 ≠ 0) (h20 : 20 ≤ n) :
    ∃ b : Nat → Nat, Suitable n b := by
  by_cases h4 : n % 4 = 0
  · -- part A: n = 4M
    obtain ⟨M, rfl⟩ : ∃ M, n = 4 * M := ⟨n / 4, by omega⟩
    by_cases hg : 19 ≤ M ∧ M ≠ 20
    · exact A.exists_band M (by omega) hg.1 hg.2
    · -- M = 5, 7, 8, 10, 11, 13, 14, 16, 17 or 20: a small order
      have hM : M ≤ 20 := by omega
      interval_cases M <;>
        first
        | omega
        | exact Small.suitable_small (by unfold Small.SmallOrder; omega)
  · -- part B: n = 2m, m odd
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    by_cases hg : 83 ≤ m
    · exact B.exists_band m (by omega) (by omega) hg
    · -- m ≤ 79: a small order
      have hm : m ≤ 82 := by omega
      interval_cases m <;>
        first
        | omega
        | exact Small.suitable_small (by unfold Small.SmallOrder; omega)

/-- **2. Corollary.** The n × n board is colourable for every even n that is
not a multiple of 3, from 20 on. -/
theorem colourable_even_non_multiple_of_3 (n : Nat) (h2 : n % 2 = 0) (h3 : n % 3 ≠ 0)
    (h20 : 20 ≤ n) : Colourable n := by
  obtain ⟨b, hb⟩ := theorem_P n h2 h3 h20
  exact colourable_of_suitable hb

/-! ## What the result rests on

Only the three standard axioms of Lean are expected (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms theorem_P
#print axioms colourable_even_non_multiple_of_3

end Queens.EvenOrders
