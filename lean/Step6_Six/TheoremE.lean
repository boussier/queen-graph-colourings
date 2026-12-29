/-
# Step 6 — Theorem E

> For every odd integer t ≥ 3, the 6t × 6t board can be coloured with 6t
> colours. In other words: the n × n board is colourable for every
> n ≡ 6 (mod 12), n ≥ 18.

This is Theorem E of the article, Section 8. The article takes the
18 × 18 and 30 × 30 boards as "known"; they are checked in step 8. The
three statements therefore have no hypothesis.

This is THE file to review for this part: three statements, which involve
only `Colourable` (step 0).
-/
import Step6_Six.SmallT
import Step6_Six.Insertion.Bases1
import Step6_Six.Insertion.Bases2

namespace Queens.Six

/-- **1.** The 6t × 6t board is colourable for every odd t
from 59 on: by a direct certificate up to 91 (except 75, 81, 87), and by
insertion of periods into one of the fourteen bases beyond that. -/
theorem large_t (t : Nat) (h2 : t % 2 = 1) (h59 : 59 ≤ t) : Colourable (6 * t) := by
  have claim : ∀ {t1 a q : Nat} {Φ : Ins.Pattern}, Ins.Base t1 Φ a q → t1 ≤ t →
      (t - t1) % q = 0 → Colourable (6 * t) := by
    intro t1 a q Φ hB hle hmod
    obtain ⟨Ψ, hΨ⟩ := Ins.iterated_base hB ((t - t1) / q)
    have e : t1 + q * ((t - t1) / q) = t := by
      have := Nat.div_add_mod (t - t1) q
      omega
    rw [e] at hΨ
    exact Ins.colourable_of_base hΨ
  by_cases h3 : t % 3 = 0
  · -- t a multiple of 3: 63 and 69 have a certificate, the others come from 75 and 81
    by_cases h75 : 75 ≤ t
    · rcases (by omega : t % 12 = 3 ∨ t % 12 = 9) with h | h
      · exact claim Ins.base75 (by omega) (by omega)
      · exact claim Ins.base81 (by omega) (by omega)
    · exact DirectCerts.colourable_direct (by unfold DirectCerts.Direct; omega)
  · -- t coprime to 6
    by_cases h93 : 93 ≤ t
    · rcases (by omega : t % 36 = 23 ∨ t % 36 = 25 ∨ t % 36 = 29 ∨ t % 36 = 31 ∨
          t % 36 = 35 ∨ t % 36 = 1 ∨ t % 36 = 5 ∨ t % 36 = 7 ∨
          t % 36 = 11 ∨ t % 36 = 13 ∨ t % 36 = 17 ∨ t % 36 = 19) with
          h | h | h | h | h | h | h | h | h | h | h | h
      · exact claim Ins.base95 (by omega) (by omega)
      · exact claim Ins.base97 (by omega) (by omega)
      · exact claim Ins.base101 (by omega) (by omega)
      · exact claim Ins.base103 (by omega) (by omega)
      · exact claim Ins.base107 (by omega) (by omega)
      · exact claim Ins.base109 (by omega) (by omega)
      · exact claim Ins.base113 (by omega) (by omega)
      · exact claim Ins.base115 (by omega) (by omega)
      · exact claim Ins.base119 (by omega) (by omega)
      · exact claim Ins.base121 (by omega) (by omega)
      · exact claim Ins.base125 (by omega) (by omega)
      · exact claim Ins.base127 (by omega) (by omega)
    · have h91 : t ≤ 91 := by omega
      interval_cases t <;>
        first
        | omega
        | exact DirectCerts.colourable_direct (by unfold DirectCerts.Direct; omega)

/-- **2. Theorem E.** The 6t × 6t board is colourable for every odd t
≥ 3. -/
theorem theorem_E (t : Nat) (h2 : t % 2 = 1) (h3 : 3 ≤ t) : Colourable (6 * t) := by
  by_cases h : t ≤ 57
  · exact small_t t h2 h3 h
  · exact large_t t h2 (by omega)

/-- **3. The same, in terms of n.** The n × n board is colourable for every
n ≡ 6 (mod 12), n ≥ 18. -/
theorem colourable_6_mod_12 (n : Nat) (h : n % 12 = 6) (hn : 18 ≤ n) : Colourable n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = 6 * t := ⟨n / 6, by omega⟩
  exact theorem_E t (by omega) (by omega)

/-! ## What the result rests on

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms large_t
#print axioms theorem_E

end Queens.Six
