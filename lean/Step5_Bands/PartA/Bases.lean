/-
# Step 5, part A — The four base bands, and the conclusion

For M = 19, 22, 23 and 26 (one for each remainder modulo 6 that is not a
multiple of 3), Lean checks by computation:

- that the pattern is a base band (`base19`, …): conditions (R1) to (R4)
  of Lemma A2, of type I, and period 6 in the middle;
- that the band of the pattern is indeed that of the file `data/bases/t<n>.txt`
  (`band19_is_t76`, …).

Every M ≥ 19 that is not a multiple of 3, except 20, can be written M0 + 6s
with M0 one of these four values: the insertion theorem then gives a suitable
band of order 4M.
-/
import Step5_Bands.PartA.Insertion
import Step5_Bands.PartA.BaseData

namespace Queens.EvenOrders.A

def Φ19 : Pattern := patternOf w19 th19
def Φ22 : Pattern := patternOf w22 th22
def Φ23 : Pattern := patternOf w23 th23
def Φ26 : Pattern := patternOf w26 th26

/-! ## The patterns are base bands (type I) -/

theorem base19 : Base 19 Φ19 true 3 := by decide +kernel
theorem base22 : Base 22 Φ22 true 3 := by decide +kernel
theorem base23 : Base 23 Φ23 true 3 := by decide +kernel
theorem base26 : Base 26 Φ26 true 5 := by decide +kernel

/-! ## Their bands are those of the files -/

theorem band19_is_t76 : ∀ l, l < 75 → 1 ≤ l → band 19 Φ19 l = t76.getD (l - 1) 0 := by
  decide +kernel
theorem band22_is_t88 : ∀ l, l < 87 → 1 ≤ l → band 22 Φ22 l = t88.getD (l - 1) 0 := by
  decide +kernel
theorem band23_is_t92 : ∀ l, l < 91 → 1 ≤ l → band 23 Φ23 l = t92.getD (l - 1) 0 := by
  decide +kernel
theorem band26_is_t104 : ∀ l, l < 103 → 1 ≤ l → band 26 Φ26 l = t104.getD (l - 1) 0 := by
  decide +kernel

/-! ## Conclusion of part A -/

/-- For every M ≥ 19 that is not a multiple of 3, other than 20, there is a
suitable band of order 4M. -/
theorem exists_band (M : Nat) (h3 : M % 3 ≠ 0) (h19 : 19 ≤ M) (h20 : M ≠ 20) :
    ∃ b : Nat → Nat, Suitable (4 * M) b := by
  have claim : ∀ {M0 a : Nat} {Φ : Pattern} {I : Bool}, Base M0 Φ I a → M0 ≤ M →
      (M - M0) % 6 = 0 → ∃ b : Nat → Nat, Suitable (4 * M) b := by
    intro M0 a Φ I hB hle hmod
    obtain ⟨Ψ, hΨ⟩ := iterated_base hB ((M - M0) / 6)
    have e : M0 + 6 * ((M - M0) / 6) = M := by omega
    rw [e] at hΨ
    exact ⟨_, suitable_of_base hΨ⟩
  rcases (by omega : M % 6 = 1 ∨ M % 6 = 2 ∨ M % 6 = 4 ∨ M % 6 = 5) with h | h | h | h
  · exact claim base19 (by omega) (by omega)
  · exact claim base26 (by omega) (by omega)
  · exact claim base22 (by omega) (by omega)
  · exact claim base23 (by omega) (by omega)

end Queens.EvenOrders.A
