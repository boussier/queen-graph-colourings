/-
# Step 5, part B — The four base bands, and the conclusion

For m = 83, 85, 89 and 91 (one for each remainder modulo 12 that is odd and
not a multiple of 3), Lean checks by computation:

- that the pattern is a base band (`base83`, …): conditions (R1) to (R4)
  of Lemma B2, of type I (of type II for 89), and period 12 in the middle;
- that the band of the pattern is indeed that of the file `data/bases/d<n>.txt`
  (`band83_is_d166`, …).

Every odd m ≥ 83 that is not a multiple of 3 can be written m0 + 12s with m0
one of these four values: the insertion theorem then gives a suitable band of
order 2m.
-/
import Step5_Bands.PartB.Insertion
import Step5_Bands.PartB.BaseData

namespace Queens.EvenOrders.B

def Φ83 : Pattern := patternOf w83 th83
def Φ85 : Pattern := patternOf w85 th85
def Φ89 : Pattern := patternOf w89 th89
def Φ91 : Pattern := patternOf w91 th91

/-! ## The patterns are base bands -/

theorem base83 : Base 83 Φ83 true 19 := by decide +kernel
theorem base85 : Base 85 Φ85 true 16 := by decide +kernel
theorem base89 : Base 89 Φ89 false 17 := by decide +kernel
theorem base91 : Base 91 Φ91 true 19 := by decide +kernel

/-! ## Their bands are those of the files -/

theorem band83_is_d166 : ∀ l, l < 165 → 1 ≤ l → band 83 Φ83 l = d166.getD (l - 1) 0 := by
  decide +kernel
theorem band85_is_d170 : ∀ l, l < 169 → 1 ≤ l → band 85 Φ85 l = d170.getD (l - 1) 0 := by
  decide +kernel
theorem band89_is_d178 : ∀ l, l < 177 → 1 ≤ l → band 89 Φ89 l = d178.getD (l - 1) 0 := by
  decide +kernel
theorem band91_is_d182 : ∀ l, l < 181 → 1 ≤ l → band 91 Φ91 l = d182.getD (l - 1) 0 := by
  decide +kernel

/-! ## Conclusion of part B -/

/-- For every odd m ≥ 83 that is not a multiple of 3, there is a suitable
band of order 2m. -/
theorem exists_band (m : Nat) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (h83 : 83 ≤ m) :
    ∃ b : Nat → Nat, Suitable (2 * m) b := by
  have claim : ∀ {m0 a : Nat} {Φ : Pattern} {I : Bool}, Base m0 Φ I a → m0 ≤ m →
      (m - m0) % 12 = 0 → ∃ b : Nat → Nat, Suitable (2 * m) b := by
    intro m0 a Φ I hB hle hmod
    obtain ⟨Ψ, hΨ⟩ := iterated_base hB ((m - m0) / 12)
    have e : m0 + 12 * ((m - m0) / 12) = m := by omega
    rw [e] at hΨ
    exact ⟨_, suitable_of_base hΨ⟩
  rcases (by omega : m % 12 = 1 ∨ m % 12 = 5 ∨ m % 12 = 7 ∨ m % 12 = 11) with h | h | h | h
  · exact claim base85 (by omega) (by omega)
  · exact claim base89 (by omega) (by omega)
  · exact claim base91 (by omega) (by omega)
  · exact claim base83 (by omega) (by omega)

end Queens.EvenOrders.B
