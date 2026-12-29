/-
# Step 10 — Theorem F: the multiples of 12

> For every integer τ ≥ 1, the 12τ × 12τ board can be coloured with 12τ colours.
> In other words: the n × n board is colourable for every multiple of 12.

This is Theorem 1.11 of the article (Section 8.4). The proof follows the same
plan as Theorem E of step 6 (n = 6t, t odd); here t = 2τ.

1. **τ coprime to 6**: product theorem, starting from the 12 × 12 board.
2. **τ ≤ 57, not coprime to 6** (`small_cases`): the 24 × 24 board; a
   direct certificate for 36, 48, 72, 96, 108, 144, 192, 216, 288, 324, 384,
   432, 576, 600, 612, 624 and 648; the product theorem for the twenty
   other orders.
3. **τ ≥ 58, not coprime to 6** (`large_cases`): insertion of periods into
   one of the four insertion bases, one for each class of τ modulo 6
   (τ = 60, 62, 63, 58 for the classes 0, 2, 3, 4).

This is THE file to review for this step: the statements involve only
`Colourable` (step 0).
-/
import Step6_Six.Examples
import Step7_Classical.Product
import Step10_Twelve.Board12
import Step10_Twelve.Board24
import Step10_Twelve.DirectCerts
import Step10_Twelve.Insertion.Bases

namespace Queens.Six.EvenT

open DirectCerts

/-- **1.** If τ is coprime to 6, the 12τ × 12τ board is colourable:
product theorem, starting from the 12 × 12 board. -/
theorem coprime_to_6 (τ : Nat) (h2 : τ % 2 = 1) (h3 : τ % 3 ≠ 0) : Colourable (12 * τ) :=
  colourable_product colourable_12 h2 h3

/-- **2.** The 12τ × 12τ board is colourable for every τ from 1 to 57. -/
theorem small_cases (τ : Nat) (h1 : 1 ≤ τ) (h57 : τ ≤ 57) : Colourable (12 * τ) := by
  by_cases hp : τ % 2 = 1 ∧ τ % 3 ≠ 0
  · exact coprime_to_6 τ hp.1 hp.2
  have hcases :
      τ = 2 ∨ τ = 3 ∨ τ = 4 ∨ τ = 6 ∨ τ = 8 ∨ τ = 9 ∨ τ = 10 ∨ τ = 12 ∨ τ = 14 ∨ τ = 15 ∨
      τ = 16 ∨ τ = 18 ∨ τ = 20 ∨ τ = 21 ∨ τ = 22 ∨ τ = 24 ∨ τ = 26 ∨ τ = 27 ∨ τ = 28 ∨ τ = 30 ∨
      τ = 32 ∨ τ = 33 ∨ τ = 34 ∨ τ = 36 ∨ τ = 38 ∨ τ = 39 ∨ τ = 40 ∨ τ = 42 ∨ τ = 44 ∨ τ = 45 ∨
      τ = 46 ∨ τ = 48 ∨ τ = 50 ∨ τ = 51 ∨ τ = 52 ∨ τ = 54 ∨ τ = 56 ∨ τ = 57 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact colourable_24
  · exact Six.colourable_36
  · exact colourable_48
  · exact colourable_72
  · exact colourable_96
  · exact colourable_108
  · exact colourable_product colourable_24 (p := 5) (by decide) (by decide)
  · exact colourable_144
  · exact colourable_product colourable_24 (p := 7) (by decide) (by decide)
  · exact colourable_product Six.colourable_36 (p := 5) (by decide) (by decide)
  · exact colourable_192
  · exact colourable_216
  · exact colourable_product colourable_48 (p := 5) (by decide) (by decide)
  · exact colourable_product Six.colourable_36 (p := 7) (by decide) (by decide)
  · exact colourable_product colourable_24 (p := 11) (by decide) (by decide)
  · exact colourable_288
  · exact colourable_product colourable_24 (p := 13) (by decide) (by decide)
  · exact colourable_324
  · exact colourable_product colourable_48 (p := 7) (by decide) (by decide)
  · exact colourable_product colourable_72 (p := 5) (by decide) (by decide)
  · exact colourable_384
  · exact colourable_product Six.colourable_36 (p := 11) (by decide) (by decide)
  · exact colourable_product colourable_24 (p := 17) (by decide) (by decide)
  · exact colourable_432
  · exact colourable_product colourable_24 (p := 19) (by decide) (by decide)
  · exact colourable_product Six.colourable_36 (p := 13) (by decide) (by decide)
  · exact colourable_product colourable_96 (p := 5) (by decide) (by decide)
  · exact colourable_product colourable_72 (p := 7) (by decide) (by decide)
  · exact colourable_product colourable_48 (p := 11) (by decide) (by decide)
  · exact colourable_product colourable_108 (p := 5) (by decide) (by decide)
  · exact colourable_product colourable_24 (p := 23) (by decide) (by decide)
  · exact colourable_576
  · exact colourable_600
  · exact colourable_612
  · exact colourable_624
  · exact colourable_648
  · exact colourable_product colourable_96 (p := 7) (by decide) (by decide)
  · exact colourable_product Six.colourable_36 (p := 19) (by decide) (by decide)

/-- **3.** The 12τ × 12τ board is colourable for every τ ≥ 58: by the
product theorem if τ is coprime to 6, and otherwise by insertion of
periods into one of the four insertion bases. -/
theorem large_cases (τ : Nat) (h58 : 58 ≤ τ) : Colourable (12 * τ) := by
  have claim : ∀ {τ1 a q : Nat} {Φ : Ins.Pattern}, Base τ1 Φ a q → τ1 ≤ τ →
      (τ - τ1) % q = 0 → Colourable (12 * τ) := by
    intro τ1 a q Φ hB hle hmod
    obtain ⟨Ψ, hΨ⟩ := iterated_base hB ((τ - τ1) / q)
    have e : τ1 + q * ((τ - τ1) / q) = τ := by
      have := Nat.div_add_mod (τ - τ1) q
      omega
    rw [e] at hΨ
    exact colourable_of_base hΨ
  rcases (by omega : τ % 6 = 0 ∨ τ % 6 = 1 ∨ τ % 6 = 2 ∨ τ % 6 = 3 ∨ τ % 6 = 4 ∨ τ % 6 = 5) with
    h | h | h | h | h | h
  · exact claim base60 (by omega) (by omega)
  · exact coprime_to_6 τ (by omega) (by omega)
  · exact claim base62 (by omega) (by omega)
  · exact claim base63 (by omega) (by omega)
  · exact claim base58 (by omega) (by omega)
  · exact coprime_to_6 τ (by omega) (by omega)

/-- **4. Theorem F.** The 12τ × 12τ board is colourable for every τ ≥ 1. -/
theorem theorem_F (τ : Nat) (h1 : 1 ≤ τ) : Colourable (12 * τ) := by
  by_cases h : τ ≤ 57
  · exact small_cases τ h1 h
  · exact large_cases τ (by omega)

/-- **5. The same, in terms of n.** The n × n board is colourable for every
multiple of 12 (n > 0). -/
theorem colourable_multiple_of_12 (n : Nat) (h : n % 12 = 0) (hn : 0 < n) : Colourable n := by
  obtain ⟨τ, rfl⟩ : ∃ τ, n = 12 * τ := ⟨n / 12, by omega⟩
  exact theorem_F τ (by omega)

/-! ## What the result rests on

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms large_cases
#print axioms theorem_F

end Queens.Six.EvenT
