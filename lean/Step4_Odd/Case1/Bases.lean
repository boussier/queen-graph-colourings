/-
# Step 4, case 1 — The six base sequences, and the conclusion of case 1

Lean checks by computation that the patterns of the sequences `a141.txt` to `a183.txt`
(m = 47, 49, 53, 55, 59, 61) are base sequences: conditions (P1) to (P6)
and period 18 in the middle. It also checks that the sequence of each pattern is
indeed, term by term, the sequence of the file.

There is a base sequence for each possible remainder of m modulo 18; by
inserting periods of 18 into them, every m ≥ 47 is reached.

Conclusion: for every odd m ≥ 47 that is not a multiple of 3, there exists an
admissible sequence of order 3m.
-/
import Step4_Odd.Case1.Insertion
import Step4_Odd.Case1.BaseData

namespace Queens.Case1

/-! ## m = 47 (order 141) -/

def Φ47 : Pattern := patternOf w47 al47

/-- The pattern of `a141.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base47 : Base 47 Φ47 := by decide +kernel

/-- The sequence of the pattern Φ47 is the sequence of the file `a141.txt`. -/
theorem seq47_is_a141 : ∀ l, l < 141 → seq 47 Φ47 l = a141.getD l 0 := by
  decide +kernel

/-! ## m = 49 (order 147) -/

def Φ49 : Pattern := patternOf w49 al49

/-- The pattern of `a147.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base49 : Base 49 Φ49 := by decide +kernel

/-- The sequence of the pattern Φ49 is the sequence of the file `a147.txt`. -/
theorem seq49_is_a147 : ∀ l, l < 147 → seq 49 Φ49 l = a147.getD l 0 := by
  decide +kernel

/-! ## m = 53 (order 159) -/

def Φ53 : Pattern := patternOf w53 al53

/-- The pattern of `a159.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base53 : Base 53 Φ53 := by decide +kernel

/-- The sequence of the pattern Φ53 is the sequence of the file `a159.txt`. -/
theorem seq53_is_a159 : ∀ l, l < 159 → seq 53 Φ53 l = a159.getD l 0 := by
  decide +kernel

/-! ## m = 55 (order 165) -/

def Φ55 : Pattern := patternOf w55 al55

/-- The pattern of `a165.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base55 : Base 55 Φ55 := by decide +kernel

/-- The sequence of the pattern Φ55 is the sequence of the file `a165.txt`. -/
theorem seq55_is_a165 : ∀ l, l < 165 → seq 55 Φ55 l = a165.getD l 0 := by
  decide +kernel

/-! ## m = 59 (order 177) -/

def Φ59 : Pattern := patternOf w59 al59

/-- The pattern of `a177.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base59 : Base 59 Φ59 := by decide +kernel

/-- The sequence of the pattern Φ59 is the sequence of the file `a177.txt`. -/
theorem seq59_is_a177 : ∀ l, l < 177 → seq 59 Φ59 l = a177.getD l 0 := by
  decide +kernel

/-! ## m = 61 (order 183) -/

def Φ61 : Pattern := patternOf w61 al61

/-- The pattern of `a183.txt` is a base sequence: (P1) to (P6), period 18. -/
theorem base61 : Base 61 Φ61 := by decide +kernel

/-- The sequence of the pattern Φ61 is the sequence of the file `a183.txt`. -/
theorem seq61_is_a183 : ∀ l, l < 183 → seq 61 Φ61 l = a183.getD l 0 := by
  decide +kernel

/-! ## Conclusion of case 1 -/

/-- For every odd m ≥ 47 that is not a multiple of 3, there exists an admissible
sequence of order 3m. -/
theorem exists_admissible (m : Nat) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0) (h47 : 47 ≤ m) :
    ∃ a : Nat → Nat, Admissible m (3 * m) a := by
  have claim : ∀ m0 Φ0, Base m0 Φ0 → m0 ≤ m → (m - m0) % 18 = 0 →
      ∃ a : Nat → Nat, Admissible m (3 * m) a := by
    intro m0 Φ0 hB hle hmod
    obtain ⟨Ψ, hΨ⟩ := iterated_base hB ((m - m0) / 18)
    have e : m0 + 18 * ((m - m0) / 18) = m := by omega
    rw [e] at hΨ
    exact ⟨_, admissible_of_base hΨ⟩
  rcases (by omega : m % 18 = 11 ∨ m % 18 = 13 ∨ m % 18 = 17 ∨ m % 18 = 1 ∨ m % 18 = 5 ∨
      m % 18 = 7) with h | h | h | h | h | h
  · exact claim 47 Φ47 base47 (by omega) (by omega)
  · exact claim 49 Φ49 base49 (by omega) (by omega)
  · exact claim 53 Φ53 base53 (by omega) (by omega)
  · exact claim 55 Φ55 base55 (by omega) (by omega)
  · exact claim 59 Φ59 base59 (by omega) (by omega)
  · exact claim 61 Φ61 base61 (by omega) (by omega)

end Queens.Case1
