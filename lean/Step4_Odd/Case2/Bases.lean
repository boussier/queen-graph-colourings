/-
# Step 4, case 2 — The two base sequences, and the conclusion of case 2

Lean checks by computation that the patterns of the sequences `a99.txt` (k = 11) and
`a117.txt` (k = 13) are base sequences: conditions (P1′) to (P6′) and
period 4 in the middle. It also checks that the sequence of each pattern is indeed,
term by term, the sequence of the file.

Conclusion: for every odd k ≥ 11, there exists an admissible sequence of order 9k.
-/
import Step4_Odd.Case2.Insertion
import Step4_Odd.Case2.BaseData

namespace Queens.Case2

/-- The pattern stored in two lists: the site (y, v) is at index 9y + v. -/
def patternOf (W T : List Int) : Pattern where
  w y v := W.getD (9 * y + v) 0
  t y v := T.getD (9 * y + v) 0

def Φ11 : Pattern := patternOf w11 t11
def Φ13 : Pattern := patternOf w13 t13

/-! ## k = 11 (order 99) -/

/-- The pattern of `a99.txt` is a base sequence: (P1′) to (P6′), period 4. -/
theorem base11 : Base 11 Φ11 := by decide +kernel

/-- The sequence of the pattern Φ11 is the sequence of the file `a99.txt`. -/
theorem seq11_is_a99 : ∀ l, l < 99 → seq 11 Φ11 l = a99.getD l 0 := by decide +kernel

/-! ## k = 13 (order 117) -/

/-- The pattern of `a117.txt` is a base sequence: (P1′) to (P6′), period 4. -/
theorem base13 : Base 13 Φ13 := by decide +kernel

/-- The sequence of the pattern Φ13 is the sequence of the file `a117.txt`. -/
theorem seq13_is_a117 : ∀ l, l < 117 → seq 13 Φ13 l = a117.getD l 0 := by decide +kernel

/-! ## Conclusion of case 2 -/

/-- For every odd k ≥ 11, there exists an admissible sequence of order 9k
(with W = 3k). -/
theorem exists_admissible (k : Nat) (h2 : k % 2 = 1) (h11 : 11 ≤ k) :
    ∃ a : Nat → Nat, Admissible (3 * k) (9 * k) a := by
  rcases (by omega : k % 4 = 3 ∨ k % 4 = 1) with h | h
  · obtain ⟨Ψ, hΨ⟩ := iterated_base base11 ((k - 11) / 4)
    have e : 11 + 4 * ((k - 11) / 4) = k := by omega
    rw [e] at hΨ
    exact ⟨_, admissible_of_base hΨ⟩
  · obtain ⟨Ψ, hΨ⟩ := iterated_base base13 ((k - 13) / 4)
    have e : 13 + 4 * ((k - 13) / 4) = k := by omega
    rw [e] at hΨ
    exact ⟨_, admissible_of_base hΨ⟩

end Queens.Case2
