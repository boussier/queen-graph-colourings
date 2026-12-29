/-
# Step 3 — The theorem applied: the 20 × 20 and 22 × 22 boards

A theorem whose hypotheses were never satisfied would be true,
but empty. This file shows that this is not the case.

1. The band of order 20 of `known_bands.txt` is suitable, in the exact sense
   of `Statement.lean`: the 20 × 20 board is colourable. And the board constructed
   is, cell for cell, that of `queens20.sol`.
2. Likewise for 22, where h = 11 is odd: one class is its own associated class.
3. A band is not always suitable, and an arbitrary sequence is not
   a band.
-/
import Step0_Definitions.Verification
import Step3_Even.Theorem
import Step3_Even.Compute
import Step3_Even.CertData

namespace Queens.EvenOrders

/-- A list b(1), …, b(n−2) viewed as a function: `entry s l` is b(l). -/
def entry (s : List Nat) (l : Nat) : Nat := s.getD (l - 1) 0

/-- A choice of options written as a list: class 0, class 1, … -/
def pick (s : List Bool) (t : Nat) : Bool := s.getD t false

/-! ## 1. The 20 × 20 board -/

def b20 : Nat → Nat := entry list20

/-- The band of order 20 is suitable. Lean checks the hypotheses by
computation, on 18 numbers. -/
theorem band20_suitable : Suitable 20 b20 := by decide +kernel

/-- The 20 × 20 board is colourable: it is the smallest even order to which
the proposition applies. -/
theorem colourable_20 : Colourable 20 :=
  colourable_of_suitable band20_suitable

/-- The free classes of the band of order 20 are the classes 1 to 6. -/
example : ∀ t, t < 10 → (FreeClass 20 b20 t ↔ 1 ≤ t ∧ t ≤ 6) := by decide +kernel

/-- The choice of options of the file `queens20.sol`: option A for the classes
1 to 5. -/
def T20 : Nat → Bool :=
  pick [false, true, true, true, true, true, false, false, false, false]

theorem T20_valid : ValidChoice 20 b20 T20 := by decide +kernel

/-- The board constructed by the proposition from `b20` and `T20` is
exactly that of `queens20.sol`: in each of the 400 cells, the colour
constructed is the number in the file, the colour 0 being written 20. -/
theorem board20_matches_file :
    ∀ l c : Fin 20,
      (board 20 b20 T20 (by decide) l c).val = (table20.getD l []).getD c 0 % 20 := by
  decide +kernel

/-- Direct check, without going through the proposition: the checker of
step 0 accepts this board. -/
example : check (board 20 b20 T20 (by decide)) = true := by decide +kernel

/-- The classes 5 and 6 are associated and both free: option A may also
be given to both. This is another valid choice, hence another
colouring, which the article does not consider (see `lean/README.md`). -/
def T20' : Nat → Bool :=
  pick [false, true, true, true, true, true, true, false, false, false]

example : associated 20 5 = 6 := by decide
example : ValidChoice 20 b20 T20' := by decide +kernel
example : check (board 20 b20 T20' (by decide)) = true := by decide +kernel

/-! ## 2. The 22 × 22 board: h odd -/

def b22 : Nat → Nat := entry list22

theorem band22_suitable : Suitable 22 b22 := by decide +kernel

theorem colourable_22 : Colourable 22 :=
  colourable_of_suitable band22_suitable

/-- The class 6 is its own associated class (2 × 6 = 12 = 1 modulo 11): it must
be free, and it is. -/
example : associated 22 6 = 6 ∧ FreeClass 22 b22 6 := by decide +kernel

def T22 : Nat → Bool :=
  pick [true, false, false, false, false, false, true, true, true, true, true]

theorem T22_valid : ValidChoice 22 b22 T22 := by decide +kernel

theorem board22_matches_file :
    ∀ l c : Fin 22,
      (board 22 b22 T22 (by decide) l c).val = (table22.getD l []).getD c 0 % 22 := by
  decide +kernel

/-! ## 3. The hypotheses are not always true -/

/-- A band of order 8: 1, 4, 6, 0, 2, 5. -/
def b8 : Nat → Nat := entry [1, 4, 6, 0, 2, 5]

/-- It is a band, but it is not suitable. (The article, Section 6: four
bands of order 8, none of them suitable.) -/
example : Band 8 b8 ∧ ¬ Suitable 8 b8 := by decide +kernel

/-- An arbitrary sequence is not a band. -/
example : ¬ Band 20 (fun l => l) := by decide +kernel

/-- A wrong choice of options is rejected: option A everywhere. -/
example : ¬ ValidChoice 20 b20 (fun _ => true) := by decide +kernel

/-! ## 4. Why the hypothesis n ≥ 4

For n = 2 the band has no row: (P1), (P2) and "the class 0 is
free" are true for any function `b`. But the 2 × 2 board
is not colourable (step 0, `Examples.lean`). Without the hypothesis n ≥ 4, the
proposition would therefore be false.
-/

example : ∀ b : Nat → Nat, FreeClass 2 b 0 :=
  fun _ => ⟨fun l h1 h2 => by omega, fun l h1 h2 => by omega⟩

end Queens.EvenOrders
