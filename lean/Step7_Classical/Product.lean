/-
# Step 7 — The product theorem

> If the n × n board is colourable and if p is a multiple of neither 2 nor 3,
> then the np × np board is colourable.

This is the "product theorem" of the 2006 note, which the article (Section 8)
uses for a few multiples of 6 (198 = 18 × 11, 210 = 42 × 5, …).

The construction: we cut the np × np board into n × n blocks of p × p cells.
The cell (i, j) is in the block (i div p, j div p), at the place
(i mod p, j mod p); it receives the pair

    (colour of the block in the n × n board,  classical colour c + 2l of the place),

written as a single number between 0 and np − 1. This works because the
classical colouring remains a colouring when the diagonals "wrap around"
the p × p board.

To be reviewed: the definition `productColour` and the two statements at the end. This
file uses only Lean itself (not Mathlib).
-/
import Step7_Classical.Theorem

namespace Queens

/-! ## 1. The classical colouring, with wrapped diagonals -/

/-- In the p × p board, two cells of the same classical colour that are in
the same row, the same column, or on the same diagonal *modulo p*, are the
same cell. -/
theorem classical_toric {p i j i' j' : Nat} (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0)
    (hi : i < p) (hj : j < p) (hi' : i' < p) (hj' : j' < p)
    (hE : (j + 2 * i) % p = (j' + 2 * i') % p)
    (hV : i = i' ∨ j = j' ∨ (i + j') % p = (i' + j) % p ∨ (i + j) % p = (i' + j') % p) :
    i = i' ∧ j = j' := by
  have c := mod_eq_case3 (by omega) (by omega) hE
  rcases hV with h | h | h | h
  · omega
  · omega
  · have d := mod_eq_case3 (by omega) (by omega) h
    omega
  · have d := mod_eq_case3 (by omega) (by omega) h
    omega

/-! ## 2. Two lemmas about division -/

/-- F·p + r < n·p when F < n and r < p. -/
theorem bound_product {F n p r : Nat} (hF : F < n) (hr : r < p) : F * p + r < n * p := by
  have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hF)
  rw [Nat.succ_mul] at h
  omega

/-- The expression F·p + r, with r < p, is unique. -/
theorem unique_writing {p F r F' r' : Nat} (hr : r < p) (hr' : r' < p)
    (h : F * p + r = F' * p + r') : F = F' ∧ r = r' := by
  have e : r = r' := by
    have h' := congrArg (· % p) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'] at h'
    exact h'
  subst e
  have hp : 0 < p := by omega
  have hm : F * p = F' * p := by omega
  exact ⟨Nat.eq_of_mul_eq_mul_right hp hm, rfl⟩

/-! ## 3. The construction -/

/-- The product colouring: colour of the block, then classical colour of the place
within the block. -/
def productColour (n p : Nat) (f : Fin n → Fin n → Fin n) (hp : 0 < p)
    (l c : Fin (n * p)) : Fin (n * p) :=
  ⟨(f ⟨l.val / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq l.isLt (Nat.mul_comm n p))⟩
      ⟨c.val / p, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq c.isLt (Nat.mul_comm n p))⟩).val * p
    + (c.val % p + 2 * (l.val % p)) % p,
   bound_product (Fin.isLt _) (Nat.mod_lt _ hp)⟩

/-! ## 4. The theorem -/

/-- If two cells of the large board attack each other and are at the same place in
their blocks, then the two blocks attack each other in the n × n board. -/
theorem blocks_attack {p I J I' J' x y : Nat} (hp : 0 < p)
    (hV : attack (p * I + x) (p * J + y) (p * I' + x) (p * J' + y)) :
    attack I J I' J' := by
  unfold attack at *
  have k : ∀ A B : Nat, p * A = p * B → A = B := fun A B h => Nat.eq_of_mul_eq_mul_left hp h
  refine ⟨?_, ?_⟩
  · rcases hV.1 with h | h
    · left; intro e; apply h; rw [e]
    · right; intro e; apply h; rw [e]
  · rcases hV.2 with h | h | h | h
    · left; exact k _ _ (by omega)
    · right; left; exact k _ _ (by omega)
    · right; right; left
      apply k; rw [Nat.mul_add, Nat.mul_add]; omega
    · right; right; right
      apply k; rw [Nat.mul_add, Nat.mul_add]; omega

/-- **Product theorem.** If `f` is a colouring of the n × n board and if p
is a multiple of neither 2 nor 3, `productColour` is a colouring of the
np × np board. -/
theorem product_is_colouring {n p : Nat} {f : Fin n → Fin n → Fin n}
    (hf : IsColouring n n f) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    IsColouring (n * p) (n * p) (productColour n p f (by omega)) := by
  intro l c l' c' hV hE
  have hp : 0 < p := by omega
  have hE' := congrArg Fin.val hE
  simp only [productColour] at hE'
  obtain ⟨eF, er⟩ := unique_writing (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) hE'
  -- the places within the blocks are the same
  have same_place : l.val % p = l'.val % p ∧ c.val % p = c'.val % p := by
    apply classical_toric h2 h3 (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) (Nat.mod_lt _ hp)
      (Nat.mod_lt _ hp) er
    have hV' := hV
    unfold attack at hV'
    rcases hV'.2 with h | h | h | h
    · left; rw [h]
    · right; left; rw [h]
    · right; right; left
      have := congrArg (fun x => x % p) h
      rw [Nat.add_mod, Nat.add_mod l'.val] at this
      exact this
    · right; right; right
      have := congrArg (fun x => x % p) h
      rw [Nat.add_mod, Nat.add_mod l'.val] at this
      exact this
  -- hence the two blocks attack each other
  have dl := Nat.div_add_mod l.val p
  have dc := Nat.div_add_mod c.val p
  have dl' := Nat.div_add_mod l'.val p
  have dc' := Nat.div_add_mod c'.val p
  rw [← same_place.1] at dl'
  rw [← same_place.2] at dc'
  have hV2 : attack (p * (l.val / p) + l.val % p) (p * (c.val / p) + c.val % p)
      (p * (l'.val / p) + l.val % p) (p * (c'.val / p) + c.val % p) := by
    rw [dl, dc, dl', dc']; exact hV
  have hP := blocks_attack hp hV2
  -- and they have the same colour in the n × n board: contradiction
  exact hf _ _ _ _ hP (Fin.ext eF)

/-- **Corollary.** If the n × n board is colourable and if p is a multiple
of neither 2 nor 3, the np × np board is colourable. -/
theorem colourable_product {n p : Nat} (hn : Colourable n) (h2 : p % 2 = 1) (h3 : p % 3 ≠ 0) :
    Colourable (n * p) := by
  obtain ⟨f, hf⟩ := hn
  exact ⟨_, product_is_colouring hf h2 h3⟩

#print axioms colourable_product

end Queens
