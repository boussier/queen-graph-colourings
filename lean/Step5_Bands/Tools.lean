/-
# Step 5 — Tools

Small arithmetic lemmas shared by parts A and B: passing from an equality of
remainders modulo n to an equality between integers. Nothing has to be
reviewed: everything is proved.
-/
import Step4_Odd.Tools

namespace Queens.EvenOrders

/-- δ(l) = δ(l′): the two values b − l differ by a multiple of n. -/
theorem delta_int {n b l b' l' : Nat} (hl : l ≤ n) (hl' : l' ≤ n)
    (h : (b + n - l) % n = (b' + n - l') % n) :
    ∃ K : Int, (b : Int) - l - (b' - l') = n * K := by
  obtain ⟨K, hK⟩ := mod_eq_to_int h
  have c1 : ((b + n - l : Nat) : Int) = b + n - l := by omega
  have c2 : ((b' + n - l' : Nat) : Int) = b' + n - l' := by omega
  rw [c1, c2] at hK
  exact ⟨K, by linarith⟩

/-- σ(l) = σ(l′): the two values b + l differ by a multiple of n. -/
theorem sigma_int {n b l b' l' : Nat} (h : (b + l) % n = (b' + l') % n) :
    ∃ K : Int, (b : Int) + l - (b' + l') = n * K := by
  obtain ⟨K, hK⟩ := mod_eq_to_int h
  push_cast at hK
  exact ⟨K, by linarith⟩

/-- δ(l) = v. -/
theorem delta_val {n b l v : Nat} (hl : l ≤ n) (hv : v < n) (h : (b + n - l) % n = v) :
    ∃ K : Int, (b : Int) - l - v = n * K := by
  have h' : (b + n - l) % n = v % n := by rw [h, Nat.mod_eq_of_lt hv]
  obtain ⟨K, hK⟩ := mod_eq_to_int h'
  have c1 : ((b + n - l : Nat) : Int) = b + n - l := by omega
  rw [c1] at hK
  exact ⟨K - 1, by linarith⟩

/-- σ(l) = v. -/
theorem sigma_val {n b l v : Nat} (hv : v < n) (h : (b + l) % n = v) :
    ∃ K : Int, (b : Int) + l - v = n * K := by
  have h' : (b + l) % n = v % n := by rw [h, Nat.mod_eq_of_lt hv]
  obtain ⟨K, hK⟩ := mod_eq_to_int h'
  push_cast at hK
  exact ⟨K, by linarith⟩

end Queens.EvenOrders
