/-
# Step 6 — The small values of t (t odd, from 3 to 57)

The article, Section 8: below the base maps (t ≥ 59), the
6t × 6t board is obtained

- by a direct certificate, for eighteen values of t (`DirectCerts.lean`);
- by the product theorem, for eight others: 198 = 18 × 11, 210 = 42 × 5,
  234 = 18 × 13, 270 = 54 × 5, 294 = 42 × 7, 306 = 18 × 17, 330 = 66 × 5,
  342 = 18 × 19;
- for t = 3 and t = 5, by the 18 × 18 and 30 × 30 boards, which the article
  calls "known".

The 18 × 18 and 30 × 30 boards are checked in step 8 (`Board18.lean`,
`Board30.lean`). The statement therefore has no hypothesis.
-/
import Step6_Six.DirectCerts
import Step7_Classical.Product
import Step8_SmallOrders.Board18
import Step8_SmallOrders.Board30

namespace Queens.Six

open DirectCerts in
/-- The values of t that have a direct certificate, and four products
(210 = 42 × 5, 270 = 54 × 5, 294 = 42 × 7, 330 = 66 × 5). -/
theorem direct_and_products (t : Nat)
    (h : Direct t ∨ t = 35 ∨ t = 45 ∨ t = 49 ∨ t = 55) : Colourable (6 * t) := by
  rcases h with h | rfl | rfl | rfl | rfl
  · exact colourable_direct h
  · exact colourable_product (colourable_of_hypD hyp_42) (p := 5) (by decide) (by decide)
  · exact colourable_product (colourable_of_hypD hyp_54) (p := 5) (by decide) (by decide)
  · exact colourable_product (colourable_of_hypD hyp_42) (p := 7) (by decide) (by decide)
  · exact colourable_product (colourable_of_hypD hyp_66) (p := 5) (by decide) (by decide)

/-- The 6t × 6t board is colourable for every odd t from 3 to 57. -/
theorem small_t (t : Nat) (h2 : t % 2 = 1) (h3 : 3 ≤ t) (h57 : t ≤ 57) :
    Colourable (6 * t) := by
  have hcases : t = 3 ∨ t = 5 ∨ t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 ∨ t = 17 ∨ t = 19 ∨
      t = 21 ∨ t = 23 ∨ t = 25 ∨ t = 27 ∨ t = 29 ∨ t = 31 ∨ t = 33 ∨ t = 35 ∨ t = 37 ∨ t = 39 ∨
      t = 41 ∨ t = 43 ∨ t = 45 ∨ t = 47 ∨ t = 49 ∨ t = 51 ∨ t = 53 ∨ t = 55 ∨ t = 57 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact colourable_18
  · exact colourable_30
  · exact direct_and_products 7 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 9 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 11 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 13 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 15 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 17 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 19 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 21 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 23 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 25 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 27 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 29 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 31 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact colourable_product colourable_18 (p := 11) (by decide) (by decide)
  · exact direct_and_products 35 (by omega)
  · exact direct_and_products 37 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact colourable_product colourable_18 (p := 13) (by decide) (by decide)
  · exact direct_and_products 41 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 43 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 45 (by omega)
  · exact direct_and_products 47 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 49 (by omega)
  · exact colourable_product colourable_18 (p := 17) (by decide) (by decide)
  · exact direct_and_products 53 (Or.inl (by unfold DirectCerts.Direct; omega))
  · exact direct_and_products 55 (by omega)
  · exact colourable_product colourable_18 (p := 19) (by decide) (by decide)

end Queens.Six
