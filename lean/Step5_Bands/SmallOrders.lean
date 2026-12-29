/-
# Step 5 — The small orders

The 34 even orders, not multiples of 3, that the insertion of periods does
not reach (from 20 to 158) each have a band, given in `data/small/`. Lean
checks by computation, on the definitions of step 3 and of Lemma S, that each
of them is a band of type I or II; Lemma S then says that it is suitable.

Nothing has to be reviewed here: it is computed.
-/
import Step3_Even.Compute
import Step5_Bands.LemmaS
import Step5_Bands.SmallData

namespace Queens.EvenOrders

/-- A list b(1), …, b(n−2) seen as a function: `seqOf s l` is b(l). -/
def seqOf (s : List Nat) (l : Nat) : Nat := s.getD (l - 1) 0

namespace Small

theorem band_20 : Band 20 (seqOf e20) ∧ (TypeI 20 (seqOf e20) ∨ TypeII 20 (seqOf e20)) := by
  decide +kernel

theorem band_22 : Band 22 (seqOf e22) ∧ (TypeI 22 (seqOf e22) ∨ TypeII 22 (seqOf e22)) := by
  decide +kernel

theorem band_26 : Band 26 (seqOf e26) ∧ (TypeI 26 (seqOf e26) ∨ TypeII 26 (seqOf e26)) := by
  decide +kernel

theorem band_28 : Band 28 (seqOf e28) ∧ (TypeI 28 (seqOf e28) ∨ TypeII 28 (seqOf e28)) := by
  decide +kernel

theorem band_32 : Band 32 (seqOf e32) ∧ (TypeI 32 (seqOf e32) ∨ TypeII 32 (seqOf e32)) := by
  decide +kernel

theorem band_34 : Band 34 (seqOf e34) ∧ (TypeI 34 (seqOf e34) ∨ TypeII 34 (seqOf e34)) := by
  decide +kernel

theorem band_38 : Band 38 (seqOf e38) ∧ (TypeI 38 (seqOf e38) ∨ TypeII 38 (seqOf e38)) := by
  decide +kernel

theorem band_40 : Band 40 (seqOf e40) ∧ (TypeI 40 (seqOf e40) ∨ TypeII 40 (seqOf e40)) := by
  decide +kernel

theorem band_44 : Band 44 (seqOf e44) ∧ (TypeI 44 (seqOf e44) ∨ TypeII 44 (seqOf e44)) := by
  decide +kernel

theorem band_46 : Band 46 (seqOf e46) ∧ (TypeI 46 (seqOf e46) ∨ TypeII 46 (seqOf e46)) := by
  decide +kernel

theorem band_50 : Band 50 (seqOf e50) ∧ (TypeI 50 (seqOf e50) ∨ TypeII 50 (seqOf e50)) := by
  decide +kernel

theorem band_52 : Band 52 (seqOf e52) ∧ (TypeI 52 (seqOf e52) ∨ TypeII 52 (seqOf e52)) := by
  decide +kernel

theorem band_56 : Band 56 (seqOf e56) ∧ (TypeI 56 (seqOf e56) ∨ TypeII 56 (seqOf e56)) := by
  decide +kernel

theorem band_58 : Band 58 (seqOf e58) ∧ (TypeI 58 (seqOf e58) ∨ TypeII 58 (seqOf e58)) := by
  decide +kernel

theorem band_62 : Band 62 (seqOf e62) ∧ (TypeI 62 (seqOf e62) ∨ TypeII 62 (seqOf e62)) := by
  decide +kernel

theorem band_64 : Band 64 (seqOf e64) ∧ (TypeI 64 (seqOf e64) ∨ TypeII 64 (seqOf e64)) := by
  decide +kernel

theorem band_68 : Band 68 (seqOf e68) ∧ (TypeI 68 (seqOf e68) ∨ TypeII 68 (seqOf e68)) := by
  decide +kernel

theorem band_70 : Band 70 (seqOf e70) ∧ (TypeI 70 (seqOf e70) ∨ TypeII 70 (seqOf e70)) := by
  decide +kernel

theorem band_74 : Band 74 (seqOf e74) ∧ (TypeI 74 (seqOf e74) ∨ TypeII 74 (seqOf e74)) := by
  decide +kernel

theorem band_80 : Band 80 (seqOf e80) ∧ (TypeI 80 (seqOf e80) ∨ TypeII 80 (seqOf e80)) := by
  decide +kernel

theorem band_82 : Band 82 (seqOf e82) ∧ (TypeI 82 (seqOf e82) ∨ TypeII 82 (seqOf e82)) := by
  decide +kernel

theorem band_86 : Band 86 (seqOf e86) ∧ (TypeI 86 (seqOf e86) ∨ TypeII 86 (seqOf e86)) := by
  decide +kernel

theorem band_94 : Band 94 (seqOf e94) ∧ (TypeI 94 (seqOf e94) ∨ TypeII 94 (seqOf e94)) := by
  decide +kernel

theorem band_98 : Band 98 (seqOf e98) ∧ (TypeI 98 (seqOf e98) ∨ TypeII 98 (seqOf e98)) := by
  decide +kernel

theorem band_106 : Band 106 (seqOf e106) ∧ (TypeI 106 (seqOf e106) ∨ TypeII 106 (seqOf e106)) := by
  decide +kernel

theorem band_110 : Band 110 (seqOf e110) ∧ (TypeI 110 (seqOf e110) ∨ TypeII 110 (seqOf e110)) := by
  decide +kernel

theorem band_118 : Band 118 (seqOf e118) ∧ (TypeI 118 (seqOf e118) ∨ TypeII 118 (seqOf e118)) := by
  decide +kernel

theorem band_122 : Band 122 (seqOf e122) ∧ (TypeI 122 (seqOf e122) ∨ TypeII 122 (seqOf e122)) := by
  decide +kernel

theorem band_130 : Band 130 (seqOf e130) ∧ (TypeI 130 (seqOf e130) ∨ TypeII 130 (seqOf e130)) := by
  decide +kernel

theorem band_134 : Band 134 (seqOf e134) ∧ (TypeI 134 (seqOf e134) ∨ TypeII 134 (seqOf e134)) := by
  decide +kernel

theorem band_142 : Band 142 (seqOf e142) ∧ (TypeI 142 (seqOf e142) ∨ TypeII 142 (seqOf e142)) := by
  decide +kernel

theorem band_146 : Band 146 (seqOf e146) ∧ (TypeI 146 (seqOf e146) ∨ TypeII 146 (seqOf e146)) := by
  decide +kernel

theorem band_154 : Band 154 (seqOf e154) ∧ (TypeI 154 (seqOf e154) ∨ TypeII 154 (seqOf e154)) := by
  decide +kernel

theorem band_158 : Band 158 (seqOf e158) ∧ (TypeI 158 (seqOf e158) ∨ TypeII 158 (seqOf e158)) := by
  decide +kernel

/-- The 34 small orders. -/
def SmallOrder (n : Nat) : Prop :=
  n = 20 ∨ n = 22 ∨ n = 26 ∨ n = 28 ∨ n = 32 ∨ n = 34 ∨ n = 38 ∨ n = 40 ∨ n = 44 ∨ n = 46 ∨ n = 50 ∨ n = 52 ∨ n = 56 ∨ n = 58 ∨ n = 62 ∨
  n = 64 ∨ n = 68 ∨ n = 70 ∨ n = 74 ∨ n = 80 ∨ n = 82 ∨ n = 86 ∨ n = 94 ∨ n = 98 ∨ n = 106 ∨ n = 110 ∨
  n = 118 ∨ n = 122 ∨ n = 130 ∨ n = 134 ∨ n = 142 ∨ n = 146 ∨ n = 154 ∨ n = 158

/-- Each of the 34 small orders has a suitable band. -/
theorem suitable_small {n : Nat} (h : SmallOrder n) : ∃ b : Nat → Nat, Suitable n b := by
  unfold SmallOrder at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, lemma_S band_20.1 band_20.2⟩
  · exact ⟨_, lemma_S band_22.1 band_22.2⟩
  · exact ⟨_, lemma_S band_26.1 band_26.2⟩
  · exact ⟨_, lemma_S band_28.1 band_28.2⟩
  · exact ⟨_, lemma_S band_32.1 band_32.2⟩
  · exact ⟨_, lemma_S band_34.1 band_34.2⟩
  · exact ⟨_, lemma_S band_38.1 band_38.2⟩
  · exact ⟨_, lemma_S band_40.1 band_40.2⟩
  · exact ⟨_, lemma_S band_44.1 band_44.2⟩
  · exact ⟨_, lemma_S band_46.1 band_46.2⟩
  · exact ⟨_, lemma_S band_50.1 band_50.2⟩
  · exact ⟨_, lemma_S band_52.1 band_52.2⟩
  · exact ⟨_, lemma_S band_56.1 band_56.2⟩
  · exact ⟨_, lemma_S band_58.1 band_58.2⟩
  · exact ⟨_, lemma_S band_62.1 band_62.2⟩
  · exact ⟨_, lemma_S band_64.1 band_64.2⟩
  · exact ⟨_, lemma_S band_68.1 band_68.2⟩
  · exact ⟨_, lemma_S band_70.1 band_70.2⟩
  · exact ⟨_, lemma_S band_74.1 band_74.2⟩
  · exact ⟨_, lemma_S band_80.1 band_80.2⟩
  · exact ⟨_, lemma_S band_82.1 band_82.2⟩
  · exact ⟨_, lemma_S band_86.1 band_86.2⟩
  · exact ⟨_, lemma_S band_94.1 band_94.2⟩
  · exact ⟨_, lemma_S band_98.1 band_98.2⟩
  · exact ⟨_, lemma_S band_106.1 band_106.2⟩
  · exact ⟨_, lemma_S band_110.1 band_110.2⟩
  · exact ⟨_, lemma_S band_118.1 band_118.2⟩
  · exact ⟨_, lemma_S band_122.1 band_122.2⟩
  · exact ⟨_, lemma_S band_130.1 band_130.2⟩
  · exact ⟨_, lemma_S band_134.1 band_134.2⟩
  · exact ⟨_, lemma_S band_142.1 band_142.2⟩
  · exact ⟨_, lemma_S band_146.1 band_146.2⟩
  · exact ⟨_, lemma_S band_154.1 band_154.2⟩
  · exact ⟨_, lemma_S band_158.1 band_158.2⟩

end Small

end Queens.EvenOrders
