/-
# Step 0 — Elementary properties of the definitions

Small facts about the definitions of `Colouring.lean`, proved once and for
all and used by the following steps.
-/
import Step0_Definitions.Colouring

namespace Queens

/-- The relation is symmetric: if one cell attacks the other, the other attacks it. -/
theorem attack_symmetric {l c l' c' : Nat} (h : attack l c l' c') :
    attack l' c' l c := by
  unfold attack at *
  omega

end Queens
