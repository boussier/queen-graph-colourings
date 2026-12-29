/-
# Step 10 — The direct certificates (multiples of 12)

A map satisfying the hypotheses of Proposition D is given in
`data/s<n>.txt` for n = 48, 72, 96, 108, 144, 192, 216, 288, 324, 384,
432 (the multiples of 12 below 576 that are not obtained otherwise), for
the four "base maps" 576, 600, 612, 624, and for 648.

Lean checks this by computation (`Step6_Six/Certificate.lean`), and
Proposition D gives the colouring.

There is nothing to review here: it is computed.
-/
import Step6_Six.Theorem
import Step6_Six.Certificate
import Step10_Twelve.DirectData

namespace Queens.Six.EvenT.DirectCerts

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_48 : HypD 8 48 (seqOf s48) :=
  hypD_of_certificate (iA := tableOf iA48) (iD := tableOf iD48) (iS := tableOf iS48)
    (by decide +kernel)

theorem colourable_48 : Colourable 48 := colourable_of_hypD hyp_48

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_72 : HypD 12 72 (seqOf s72) :=
  hypD_of_certificate (iA := tableOf iA72) (iD := tableOf iD72) (iS := tableOf iS72)
    (by decide +kernel)

theorem colourable_72 : Colourable 72 := colourable_of_hypD hyp_72

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_96 : HypD 16 96 (seqOf s96) :=
  hypD_of_certificate (iA := tableOf iA96) (iD := tableOf iD96) (iS := tableOf iS96)
    (by decide +kernel)

theorem colourable_96 : Colourable 96 := colourable_of_hypD hyp_96

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_108 : HypD 18 108 (seqOf s108) :=
  hypD_of_certificate (iA := tableOf iA108) (iD := tableOf iD108) (iS := tableOf iS108)
    (by decide +kernel)

theorem colourable_108 : Colourable 108 := colourable_of_hypD hyp_108

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_144 : HypD 24 144 (seqOf s144) :=
  hypD_of_certificate (iA := tableOf iA144) (iD := tableOf iD144) (iS := tableOf iS144)
    (by decide +kernel)

theorem colourable_144 : Colourable 144 := colourable_of_hypD hyp_144

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_192 : HypD 32 192 (seqOf s192) :=
  hypD_of_certificate (iA := tableOf iA192) (iD := tableOf iD192) (iS := tableOf iS192)
    (by decide +kernel)

theorem colourable_192 : Colourable 192 := colourable_of_hypD hyp_192

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_216 : HypD 36 216 (seqOf s216) :=
  hypD_of_certificate (iA := tableOf iA216) (iD := tableOf iD216) (iS := tableOf iS216)
    (by decide +kernel)

theorem colourable_216 : Colourable 216 := colourable_of_hypD hyp_216

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_288 : HypD 48 288 (seqOf s288) :=
  hypD_of_certificate (iA := tableOf iA288) (iD := tableOf iD288) (iS := tableOf iS288)
    (by decide +kernel)

theorem colourable_288 : Colourable 288 := colourable_of_hypD hyp_288

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_324 : HypD 54 324 (seqOf s324) :=
  hypD_of_certificate (iA := tableOf iA324) (iD := tableOf iD324) (iS := tableOf iS324)
    (by decide +kernel)

theorem colourable_324 : Colourable 324 := colourable_of_hypD hyp_324

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_384 : HypD 64 384 (seqOf s384) :=
  hypD_of_certificate (iA := tableOf iA384) (iD := tableOf iD384) (iS := tableOf iS384)
    (by decide +kernel)

theorem colourable_384 : Colourable 384 := colourable_of_hypD hyp_384

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_432 : HypD 72 432 (seqOf s432) :=
  hypD_of_certificate (iA := tableOf iA432) (iD := tableOf iD432) (iS := tableOf iS432)
    (by decide +kernel)

theorem colourable_432 : Colourable 432 := colourable_of_hypD hyp_432

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_576 : HypD 96 576 (seqOf s576) :=
  hypD_of_certificate (iA := tableOf iA576) (iD := tableOf iD576) (iS := tableOf iS576)
    (by decide +kernel)

theorem colourable_576 : Colourable 576 := colourable_of_hypD hyp_576

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_600 : HypD 100 600 (seqOf s600) :=
  hypD_of_certificate (iA := tableOf iA600) (iD := tableOf iD600) (iS := tableOf iS600)
    (by decide +kernel)

theorem colourable_600 : Colourable 600 := colourable_of_hypD hyp_600

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_612 : HypD 102 612 (seqOf s612) :=
  hypD_of_certificate (iA := tableOf iA612) (iD := tableOf iD612) (iS := tableOf iS612)
    (by decide +kernel)

theorem colourable_612 : Colourable 612 := colourable_of_hypD hyp_612

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_624 : HypD 104 624 (seqOf s624) :=
  hypD_of_certificate (iA := tableOf iA624) (iD := tableOf iD624) (iS := tableOf iS624)
    (by decide +kernel)

theorem colourable_624 : Colourable 624 := colourable_of_hypD hyp_624

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem hyp_648 : HypD 108 648 (seqOf s648) :=
  hypD_of_certificate (iA := tableOf iA648) (iD := tableOf iD648) (iS := tableOf iS648)
    (by decide +kernel)

theorem colourable_648 : Colourable 648 := colourable_of_hypD hyp_648

/-! ## What the result rests on

We expect only the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`), and neither `sorryAx` (a proof with holes)
nor `Lean.ofReduceBool` (trust in the compiler).
-/

#print axioms colourable_576
#print axioms colourable_600
#print axioms colourable_612
#print axioms colourable_624

end Queens.Six.EvenT.DirectCerts
