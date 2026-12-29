/-
# Step 6 — The direct certificates

The article, Section 8: a map satisfying the hypotheses of
Proposition D is given in `data/s<6t>.txt`

- for t = 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 37, 41, 43, 47
  and 53 (the "direct certificates" of the small values of t);
- for t = 59, 61, 63, 65, 67, 69, 71, 73, 77, 79, 83, 85, 89 and 91 (the
  fourteen "base maps").

Lean checks this by computation (`Certificate.lean`), and Proposition D gives
the colouring.

Nothing here needs to be reviewed: it is computed.
-/
import Step6_Six.Theorem
import Step6_Six.Certificate
import Step6_Six.DirectData

namespace Queens.Six.DirectCerts

theorem hyp_42 : HypD 7 42 (seqOf s42) :=
  hypD_of_certificate (iA := tableOf iA42) (iD := tableOf iD42) (iS := tableOf iS42)
    (by decide +kernel)

theorem hyp_54 : HypD 9 54 (seqOf s54) :=
  hypD_of_certificate (iA := tableOf iA54) (iD := tableOf iD54) (iS := tableOf iS54)
    (by decide +kernel)

theorem hyp_66 : HypD 11 66 (seqOf s66) :=
  hypD_of_certificate (iA := tableOf iA66) (iD := tableOf iD66) (iS := tableOf iS66)
    (by decide +kernel)

theorem hyp_78 : HypD 13 78 (seqOf s78) :=
  hypD_of_certificate (iA := tableOf iA78) (iD := tableOf iD78) (iS := tableOf iS78)
    (by decide +kernel)

theorem hyp_90 : HypD 15 90 (seqOf s90) :=
  hypD_of_certificate (iA := tableOf iA90) (iD := tableOf iD90) (iS := tableOf iS90)
    (by decide +kernel)

theorem hyp_102 : HypD 17 102 (seqOf s102) :=
  hypD_of_certificate (iA := tableOf iA102) (iD := tableOf iD102) (iS := tableOf iS102)
    (by decide +kernel)

theorem hyp_114 : HypD 19 114 (seqOf s114) :=
  hypD_of_certificate (iA := tableOf iA114) (iD := tableOf iD114) (iS := tableOf iS114)
    (by decide +kernel)

theorem hyp_126 : HypD 21 126 (seqOf s126) :=
  hypD_of_certificate (iA := tableOf iA126) (iD := tableOf iD126) (iS := tableOf iS126)
    (by decide +kernel)

theorem hyp_138 : HypD 23 138 (seqOf s138) :=
  hypD_of_certificate (iA := tableOf iA138) (iD := tableOf iD138) (iS := tableOf iS138)
    (by decide +kernel)

theorem hyp_150 : HypD 25 150 (seqOf s150) :=
  hypD_of_certificate (iA := tableOf iA150) (iD := tableOf iD150) (iS := tableOf iS150)
    (by decide +kernel)

theorem hyp_162 : HypD 27 162 (seqOf s162) :=
  hypD_of_certificate (iA := tableOf iA162) (iD := tableOf iD162) (iS := tableOf iS162)
    (by decide +kernel)

theorem hyp_174 : HypD 29 174 (seqOf s174) :=
  hypD_of_certificate (iA := tableOf iA174) (iD := tableOf iD174) (iS := tableOf iS174)
    (by decide +kernel)

theorem hyp_186 : HypD 31 186 (seqOf s186) :=
  hypD_of_certificate (iA := tableOf iA186) (iD := tableOf iD186) (iS := tableOf iS186)
    (by decide +kernel)

theorem hyp_222 : HypD 37 222 (seqOf s222) :=
  hypD_of_certificate (iA := tableOf iA222) (iD := tableOf iD222) (iS := tableOf iS222)
    (by decide +kernel)

theorem hyp_246 : HypD 41 246 (seqOf s246) :=
  hypD_of_certificate (iA := tableOf iA246) (iD := tableOf iD246) (iS := tableOf iS246)
    (by decide +kernel)

theorem hyp_258 : HypD 43 258 (seqOf s258) :=
  hypD_of_certificate (iA := tableOf iA258) (iD := tableOf iD258) (iS := tableOf iS258)
    (by decide +kernel)

theorem hyp_282 : HypD 47 282 (seqOf s282) :=
  hypD_of_certificate (iA := tableOf iA282) (iD := tableOf iD282) (iS := tableOf iS282)
    (by decide +kernel)

theorem hyp_318 : HypD 53 318 (seqOf s318) :=
  hypD_of_certificate (iA := tableOf iA318) (iD := tableOf iD318) (iS := tableOf iS318)
    (by decide +kernel)

theorem hyp_354 : HypD 59 354 (seqOf s354) :=
  hypD_of_certificate (iA := tableOf iA354) (iD := tableOf iD354) (iS := tableOf iS354)
    (by decide +kernel)

theorem hyp_366 : HypD 61 366 (seqOf s366) :=
  hypD_of_certificate (iA := tableOf iA366) (iD := tableOf iD366) (iS := tableOf iS366)
    (by decide +kernel)

theorem hyp_378 : HypD 63 378 (seqOf s378) :=
  hypD_of_certificate (iA := tableOf iA378) (iD := tableOf iD378) (iS := tableOf iS378)
    (by decide +kernel)

theorem hyp_390 : HypD 65 390 (seqOf s390) :=
  hypD_of_certificate (iA := tableOf iA390) (iD := tableOf iD390) (iS := tableOf iS390)
    (by decide +kernel)

theorem hyp_402 : HypD 67 402 (seqOf s402) :=
  hypD_of_certificate (iA := tableOf iA402) (iD := tableOf iD402) (iS := tableOf iS402)
    (by decide +kernel)

theorem hyp_414 : HypD 69 414 (seqOf s414) :=
  hypD_of_certificate (iA := tableOf iA414) (iD := tableOf iD414) (iS := tableOf iS414)
    (by decide +kernel)

theorem hyp_426 : HypD 71 426 (seqOf s426) :=
  hypD_of_certificate (iA := tableOf iA426) (iD := tableOf iD426) (iS := tableOf iS426)
    (by decide +kernel)

theorem hyp_438 : HypD 73 438 (seqOf s438) :=
  hypD_of_certificate (iA := tableOf iA438) (iD := tableOf iD438) (iS := tableOf iS438)
    (by decide +kernel)

theorem hyp_462 : HypD 77 462 (seqOf s462) :=
  hypD_of_certificate (iA := tableOf iA462) (iD := tableOf iD462) (iS := tableOf iS462)
    (by decide +kernel)

theorem hyp_474 : HypD 79 474 (seqOf s474) :=
  hypD_of_certificate (iA := tableOf iA474) (iD := tableOf iD474) (iS := tableOf iS474)
    (by decide +kernel)

theorem hyp_498 : HypD 83 498 (seqOf s498) :=
  hypD_of_certificate (iA := tableOf iA498) (iD := tableOf iD498) (iS := tableOf iS498)
    (by decide +kernel)

theorem hyp_510 : HypD 85 510 (seqOf s510) :=
  hypD_of_certificate (iA := tableOf iA510) (iD := tableOf iD510) (iS := tableOf iS510)
    (by decide +kernel)

theorem hyp_534 : HypD 89 534 (seqOf s534) :=
  hypD_of_certificate (iA := tableOf iA534) (iD := tableOf iD534) (iS := tableOf iS534)
    (by decide +kernel)

theorem hyp_546 : HypD 91 546 (seqOf s546) :=
  hypD_of_certificate (iA := tableOf iA546) (iD := tableOf iD546) (iS := tableOf iS546)
    (by decide +kernel)

/-- The thirty-two values of t that have a direct certificate. -/
def Direct (t : Nat) : Prop :=
  t = 7 ∨ t = 9 ∨ t = 11 ∨ t = 13 ∨ t = 15 ∨ t = 17 ∨ t = 19 ∨ t = 21 ∨ t = 23 ∨ t = 25 ∨
  t = 27 ∨ t = 29 ∨ t = 31 ∨ t = 37 ∨ t = 41 ∨ t = 43 ∨ t = 47 ∨ t = 53 ∨ t = 59 ∨
  t = 61 ∨ t = 63 ∨ t = 65 ∨ t = 67 ∨ t = 69 ∨ t = 71 ∨ t = 73 ∨ t = 77 ∨ t = 79 ∨
  t = 83 ∨ t = 85 ∨ t = 89 ∨ t = 91

/-- For each of these values, the 6t × 6t board is colourable. -/
theorem colourable_direct {t : Nat} (h : Direct t) : Colourable (6 * t) := by
  unfold Direct at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact colourable_of_hypD hyp_42
  · exact colourable_of_hypD hyp_54
  · exact colourable_of_hypD hyp_66
  · exact colourable_of_hypD hyp_78
  · exact colourable_of_hypD hyp_90
  · exact colourable_of_hypD hyp_102
  · exact colourable_of_hypD hyp_114
  · exact colourable_of_hypD hyp_126
  · exact colourable_of_hypD hyp_138
  · exact colourable_of_hypD hyp_150
  · exact colourable_of_hypD hyp_162
  · exact colourable_of_hypD hyp_174
  · exact colourable_of_hypD hyp_186
  · exact colourable_of_hypD hyp_222
  · exact colourable_of_hypD hyp_246
  · exact colourable_of_hypD hyp_258
  · exact colourable_of_hypD hyp_282
  · exact colourable_of_hypD hyp_318
  · exact colourable_of_hypD hyp_354
  · exact colourable_of_hypD hyp_366
  · exact colourable_of_hypD hyp_378
  · exact colourable_of_hypD hyp_390
  · exact colourable_of_hypD hyp_402
  · exact colourable_of_hypD hyp_414
  · exact colourable_of_hypD hyp_426
  · exact colourable_of_hypD hyp_438
  · exact colourable_of_hypD hyp_462
  · exact colourable_of_hypD hyp_474
  · exact colourable_of_hypD hyp_498
  · exact colourable_of_hypD hyp_510
  · exact colourable_of_hypD hyp_534
  · exact colourable_of_hypD hyp_546

end Queens.Six.DirectCerts
