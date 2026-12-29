/-
# Step 10 — The four insertion bases (t even)

One for each class of τ modulo 6 among 0, 2, 3, 4:

| insertion base | n | comes from the base map | seam zone |
|---|---|---|---|
| τ = 58 | 696 | 624 (τ = 52), one period inserted | A = 16 |
| τ = 60 | 720 | 576 (τ = 48), two periods inserted | A = 16 |
| τ = 62 | 744 | 600 (τ = 50), two periods inserted | A = 18 |
| τ = 63 | 756 | 612 (τ = 51), two periods inserted | A = 16 |

For each of them, Lean checks by computation:

- that the values of the pattern are allowed (`values`);
- that the map of the pattern satisfies the hypotheses of Proposition D
  (`hyp`, by the fast verification of `Step6_Six/Certificate.lean`);
- that the middle of the pattern has period 6 (`period`), on columns A to
  τ − 3 − A, and that it is long enough (`wide`).

There is nothing to review here: it is computed.
-/
import Step6_Six.Certificate
import Step10_Twelve.Insertion.Insertion
import Step10_Twelve.Insertion.BaseData

namespace Queens.Six.EvenT

open Queens.Six.Ins (Pattern)

def Φ58 : Pattern := patternOf 58 m58

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base58 : Base 58 Φ58 16 6 where
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA58) (iD := tableOf iD58) (iS := tableOf iS58)
    (by decide +kernel)
  period := by decide +kernel

def Φ60 : Pattern := patternOf 60 m60

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base60 : Base 60 Φ60 16 6 where
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA60) (iD := tableOf iD60) (iS := tableOf iS60)
    (by decide +kernel)
  period := by decide +kernel

def Φ62 : Pattern := patternOf 62 m62

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base62 : Base 62 Φ62 18 6 where
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA62) (iD := tableOf iD62) (iS := tableOf iS62)
    (by decide +kernel)
  period := by decide +kernel

def Φ63 : Pattern := patternOf 63 m63

-- The verification by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base63 : Base 63 Φ63 16 6 where
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA63) (iD := tableOf iD63) (iS := tableOf iS63)
    (by decide +kernel)
  period := by decide +kernel

end Queens.Six.EvenT
