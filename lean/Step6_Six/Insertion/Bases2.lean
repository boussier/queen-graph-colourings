/-
# Step 6 — The insertion bases (second part: t = 113 to 127)

For each insertion base, Lean checks by computation:

- that the values of the pattern are allowed (`values`);
- that the map of the pattern satisfies the hypotheses of Proposition D
  (`hyp`, by the quick check of `Certificate.lean`);
- that the middle of the pattern has period q (`period`), on columns 16 to
  t − 19, and that it is long enough (`wide`).

Nothing here needs to be reviewed: it is computed.
-/
import Step6_Six.Certificate
import Step6_Six.Insertion.Insertion
import Step6_Six.Insertion.BaseData

namespace Queens.Six.Ins

def Φ113 : Pattern := patternOf 113 m113

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base113 : Base 113 Φ113 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA113) (iD := tableOf iD113) (iS := tableOf iS113)
    (by decide +kernel)
  period := by decide +kernel

def Φ115 : Pattern := patternOf 115 m115

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base115 : Base 115 Φ115 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA115) (iD := tableOf iD115) (iS := tableOf iS115)
    (by decide +kernel)
  period := by decide +kernel

def Φ119 : Pattern := patternOf 119 m119

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base119 : Base 119 Φ119 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA119) (iD := tableOf iD119) (iS := tableOf iS119)
    (by decide +kernel)
  period := by decide +kernel

def Φ121 : Pattern := patternOf 121 m121

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base121 : Base 121 Φ121 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA121) (iD := tableOf iD121) (iS := tableOf iS121)
    (by decide +kernel)
  period := by decide +kernel

def Φ125 : Pattern := patternOf 125 m125

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base125 : Base 125 Φ125 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA125) (iD := tableOf iD125) (iS := tableOf iS125)
    (by decide +kernel)
  period := by decide +kernel

def Φ127 : Pattern := patternOf 127 m127

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base127 : Base 127 Φ127 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA127) (iD := tableOf iD127) (iS := tableOf iS127)
    (by decide +kernel)
  period := by decide +kernel

end Queens.Six.Ins
