/-
# Step 6 — The insertion bases (first part: t = 75, 81, 95 to 109)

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

def Φ75 : Pattern := patternOf 75 m75

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base75 : Base 75 Φ75 16 12 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA75) (iD := tableOf iD75) (iS := tableOf iS75)
    (by decide +kernel)
  period := by decide +kernel

def Φ81 : Pattern := patternOf 81 m81

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base81 : Base 81 Φ81 16 12 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA81) (iD := tableOf iD81) (iS := tableOf iS81)
    (by decide +kernel)
  period := by decide +kernel

def Φ95 : Pattern := patternOf 95 m95

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base95 : Base 95 Φ95 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA95) (iD := tableOf iD95) (iS := tableOf iS95)
    (by decide +kernel)
  period := by decide +kernel

def Φ97 : Pattern := patternOf 97 m97

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base97 : Base 97 Φ97 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA97) (iD := tableOf iD97) (iS := tableOf iS97)
    (by decide +kernel)
  period := by decide +kernel

def Φ101 : Pattern := patternOf 101 m101

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base101 : Base 101 Φ101 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA101) (iD := tableOf iD101) (iS := tableOf iS101)
    (by decide +kernel)
  period := by decide +kernel

def Φ103 : Pattern := patternOf 103 m103

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base103 : Base 103 Φ103 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA103) (iD := tableOf iD103) (iS := tableOf iS103)
    (by decide +kernel)
  period := by decide +kernel

def Φ107 : Pattern := patternOf 107 m107

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base107 : Base 107 Φ107 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA107) (iD := tableOf iD107) (iS := tableOf iS107)
    (by decide +kernel)
  period := by decide +kernel

def Φ109 : Pattern := patternOf 109 m109

-- The check by computation exceeds Lean's default budget: we lift the limit.
set_option maxHeartbeats 0 in
theorem base109 : Base 109 Φ109 16 36 where
  odd := by decide
  stride := by decide
  stride_pos := by decide
  a_min := by decide
  wide := by decide
  values := by decide +kernel
  hyp := hypD_of_certificate (iA := tableOf iA109) (iD := tableOf iD109) (iS := tableOf iS109)
    (by decide +kernel)
  period := by decide +kernel

end Queens.Six.Ins
