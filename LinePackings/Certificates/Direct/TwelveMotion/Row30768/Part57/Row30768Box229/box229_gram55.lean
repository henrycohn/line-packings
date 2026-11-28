module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

/-! # Motion replay on coherence interval 229
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box229_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381))).map Grid.toRows)
private def box229_gram55_run0 : Option (Grid 12) := box229_gram55_run0Rows.map Grid.ofRows
private theorem box229_gram55_run0_eq : (box229_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381)) = box229_gram55_run0 := by decide +kernel

private theorem box229_gram55_run : box229_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381) = box229_gram55_run0 :=
  box229_gram55_run0_eq

def box229_gram55 : Tree 12 := .close 3 0x415343a66381
theorem box229_gram55_checked : box229_gram55.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram1_right = true :=
  Tree.checkToFrom_close_eq box229_gram55_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
