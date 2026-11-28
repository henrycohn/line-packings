module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part56.Row30768Box227.Bounds

/-! # Motion replay on coherence interval 227
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box227_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box227_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381))).map Grid.toRows)
private def box227_gram53_run0 : Option (Grid 12) := box227_gram53_run0Rows.map Grid.ofRows
private theorem box227_gram53_run0_eq : (box227_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381)) = box227_gram53_run0 := by decide +kernel

private theorem box227_gram53_run : box227_gram1_right.bind (run (encodedSigns sides) 3 0x415343a66381) = box227_gram53_run0 :=
  box227_gram53_run0_eq

def box227_gram53 : Tree 12 := .close 3 0x415343a66381
theorem box227_gram53_checked : box227_gram53.checkToFrom (encodedSigns sides) (finish box227Bounds) box227_gram1_right = true :=
  Tree.checkToFrom_close_eq box227_gram53_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
