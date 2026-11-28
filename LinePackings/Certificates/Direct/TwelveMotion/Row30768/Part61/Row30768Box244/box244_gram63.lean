module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box244.Bounds

/-! # Motion replay on coherence interval 244
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box244_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box244_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351))).map Grid.toRows)
private def box244_gram63_run0 : Option (Grid 12) := box244_gram63_run0Rows.map Grid.ofRows
private theorem box244_gram63_run0_eq : (box244_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351)) = box244_gram63_run0 := by decide +kernel

private theorem box244_gram63_run : box244_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351) = box244_gram63_run0 :=
  box244_gram63_run0_eq

def box244_gram63 : Tree 12 := .close 5 0x835181a63154a1534351
theorem box244_gram63_checked : box244_gram63.checkToFrom (encodedSigns sides) (finish box244Bounds) box244_gram1_right = true :=
  Tree.checkToFrom_close_eq box244_gram63_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
