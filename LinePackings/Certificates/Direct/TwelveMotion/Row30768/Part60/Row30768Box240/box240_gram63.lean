module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box240.Bounds

/-! # Motion replay on coherence interval 240
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box240_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box240_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351))).map Grid.toRows)
private def box240_gram63_run0 : Option (Grid 12) := box240_gram63_run0Rows.map Grid.ofRows
private theorem box240_gram63_run0_eq : (box240_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351)) = box240_gram63_run0 := by decide +kernel

private theorem box240_gram63_run : box240_gram1_right.bind (run (encodedSigns sides) 5 0x835181a63154a1534351) = box240_gram63_run0 :=
  box240_gram63_run0_eq

def box240_gram63 : Tree 12 := .close 5 0x835181a63154a1534351
theorem box240_gram63_checked : box240_gram63.checkToFrom (encodedSigns sides) (finish box240Bounds) box240_gram1_right = true :=
  Tree.checkToFrom_close_eq box240_gram63_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
