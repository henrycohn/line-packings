module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part60.Row30768Box241.Bounds

/-! # Motion replay on coherence interval 241
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box241_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box241_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153))).map Grid.toRows)
private def box241_gram63_run0 : Option (Grid 12) := box241_gram63_run0Rows.map Grid.ofRows
private theorem box241_gram63_run0_eq : (box241_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153)) = box241_gram63_run0 := by decide +kernel

private theorem box241_gram63_run : box241_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153) = box241_gram63_run0 :=
  box241_gram63_run0_eq

def box241_gram63 : Tree 12 := .close 3 0x835181a6a153
theorem box241_gram63_checked : box241_gram63.checkToFrom (encodedSigns sides) (finish box241Bounds) box241_gram1_right = true :=
  Tree.checkToFrom_close_eq box241_gram63_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
