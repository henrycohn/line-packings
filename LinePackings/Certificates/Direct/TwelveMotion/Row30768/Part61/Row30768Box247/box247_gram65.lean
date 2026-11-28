module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part61.Row30768Box247.Bounds

/-! # Motion replay on coherence interval 247
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box247_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box247_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153))).map Grid.toRows)
private def box247_gram65_run0 : Option (Grid 12) := box247_gram65_run0Rows.map Grid.ofRows
private theorem box247_gram65_run0_eq : (box247_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153)) = box247_gram65_run0 := by decide +kernel

private theorem box247_gram65_run : box247_gram1_right.bind (run (encodedSigns sides) 3 0x835181a6a153) = box247_gram65_run0 :=
  box247_gram65_run0_eq

def box247_gram65 : Tree 12 := .close 3 0x835181a6a153
theorem box247_gram65_checked : box247_gram65.checkToFrom (encodedSigns sides) (finish box247Bounds) box247_gram1_right = true :=
  Tree.checkToFrom_close_eq box247_gram65_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
