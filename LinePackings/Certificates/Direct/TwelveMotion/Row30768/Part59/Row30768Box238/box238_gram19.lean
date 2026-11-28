module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box238.Bounds

/-! # Motion replay on coherence interval 238
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box238_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box238_gram18_left.bind (run (encodedSigns sides) 15 0xb186b1a3b893a1438672b3a1b381b8714351873186317631a13071307310))).map Grid.toRows)
private def box238_gram19_run0 : Option (Grid 12) := box238_gram19_run0Rows.map Grid.ofRows
private theorem box238_gram19_run0_eq : (box238_gram18_left.bind (run (encodedSigns sides) 15 0xb186b1a3b893a1438672b3a1b381b8714351873186317631a13071307310)) = box238_gram19_run0 := by decide +kernel

private theorem box238_gram19_run : box238_gram18_left.bind (run (encodedSigns sides) 15 0xb186b1a3b893a1438672b3a1b381b8714351873186317631a13071307310) = box238_gram19_run0 :=
  box238_gram19_run0_eq

def box238_gram19 : Tree 12 := .close 15 0xb186b1a3b893a1438672b3a1b381b8714351873186317631a13071307310
theorem box238_gram19_checked : box238_gram19.checkToFrom (encodedSigns sides) (finish box238Bounds) box238_gram18_left = true :=
  Tree.checkToFrom_close_eq box238_gram19_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
