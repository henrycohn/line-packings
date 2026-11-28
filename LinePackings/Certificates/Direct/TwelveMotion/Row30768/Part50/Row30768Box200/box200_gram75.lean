module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part50.Row30768Box200.Bounds

/-! # Motion replay on coherence interval 200
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box200_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram37_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box200_gram75_run0 : Option (Grid 12) := box200_gram75_run0Rows.map Grid.ofRows
private theorem box200_gram75_run0_eq : (box200_gram37_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box200_gram75_run0 := by decide +kernel

private theorem box200_gram75_run : box200_gram37_right.bind (run (encodedSigns sides) 3 0x985353989853) = box200_gram75_run0 :=
  box200_gram75_run0_eq

def box200_gram75 : Tree 12 := .close 3 0x985353989853
theorem box200_gram75_checked : box200_gram75.checkToFrom (encodedSigns sides) (finish box200Bounds) box200_gram37_right = true :=
  Tree.checkToFrom_close_eq box200_gram75_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
