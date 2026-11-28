module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part51.Row30768Box206.Bounds

/-! # Motion replay on coherence interval 206
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box206_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box206_gram81_run0 : Option (Grid 12) := box206_gram81_run0Rows.map Grid.ofRows
private theorem box206_gram81_run0_eq : (box206_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box206_gram81_run0 := by decide +kernel

private theorem box206_gram81_run : box206_gram43_right.bind (run (encodedSigns sides) 3 0x985353989853) = box206_gram81_run0 :=
  box206_gram81_run0_eq

def box206_gram81 : Tree 12 := .close 3 0x985353989853
theorem box206_gram81_checked : box206_gram81.checkToFrom (encodedSigns sides) (finish box206Bounds) box206_gram43_right = true :=
  Tree.checkToFrom_close_eq box206_gram81_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
