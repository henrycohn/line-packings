module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box231.Bounds

/-! # Motion replay on coherence interval 231
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box231_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box231_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box231_gram111_run0 : Option (Grid 12) := box231_gram111_run0Rows.map Grid.ofRows
private theorem box231_gram111_run0_eq : (box231_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box231_gram111_run0 := by decide +kernel

private theorem box231_gram111_run : box231_gram57_right.bind (run (encodedSigns sides) 3 0x985353989853) = box231_gram111_run0 :=
  box231_gram111_run0_eq

def box231_gram111 : Tree 12 := .close 3 0x985353989853
theorem box231_gram111_checked : box231_gram111.checkToFrom (encodedSigns sides) (finish box231Bounds) box231_gram57_right = true :=
  Tree.checkToFrom_close_eq box231_gram111_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
