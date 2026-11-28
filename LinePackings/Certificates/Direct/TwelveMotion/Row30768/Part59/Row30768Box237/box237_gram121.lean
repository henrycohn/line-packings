module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box237.Bounds

/-! # Motion replay on coherence interval 237
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box237_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box237_gram61_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box237_gram121_run0 : Option (Grid 12) := box237_gram121_run0Rows.map Grid.ofRows
private theorem box237_gram121_run0_eq : (box237_gram61_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box237_gram121_run0 := by decide +kernel

private theorem box237_gram121_run : box237_gram61_right.bind (run (encodedSigns sides) 3 0x985353989853) = box237_gram121_run0 :=
  box237_gram121_run0_eq

def box237_gram121 : Tree 12 := .close 3 0x985353989853
theorem box237_gram121_checked : box237_gram121.checkToFrom (encodedSigns sides) (finish box237Bounds) box237_gram61_right = true :=
  Tree.checkToFrom_close_eq box237_gram121_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
