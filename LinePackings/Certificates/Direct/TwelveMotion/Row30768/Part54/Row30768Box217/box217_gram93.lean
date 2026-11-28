module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part54.Row30768Box217.Bounds

/-! # Motion replay on coherence interval 217
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box217_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box217_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box217_gram93_run0 : Option (Grid 12) := box217_gram93_run0Rows.map Grid.ofRows
private theorem box217_gram93_run0_eq : (box217_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box217_gram93_run0 := by decide +kernel

private theorem box217_gram93_run : box217_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box217_gram93_run0 :=
  box217_gram93_run0_eq

def box217_gram93 : Tree 12 := .close 3 0x985353989853
theorem box217_gram93_checked : box217_gram93.checkToFrom (encodedSigns sides) (finish box217Bounds) box217_gram47_right = true :=
  Tree.checkToFrom_close_eq box217_gram93_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
