module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part53.Row30768Box215.Bounds

/-! # Motion replay on coherence interval 215
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box215_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box215_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853))).map Grid.toRows)
private def box215_gram93_run0 : Option (Grid 12) := box215_gram93_run0Rows.map Grid.ofRows
private theorem box215_gram93_run0_eq : (box215_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853)) = box215_gram93_run0 := by decide +kernel

private theorem box215_gram93_run : box215_gram47_right.bind (run (encodedSigns sides) 3 0x985353989853) = box215_gram93_run0 :=
  box215_gram93_run0_eq

def box215_gram93 : Tree 12 := .close 3 0x985353989853
theorem box215_gram93_checked : box215_gram93.checkToFrom (encodedSigns sides) (finish box215Bounds) box215_gram47_right = true :=
  Tree.checkToFrom_close_eq box215_gram93_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
