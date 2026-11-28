module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram82_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_15_gram112_run0 : Option (Grid 12) := box27029_15_gram112_run0Rows.map Grid.ofRows
private theorem box27029_15_gram112_run0_eq : (box27029_15_gram82_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_15_gram112_run0 := by decide +kernel

private theorem box27029_15_gram112_run : box27029_15_gram82_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_15_gram112_run0 :=
  box27029_15_gram112_run0_eq

def box27029_15_gram112 : Tree 12 := .close 1 0xb031
theorem box27029_15_gram112_checked : box27029_15_gram112.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram82_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram112_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
