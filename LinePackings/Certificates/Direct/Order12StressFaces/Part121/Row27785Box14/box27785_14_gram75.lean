module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box14.Bounds

/-! # Gram checks for row 27785 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_14_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784))).map Grid.toRows)
private def box27785_14_gram75_run0 : Option (Grid 12) := box27785_14_gram75_run0Rows.map Grid.ofRows
private theorem box27785_14_gram75_run0_eq : (box27785_14_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784)) = box27785_14_gram75_run0 := by decide +kernel

private theorem box27785_14_gram75_run : box27785_14_gram11_right.bind (run row27785Orientation.signs 2 0xa487a784) = box27785_14_gram75_run0 :=
  box27785_14_gram75_run0_eq

def box27785_14_gram75 : Tree 12 := .close 2 0xa487a784
theorem box27785_14_gram75_checked : box27785_14_gram75.checkToFrom row27785Orientation.signs (fun _ => false) box27785_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box27785_14_gram75_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
