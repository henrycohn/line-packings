module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Box12.Bounds

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13172_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram18_right.bind (run row13172Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13172_12_gram54_run0 : Option (Grid 12) := box13172_12_gram54_run0Rows.map Grid.ofRows
private theorem box13172_12_gram54_run0_eq : (box13172_12_gram18_right.bind (run row13172Orientation.signs 1 0x3041)) = box13172_12_gram54_run0 := by decide +kernel

private theorem box13172_12_gram54_run : box13172_12_gram18_right.bind (run row13172Orientation.signs 1 0x3041) = box13172_12_gram54_run0 :=
  box13172_12_gram54_run0_eq

def box13172_12_gram54 : Tree 12 := .close 1 0x3041
theorem box13172_12_gram54_checked : box13172_12_gram54.checkToFrom row13172Orientation.signs (fun _ => false) box13172_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box13172_12_gram54_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
