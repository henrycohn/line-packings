module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

/-! # Gram checks for row 13175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13175_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram2_right.bind (run row13175Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13175_15_gram28_run0 : Option (Grid 12) := box13175_15_gram28_run0Rows.map Grid.ofRows
private theorem box13175_15_gram28_run0_eq : (box13175_15_gram2_right.bind (run row13175Orientation.signs 1 0x3041)) = box13175_15_gram28_run0 := by decide +kernel

private theorem box13175_15_gram28_run : box13175_15_gram2_right.bind (run row13175Orientation.signs 1 0x3041) = box13175_15_gram28_run0 :=
  box13175_15_gram28_run0_eq

def box13175_15_gram28 : Tree 12 := .close 1 0x3041
theorem box13175_15_gram28_checked : box13175_15_gram28.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram28_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
