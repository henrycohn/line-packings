module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Box15.Bounds

/-! # Gram checks for row 30597 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30597_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_15_gram49_left.bind (run row30597Orientation.signs 2 0x21757162))).map Grid.toRows)
private def box30597_15_gram50_run0 : Option (Grid 12) := box30597_15_gram50_run0Rows.map Grid.ofRows
private theorem box30597_15_gram50_run0_eq : (box30597_15_gram49_left.bind (run row30597Orientation.signs 2 0x21757162)) = box30597_15_gram50_run0 := by decide +kernel

private theorem box30597_15_gram50_run : box30597_15_gram49_left.bind (run row30597Orientation.signs 2 0x21757162) = box30597_15_gram50_run0 :=
  box30597_15_gram50_run0_eq

def box30597_15_gram50 : Tree 12 := .close 2 0x21757162
theorem box30597_15_gram50_checked : box30597_15_gram50.checkToFrom row30597Orientation.signs (fun _ => false) box30597_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box30597_15_gram50_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
