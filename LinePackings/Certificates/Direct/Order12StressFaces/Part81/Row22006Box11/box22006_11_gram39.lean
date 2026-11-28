module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box11.Bounds

/-! # Gram checks for row 22006 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22006_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_11_gram3_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7))).map Grid.toRows)
private def box22006_11_gram39_run0 : Option (Grid 12) := box22006_11_gram39_run0Rows.map Grid.ofRows
private theorem box22006_11_gram39_run0_eq : (box22006_11_gram3_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7)) = box22006_11_gram39_run0 := by decide +kernel

private theorem box22006_11_gram39_run : box22006_11_gram3_right.bind (run row22006Orientation.signs 4 0xb7a8a8b7b7a8a8b7) = box22006_11_gram39_run0 :=
  box22006_11_gram39_run0_eq

def box22006_11_gram39 : Tree 12 := .close 4 0xb7a8a8b7b7a8a8b7
theorem box22006_11_gram39_checked : box22006_11_gram39.checkToFrom row22006Orientation.signs (fun _ => false) box22006_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box22006_11_gram39_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
