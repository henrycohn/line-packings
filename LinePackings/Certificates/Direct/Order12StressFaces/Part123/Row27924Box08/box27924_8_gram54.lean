module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box08.Bounds

/-! # Gram checks for row 27924 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_8_gram16_right.bind (run row27924Orientation.signs 10 0x7398978373989783739897837398978373989783))).map Grid.toRows)
private def box27924_8_gram54_run0 : Option (Grid 12) := box27924_8_gram54_run0Rows.map Grid.ofRows
private theorem box27924_8_gram54_run0_eq : (box27924_8_gram16_right.bind (run row27924Orientation.signs 10 0x7398978373989783739897837398978373989783)) = box27924_8_gram54_run0 := by decide +kernel

private theorem box27924_8_gram54_run : box27924_8_gram16_right.bind (run row27924Orientation.signs 10 0x7398978373989783739897837398978373989783) = box27924_8_gram54_run0 :=
  box27924_8_gram54_run0_eq

def box27924_8_gram54 : Tree 12 := .close 10 0x7398978373989783739897837398978373989783
theorem box27924_8_gram54_checked : box27924_8_gram54.checkToFrom row27924Orientation.signs (fun _ => false) box27924_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box27924_8_gram54_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
