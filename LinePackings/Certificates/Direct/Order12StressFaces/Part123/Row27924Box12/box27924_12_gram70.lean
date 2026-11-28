module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box12.Bounds

/-! # Gram checks for row 27924 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_12_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_12_gram14_right.bind (run row27924Orientation.signs 14 0xb793b753b397b795b375b79397839573739897837398978373989783))).map Grid.toRows)
private def box27924_12_gram70_run0 : Option (Grid 12) := box27924_12_gram70_run0Rows.map Grid.ofRows
private theorem box27924_12_gram70_run0_eq : (box27924_12_gram14_right.bind (run row27924Orientation.signs 14 0xb793b753b397b795b375b79397839573739897837398978373989783)) = box27924_12_gram70_run0 := by decide +kernel

private theorem box27924_12_gram70_run : box27924_12_gram14_right.bind (run row27924Orientation.signs 14 0xb793b753b397b795b375b79397839573739897837398978373989783) = box27924_12_gram70_run0 :=
  box27924_12_gram70_run0_eq

def box27924_12_gram70 : Tree 12 := .close 14 0xb793b753b397b795b375b79397839573739897837398978373989783
theorem box27924_12_gram70_checked : box27924_12_gram70.checkToFrom row27924Orientation.signs (fun _ => false) box27924_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27924_12_gram70_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
