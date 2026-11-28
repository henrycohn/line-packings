module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram14_right.bind (run row27924Orientation.signs 16 0xb7939783b7537398b397b375b7939783b7537398b397b793978373989783b753))).map Grid.toRows)
private def box27924_15_gram84_run0 : Option (Grid 12) := box27924_15_gram84_run0Rows.map Grid.ofRows
private theorem box27924_15_gram84_run0_eq : (box27924_15_gram14_right.bind (run row27924Orientation.signs 16 0xb7939783b7537398b397b375b7939783b7537398b397b793978373989783b753)) = box27924_15_gram84_run0 := by decide +kernel

private theorem box27924_15_gram84_run : box27924_15_gram14_right.bind (run row27924Orientation.signs 16 0xb7939783b7537398b397b375b7939783b7537398b397b793978373989783b753) = box27924_15_gram84_run0 :=
  box27924_15_gram84_run0_eq

def box27924_15_gram84 : Tree 12 := .close 16 0xb7939783b7537398b397b375b7939783b7537398b397b793978373989783b753
theorem box27924_15_gram84_checked : box27924_15_gram84.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram84_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
