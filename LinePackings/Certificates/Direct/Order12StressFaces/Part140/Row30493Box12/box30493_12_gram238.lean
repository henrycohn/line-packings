module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box12.Bounds

/-! # Gram checks for row 30493 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_12_gram206_right.bind (run row30493Orientation.signs 2 0x90849832))).map Grid.toRows)
private def box30493_12_gram238_run0 : Option (Grid 12) := box30493_12_gram238_run0Rows.map Grid.ofRows
private theorem box30493_12_gram238_run0_eq : (box30493_12_gram206_right.bind (run row30493Orientation.signs 2 0x90849832)) = box30493_12_gram238_run0 := by decide +kernel

private theorem box30493_12_gram238_run : box30493_12_gram206_right.bind (run row30493Orientation.signs 2 0x90849832) = box30493_12_gram238_run0 :=
  box30493_12_gram238_run0_eq

def box30493_12_gram238 : Tree 12 := .close 2 0x90849832
theorem box30493_12_gram238_checked : box30493_12_gram238.checkToFrom row30493Orientation.signs (fun _ => false) box30493_12_gram206_right = true :=
  Tree.checkToFrom_close_eq box30493_12_gram238_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
