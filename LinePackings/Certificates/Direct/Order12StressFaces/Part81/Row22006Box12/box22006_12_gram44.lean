module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Box12.Bounds

/-! # Gram checks for row 22006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22006_12_gram44_run : box22006_12_gram2_right.bind (run row22006Orientation.signs 0 0x0) = box22006_12_gram2_right :=
  run_from_zero row22006Orientation.signs 0 box22006_12_gram2_right

private def box22006_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_right 0 0 7 11 (-71794378605327) false).map Grid.toRows)
private def box22006_12_gram44_left : Option (Grid 12) := box22006_12_gram44_leftRows.map Grid.ofRows
private theorem box22006_12_gram44_left_eq : splitChild? row22006Orientation.signs box22006_12_gram2_right 0 0 7 11 (-71794378605327) false = box22006_12_gram44_left := by decide +kernel

private def box22006_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_right 0 0 7 11 (-71794378605327) true).map Grid.toRows)
private def box22006_12_gram44_right : Option (Grid 12) := box22006_12_gram44_rightRows.map Grid.ofRows
private theorem box22006_12_gram44_right_eq : splitChild? row22006Orientation.signs box22006_12_gram2_right 0 0 7 11 (-71794378605327) true = box22006_12_gram44_right := by decide +kernel

private def box22006_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram44_left.bind (run row22006Orientation.signs 14 0x60535362506260526532536150616031613063b9b3866185635265b7))).map Grid.toRows)
private def box22006_12_gram45_run0 : Option (Grid 12) := box22006_12_gram45_run0Rows.map Grid.ofRows
private theorem box22006_12_gram45_run0_eq : (box22006_12_gram44_left.bind (run row22006Orientation.signs 14 0x60535362506260526532536150616031613063b9b3866185635265b7)) = box22006_12_gram45_run0 := by decide +kernel

private theorem box22006_12_gram45_run : box22006_12_gram44_left.bind (run row22006Orientation.signs 14 0x60535362506260526532536150616031613063b9b3866185635265b7) = box22006_12_gram45_run0 :=
  box22006_12_gram45_run0_eq

def box22006_12_gram45 : Tree 12 := .close 14 0x60535362506260526532536150616031613063b9b3866185635265b7
private theorem box22006_12_gram45_checked : box22006_12_gram45.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box22006_12_gram45_run (by decide +kernel)

private def box22006_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram44_right.bind (run row22006Orientation.signs 2 0xa7b8a8b7))).map Grid.toRows)
private def box22006_12_gram46_run0 : Option (Grid 12) := box22006_12_gram46_run0Rows.map Grid.ofRows
private theorem box22006_12_gram46_run0_eq : (box22006_12_gram44_right.bind (run row22006Orientation.signs 2 0xa7b8a8b7)) = box22006_12_gram46_run0 := by decide +kernel

private theorem box22006_12_gram46_run : box22006_12_gram44_right.bind (run row22006Orientation.signs 2 0xa7b8a8b7) = box22006_12_gram46_run0 :=
  box22006_12_gram46_run0_eq

def box22006_12_gram46 : Tree 12 := .close 2 0xa7b8a8b7
private theorem box22006_12_gram46_checked : box22006_12_gram46.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box22006_12_gram46_run (by decide +kernel)

def box22006_12_gram44 : Tree 12 := .split 0 0x0 7 11 (-71794378605327) box22006_12_gram45 box22006_12_gram46
theorem box22006_12_gram44_checked : box22006_12_gram44.checkToFrom row22006Orientation.signs (fun _ => false) box22006_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box22006_12_gram44_run box22006_12_gram44_left_eq box22006_12_gram44_right_eq box22006_12_gram45_checked box22006_12_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
