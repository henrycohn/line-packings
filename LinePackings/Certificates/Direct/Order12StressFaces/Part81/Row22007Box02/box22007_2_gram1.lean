module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Box02.Bounds

/-! # Gram checks for row 22007 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box22007_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram0_left.bind (run row22007Orientation.signs 31 0x4276607240627460706460724062706460724062706460724062706460724062706421536072746032104076706421536072213032107064215321303210))).map Grid.toRows)
private def box22007_2_gram1_run0 : Option (Grid 12) := box22007_2_gram1_run0Rows.map Grid.ofRows
private theorem box22007_2_gram1_run0_eq : (box22007_2_gram0_left.bind (run row22007Orientation.signs 31 0x4276607240627460706460724062706460724062706460724062706460724062706421536072746032104076706421536072213032107064215321303210)) = box22007_2_gram1_run0 := by decide +kernel

private theorem box22007_2_gram1_run : box22007_2_gram0_left.bind (run row22007Orientation.signs 31 0x4276607240627460706460724062706460724062706460724062706460724062706421536072746032104076706421536072213032107064215321303210) = box22007_2_gram1_run0 :=
  box22007_2_gram1_run0_eq

private def box22007_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram1_run0 0 0 1 2 (78145238784534) false).map Grid.toRows)
private def box22007_2_gram1_left : Option (Grid 12) := box22007_2_gram1_leftRows.map Grid.ofRows
private theorem box22007_2_gram1_left_eq : splitChild? row22007Orientation.signs box22007_2_gram1_run0 0 0 1 2 (78145238784534) false = box22007_2_gram1_left := by decide +kernel

private def box22007_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_2_gram1_run0 0 0 1 2 (78145238784534) true).map Grid.toRows)
private def box22007_2_gram1_right : Option (Grid 12) := box22007_2_gram1_rightRows.map Grid.ofRows
private theorem box22007_2_gram1_right_eq : splitChild? row22007Orientation.signs box22007_2_gram1_run0 0 0 1 2 (78145238784534) true = box22007_2_gram1_right := by decide +kernel

private def box22007_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram1_left.bind (run row22007Orientation.signs 20 0x50415421426021405410421042762153607240627042325140515431542153214321502174602140))).map Grid.toRows)
private def box22007_2_gram2_run0 : Option (Grid 12) := box22007_2_gram2_run0Rows.map Grid.ofRows
private theorem box22007_2_gram2_run0_eq : (box22007_2_gram1_left.bind (run row22007Orientation.signs 20 0x50415421426021405410421042762153607240627042325140515431542153214321502174602140)) = box22007_2_gram2_run0 := by decide +kernel

private theorem box22007_2_gram2_run : box22007_2_gram1_left.bind (run row22007Orientation.signs 20 0x50415421426021405410421042762153607240627042325140515431542153214321502174602140) = box22007_2_gram2_run0 :=
  box22007_2_gram2_run0_eq

def box22007_2_gram2 : Tree 12 := .close 20 0x50415421426021405410421042762153607240627042325140515431542153214321502174602140
private theorem box22007_2_gram2_checked : box22007_2_gram2.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box22007_2_gram2_run (by decide +kernel)

private def box22007_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_2_gram1_right.bind (run row22007Orientation.signs 3 0x214021303210))).map Grid.toRows)
private def box22007_2_gram3_run0 : Option (Grid 12) := box22007_2_gram3_run0Rows.map Grid.ofRows
private theorem box22007_2_gram3_run0_eq : (box22007_2_gram1_right.bind (run row22007Orientation.signs 3 0x214021303210)) = box22007_2_gram3_run0 := by decide +kernel

private theorem box22007_2_gram3_run : box22007_2_gram1_right.bind (run row22007Orientation.signs 3 0x214021303210) = box22007_2_gram3_run0 :=
  box22007_2_gram3_run0_eq

def box22007_2_gram3 : Tree 12 := .close 3 0x214021303210
private theorem box22007_2_gram3_checked : box22007_2_gram3.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box22007_2_gram3_run (by decide +kernel)

def box22007_2_gram1 : Tree 12 := .split 31 0x4276607240627460706460724062706460724062706460724062706460724062706421536072746032104076706421536072213032107064215321303210 1 2 (78145238784534) box22007_2_gram2 box22007_2_gram3
theorem box22007_2_gram1_checked : box22007_2_gram1.checkToFrom row22007Orientation.signs (fun _ => false) box22007_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box22007_2_gram1_run box22007_2_gram1_left_eq box22007_2_gram1_right_eq box22007_2_gram2_checked box22007_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
