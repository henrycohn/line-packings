module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram974_left.bind (run row27686Orientation.signs 13 0x21303210a27321303210823021303210217375a1847132718731))).map Grid.toRows)
private def box27686_7_gram975_run0 : Option (Grid 12) := box27686_7_gram975_run0Rows.map Grid.ofRows
private theorem box27686_7_gram975_run0_eq : (box27686_7_gram974_left.bind (run row27686Orientation.signs 13 0x21303210a27321303210823021303210217375a1847132718731)) = box27686_7_gram975_run0 := by decide +kernel

private theorem box27686_7_gram975_run : box27686_7_gram974_left.bind (run row27686Orientation.signs 13 0x21303210a27321303210823021303210217375a1847132718731) = box27686_7_gram975_run0 :=
  box27686_7_gram975_run0_eq

private def box27686_7_gram975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram975_run0 0 0 3 7 (132888305317364) false).map Grid.toRows)
private def box27686_7_gram975_left : Option (Grid 12) := box27686_7_gram975_leftRows.map Grid.ofRows
private theorem box27686_7_gram975_left_eq : splitChild? row27686Orientation.signs box27686_7_gram975_run0 0 0 3 7 (132888305317364) false = box27686_7_gram975_left := by decide +kernel

private def box27686_7_gram975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram975_run0 0 0 3 7 (132888305317364) true).map Grid.toRows)
private def box27686_7_gram975_right : Option (Grid 12) := box27686_7_gram975_rightRows.map Grid.ofRows
private theorem box27686_7_gram975_right_eq : splitChild? row27686Orientation.signs box27686_7_gram975_run0 0 0 3 7 (132888305317364) true = box27686_7_gram975_right := by decide +kernel

private def box27686_7_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram975_left.bind (run row27686Orientation.signs 2 0x82737031))).map Grid.toRows)
private def box27686_7_gram976_run0 : Option (Grid 12) := box27686_7_gram976_run0Rows.map Grid.ofRows
private theorem box27686_7_gram976_run0_eq : (box27686_7_gram975_left.bind (run row27686Orientation.signs 2 0x82737031)) = box27686_7_gram976_run0 := by decide +kernel

private theorem box27686_7_gram976_run : box27686_7_gram975_left.bind (run row27686Orientation.signs 2 0x82737031) = box27686_7_gram976_run0 :=
  box27686_7_gram976_run0_eq

private def box27686_7_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram976_run0 0 0 1 10 (87828585099816) false).map Grid.toRows)
private def box27686_7_gram976_left : Option (Grid 12) := box27686_7_gram976_leftRows.map Grid.ofRows
private theorem box27686_7_gram976_left_eq : splitChild? row27686Orientation.signs box27686_7_gram976_run0 0 0 1 10 (87828585099816) false = box27686_7_gram976_left := by decide +kernel

private def box27686_7_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram976_run0 0 0 1 10 (87828585099816) true).map Grid.toRows)
private def box27686_7_gram976_right : Option (Grid 12) := box27686_7_gram976_rightRows.map Grid.ofRows
private theorem box27686_7_gram976_right_eq : splitChild? row27686Orientation.signs box27686_7_gram976_run0 0 0 1 10 (87828585099816) true = box27686_7_gram976_right := by decide +kernel

private def box27686_7_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram976_left.bind (run row27686Orientation.signs 3 0x71a881a787a1))).map Grid.toRows)
private def box27686_7_gram977_run0 : Option (Grid 12) := box27686_7_gram977_run0Rows.map Grid.ofRows
private theorem box27686_7_gram977_run0_eq : (box27686_7_gram976_left.bind (run row27686Orientation.signs 3 0x71a881a787a1)) = box27686_7_gram977_run0 := by decide +kernel

private theorem box27686_7_gram977_run : box27686_7_gram976_left.bind (run row27686Orientation.signs 3 0x71a881a787a1) = box27686_7_gram977_run0 :=
  box27686_7_gram977_run0_eq

def box27686_7_gram977 : Tree 12 := .close 3 0x71a881a787a1
private theorem box27686_7_gram977_checked : box27686_7_gram977.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram976_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram977_run (by decide +kernel)

private def box27686_7_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram976_right.bind (run row27686Orientation.signs 30 0x71a881a77184817487a1874184a08490984084a7a087718370838173a073807387a1a0517051a3218490984084a78073507387a275a182a1a471a271))).map Grid.toRows)
private def box27686_7_gram978_run0 : Option (Grid 12) := box27686_7_gram978_run0Rows.map Grid.ofRows
private theorem box27686_7_gram978_run0_eq : (box27686_7_gram976_right.bind (run row27686Orientation.signs 30 0x71a881a77184817487a1874184a08490984084a7a087718370838173a073807387a1a0517051a3218490984084a78073507387a275a182a1a471a271)) = box27686_7_gram978_run0 := by decide +kernel

private theorem box27686_7_gram978_run : box27686_7_gram976_right.bind (run row27686Orientation.signs 30 0x71a881a77184817487a1874184a08490984084a7a087718370838173a073807387a1a0517051a3218490984084a78073507387a275a182a1a471a271) = box27686_7_gram978_run0 :=
  box27686_7_gram978_run0_eq

def box27686_7_gram978 : Tree 12 := .close 30 0x71a881a77184817487a1874184a08490984084a7a087718370838173a073807387a1a0517051a3218490984084a78073507387a275a182a1a471a271
private theorem box27686_7_gram978_checked : box27686_7_gram978.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram976_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram978_run (by decide +kernel)

def box27686_7_gram976 : Tree 12 := .split 2 0x82737031 1 10 (87828585099816) box27686_7_gram977 box27686_7_gram978
private theorem box27686_7_gram976_checked : box27686_7_gram976.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram975_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram976_run box27686_7_gram976_left_eq box27686_7_gram976_right_eq box27686_7_gram977_checked box27686_7_gram978_checked

private def box27686_7_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram975_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531))).map Grid.toRows)
private def box27686_7_gram979_run0 : Option (Grid 12) := box27686_7_gram979_run0Rows.map Grid.ofRows
private theorem box27686_7_gram979_run0_eq : (box27686_7_gram975_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531)) = box27686_7_gram979_run0 := by decide +kernel

private theorem box27686_7_gram979_run : box27686_7_gram975_right.bind (run row27686Orientation.signs 11 0x51a7a18787a571a5a1758573713287a1327187317531) = box27686_7_gram979_run0 :=
  box27686_7_gram979_run0_eq

def box27686_7_gram979 : Tree 12 := .close 11 0x51a7a18787a571a5a1758573713287a1327187317531
private theorem box27686_7_gram979_checked : box27686_7_gram979.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram975_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram979_run (by decide +kernel)

def box27686_7_gram975 : Tree 12 := .split 13 0x21303210a27321303210823021303210217375a1847132718731 3 7 (132888305317364) box27686_7_gram976 box27686_7_gram979
theorem box27686_7_gram975_checked : box27686_7_gram975.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram974_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram975_run box27686_7_gram975_left_eq box27686_7_gram975_right_eq box27686_7_gram976_checked box27686_7_gram979_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
