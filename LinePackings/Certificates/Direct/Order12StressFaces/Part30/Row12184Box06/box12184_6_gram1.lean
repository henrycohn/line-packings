module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Box06.Bounds

/-! # Gram checks for row 12184 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12184_6_gram1_run : box12184_6_gram0_left.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram0_left :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram0_left

private def box12184_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram0_left 0 0 0 7 (115447380884958) false).map Grid.toRows)
private def box12184_6_gram1_left : Option (Grid 12) := box12184_6_gram1_leftRows.map Grid.ofRows
private theorem box12184_6_gram1_left_eq : splitChild? row12184Orientation.signs box12184_6_gram0_left 0 0 0 7 (115447380884958) false = box12184_6_gram1_left := by decide +kernel

private def box12184_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram0_left 0 0 0 7 (115447380884958) true).map Grid.toRows)
private def box12184_6_gram1_right : Option (Grid 12) := box12184_6_gram1_rightRows.map Grid.ofRows
private theorem box12184_6_gram1_right_eq : splitChild? row12184Orientation.signs box12184_6_gram0_left 0 0 0 7 (115447380884958) true = box12184_6_gram1_right := by decide +kernel

private def box12184_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram1_left.bind (run row12184Orientation.signs 8 0x875085b787b587a58570873087a58570))).map Grid.toRows)
private def box12184_6_gram2_run0 : Option (Grid 12) := box12184_6_gram2_run0Rows.map Grid.ofRows
private theorem box12184_6_gram2_run0_eq : (box12184_6_gram1_left.bind (run row12184Orientation.signs 8 0x875085b787b587a58570873087a58570)) = box12184_6_gram2_run0 := by decide +kernel

private theorem box12184_6_gram2_run : box12184_6_gram1_left.bind (run row12184Orientation.signs 8 0x875085b787b587a58570873087a58570) = box12184_6_gram2_run0 :=
  box12184_6_gram2_run0_eq

def box12184_6_gram2 : Tree 12 := .close 8 0x875085b787b587a58570873087a58570
private theorem box12184_6_gram2_checked : box12184_6_gram2.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram2_run (by decide +kernel)

private def box12184_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram1_right.bind (run row12184Orientation.signs 4 0x7053532050735320))).map Grid.toRows)
private def box12184_6_gram3_run0 : Option (Grid 12) := box12184_6_gram3_run0Rows.map Grid.ofRows
private theorem box12184_6_gram3_run0_eq : (box12184_6_gram1_right.bind (run row12184Orientation.signs 4 0x7053532050735320)) = box12184_6_gram3_run0 := by decide +kernel

private theorem box12184_6_gram3_run : box12184_6_gram1_right.bind (run row12184Orientation.signs 4 0x7053532050735320) = box12184_6_gram3_run0 :=
  box12184_6_gram3_run0_eq

private def box12184_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram3_run0 0 0 0 5 (76641061521116) false).map Grid.toRows)
private def box12184_6_gram3_left : Option (Grid 12) := box12184_6_gram3_leftRows.map Grid.ofRows
private theorem box12184_6_gram3_left_eq : splitChild? row12184Orientation.signs box12184_6_gram3_run0 0 0 0 5 (76641061521116) false = box12184_6_gram3_left := by decide +kernel

private def box12184_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram3_run0 0 0 0 5 (76641061521116) true).map Grid.toRows)
private def box12184_6_gram3_right : Option (Grid 12) := box12184_6_gram3_rightRows.map Grid.ofRows
private theorem box12184_6_gram3_right_eq : splitChild? row12184Orientation.signs box12184_6_gram3_run0 0 0 0 5 (76641061521116) true = box12184_6_gram3_right := by decide +kernel

private def box12184_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram3_left.bind (run row12184Orientation.signs 2 0x75305320))).map Grid.toRows)
private def box12184_6_gram4_run0 : Option (Grid 12) := box12184_6_gram4_run0Rows.map Grid.ofRows
private theorem box12184_6_gram4_run0_eq : (box12184_6_gram3_left.bind (run row12184Orientation.signs 2 0x75305320)) = box12184_6_gram4_run0 := by decide +kernel

private theorem box12184_6_gram4_run : box12184_6_gram3_left.bind (run row12184Orientation.signs 2 0x75305320) = box12184_6_gram4_run0 :=
  box12184_6_gram4_run0_eq

def box12184_6_gram4 : Tree 12 := .close 2 0x75305320
private theorem box12184_6_gram4_checked : box12184_6_gram4.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram4_run (by decide +kernel)

private theorem box12184_6_gram5_run : box12184_6_gram3_right.bind (run row12184Orientation.signs 0 0x0) = box12184_6_gram3_right :=
  run_from_zero row12184Orientation.signs 0 box12184_6_gram3_right

private def box12184_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram3_right 0 0 0 7 (175992311284208) false).map Grid.toRows)
private def box12184_6_gram5_left : Option (Grid 12) := box12184_6_gram5_leftRows.map Grid.ofRows
private theorem box12184_6_gram5_left_eq : splitChild? row12184Orientation.signs box12184_6_gram3_right 0 0 0 7 (175992311284208) false = box12184_6_gram5_left := by decide +kernel

private def box12184_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_6_gram3_right 0 0 0 7 (175992311284208) true).map Grid.toRows)
private def box12184_6_gram5_right : Option (Grid 12) := box12184_6_gram5_rightRows.map Grid.ofRows
private theorem box12184_6_gram5_right_eq : splitChild? row12184Orientation.signs box12184_6_gram3_right 0 0 0 7 (175992311284208) true = box12184_6_gram5_right := by decide +kernel

private def box12184_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram5_left.bind (run row12184Orientation.signs 2 0x70535370))).map Grid.toRows)
private def box12184_6_gram6_run0 : Option (Grid 12) := box12184_6_gram6_run0Rows.map Grid.ofRows
private theorem box12184_6_gram6_run0_eq : (box12184_6_gram5_left.bind (run row12184Orientation.signs 2 0x70535370)) = box12184_6_gram6_run0 := by decide +kernel

private theorem box12184_6_gram6_run : box12184_6_gram5_left.bind (run row12184Orientation.signs 2 0x70535370) = box12184_6_gram6_run0 :=
  box12184_6_gram6_run0_eq

def box12184_6_gram6 : Tree 12 := .close 2 0x70535370
private theorem box12184_6_gram6_checked : box12184_6_gram6.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12184_6_gram6_run (by decide +kernel)

private def box12184_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_6_gram5_right.bind (run row12184Orientation.signs 10 0x7053537053203250532032505320327072507230))).map Grid.toRows)
private def box12184_6_gram7_run0 : Option (Grid 12) := box12184_6_gram7_run0Rows.map Grid.ofRows
private theorem box12184_6_gram7_run0_eq : (box12184_6_gram5_right.bind (run row12184Orientation.signs 10 0x7053537053203250532032505320327072507230)) = box12184_6_gram7_run0 := by decide +kernel

private theorem box12184_6_gram7_run : box12184_6_gram5_right.bind (run row12184Orientation.signs 10 0x7053537053203250532032505320327072507230) = box12184_6_gram7_run0 :=
  box12184_6_gram7_run0_eq

def box12184_6_gram7 : Tree 12 := .close 10 0x7053537053203250532032505320327072507230
private theorem box12184_6_gram7_checked : box12184_6_gram7.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box12184_6_gram7_run (by decide +kernel)

def box12184_6_gram5 : Tree 12 := .split 0 0x0 0 7 (175992311284208) box12184_6_gram6 box12184_6_gram7
private theorem box12184_6_gram5_checked : box12184_6_gram5.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram5_run box12184_6_gram5_left_eq box12184_6_gram5_right_eq box12184_6_gram6_checked box12184_6_gram7_checked

def box12184_6_gram3 : Tree 12 := .split 4 0x7053532050735320 0 5 (76641061521116) box12184_6_gram4 box12184_6_gram5
private theorem box12184_6_gram3_checked : box12184_6_gram3.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12184_6_gram3_run box12184_6_gram3_left_eq box12184_6_gram3_right_eq box12184_6_gram4_checked box12184_6_gram5_checked

def box12184_6_gram1 : Tree 12 := .split 0 0x0 0 7 (115447380884958) box12184_6_gram2 box12184_6_gram3
theorem box12184_6_gram1_checked : box12184_6_gram1.checkToFrom row12184Orientation.signs (fun _ => false) box12184_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12184_6_gram1_run box12184_6_gram1_left_eq box12184_6_gram1_right_eq box12184_6_gram2_checked box12184_6_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
