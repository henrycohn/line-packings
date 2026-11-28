module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box14.Bounds

/-! # Gram checks for row 30493 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30493_14_gram1_run : box30493_14_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram0_left

private def box30493_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_left 0 0 2 3 (63173669283730) false).map Grid.toRows)
private def box30493_14_gram1_left : Option (Grid 12) := box30493_14_gram1_leftRows.map Grid.ofRows
private theorem box30493_14_gram1_left_eq : splitChild? row30493Orientation.signs box30493_14_gram0_left 0 0 2 3 (63173669283730) false = box30493_14_gram1_left := by decide +kernel

private def box30493_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram0_left 0 0 2 3 (63173669283730) true).map Grid.toRows)
private def box30493_14_gram1_right : Option (Grid 12) := box30493_14_gram1_rightRows.map Grid.ofRows
private theorem box30493_14_gram1_right_eq : splitChild? row30493Orientation.signs box30493_14_gram0_left 0 0 2 3 (63173669283730) true = box30493_14_gram1_right := by decide +kernel

private def box30493_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram1_left.bind (run row30493Orientation.signs 1 0x7320))).map Grid.toRows)
private def box30493_14_gram2_run0 : Option (Grid 12) := box30493_14_gram2_run0Rows.map Grid.ofRows
private theorem box30493_14_gram2_run0_eq : (box30493_14_gram1_left.bind (run row30493Orientation.signs 1 0x7320)) = box30493_14_gram2_run0 := by decide +kernel

private theorem box30493_14_gram2_run : box30493_14_gram1_left.bind (run row30493Orientation.signs 1 0x7320) = box30493_14_gram2_run0 :=
  box30493_14_gram2_run0_eq

def box30493_14_gram2 : Tree 12 := .close 1 0x7320
private theorem box30493_14_gram2_checked : box30493_14_gram2.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram2_run (by decide +kernel)

private theorem box30493_14_gram3_run : box30493_14_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_14_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_14_gram1_right

private def box30493_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram1_right 0 0 2 3 (73981150798451) false).map Grid.toRows)
private def box30493_14_gram3_left : Option (Grid 12) := box30493_14_gram3_leftRows.map Grid.ofRows
private theorem box30493_14_gram3_left_eq : splitChild? row30493Orientation.signs box30493_14_gram1_right 0 0 2 3 (73981150798451) false = box30493_14_gram3_left := by decide +kernel

private def box30493_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_14_gram1_right 0 0 2 3 (73981150798451) true).map Grid.toRows)
private def box30493_14_gram3_right : Option (Grid 12) := box30493_14_gram3_rightRows.map Grid.ofRows
private theorem box30493_14_gram3_right_eq : splitChild? row30493Orientation.signs box30493_14_gram1_right 0 0 2 3 (73981150798451) true = box30493_14_gram3_right := by decide +kernel

private def box30493_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram3_left.bind (run row30493Orientation.signs 7 0x7032327070323270703232707032))).map Grid.toRows)
private def box30493_14_gram4_run0 : Option (Grid 12) := box30493_14_gram4_run0Rows.map Grid.ofRows
private theorem box30493_14_gram4_run0_eq : (box30493_14_gram3_left.bind (run row30493Orientation.signs 7 0x7032327070323270703232707032)) = box30493_14_gram4_run0 := by decide +kernel

private theorem box30493_14_gram4_run : box30493_14_gram3_left.bind (run row30493Orientation.signs 7 0x7032327070323270703232707032) = box30493_14_gram4_run0 :=
  box30493_14_gram4_run0_eq

def box30493_14_gram4 : Tree 12 := .close 7 0x7032327070323270703232707032
private theorem box30493_14_gram4_checked : box30493_14_gram4.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box30493_14_gram4_run (by decide +kernel)

private def box30493_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_14_gram3_right.bind (run row30493Orientation.signs 3 0x205350212153))).map Grid.toRows)
private def box30493_14_gram5_run0 : Option (Grid 12) := box30493_14_gram5_run0Rows.map Grid.ofRows
private theorem box30493_14_gram5_run0_eq : (box30493_14_gram3_right.bind (run row30493Orientation.signs 3 0x205350212153)) = box30493_14_gram5_run0 := by decide +kernel

private theorem box30493_14_gram5_run : box30493_14_gram3_right.bind (run row30493Orientation.signs 3 0x205350212153) = box30493_14_gram5_run0 :=
  box30493_14_gram5_run0_eq

def box30493_14_gram5 : Tree 12 := .close 3 0x205350212153
private theorem box30493_14_gram5_checked : box30493_14_gram5.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box30493_14_gram5_run (by decide +kernel)

def box30493_14_gram3 : Tree 12 := .split 0 0x0 2 3 (73981150798451) box30493_14_gram4 box30493_14_gram5
private theorem box30493_14_gram3_checked : box30493_14_gram3.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30493_14_gram3_run box30493_14_gram3_left_eq box30493_14_gram3_right_eq box30493_14_gram4_checked box30493_14_gram5_checked

def box30493_14_gram1 : Tree 12 := .split 0 0x0 2 3 (63173669283730) box30493_14_gram2 box30493_14_gram3
theorem box30493_14_gram1_checked : box30493_14_gram1.checkToFrom row30493Orientation.signs (fun _ => false) box30493_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30493_14_gram1_run box30493_14_gram1_left_eq box30493_14_gram1_right_eq box30493_14_gram2_checked box30493_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
