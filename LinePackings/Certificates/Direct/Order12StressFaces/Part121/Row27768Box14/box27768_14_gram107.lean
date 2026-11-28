module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27768Box14.Bounds

/-! # Gram checks for row 27768 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27768_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram69_right.bind (run row27768Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27768_14_gram107_run0 : Option (Grid 12) := box27768_14_gram107_run0Rows.map Grid.ofRows
private theorem box27768_14_gram107_run0_eq : (box27768_14_gram69_right.bind (run row27768Orientation.signs 2 0x43904051)) = box27768_14_gram107_run0 := by decide +kernel

private theorem box27768_14_gram107_run : box27768_14_gram69_right.bind (run row27768Orientation.signs 2 0x43904051) = box27768_14_gram107_run0 :=
  box27768_14_gram107_run0_eq

private def box27768_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram107_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
private def box27768_14_gram107_left : Option (Grid 12) := box27768_14_gram107_leftRows.map Grid.ofRows
private theorem box27768_14_gram107_left_eq : splitChild? row27768Orientation.signs box27768_14_gram107_run0 0 0 1 2 (60606597546663) false = box27768_14_gram107_left := by decide +kernel

private def box27768_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram107_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
private def box27768_14_gram107_right : Option (Grid 12) := box27768_14_gram107_rightRows.map Grid.ofRows
private theorem box27768_14_gram107_right_eq : splitChild? row27768Orientation.signs box27768_14_gram107_run0 0 0 1 2 (60606597546663) true = box27768_14_gram107_right := by decide +kernel

private theorem box27768_14_gram108_run : box27768_14_gram107_left.bind (run row27768Orientation.signs 0 0x0) = box27768_14_gram107_left :=
  run_from_zero row27768Orientation.signs 0 box27768_14_gram107_left

private def box27768_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram107_left 0 0 0 5 (187252933878527) false).map Grid.toRows)
private def box27768_14_gram108_left : Option (Grid 12) := box27768_14_gram108_leftRows.map Grid.ofRows
private theorem box27768_14_gram108_left_eq : splitChild? row27768Orientation.signs box27768_14_gram107_left 0 0 0 5 (187252933878527) false = box27768_14_gram108_left := by decide +kernel

private def box27768_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27768Orientation.signs box27768_14_gram107_left 0 0 0 5 (187252933878527) true).map Grid.toRows)
private def box27768_14_gram108_right : Option (Grid 12) := box27768_14_gram108_rightRows.map Grid.ofRows
private theorem box27768_14_gram108_right_eq : splitChild? row27768Orientation.signs box27768_14_gram107_left 0 0 0 5 (187252933878527) true = box27768_14_gram108_right := by decide +kernel

private def box27768_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram108_left.bind (run row27768Orientation.signs 4 0x3041403143505310))).map Grid.toRows)
private def box27768_14_gram109_run0 : Option (Grid 12) := box27768_14_gram109_run0Rows.map Grid.ofRows
private theorem box27768_14_gram109_run0_eq : (box27768_14_gram108_left.bind (run row27768Orientation.signs 4 0x3041403143505310)) = box27768_14_gram109_run0 := by decide +kernel

private theorem box27768_14_gram109_run : box27768_14_gram108_left.bind (run row27768Orientation.signs 4 0x3041403143505310) = box27768_14_gram109_run0 :=
  box27768_14_gram109_run0_eq

def box27768_14_gram109 : Tree 12 := .close 4 0x3041403143505310
private theorem box27768_14_gram109_checked : box27768_14_gram109.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram108_left = true :=
  Tree.checkToFrom_close_eq box27768_14_gram109_run (by decide +kernel)

private def box27768_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram108_right.bind (run row27768Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27768_14_gram110_run0 : Option (Grid 12) := box27768_14_gram110_run0Rows.map Grid.ofRows
private theorem box27768_14_gram110_run0_eq : (box27768_14_gram108_right.bind (run row27768Orientation.signs 3 0x543143505310)) = box27768_14_gram110_run0 := by decide +kernel

private theorem box27768_14_gram110_run : box27768_14_gram108_right.bind (run row27768Orientation.signs 3 0x543143505310) = box27768_14_gram110_run0 :=
  box27768_14_gram110_run0_eq

def box27768_14_gram110 : Tree 12 := .close 3 0x543143505310
private theorem box27768_14_gram110_checked : box27768_14_gram110.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram108_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram110_run (by decide +kernel)

def box27768_14_gram108 : Tree 12 := .split 0 0x0 0 5 (187252933878527) box27768_14_gram109 box27768_14_gram110
private theorem box27768_14_gram108_checked : box27768_14_gram108.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram107_left = true :=
  Tree.checkToFrom_split_eq box27768_14_gram108_run box27768_14_gram108_left_eq box27768_14_gram108_right_eq box27768_14_gram109_checked box27768_14_gram110_checked

private def box27768_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27768_14_gram107_right.bind (run row27768Orientation.signs 4 0x521021a552a15210))).map Grid.toRows)
private def box27768_14_gram111_run0 : Option (Grid 12) := box27768_14_gram111_run0Rows.map Grid.ofRows
private theorem box27768_14_gram111_run0_eq : (box27768_14_gram107_right.bind (run row27768Orientation.signs 4 0x521021a552a15210)) = box27768_14_gram111_run0 := by decide +kernel

private theorem box27768_14_gram111_run : box27768_14_gram107_right.bind (run row27768Orientation.signs 4 0x521021a552a15210) = box27768_14_gram111_run0 :=
  box27768_14_gram111_run0_eq

def box27768_14_gram111 : Tree 12 := .close 4 0x521021a552a15210
private theorem box27768_14_gram111_checked : box27768_14_gram111.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box27768_14_gram111_run (by decide +kernel)

def box27768_14_gram107 : Tree 12 := .split 2 0x43904051 1 2 (60606597546663) box27768_14_gram108 box27768_14_gram111
theorem box27768_14_gram107_checked : box27768_14_gram107.checkToFrom row27768Orientation.signs (fun _ => false) box27768_14_gram69_right = true :=
  Tree.checkToFrom_split_eq box27768_14_gram107_run box27768_14_gram107_left_eq box27768_14_gram107_right_eq box27768_14_gram108_checked box27768_14_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
