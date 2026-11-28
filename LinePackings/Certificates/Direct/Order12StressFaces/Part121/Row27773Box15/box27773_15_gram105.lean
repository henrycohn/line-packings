module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box15.Bounds

/-! # Gram checks for row 27773 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram67_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_15_gram105_run0 : Option (Grid 12) := box27773_15_gram105_run0Rows.map Grid.ofRows
private theorem box27773_15_gram105_run0_eq : (box27773_15_gram67_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_15_gram105_run0 := by decide +kernel

private theorem box27773_15_gram105_run : box27773_15_gram67_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_15_gram105_run0 :=
  box27773_15_gram105_run0_eq

private def box27773_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram105_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box27773_15_gram105_left : Option (Grid 12) := box27773_15_gram105_leftRows.map Grid.ofRows
private theorem box27773_15_gram105_left_eq : splitChild? row27773Orientation.signs box27773_15_gram105_run0 0 0 1 2 (61567976695786) false = box27773_15_gram105_left := by decide +kernel

private def box27773_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram105_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box27773_15_gram105_right : Option (Grid 12) := box27773_15_gram105_rightRows.map Grid.ofRows
private theorem box27773_15_gram105_right_eq : splitChild? row27773Orientation.signs box27773_15_gram105_run0 0 0 1 2 (61567976695786) true = box27773_15_gram105_right := by decide +kernel

private theorem box27773_15_gram106_run : box27773_15_gram105_left.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram105_left :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram105_left

private def box27773_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram105_left 0 0 0 5 (187705735890370) false).map Grid.toRows)
private def box27773_15_gram106_left : Option (Grid 12) := box27773_15_gram106_leftRows.map Grid.ofRows
private theorem box27773_15_gram106_left_eq : splitChild? row27773Orientation.signs box27773_15_gram105_left 0 0 0 5 (187705735890370) false = box27773_15_gram106_left := by decide +kernel

private def box27773_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram105_left 0 0 0 5 (187705735890370) true).map Grid.toRows)
private def box27773_15_gram106_right : Option (Grid 12) := box27773_15_gram106_rightRows.map Grid.ofRows
private theorem box27773_15_gram106_right_eq : splitChild? row27773Orientation.signs box27773_15_gram105_left 0 0 0 5 (187705735890370) true = box27773_15_gram106_right := by decide +kernel

private def box27773_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram106_left.bind (run row27773Orientation.signs 4 0x3041403143505310))).map Grid.toRows)
private def box27773_15_gram107_run0 : Option (Grid 12) := box27773_15_gram107_run0Rows.map Grid.ofRows
private theorem box27773_15_gram107_run0_eq : (box27773_15_gram106_left.bind (run row27773Orientation.signs 4 0x3041403143505310)) = box27773_15_gram107_run0 := by decide +kernel

private theorem box27773_15_gram107_run : box27773_15_gram106_left.bind (run row27773Orientation.signs 4 0x3041403143505310) = box27773_15_gram107_run0 :=
  box27773_15_gram107_run0_eq

def box27773_15_gram107 : Tree 12 := .close 4 0x3041403143505310
private theorem box27773_15_gram107_checked : box27773_15_gram107.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram106_left = true :=
  Tree.checkToFrom_close_eq box27773_15_gram107_run (by decide +kernel)

private def box27773_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram106_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_15_gram108_run0 : Option (Grid 12) := box27773_15_gram108_run0Rows.map Grid.ofRows
private theorem box27773_15_gram108_run0_eq : (box27773_15_gram106_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_15_gram108_run0 := by decide +kernel

private theorem box27773_15_gram108_run : box27773_15_gram106_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_15_gram108_run0 :=
  box27773_15_gram108_run0_eq

def box27773_15_gram108 : Tree 12 := .close 3 0x543143505310
private theorem box27773_15_gram108_checked : box27773_15_gram108.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram108_run (by decide +kernel)

def box27773_15_gram106 : Tree 12 := .split 0 0x0 0 5 (187705735890370) box27773_15_gram107 box27773_15_gram108
private theorem box27773_15_gram106_checked : box27773_15_gram106.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box27773_15_gram106_run box27773_15_gram106_left_eq box27773_15_gram106_right_eq box27773_15_gram107_checked box27773_15_gram108_checked

private def box27773_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram105_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_15_gram109_run0 : Option (Grid 12) := box27773_15_gram109_run0Rows.map Grid.ofRows
private theorem box27773_15_gram109_run0_eq : (box27773_15_gram105_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_15_gram109_run0 := by decide +kernel

private theorem box27773_15_gram109_run : box27773_15_gram105_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_15_gram109_run0 :=
  box27773_15_gram109_run0_eq

def box27773_15_gram109 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_15_gram109_checked : box27773_15_gram109.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box27773_15_gram109_run (by decide +kernel)

def box27773_15_gram105 : Tree 12 := .split 2 0x43904051 1 2 (61567976695786) box27773_15_gram106 box27773_15_gram109
theorem box27773_15_gram105_checked : box27773_15_gram105.checkToFrom row27773Orientation.signs (fun _ => false) box27773_15_gram67_right = true :=
  Tree.checkToFrom_split_eq box27773_15_gram105_run box27773_15_gram105_left_eq box27773_15_gram105_right_eq box27773_15_gram106_checked box27773_15_gram109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
