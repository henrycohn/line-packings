module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram172_run : box27686_1_gram171_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram171_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram171_left

private def box27686_1_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram171_left 0 0 1 7 (-61648127543458) false).map Grid.toRows)
private def box27686_1_gram172_left : Option (Grid 12) := box27686_1_gram172_leftRows.map Grid.ofRows
private theorem box27686_1_gram172_left_eq : splitChild? row27686Orientation.signs box27686_1_gram171_left 0 0 1 7 (-61648127543458) false = box27686_1_gram172_left := by decide +kernel

private def box27686_1_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram171_left 0 0 1 7 (-61648127543458) true).map Grid.toRows)
private def box27686_1_gram172_right : Option (Grid 12) := box27686_1_gram172_rightRows.map Grid.ofRows
private theorem box27686_1_gram172_right_eq : splitChild? row27686Orientation.signs box27686_1_gram171_left 0 0 1 7 (-61648127543458) true = box27686_1_gram172_right := by decide +kernel

private theorem box27686_1_gram173_run : box27686_1_gram172_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram172_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram172_left

private def box27686_1_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram172_left 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram173_left : Option (Grid 12) := box27686_1_gram173_leftRows.map Grid.ofRows
private theorem box27686_1_gram173_left_eq : splitChild? row27686Orientation.signs box27686_1_gram172_left 0 0 1 10 (156654255211450) false = box27686_1_gram173_left := by decide +kernel

private def box27686_1_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram172_left 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram173_right : Option (Grid 12) := box27686_1_gram173_rightRows.map Grid.ofRows
private theorem box27686_1_gram173_right_eq : splitChild? row27686Orientation.signs box27686_1_gram172_left 0 0 1 10 (156654255211450) true = box27686_1_gram173_right := by decide +kernel

private def box27686_1_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram173_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471))).map Grid.toRows)
private def box27686_1_gram174_run0 : Option (Grid 12) := box27686_1_gram174_run0Rows.map Grid.ofRows
private theorem box27686_1_gram174_run0_eq : (box27686_1_gram173_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471)) = box27686_1_gram174_run0 := by decide +kernel

private theorem box27686_1_gram174_run : box27686_1_gram173_left.bind (run row27686Orientation.signs 9 0x31744371437554717341437575a154a1a471) = box27686_1_gram174_run0 :=
  box27686_1_gram174_run0_eq

def box27686_1_gram174 : Tree 12 := .close 9 0x31744371437554717341437575a154a1a471
private theorem box27686_1_gram174_checked : box27686_1_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram174_run (by decide +kernel)

private def box27686_1_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram173_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471))).map Grid.toRows)
private def box27686_1_gram175_run0 : Option (Grid 12) := box27686_1_gram175_run0Rows.map Grid.ofRows
private theorem box27686_1_gram175_run0_eq : (box27686_1_gram173_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471)) = box27686_1_gram175_run0 := by decide +kernel

private theorem box27686_1_gram175_run : box27686_1_gram173_right.bind (run row27686Orientation.signs 6 0x7341437571a375a154a1a471) = box27686_1_gram175_run0 :=
  box27686_1_gram175_run0_eq

def box27686_1_gram175 : Tree 12 := .close 6 0x7341437571a375a154a1a471
private theorem box27686_1_gram175_checked : box27686_1_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram173_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram175_run (by decide +kernel)

def box27686_1_gram173 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram174 box27686_1_gram175
private theorem box27686_1_gram173_checked : box27686_1_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram173_run box27686_1_gram173_left_eq box27686_1_gram173_right_eq box27686_1_gram174_checked box27686_1_gram175_checked

private def box27686_1_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram172_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031))).map Grid.toRows)
private def box27686_1_gram176_run0 : Option (Grid 12) := box27686_1_gram176_run0Rows.map Grid.ofRows
private theorem box27686_1_gram176_run0_eq : (box27686_1_gram172_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031)) = box27686_1_gram176_run0 := by decide +kernel

private theorem box27686_1_gram176_run : box27686_1_gram172_right.bind (run row27686Orientation.signs 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031) = box27686_1_gram176_run0 :=
  box27686_1_gram176_run0_eq

def box27686_1_gram176 : Tree 12 := .close 20 0x70212170213071203210217370327031327021307320703270313270732070327031327073207031
private theorem box27686_1_gram176_checked : box27686_1_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram172_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram176_run (by decide +kernel)

def box27686_1_gram172 : Tree 12 := .split 0 0x0 1 7 (-61648127543458) box27686_1_gram173 box27686_1_gram176
theorem box27686_1_gram172_checked : box27686_1_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram172_run box27686_1_gram172_left_eq box27686_1_gram172_right_eq box27686_1_gram173_checked box27686_1_gram176_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
