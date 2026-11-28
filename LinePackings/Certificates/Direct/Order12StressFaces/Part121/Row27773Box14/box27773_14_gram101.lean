module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box14.Bounds

/-! # Gram checks for row 27773 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram65_right.bind (run row27773Orientation.signs 2 0x43904051))).map Grid.toRows)
private def box27773_14_gram101_run0 : Option (Grid 12) := box27773_14_gram101_run0Rows.map Grid.ofRows
private theorem box27773_14_gram101_run0_eq : (box27773_14_gram65_right.bind (run row27773Orientation.signs 2 0x43904051)) = box27773_14_gram101_run0 := by decide +kernel

private theorem box27773_14_gram101_run : box27773_14_gram65_right.bind (run row27773Orientation.signs 2 0x43904051) = box27773_14_gram101_run0 :=
  box27773_14_gram101_run0_eq

private def box27773_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram101_run0 0 0 1 2 (60606597546663) false).map Grid.toRows)
private def box27773_14_gram101_left : Option (Grid 12) := box27773_14_gram101_leftRows.map Grid.ofRows
private theorem box27773_14_gram101_left_eq : splitChild? row27773Orientation.signs box27773_14_gram101_run0 0 0 1 2 (60606597546663) false = box27773_14_gram101_left := by decide +kernel

private def box27773_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram101_run0 0 0 1 2 (60606597546663) true).map Grid.toRows)
private def box27773_14_gram101_right : Option (Grid 12) := box27773_14_gram101_rightRows.map Grid.ofRows
private theorem box27773_14_gram101_right_eq : splitChild? row27773Orientation.signs box27773_14_gram101_run0 0 0 1 2 (60606597546663) true = box27773_14_gram101_right := by decide +kernel

private theorem box27773_14_gram102_run : box27773_14_gram101_left.bind (run row27773Orientation.signs 0 0x0) = box27773_14_gram101_left :=
  run_from_zero row27773Orientation.signs 0 box27773_14_gram101_left

private def box27773_14_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram101_left 0 0 0 5 (187252933878527) false).map Grid.toRows)
private def box27773_14_gram102_left : Option (Grid 12) := box27773_14_gram102_leftRows.map Grid.ofRows
private theorem box27773_14_gram102_left_eq : splitChild? row27773Orientation.signs box27773_14_gram101_left 0 0 0 5 (187252933878527) false = box27773_14_gram102_left := by decide +kernel

private def box27773_14_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_14_gram101_left 0 0 0 5 (187252933878527) true).map Grid.toRows)
private def box27773_14_gram102_right : Option (Grid 12) := box27773_14_gram102_rightRows.map Grid.ofRows
private theorem box27773_14_gram102_right_eq : splitChild? row27773Orientation.signs box27773_14_gram101_left 0 0 0 5 (187252933878527) true = box27773_14_gram102_right := by decide +kernel

private def box27773_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram102_left.bind (run row27773Orientation.signs 4 0x3041403143505310))).map Grid.toRows)
private def box27773_14_gram103_run0 : Option (Grid 12) := box27773_14_gram103_run0Rows.map Grid.ofRows
private theorem box27773_14_gram103_run0_eq : (box27773_14_gram102_left.bind (run row27773Orientation.signs 4 0x3041403143505310)) = box27773_14_gram103_run0 := by decide +kernel

private theorem box27773_14_gram103_run : box27773_14_gram102_left.bind (run row27773Orientation.signs 4 0x3041403143505310) = box27773_14_gram103_run0 :=
  box27773_14_gram103_run0_eq

def box27773_14_gram103 : Tree 12 := .close 4 0x3041403143505310
private theorem box27773_14_gram103_checked : box27773_14_gram103.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram102_left = true :=
  Tree.checkToFrom_close_eq box27773_14_gram103_run (by decide +kernel)

private def box27773_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram102_right.bind (run row27773Orientation.signs 3 0x543143505310))).map Grid.toRows)
private def box27773_14_gram104_run0 : Option (Grid 12) := box27773_14_gram104_run0Rows.map Grid.ofRows
private theorem box27773_14_gram104_run0_eq : (box27773_14_gram102_right.bind (run row27773Orientation.signs 3 0x543143505310)) = box27773_14_gram104_run0 := by decide +kernel

private theorem box27773_14_gram104_run : box27773_14_gram102_right.bind (run row27773Orientation.signs 3 0x543143505310) = box27773_14_gram104_run0 :=
  box27773_14_gram104_run0_eq

def box27773_14_gram104 : Tree 12 := .close 3 0x543143505310
private theorem box27773_14_gram104_checked : box27773_14_gram104.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram102_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram104_run (by decide +kernel)

def box27773_14_gram102 : Tree 12 := .split 0 0x0 0 5 (187252933878527) box27773_14_gram103 box27773_14_gram104
private theorem box27773_14_gram102_checked : box27773_14_gram102.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram101_left = true :=
  Tree.checkToFrom_split_eq box27773_14_gram102_run box27773_14_gram102_left_eq box27773_14_gram102_right_eq box27773_14_gram103_checked box27773_14_gram104_checked

private def box27773_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_14_gram101_right.bind (run row27773Orientation.signs 5 0x30414321425152103210))).map Grid.toRows)
private def box27773_14_gram105_run0 : Option (Grid 12) := box27773_14_gram105_run0Rows.map Grid.ofRows
private theorem box27773_14_gram105_run0_eq : (box27773_14_gram101_right.bind (run row27773Orientation.signs 5 0x30414321425152103210)) = box27773_14_gram105_run0 := by decide +kernel

private theorem box27773_14_gram105_run : box27773_14_gram101_right.bind (run row27773Orientation.signs 5 0x30414321425152103210) = box27773_14_gram105_run0 :=
  box27773_14_gram105_run0_eq

def box27773_14_gram105 : Tree 12 := .close 5 0x30414321425152103210
private theorem box27773_14_gram105_checked : box27773_14_gram105.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box27773_14_gram105_run (by decide +kernel)

def box27773_14_gram101 : Tree 12 := .split 2 0x43904051 1 2 (60606597546663) box27773_14_gram102 box27773_14_gram105
theorem box27773_14_gram101_checked : box27773_14_gram101.checkToFrom row27773Orientation.signs (fun _ => false) box27773_14_gram65_right = true :=
  Tree.checkToFrom_split_eq box27773_14_gram101_run box27773_14_gram101_left_eq box27773_14_gram101_right_eq box27773_14_gram102_checked box27773_14_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
