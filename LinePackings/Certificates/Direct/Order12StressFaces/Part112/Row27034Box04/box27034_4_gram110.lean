module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram109_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_4_gram110_run0 : Option (Grid 12) := box27034_4_gram110_run0Rows.map Grid.ofRows
private theorem box27034_4_gram110_run0_eq : (box27034_4_gram109_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_4_gram110_run0 := by decide +kernel

private theorem box27034_4_gram110_run : box27034_4_gram109_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_4_gram110_run0 :=
  box27034_4_gram110_run0_eq

private def box27034_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram110_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box27034_4_gram110_left : Option (Grid 12) := box27034_4_gram110_leftRows.map Grid.ofRows
private theorem box27034_4_gram110_left_eq : splitChild? row27034Orientation.signs box27034_4_gram110_run0 0 0 4 6 (-111770001300544) false = box27034_4_gram110_left := by decide +kernel

private def box27034_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram110_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box27034_4_gram110_right : Option (Grid 12) := box27034_4_gram110_rightRows.map Grid.ofRows
private theorem box27034_4_gram110_right_eq : splitChild? row27034Orientation.signs box27034_4_gram110_run0 0 0 4 6 (-111770001300544) true = box27034_4_gram110_right := by decide +kernel

private def box27034_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_4_gram111_run0 : Option (Grid 12) := box27034_4_gram111_run0Rows.map Grid.ofRows
private theorem box27034_4_gram111_run0_eq : (box27034_4_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_4_gram111_run0 := by decide +kernel

private theorem box27034_4_gram111_run : box27034_4_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_4_gram111_run0 :=
  box27034_4_gram111_run0_eq

private def box27034_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram111_run0 0 0 0 11 (63135425826827) false).map Grid.toRows)
private def box27034_4_gram111_left : Option (Grid 12) := box27034_4_gram111_leftRows.map Grid.ofRows
private theorem box27034_4_gram111_left_eq : splitChild? row27034Orientation.signs box27034_4_gram111_run0 0 0 0 11 (63135425826827) false = box27034_4_gram111_left := by decide +kernel

private def box27034_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram111_run0 0 0 0 11 (63135425826827) true).map Grid.toRows)
private def box27034_4_gram111_right : Option (Grid 12) := box27034_4_gram111_rightRows.map Grid.ofRows
private theorem box27034_4_gram111_right_eq : splitChild? row27034Orientation.signs box27034_4_gram111_run0 0 0 0 11 (63135425826827) true = box27034_4_gram111_right := by decide +kernel

private def box27034_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram111_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram112_run0 : Option (Grid 12) := box27034_4_gram112_run0Rows.map Grid.ofRows
private theorem box27034_4_gram112_run0_eq : (box27034_4_gram111_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram112_run0 := by decide +kernel

private theorem box27034_4_gram112_run : box27034_4_gram111_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram112_run0 :=
  box27034_4_gram112_run0_eq

private def box27034_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram112_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram112_left : Option (Grid 12) := box27034_4_gram112_leftRows.map Grid.ofRows
private theorem box27034_4_gram112_left_eq : splitChild? row27034Orientation.signs box27034_4_gram112_run0 0 0 0 6 (64837470614226) false = box27034_4_gram112_left := by decide +kernel

private def box27034_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram112_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram112_right : Option (Grid 12) := box27034_4_gram112_rightRows.map Grid.ofRows
private theorem box27034_4_gram112_right_eq : splitChild? row27034Orientation.signs box27034_4_gram112_run0 0 0 0 6 (64837470614226) true = box27034_4_gram112_right := by decide +kernel

private def box27034_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram112_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_4_gram113_run0 : Option (Grid 12) := box27034_4_gram113_run0Rows.map Grid.ofRows
private theorem box27034_4_gram113_run0_eq : (box27034_4_gram112_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_4_gram113_run0 := by decide +kernel

private theorem box27034_4_gram113_run : box27034_4_gram112_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_4_gram113_run0 :=
  box27034_4_gram113_run0_eq

private def box27034_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram113_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram113_left : Option (Grid 12) := box27034_4_gram113_leftRows.map Grid.ofRows
private theorem box27034_4_gram113_left_eq : splitChild? row27034Orientation.signs box27034_4_gram113_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram113_left := by decide +kernel

private def box27034_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram113_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram113_right : Option (Grid 12) := box27034_4_gram113_rightRows.map Grid.ofRows
private theorem box27034_4_gram113_right_eq : splitChild? row27034Orientation.signs box27034_4_gram113_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram113_right := by decide +kernel

private def box27034_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram113_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_4_gram114_run0 : Option (Grid 12) := box27034_4_gram114_run0Rows.map Grid.ofRows
private theorem box27034_4_gram114_run0_eq : (box27034_4_gram113_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_4_gram114_run0 := by decide +kernel

private theorem box27034_4_gram114_run : box27034_4_gram113_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_4_gram114_run0 :=
  box27034_4_gram114_run0_eq

def box27034_4_gram114 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_4_gram114_checked : box27034_4_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram113_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram114_run (by decide +kernel)

private def box27034_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram113_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_4_gram115_run0 : Option (Grid 12) := box27034_4_gram115_run0Rows.map Grid.ofRows
private theorem box27034_4_gram115_run0_eq : (box27034_4_gram113_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_4_gram115_run0 := by decide +kernel

private theorem box27034_4_gram115_run : box27034_4_gram113_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_4_gram115_run0 :=
  box27034_4_gram115_run0_eq

def box27034_4_gram115 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_4_gram115_checked : box27034_4_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram113_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram115_run (by decide +kernel)

def box27034_4_gram113 : Tree 12 := .split 1 0x90b6 4 6 (-158702531986861) box27034_4_gram114 box27034_4_gram115
private theorem box27034_4_gram113_checked : box27034_4_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram112_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram113_run box27034_4_gram113_left_eq box27034_4_gram113_right_eq box27034_4_gram114_checked box27034_4_gram115_checked

private theorem box27034_4_gram116_run : box27034_4_gram112_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram112_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram112_right

private def box27034_4_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram112_right 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram116_left : Option (Grid 12) := box27034_4_gram116_leftRows.map Grid.ofRows
private theorem box27034_4_gram116_left_eq : splitChild? row27034Orientation.signs box27034_4_gram112_right 0 0 4 6 (-158702531986861) false = box27034_4_gram116_left := by decide +kernel

private def box27034_4_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram112_right 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram116_right : Option (Grid 12) := box27034_4_gram116_rightRows.map Grid.ofRows
private theorem box27034_4_gram116_right_eq : splitChild? row27034Orientation.signs box27034_4_gram112_right 0 0 4 6 (-158702531986861) true = box27034_4_gram116_right := by decide +kernel

private def box27034_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram116_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_4_gram117_run0 : Option (Grid 12) := box27034_4_gram117_run0Rows.map Grid.ofRows
private theorem box27034_4_gram117_run0_eq : (box27034_4_gram116_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_4_gram117_run0 := by decide +kernel

private theorem box27034_4_gram117_run : box27034_4_gram116_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_4_gram117_run0 :=
  box27034_4_gram117_run0_eq

private def box27034_4_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram117_run0 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram117_left : Option (Grid 12) := box27034_4_gram117_leftRows.map Grid.ofRows
private theorem box27034_4_gram117_left_eq : splitChild? row27034Orientation.signs box27034_4_gram117_run0 0 0 0 11 (39385486352435) false = box27034_4_gram117_left := by decide +kernel

private def box27034_4_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram117_run0 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram117_right : Option (Grid 12) := box27034_4_gram117_rightRows.map Grid.ofRows
private theorem box27034_4_gram117_right_eq : splitChild? row27034Orientation.signs box27034_4_gram117_run0 0 0 0 11 (39385486352435) true = box27034_4_gram117_right := by decide +kernel

private theorem box27034_4_gram118_run : box27034_4_gram117_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram117_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram117_left

private def box27034_4_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram117_left 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram118_left : Option (Grid 12) := box27034_4_gram118_leftRows.map Grid.ofRows
private theorem box27034_4_gram118_left_eq : splitChild? row27034Orientation.signs box27034_4_gram117_left 0 0 0 6 (88303735957384) false = box27034_4_gram118_left := by decide +kernel

private def box27034_4_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram117_left 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram118_right : Option (Grid 12) := box27034_4_gram118_rightRows.map Grid.ofRows
private theorem box27034_4_gram118_right_eq : splitChild? row27034Orientation.signs box27034_4_gram117_left 0 0 0 6 (88303735957384) true = box27034_4_gram118_right := by decide +kernel

private def box27034_4_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram118_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_4_gram119_run0 : Option (Grid 12) := box27034_4_gram119_run0Rows.map Grid.ofRows
private theorem box27034_4_gram119_run0_eq : (box27034_4_gram118_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_4_gram119_run0 := by decide +kernel

private theorem box27034_4_gram119_run : box27034_4_gram118_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_4_gram119_run0 :=
  box27034_4_gram119_run0_eq

def box27034_4_gram119 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_4_gram119_checked : box27034_4_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram118_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram119_run (by decide +kernel)

private def box27034_4_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram118_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_4_gram120_run0 : Option (Grid 12) := box27034_4_gram120_run0Rows.map Grid.ofRows
private theorem box27034_4_gram120_run0_eq : (box27034_4_gram118_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_4_gram120_run0 := by decide +kernel

private theorem box27034_4_gram120_run : box27034_4_gram118_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_4_gram120_run0 :=
  box27034_4_gram120_run0_eq

private def box27034_4_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram120_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram120_left : Option (Grid 12) := box27034_4_gram120_leftRows.map Grid.ofRows
private theorem box27034_4_gram120_left_eq : splitChild? row27034Orientation.signs box27034_4_gram120_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram120_left := by decide +kernel

private def box27034_4_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram120_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram120_right : Option (Grid 12) := box27034_4_gram120_rightRows.map Grid.ofRows
private theorem box27034_4_gram120_right_eq : splitChild? row27034Orientation.signs box27034_4_gram120_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram120_right := by decide +kernel

private def box27034_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram120_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b96490b6b496b460))).map Grid.toRows)
private def box27034_4_gram121_run0 : Option (Grid 12) := box27034_4_gram121_run0Rows.map Grid.ofRows
private theorem box27034_4_gram121_run0_eq : (box27034_4_gram120_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b96490b6b496b460)) = box27034_4_gram121_run0 := by decide +kernel

private theorem box27034_4_gram121_run : box27034_4_gram120_left.bind (run row27034Orientation.signs 7 0xb92092b690b4b96490b6b496b460) = box27034_4_gram121_run0 :=
  box27034_4_gram121_run0_eq

def box27034_4_gram121 : Tree 12 := .close 7 0xb92092b690b4b96490b6b496b460
private theorem box27034_4_gram121_checked : box27034_4_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram120_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram121_run (by decide +kernel)

private def box27034_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram120_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_4_gram122_run0 : Option (Grid 12) := box27034_4_gram122_run0Rows.map Grid.ofRows
private theorem box27034_4_gram122_run0_eq : (box27034_4_gram120_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_4_gram122_run0 := by decide +kernel

private theorem box27034_4_gram122_run : box27034_4_gram120_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_4_gram122_run0 :=
  box27034_4_gram122_run0_eq

def box27034_4_gram122 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_4_gram122_checked : box27034_4_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram120_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram122_run (by decide +kernel)

def box27034_4_gram120 : Tree 12 := .split 1 0xb260 4 6 (-182168797330019) box27034_4_gram121 box27034_4_gram122
private theorem box27034_4_gram120_checked : box27034_4_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram118_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram120_run box27034_4_gram120_left_eq box27034_4_gram120_right_eq box27034_4_gram121_checked box27034_4_gram122_checked

def box27034_4_gram118 : Tree 12 := .split 0 0x0 0 6 (88303735957384) box27034_4_gram119 box27034_4_gram120
private theorem box27034_4_gram118_checked : box27034_4_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram117_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram118_run box27034_4_gram118_left_eq box27034_4_gram118_right_eq box27034_4_gram119_checked box27034_4_gram120_checked

private def box27034_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram117_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram123_run0 : Option (Grid 12) := box27034_4_gram123_run0Rows.map Grid.ofRows
private theorem box27034_4_gram123_run0_eq : (box27034_4_gram117_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram123_run0 := by decide +kernel

private theorem box27034_4_gram123_run : box27034_4_gram117_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram123_run0 :=
  box27034_4_gram123_run0_eq

private def box27034_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram123_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram123_left : Option (Grid 12) := box27034_4_gram123_leftRows.map Grid.ofRows
private theorem box27034_4_gram123_left_eq : splitChild? row27034Orientation.signs box27034_4_gram123_run0 0 0 0 6 (88303735957384) false = box27034_4_gram123_left := by decide +kernel

private def box27034_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram123_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram123_right : Option (Grid 12) := box27034_4_gram123_rightRows.map Grid.ofRows
private theorem box27034_4_gram123_right_eq : splitChild? row27034Orientation.signs box27034_4_gram123_run0 0 0 0 6 (88303735957384) true = box27034_4_gram123_right := by decide +kernel

private def box27034_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram123_left.bind (run row27034Orientation.signs 8 0x90b4b96464b0b94090b6b49664b0b460))).map Grid.toRows)
private def box27034_4_gram124_run0 : Option (Grid 12) := box27034_4_gram124_run0Rows.map Grid.ofRows
private theorem box27034_4_gram124_run0_eq : (box27034_4_gram123_left.bind (run row27034Orientation.signs 8 0x90b4b96464b0b94090b6b49664b0b460)) = box27034_4_gram124_run0 := by decide +kernel

private theorem box27034_4_gram124_run : box27034_4_gram123_left.bind (run row27034Orientation.signs 8 0x90b4b96464b0b94090b6b49664b0b460) = box27034_4_gram124_run0 :=
  box27034_4_gram124_run0_eq

def box27034_4_gram124 : Tree 12 := .close 8 0x90b4b96464b0b94090b6b49664b0b460
private theorem box27034_4_gram124_checked : box27034_4_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram123_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram124_run (by decide +kernel)

private def box27034_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram123_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_4_gram125_run0 : Option (Grid 12) := box27034_4_gram125_run0Rows.map Grid.ofRows
private theorem box27034_4_gram125_run0_eq : (box27034_4_gram123_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_4_gram125_run0 := by decide +kernel

private theorem box27034_4_gram125_run : box27034_4_gram123_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_4_gram125_run0 :=
  box27034_4_gram125_run0_eq

private def box27034_4_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram125_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram125_left : Option (Grid 12) := box27034_4_gram125_leftRows.map Grid.ofRows
private theorem box27034_4_gram125_left_eq : splitChild? row27034Orientation.signs box27034_4_gram125_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram125_left := by decide +kernel

private def box27034_4_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram125_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram125_right : Option (Grid 12) := box27034_4_gram125_rightRows.map Grid.ofRows
private theorem box27034_4_gram125_right_eq : splitChild? row27034Orientation.signs box27034_4_gram125_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram125_right := by decide +kernel

private def box27034_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram125_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964))).map Grid.toRows)
private def box27034_4_gram126_run0 : Option (Grid 12) := box27034_4_gram126_run0Rows.map Grid.ofRows
private theorem box27034_4_gram126_run0_eq : (box27034_4_gram125_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964)) = box27034_4_gram126_run0 := by decide +kernel

private theorem box27034_4_gram126_run : box27034_4_gram125_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964) = box27034_4_gram126_run0 :=
  box27034_4_gram126_run0_eq

def box27034_4_gram126 : Tree 12 := .close 6 0xb094b964906292b6b496b964
private theorem box27034_4_gram126_checked : box27034_4_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram125_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram126_run (by decide +kernel)

private def box27034_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram125_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_4_gram127_run0 : Option (Grid 12) := box27034_4_gram127_run0Rows.map Grid.ofRows
private theorem box27034_4_gram127_run0_eq : (box27034_4_gram125_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_4_gram127_run0 := by decide +kernel

private theorem box27034_4_gram127_run : box27034_4_gram125_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_4_gram127_run0 :=
  box27034_4_gram127_run0_eq

def box27034_4_gram127 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_4_gram127_checked : box27034_4_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram125_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram127_run (by decide +kernel)

def box27034_4_gram125 : Tree 12 := .split 2 0xb460b260 4 6 (-182168797330019) box27034_4_gram126 box27034_4_gram127
private theorem box27034_4_gram125_checked : box27034_4_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram125_run box27034_4_gram125_left_eq box27034_4_gram125_right_eq box27034_4_gram126_checked box27034_4_gram127_checked

def box27034_4_gram123 : Tree 12 := .split 1 0xb410 0 6 (88303735957384) box27034_4_gram124 box27034_4_gram125
private theorem box27034_4_gram123_checked : box27034_4_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram117_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram123_run box27034_4_gram123_left_eq box27034_4_gram123_right_eq box27034_4_gram124_checked box27034_4_gram125_checked

def box27034_4_gram117 : Tree 12 := .split 1 0xb496 0 11 (39385486352435) box27034_4_gram118 box27034_4_gram123
private theorem box27034_4_gram117_checked : box27034_4_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram116_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram117_run box27034_4_gram117_left_eq box27034_4_gram117_right_eq box27034_4_gram118_checked box27034_4_gram123_checked

private theorem box27034_4_gram128_run : box27034_4_gram116_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram116_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram116_right

private def box27034_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram116_right 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram128_left : Option (Grid 12) := box27034_4_gram128_leftRows.map Grid.ofRows
private theorem box27034_4_gram128_left_eq : splitChild? row27034Orientation.signs box27034_4_gram116_right 0 0 0 11 (39385486352435) false = box27034_4_gram128_left := by decide +kernel

private def box27034_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram116_right 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram128_right : Option (Grid 12) := box27034_4_gram128_rightRows.map Grid.ofRows
private theorem box27034_4_gram128_right_eq : splitChild? row27034Orientation.signs box27034_4_gram116_right 0 0 0 11 (39385486352435) true = box27034_4_gram128_right := by decide +kernel

private def box27034_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram128_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260))).map Grid.toRows)
private def box27034_4_gram129_run0 : Option (Grid 12) := box27034_4_gram129_run0Rows.map Grid.ofRows
private theorem box27034_4_gram129_run0_eq : (box27034_4_gram128_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260)) = box27034_4_gram129_run0 := by decide +kernel

private theorem box27034_4_gram129_run : box27034_4_gram128_left.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260) = box27034_4_gram129_run0 :=
  box27034_4_gram129_run0_eq

def box27034_4_gram129 : Tree 12 := .close 13 0x429692b3b96393646340631032b061b0b340b14042b0b460b260
private theorem box27034_4_gram129_checked : box27034_4_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram129_run (by decide +kernel)

private def box27034_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram128_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260))).map Grid.toRows)
private def box27034_4_gram130_run0 : Option (Grid 12) := box27034_4_gram130_run0Rows.map Grid.ofRows
private theorem box27034_4_gram130_run0_eq : (box27034_4_gram128_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260)) = box27034_4_gram130_run0 := by decide +kernel

private theorem box27034_4_gram130_run : box27034_4_gram128_right.bind (run row27034Orientation.signs 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260) = box27034_4_gram130_run0 :=
  box27034_4_gram130_run0_eq

def box27034_4_gram130 : Tree 12 := .close 13 0x429692b3b96393646340631061b0b3403240b14042b0b460b260
private theorem box27034_4_gram130_checked : box27034_4_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram130_run (by decide +kernel)

def box27034_4_gram128 : Tree 12 := .split 0 0x0 0 11 (39385486352435) box27034_4_gram129 box27034_4_gram130
private theorem box27034_4_gram128_checked : box27034_4_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram116_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram128_run box27034_4_gram128_left_eq box27034_4_gram128_right_eq box27034_4_gram129_checked box27034_4_gram130_checked

def box27034_4_gram116 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram117 box27034_4_gram128
private theorem box27034_4_gram116_checked : box27034_4_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram116_run box27034_4_gram116_left_eq box27034_4_gram116_right_eq box27034_4_gram117_checked box27034_4_gram128_checked

def box27034_4_gram112 : Tree 12 := .split 1 0xb410 0 6 (64837470614226) box27034_4_gram113 box27034_4_gram116
private theorem box27034_4_gram112_checked : box27034_4_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram112_run box27034_4_gram112_left_eq box27034_4_gram112_right_eq box27034_4_gram113_checked box27034_4_gram116_checked

private theorem box27034_4_gram131_run : box27034_4_gram111_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram111_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram111_right

private def box27034_4_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram111_right 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram131_left : Option (Grid 12) := box27034_4_gram131_leftRows.map Grid.ofRows
private theorem box27034_4_gram131_left_eq : splitChild? row27034Orientation.signs box27034_4_gram111_right 0 0 0 6 (64837470614226) false = box27034_4_gram131_left := by decide +kernel

private def box27034_4_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram111_right 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram131_right : Option (Grid 12) := box27034_4_gram131_rightRows.map Grid.ofRows
private theorem box27034_4_gram131_right_eq : splitChild? row27034Orientation.signs box27034_4_gram111_right 0 0 0 6 (64837470614226) true = box27034_4_gram131_right := by decide +kernel

private def box27034_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram131_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_4_gram132_run0 : Option (Grid 12) := box27034_4_gram132_run0Rows.map Grid.ofRows
private theorem box27034_4_gram132_run0_eq : (box27034_4_gram131_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_4_gram132_run0 := by decide +kernel

private theorem box27034_4_gram132_run : box27034_4_gram131_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_4_gram132_run0 :=
  box27034_4_gram132_run0_eq

private def box27034_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram132_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram132_left : Option (Grid 12) := box27034_4_gram132_leftRows.map Grid.ofRows
private theorem box27034_4_gram132_left_eq : splitChild? row27034Orientation.signs box27034_4_gram132_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram132_left := by decide +kernel

private def box27034_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram132_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram132_right : Option (Grid 12) := box27034_4_gram132_rightRows.map Grid.ofRows
private theorem box27034_4_gram132_right_eq : splitChild? row27034Orientation.signs box27034_4_gram132_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram132_right := by decide +kernel

private def box27034_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram132_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340))).map Grid.toRows)
private def box27034_4_gram133_run0 : Option (Grid 12) := box27034_4_gram133_run0Rows.map Grid.ofRows
private theorem box27034_4_gram133_run0_eq : (box27034_4_gram132_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340)) = box27034_4_gram133_run0 := by decide +kernel

private theorem box27034_4_gram133_run : box27034_4_gram132_left.bind (run row27034Orientation.signs 5 0x90439364b49663946340) = box27034_4_gram133_run0 :=
  box27034_4_gram133_run0_eq

private def box27034_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram133_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram133_left : Option (Grid 12) := box27034_4_gram133_leftRows.map Grid.ofRows
private theorem box27034_4_gram133_left_eq : splitChild? row27034Orientation.signs box27034_4_gram133_run0 0 0 0 11 (86885365301218) false = box27034_4_gram133_left := by decide +kernel

private def box27034_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram133_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram133_right : Option (Grid 12) := box27034_4_gram133_rightRows.map Grid.ofRows
private theorem box27034_4_gram133_right_eq : splitChild? row27034Orientation.signs box27034_4_gram133_run0 0 0 0 11 (86885365301218) true = box27034_4_gram133_right := by decide +kernel

private def box27034_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram133_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_4_gram134_run0 : Option (Grid 12) := box27034_4_gram134_run0Rows.map Grid.ofRows
private theorem box27034_4_gram134_run0_eq : (box27034_4_gram133_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_4_gram134_run0 := by decide +kernel

private theorem box27034_4_gram134_run : box27034_4_gram133_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_4_gram134_run0 :=
  box27034_4_gram134_run0_eq

private def box27034_4_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram134_run0 0 0 0 6 (41371205271068) false).map Grid.toRows)
private def box27034_4_gram134_left : Option (Grid 12) := box27034_4_gram134_leftRows.map Grid.ofRows
private theorem box27034_4_gram134_left_eq : splitChild? row27034Orientation.signs box27034_4_gram134_run0 0 0 0 6 (41371205271068) false = box27034_4_gram134_left := by decide +kernel

private def box27034_4_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram134_run0 0 0 0 6 (41371205271068) true).map Grid.toRows)
private def box27034_4_gram134_right : Option (Grid 12) := box27034_4_gram134_rightRows.map Grid.ofRows
private theorem box27034_4_gram134_right_eq : splitChild? row27034Orientation.signs box27034_4_gram134_run0 0 0 0 6 (41371205271068) true = box27034_4_gram134_right := by decide +kernel

private def box27034_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram134_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460))).map Grid.toRows)
private def box27034_4_gram135_run0 : Option (Grid 12) := box27034_4_gram135_run0Rows.map Grid.ofRows
private theorem box27034_4_gram135_run0_eq : (box27034_4_gram134_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460)) = box27034_4_gram135_run0 := by decide +kernel

private theorem box27034_4_gram135_run : box27034_4_gram134_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460) = box27034_4_gram135_run0 :=
  box27034_4_gram135_run0_eq

def box27034_4_gram135 : Tree 12 := .close 5 0xb094b964b06464b0b460
private theorem box27034_4_gram135_checked : box27034_4_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram134_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram135_run (by decide +kernel)

private def box27034_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram134_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_4_gram136_run0 : Option (Grid 12) := box27034_4_gram136_run0Rows.map Grid.ofRows
private theorem box27034_4_gram136_run0_eq : (box27034_4_gram134_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_4_gram136_run0 := by decide +kernel

private theorem box27034_4_gram136_run : box27034_4_gram134_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_4_gram136_run0 :=
  box27034_4_gram136_run0_eq

def box27034_4_gram136 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_4_gram136_checked : box27034_4_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram134_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram136_run (by decide +kernel)

def box27034_4_gram134 : Tree 12 := .split 2 0x90b6b410 0 6 (41371205271068) box27034_4_gram135 box27034_4_gram136
private theorem box27034_4_gram134_checked : box27034_4_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram133_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram134_run box27034_4_gram134_left_eq box27034_4_gram134_right_eq box27034_4_gram135_checked box27034_4_gram136_checked

private def box27034_4_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram133_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram137_run0 : Option (Grid 12) := box27034_4_gram137_run0Rows.map Grid.ofRows
private theorem box27034_4_gram137_run0_eq : (box27034_4_gram133_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram137_run0 := by decide +kernel

private theorem box27034_4_gram137_run : box27034_4_gram133_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram137_run0 :=
  box27034_4_gram137_run0_eq

private def box27034_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_run0 0 0 0 6 (41371205271068) false).map Grid.toRows)
private def box27034_4_gram137_left : Option (Grid 12) := box27034_4_gram137_leftRows.map Grid.ofRows
private theorem box27034_4_gram137_left_eq : splitChild? row27034Orientation.signs box27034_4_gram137_run0 0 0 0 6 (41371205271068) false = box27034_4_gram137_left := by decide +kernel

private def box27034_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_run0 0 0 0 6 (41371205271068) true).map Grid.toRows)
private def box27034_4_gram137_right : Option (Grid 12) := box27034_4_gram137_rightRows.map Grid.ofRows
private theorem box27034_4_gram137_right_eq : splitChild? row27034Orientation.signs box27034_4_gram137_run0 0 0 0 6 (41371205271068) true = box27034_4_gram137_right := by decide +kernel

private theorem box27034_4_gram138_run : box27034_4_gram137_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram137_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram137_left

private def box27034_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_left 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram138_left : Option (Grid 12) := box27034_4_gram138_leftRows.map Grid.ofRows
private theorem box27034_4_gram138_left_eq : splitChild? row27034Orientation.signs box27034_4_gram137_left 0 0 4 6 (-182168797330019) false = box27034_4_gram138_left := by decide +kernel

private def box27034_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_left 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram138_right : Option (Grid 12) := box27034_4_gram138_rightRows.map Grid.ofRows
private theorem box27034_4_gram138_right_eq : splitChild? row27034Orientation.signs box27034_4_gram137_left 0 0 4 6 (-182168797330019) true = box27034_4_gram138_right := by decide +kernel

private def box27034_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram138_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_4_gram139_run0 : Option (Grid 12) := box27034_4_gram139_run0Rows.map Grid.ofRows
private theorem box27034_4_gram139_run0_eq : (box27034_4_gram138_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_4_gram139_run0 := by decide +kernel

private theorem box27034_4_gram139_run : box27034_4_gram138_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_4_gram139_run0 :=
  box27034_4_gram139_run0_eq

def box27034_4_gram139 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_4_gram139_checked : box27034_4_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram138_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram139_run (by decide +kernel)

private def box27034_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram138_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_4_gram140_run0 : Option (Grid 12) := box27034_4_gram140_run0Rows.map Grid.ofRows
private theorem box27034_4_gram140_run0_eq : (box27034_4_gram138_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_4_gram140_run0 := by decide +kernel

private theorem box27034_4_gram140_run : box27034_4_gram138_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_4_gram140_run0 :=
  box27034_4_gram140_run0_eq

def box27034_4_gram140 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_4_gram140_checked : box27034_4_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram138_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram140_run (by decide +kernel)

def box27034_4_gram138 : Tree 12 := .split 0 0x0 4 6 (-182168797330019) box27034_4_gram139 box27034_4_gram140
private theorem box27034_4_gram138_checked : box27034_4_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram138_run box27034_4_gram138_left_eq box27034_4_gram138_right_eq box27034_4_gram139_checked box27034_4_gram140_checked

private theorem box27034_4_gram141_run : box27034_4_gram137_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram137_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram137_right

private def box27034_4_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_right 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram141_left : Option (Grid 12) := box27034_4_gram141_leftRows.map Grid.ofRows
private theorem box27034_4_gram141_left_eq : splitChild? row27034Orientation.signs box27034_4_gram137_right 0 0 4 6 (-182168797330019) false = box27034_4_gram141_left := by decide +kernel

private def box27034_4_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram137_right 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram141_right : Option (Grid 12) := box27034_4_gram141_rightRows.map Grid.ofRows
private theorem box27034_4_gram141_right_eq : splitChild? row27034Orientation.signs box27034_4_gram137_right 0 0 4 6 (-182168797330019) true = box27034_4_gram141_right := by decide +kernel

private def box27034_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram141_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_4_gram142_run0 : Option (Grid 12) := box27034_4_gram142_run0Rows.map Grid.ofRows
private theorem box27034_4_gram142_run0_eq : (box27034_4_gram141_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_4_gram142_run0 := by decide +kernel

private theorem box27034_4_gram142_run : box27034_4_gram141_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_4_gram142_run0 :=
  box27034_4_gram142_run0_eq

def box27034_4_gram142 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_4_gram142_checked : box27034_4_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram141_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram142_run (by decide +kernel)

private def box27034_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_4_gram143_run0 : Option (Grid 12) := box27034_4_gram143_run0Rows.map Grid.ofRows
private theorem box27034_4_gram143_run0_eq : (box27034_4_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_4_gram143_run0 := by decide +kernel

private theorem box27034_4_gram143_run : box27034_4_gram141_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_4_gram143_run0 :=
  box27034_4_gram143_run0_eq

def box27034_4_gram143 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_4_gram143_checked : box27034_4_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram141_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram143_run (by decide +kernel)

def box27034_4_gram141 : Tree 12 := .split 0 0x0 4 6 (-182168797330019) box27034_4_gram142 box27034_4_gram143
private theorem box27034_4_gram141_checked : box27034_4_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram141_run box27034_4_gram141_left_eq box27034_4_gram141_right_eq box27034_4_gram142_checked box27034_4_gram143_checked

def box27034_4_gram137 : Tree 12 := .split 1 0xb410 0 6 (41371205271068) box27034_4_gram138 box27034_4_gram141
private theorem box27034_4_gram137_checked : box27034_4_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram133_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram137_run box27034_4_gram137_left_eq box27034_4_gram137_right_eq box27034_4_gram138_checked box27034_4_gram141_checked

def box27034_4_gram133 : Tree 12 := .split 5 0x90439364b49663946340 0 11 (86885365301218) box27034_4_gram134 box27034_4_gram137
private theorem box27034_4_gram133_checked : box27034_4_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram133_run box27034_4_gram133_left_eq box27034_4_gram133_right_eq box27034_4_gram134_checked box27034_4_gram137_checked

private theorem box27034_4_gram144_run : box27034_4_gram132_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram132_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram132_right

private def box27034_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram132_right 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram144_left : Option (Grid 12) := box27034_4_gram144_leftRows.map Grid.ofRows
private theorem box27034_4_gram144_left_eq : splitChild? row27034Orientation.signs box27034_4_gram132_right 0 0 0 11 (86885365301218) false = box27034_4_gram144_left := by decide +kernel

private def box27034_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram132_right 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram144_right : Option (Grid 12) := box27034_4_gram144_rightRows.map Grid.ofRows
private theorem box27034_4_gram144_right_eq : splitChild? row27034Orientation.signs box27034_4_gram132_right 0 0 0 11 (86885365301218) true = box27034_4_gram144_right := by decide +kernel

private def box27034_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram144_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram145_run0 : Option (Grid 12) := box27034_4_gram145_run0Rows.map Grid.ofRows
private theorem box27034_4_gram145_run0_eq : (box27034_4_gram144_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram145_run0 := by decide +kernel

private theorem box27034_4_gram145_run : box27034_4_gram144_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram145_run0 :=
  box27034_4_gram145_run0_eq

private def box27034_4_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram145_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram145_left : Option (Grid 12) := box27034_4_gram145_leftRows.map Grid.ofRows
private theorem box27034_4_gram145_left_eq : splitChild? row27034Orientation.signs box27034_4_gram145_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram145_left := by decide +kernel

private def box27034_4_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram145_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram145_right : Option (Grid 12) := box27034_4_gram145_rightRows.map Grid.ofRows
private theorem box27034_4_gram145_right_eq : splitChild? row27034Orientation.signs box27034_4_gram145_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram145_right := by decide +kernel

private def box27034_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram145_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_4_gram146_run0 : Option (Grid 12) := box27034_4_gram146_run0Rows.map Grid.ofRows
private theorem box27034_4_gram146_run0_eq : (box27034_4_gram145_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_4_gram146_run0 := by decide +kernel

private theorem box27034_4_gram146_run : box27034_4_gram145_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_4_gram146_run0 :=
  box27034_4_gram146_run0_eq

def box27034_4_gram146 : Tree 12 := .close 2 0xb496b460
private theorem box27034_4_gram146_checked : box27034_4_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram145_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram146_run (by decide +kernel)

private def box27034_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram145_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_4_gram147_run0 : Option (Grid 12) := box27034_4_gram147_run0Rows.map Grid.ofRows
private theorem box27034_4_gram147_run0_eq : (box27034_4_gram145_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_4_gram147_run0 := by decide +kernel

private theorem box27034_4_gram147_run : box27034_4_gram145_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_4_gram147_run0 :=
  box27034_4_gram147_run0_eq

def box27034_4_gram147 : Tree 12 := .close 2 0xb064b460
private theorem box27034_4_gram147_checked : box27034_4_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram145_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram147_run (by decide +kernel)

def box27034_4_gram145 : Tree 12 := .split 1 0xb410 4 6 (-135236266643703) box27034_4_gram146 box27034_4_gram147
private theorem box27034_4_gram145_checked : box27034_4_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram144_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram145_run box27034_4_gram145_left_eq box27034_4_gram145_right_eq box27034_4_gram146_checked box27034_4_gram147_checked

private def box27034_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram144_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_4_gram148_run0 : Option (Grid 12) := box27034_4_gram148_run0Rows.map Grid.ofRows
private theorem box27034_4_gram148_run0_eq : (box27034_4_gram144_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_4_gram148_run0 := by decide +kernel

private theorem box27034_4_gram148_run : box27034_4_gram144_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_4_gram148_run0 :=
  box27034_4_gram148_run0_eq

private def box27034_4_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram148_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram148_left : Option (Grid 12) := box27034_4_gram148_leftRows.map Grid.ofRows
private theorem box27034_4_gram148_left_eq : splitChild? row27034Orientation.signs box27034_4_gram148_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram148_left := by decide +kernel

private def box27034_4_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram148_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram148_right : Option (Grid 12) := box27034_4_gram148_rightRows.map Grid.ofRows
private theorem box27034_4_gram148_right_eq : splitChild? row27034Orientation.signs box27034_4_gram148_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram148_right := by decide +kernel

private def box27034_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram148_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_4_gram149_run0 : Option (Grid 12) := box27034_4_gram149_run0Rows.map Grid.ofRows
private theorem box27034_4_gram149_run0_eq : (box27034_4_gram148_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_4_gram149_run0 := by decide +kernel

private theorem box27034_4_gram149_run : box27034_4_gram148_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_4_gram149_run0 :=
  box27034_4_gram149_run0_eq

def box27034_4_gram149 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_4_gram149_checked : box27034_4_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram149_run (by decide +kernel)

private def box27034_4_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram148_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340))).map Grid.toRows)
private def box27034_4_gram150_run0 : Option (Grid 12) := box27034_4_gram150_run0Rows.map Grid.ofRows
private theorem box27034_4_gram150_run0_eq : (box27034_4_gram148_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340)) = box27034_4_gram150_run0 := by decide +kernel

private theorem box27034_4_gram150_run : box27034_4_gram148_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340) = box27034_4_gram150_run0 :=
  box27034_4_gram150_run0_eq

def box27034_4_gram150 : Tree 12 := .close 6 0x40b6b4636340631061436340
private theorem box27034_4_gram150_checked : box27034_4_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram148_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram150_run (by decide +kernel)

def box27034_4_gram148 : Tree 12 := .split 1 0xb310 4 6 (-135236266643703) box27034_4_gram149 box27034_4_gram150
private theorem box27034_4_gram148_checked : box27034_4_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram144_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram148_run box27034_4_gram148_left_eq box27034_4_gram148_right_eq box27034_4_gram149_checked box27034_4_gram150_checked

def box27034_4_gram144 : Tree 12 := .split 0 0x0 0 11 (86885365301218) box27034_4_gram145 box27034_4_gram148
private theorem box27034_4_gram144_checked : box27034_4_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram144_run box27034_4_gram144_left_eq box27034_4_gram144_right_eq box27034_4_gram145_checked box27034_4_gram148_checked

def box27034_4_gram132 : Tree 12 := .split 1 0x6140 4 6 (-158702531986861) box27034_4_gram133 box27034_4_gram144
private theorem box27034_4_gram132_checked : box27034_4_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram131_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram132_run box27034_4_gram132_left_eq box27034_4_gram132_right_eq box27034_4_gram133_checked box27034_4_gram144_checked

private theorem box27034_4_gram151_run : box27034_4_gram131_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram131_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram131_right

private def box27034_4_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram131_right 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram151_left : Option (Grid 12) := box27034_4_gram151_leftRows.map Grid.ofRows
private theorem box27034_4_gram151_left_eq : splitChild? row27034Orientation.signs box27034_4_gram131_right 0 0 4 6 (-158702531986861) false = box27034_4_gram151_left := by decide +kernel

private def box27034_4_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram131_right 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram151_right : Option (Grid 12) := box27034_4_gram151_rightRows.map Grid.ofRows
private theorem box27034_4_gram151_right_eq : splitChild? row27034Orientation.signs box27034_4_gram131_right 0 0 4 6 (-158702531986861) true = box27034_4_gram151_right := by decide +kernel

private def box27034_4_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram151_left.bind (run row27034Orientation.signs 3 0xb49642966394))).map Grid.toRows)
private def box27034_4_gram152_run0 : Option (Grid 12) := box27034_4_gram152_run0Rows.map Grid.ofRows
private theorem box27034_4_gram152_run0_eq : (box27034_4_gram151_left.bind (run row27034Orientation.signs 3 0xb49642966394)) = box27034_4_gram152_run0 := by decide +kernel

private theorem box27034_4_gram152_run : box27034_4_gram151_left.bind (run row27034Orientation.signs 3 0xb49642966394) = box27034_4_gram152_run0 :=
  box27034_4_gram152_run0_eq

private def box27034_4_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram152_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram152_left : Option (Grid 12) := box27034_4_gram152_leftRows.map Grid.ofRows
private theorem box27034_4_gram152_left_eq : splitChild? row27034Orientation.signs box27034_4_gram152_run0 0 0 0 11 (86885365301218) false = box27034_4_gram152_left := by decide +kernel

private def box27034_4_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram152_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram152_right : Option (Grid 12) := box27034_4_gram152_rightRows.map Grid.ofRows
private theorem box27034_4_gram152_right_eq : splitChild? row27034Orientation.signs box27034_4_gram152_run0 0 0 0 11 (86885365301218) true = box27034_4_gram152_right := by decide +kernel

private def box27034_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram152_left.bind (run row27034Orientation.signs 2 0xb140b410))).map Grid.toRows)
private def box27034_4_gram153_run0 : Option (Grid 12) := box27034_4_gram153_run0Rows.map Grid.ofRows
private theorem box27034_4_gram153_run0_eq : (box27034_4_gram152_left.bind (run row27034Orientation.signs 2 0xb140b410)) = box27034_4_gram153_run0 := by decide +kernel

private theorem box27034_4_gram153_run : box27034_4_gram152_left.bind (run row27034Orientation.signs 2 0xb140b410) = box27034_4_gram153_run0 :=
  box27034_4_gram153_run0_eq

private def box27034_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram153_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram153_left : Option (Grid 12) := box27034_4_gram153_leftRows.map Grid.ofRows
private theorem box27034_4_gram153_left_eq : splitChild? row27034Orientation.signs box27034_4_gram153_run0 0 0 0 6 (88303735957384) false = box27034_4_gram153_left := by decide +kernel

private def box27034_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram153_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram153_right : Option (Grid 12) := box27034_4_gram153_rightRows.map Grid.ofRows
private theorem box27034_4_gram153_right_eq : splitChild? row27034Orientation.signs box27034_4_gram153_run0 0 0 0 6 (88303735957384) true = box27034_4_gram153_right := by decide +kernel

private def box27034_4_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram153_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_4_gram154_run0 : Option (Grid 12) := box27034_4_gram154_run0Rows.map Grid.ofRows
private theorem box27034_4_gram154_run0_eq : (box27034_4_gram153_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_4_gram154_run0 := by decide +kernel

private theorem box27034_4_gram154_run : box27034_4_gram153_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_4_gram154_run0 :=
  box27034_4_gram154_run0_eq

private def box27034_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram154_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram154_left : Option (Grid 12) := box27034_4_gram154_leftRows.map Grid.ofRows
private theorem box27034_4_gram154_left_eq : splitChild? row27034Orientation.signs box27034_4_gram154_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram154_left := by decide +kernel

private def box27034_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram154_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram154_right : Option (Grid 12) := box27034_4_gram154_rightRows.map Grid.ofRows
private theorem box27034_4_gram154_right_eq : splitChild? row27034Orientation.signs box27034_4_gram154_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram154_right := by decide +kernel

private def box27034_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram154_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460))).map Grid.toRows)
private def box27034_4_gram155_run0 : Option (Grid 12) := box27034_4_gram155_run0Rows.map Grid.ofRows
private theorem box27034_4_gram155_run0_eq : (box27034_4_gram154_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460)) = box27034_4_gram155_run0 := by decide +kernel

private theorem box27034_4_gram155_run : box27034_4_gram154_left.bind (run row27034Orientation.signs 5 0xb94090b6b496b964b460) = box27034_4_gram155_run0 :=
  box27034_4_gram155_run0_eq

def box27034_4_gram155 : Tree 12 := .close 5 0xb94090b6b496b964b460
private theorem box27034_4_gram155_checked : box27034_4_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram154_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram155_run (by decide +kernel)

private def box27034_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram154_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_4_gram156_run0 : Option (Grid 12) := box27034_4_gram156_run0Rows.map Grid.ofRows
private theorem box27034_4_gram156_run0_eq : (box27034_4_gram154_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_4_gram156_run0 := by decide +kernel

private theorem box27034_4_gram156_run : box27034_4_gram154_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_4_gram156_run0 :=
  box27034_4_gram156_run0_eq

def box27034_4_gram156 : Tree 12 := .close 1 0xb460
private theorem box27034_4_gram156_checked : box27034_4_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram156_run (by decide +kernel)

def box27034_4_gram154 : Tree 12 := .split 3 0x904393646340 4 6 (-182168797330019) box27034_4_gram155 box27034_4_gram156
private theorem box27034_4_gram154_checked : box27034_4_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram153_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram154_run box27034_4_gram154_left_eq box27034_4_gram154_right_eq box27034_4_gram155_checked box27034_4_gram156_checked

private def box27034_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram153_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260))).map Grid.toRows)
private def box27034_4_gram157_run0 : Option (Grid 12) := box27034_4_gram157_run0Rows.map Grid.ofRows
private theorem box27034_4_gram157_run0_eq : (box27034_4_gram153_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260)) = box27034_4_gram157_run0 := by decide +kernel

private theorem box27034_4_gram157_run : box27034_4_gram153_right.bind (run row27034Orientation.signs 5 0x4231321090b621b0b260) = box27034_4_gram157_run0 :=
  box27034_4_gram157_run0_eq

private def box27034_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram157_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram157_left : Option (Grid 12) := box27034_4_gram157_leftRows.map Grid.ofRows
private theorem box27034_4_gram157_left_eq : splitChild? row27034Orientation.signs box27034_4_gram157_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram157_left := by decide +kernel

private def box27034_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram157_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram157_right : Option (Grid 12) := box27034_4_gram157_rightRows.map Grid.ofRows
private theorem box27034_4_gram157_right_eq : splitChild? row27034Orientation.signs box27034_4_gram157_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram157_right := by decide +kernel

private def box27034_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram157_left.bind (run row27034Orientation.signs 8 0x429692b3b963b3109364634063944260))).map Grid.toRows)
private def box27034_4_gram158_run0 : Option (Grid 12) := box27034_4_gram158_run0Rows.map Grid.ofRows
private theorem box27034_4_gram158_run0_eq : (box27034_4_gram157_left.bind (run row27034Orientation.signs 8 0x429692b3b963b3109364634063944260)) = box27034_4_gram158_run0 := by decide +kernel

private theorem box27034_4_gram158_run : box27034_4_gram157_left.bind (run row27034Orientation.signs 8 0x429692b3b963b3109364634063944260) = box27034_4_gram158_run0 :=
  box27034_4_gram158_run0_eq

def box27034_4_gram158 : Tree 12 := .close 8 0x429692b3b963b3109364634063944260
private theorem box27034_4_gram158_checked : box27034_4_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram157_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram158_run (by decide +kernel)

private def box27034_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram157_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_4_gram159_run0 : Option (Grid 12) := box27034_4_gram159_run0Rows.map Grid.ofRows
private theorem box27034_4_gram159_run0_eq : (box27034_4_gram157_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_4_gram159_run0 := by decide +kernel

private theorem box27034_4_gram159_run : box27034_4_gram157_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_4_gram159_run0 :=
  box27034_4_gram159_run0_eq

def box27034_4_gram159 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_4_gram159_checked : box27034_4_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram157_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram159_run (by decide +kernel)

def box27034_4_gram157 : Tree 12 := .split 5 0x4231321090b621b0b260 4 6 (-182168797330019) box27034_4_gram158 box27034_4_gram159
private theorem box27034_4_gram157_checked : box27034_4_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram153_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram157_run box27034_4_gram157_left_eq box27034_4_gram157_right_eq box27034_4_gram158_checked box27034_4_gram159_checked

def box27034_4_gram153 : Tree 12 := .split 2 0xb140b410 0 6 (88303735957384) box27034_4_gram154 box27034_4_gram157
private theorem box27034_4_gram153_checked : box27034_4_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram153_run box27034_4_gram153_left_eq box27034_4_gram153_right_eq box27034_4_gram154_checked box27034_4_gram157_checked

private def box27034_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram152_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_4_gram160_run0 : Option (Grid 12) := box27034_4_gram160_run0Rows.map Grid.ofRows
private theorem box27034_4_gram160_run0_eq : (box27034_4_gram152_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_4_gram160_run0 := by decide +kernel

private theorem box27034_4_gram160_run : box27034_4_gram152_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_4_gram160_run0 :=
  box27034_4_gram160_run0_eq

private def box27034_4_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram160_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram160_left : Option (Grid 12) := box27034_4_gram160_leftRows.map Grid.ofRows
private theorem box27034_4_gram160_left_eq : splitChild? row27034Orientation.signs box27034_4_gram160_run0 0 0 0 6 (88303735957384) false = box27034_4_gram160_left := by decide +kernel

private def box27034_4_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram160_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram160_right : Option (Grid 12) := box27034_4_gram160_rightRows.map Grid.ofRows
private theorem box27034_4_gram160_right_eq : splitChild? row27034Orientation.signs box27034_4_gram160_run0 0 0 0 6 (88303735957384) true = box27034_4_gram160_right := by decide +kernel

private theorem box27034_4_gram161_run : box27034_4_gram160_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram160_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram160_left

private def box27034_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram160_left 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram161_left : Option (Grid 12) := box27034_4_gram161_leftRows.map Grid.ofRows
private theorem box27034_4_gram161_left_eq : splitChild? row27034Orientation.signs box27034_4_gram160_left 0 0 4 6 (-182168797330019) false = box27034_4_gram161_left := by decide +kernel

private def box27034_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram160_left 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram161_right : Option (Grid 12) := box27034_4_gram161_rightRows.map Grid.ofRows
private theorem box27034_4_gram161_right_eq : splitChild? row27034Orientation.signs box27034_4_gram160_left 0 0 4 6 (-182168797330019) true = box27034_4_gram161_right := by decide +kernel

private def box27034_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram161_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_4_gram162_run0 : Option (Grid 12) := box27034_4_gram162_run0Rows.map Grid.ofRows
private theorem box27034_4_gram162_run0_eq : (box27034_4_gram161_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_4_gram162_run0 := by decide +kernel

private theorem box27034_4_gram162_run : box27034_4_gram161_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_4_gram162_run0 :=
  box27034_4_gram162_run0_eq

def box27034_4_gram162 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_4_gram162_checked : box27034_4_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram161_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram162_run (by decide +kernel)

private def box27034_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_4_gram163_run0 : Option (Grid 12) := box27034_4_gram163_run0Rows.map Grid.ofRows
private theorem box27034_4_gram163_run0_eq : (box27034_4_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_4_gram163_run0 := by decide +kernel

private theorem box27034_4_gram163_run : box27034_4_gram161_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_4_gram163_run0 :=
  box27034_4_gram163_run0_eq

def box27034_4_gram163 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_4_gram163_checked : box27034_4_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram161_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram163_run (by decide +kernel)

def box27034_4_gram161 : Tree 12 := .split 0 0x0 4 6 (-182168797330019) box27034_4_gram162 box27034_4_gram163
private theorem box27034_4_gram161_checked : box27034_4_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram160_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram161_run box27034_4_gram161_left_eq box27034_4_gram161_right_eq box27034_4_gram162_checked box27034_4_gram163_checked

private def box27034_4_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram160_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_4_gram164_run0 : Option (Grid 12) := box27034_4_gram164_run0Rows.map Grid.ofRows
private theorem box27034_4_gram164_run0_eq : (box27034_4_gram160_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_4_gram164_run0 := by decide +kernel

private theorem box27034_4_gram164_run : box27034_4_gram160_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_4_gram164_run0 :=
  box27034_4_gram164_run0_eq

private def box27034_4_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram164_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram164_left : Option (Grid 12) := box27034_4_gram164_leftRows.map Grid.ofRows
private theorem box27034_4_gram164_left_eq : splitChild? row27034Orientation.signs box27034_4_gram164_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram164_left := by decide +kernel

private def box27034_4_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram164_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram164_right : Option (Grid 12) := box27034_4_gram164_rightRows.map Grid.ofRows
private theorem box27034_4_gram164_right_eq : splitChild? row27034Orientation.signs box27034_4_gram164_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram164_right := by decide +kernel

private def box27034_4_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram164_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340))).map Grid.toRows)
private def box27034_4_gram165_run0 : Option (Grid 12) := box27034_4_gram165_run0Rows.map Grid.ofRows
private theorem box27034_4_gram165_run0_eq : (box27034_4_gram164_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340)) = box27034_4_gram165_run0 := by decide +kernel

private theorem box27034_4_gram165_run : box27034_4_gram164_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340) = box27034_4_gram165_run0 :=
  box27034_4_gram165_run0_eq

def box27034_4_gram165 : Tree 12 := .close 15 0x6094906490439062923132109364914321b06340b140b496639493646340
private theorem box27034_4_gram165_checked : box27034_4_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram164_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram165_run (by decide +kernel)

private def box27034_4_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram164_right.bind (run row27034Orientation.signs 15 0xb96393b2b942324142b021b0b460b260b140b964b3649364b064b4636340))).map Grid.toRows)
private def box27034_4_gram166_run0 : Option (Grid 12) := box27034_4_gram166_run0Rows.map Grid.ofRows
private theorem box27034_4_gram166_run0_eq : (box27034_4_gram164_right.bind (run row27034Orientation.signs 15 0xb96393b2b942324142b021b0b460b260b140b964b3649364b064b4636340)) = box27034_4_gram166_run0 := by decide +kernel

private theorem box27034_4_gram166_run : box27034_4_gram164_right.bind (run row27034Orientation.signs 15 0xb96393b2b942324142b021b0b460b260b140b964b3649364b064b4636340) = box27034_4_gram166_run0 :=
  box27034_4_gram166_run0_eq

def box27034_4_gram166 : Tree 12 := .close 15 0xb96393b2b942324142b021b0b460b260b140b964b3649364b064b4636340
private theorem box27034_4_gram166_checked : box27034_4_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram164_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram166_run (by decide +kernel)

def box27034_4_gram164 : Tree 12 := .split 1 0xb260 4 6 (-182168797330019) box27034_4_gram165 box27034_4_gram166
private theorem box27034_4_gram164_checked : box27034_4_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram160_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram164_run box27034_4_gram164_left_eq box27034_4_gram164_right_eq box27034_4_gram165_checked box27034_4_gram166_checked

def box27034_4_gram160 : Tree 12 := .split 1 0xb310 0 6 (88303735957384) box27034_4_gram161 box27034_4_gram164
private theorem box27034_4_gram160_checked : box27034_4_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram152_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram160_run box27034_4_gram160_left_eq box27034_4_gram160_right_eq box27034_4_gram161_checked box27034_4_gram164_checked

def box27034_4_gram152 : Tree 12 := .split 3 0xb49642966394 0 11 (86885365301218) box27034_4_gram153 box27034_4_gram160
private theorem box27034_4_gram152_checked : box27034_4_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram151_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram152_run box27034_4_gram152_left_eq box27034_4_gram152_right_eq box27034_4_gram153_checked box27034_4_gram160_checked

private theorem box27034_4_gram167_run : box27034_4_gram151_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram151_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram151_right

private def box27034_4_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram151_right 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram167_left : Option (Grid 12) := box27034_4_gram167_leftRows.map Grid.ofRows
private theorem box27034_4_gram167_left_eq : splitChild? row27034Orientation.signs box27034_4_gram151_right 0 0 0 11 (86885365301218) false = box27034_4_gram167_left := by decide +kernel

private def box27034_4_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram151_right 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram167_right : Option (Grid 12) := box27034_4_gram167_rightRows.map Grid.ofRows
private theorem box27034_4_gram167_right_eq : splitChild? row27034Orientation.signs box27034_4_gram151_right 0 0 0 11 (86885365301218) true = box27034_4_gram167_right := by decide +kernel

private def box27034_4_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram167_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram168_run0 : Option (Grid 12) := box27034_4_gram168_run0Rows.map Grid.ofRows
private theorem box27034_4_gram168_run0_eq : (box27034_4_gram167_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram168_run0 := by decide +kernel

private theorem box27034_4_gram168_run : box27034_4_gram167_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram168_run0 :=
  box27034_4_gram168_run0_eq

private def box27034_4_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram168_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram168_left : Option (Grid 12) := box27034_4_gram168_leftRows.map Grid.ofRows
private theorem box27034_4_gram168_left_eq : splitChild? row27034Orientation.signs box27034_4_gram168_run0 0 0 0 6 (88303735957384) false = box27034_4_gram168_left := by decide +kernel

private def box27034_4_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram168_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram168_right : Option (Grid 12) := box27034_4_gram168_rightRows.map Grid.ofRows
private theorem box27034_4_gram168_right_eq : splitChild? row27034Orientation.signs box27034_4_gram168_run0 0 0 0 6 (88303735957384) true = box27034_4_gram168_right := by decide +kernel

private def box27034_4_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram168_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460))).map Grid.toRows)
private def box27034_4_gram169_run0 : Option (Grid 12) := box27034_4_gram169_run0Rows.map Grid.ofRows
private theorem box27034_4_gram169_run0_eq : (box27034_4_gram168_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460)) = box27034_4_gram169_run0 := by decide +kernel

private theorem box27034_4_gram169_run : box27034_4_gram168_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460) = box27034_4_gram169_run0 :=
  box27034_4_gram169_run0_eq

def box27034_4_gram169 : Tree 12 := .close 4 0x40b6b49664b0b460
private theorem box27034_4_gram169_checked : box27034_4_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram169_run (by decide +kernel)

private def box27034_4_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram168_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260))).map Grid.toRows)
private def box27034_4_gram170_run0 : Option (Grid 12) := box27034_4_gram170_run0Rows.map Grid.ofRows
private theorem box27034_4_gram170_run0_eq : (box27034_4_gram168_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260)) = box27034_4_gram170_run0 := by decide +kernel

private theorem box27034_4_gram170_run : box27034_4_gram168_right.bind (run row27034Orientation.signs 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260) = box27034_4_gram170_run0 :=
  box27034_4_gram170_run0_eq

def box27034_4_gram170 : Tree 12 := .close 14 0x309493649064906264b0634064b992b6b49663b4b96464b0b460b260
private theorem box27034_4_gram170_checked : box27034_4_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram170_run (by decide +kernel)

def box27034_4_gram168 : Tree 12 := .split 1 0xb410 0 6 (88303735957384) box27034_4_gram169 box27034_4_gram170
private theorem box27034_4_gram168_checked : box27034_4_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram167_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram168_run box27034_4_gram168_left_eq box27034_4_gram168_right_eq box27034_4_gram169_checked box27034_4_gram170_checked

private def box27034_4_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram167_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_4_gram171_run0 : Option (Grid 12) := box27034_4_gram171_run0Rows.map Grid.ofRows
private theorem box27034_4_gram171_run0_eq : (box27034_4_gram167_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_4_gram171_run0 := by decide +kernel

private theorem box27034_4_gram171_run : box27034_4_gram167_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_4_gram171_run0 :=
  box27034_4_gram171_run0_eq

private def box27034_4_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram171_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram171_left : Option (Grid 12) := box27034_4_gram171_leftRows.map Grid.ofRows
private theorem box27034_4_gram171_left_eq : splitChild? row27034Orientation.signs box27034_4_gram171_run0 0 0 0 6 (88303735957384) false = box27034_4_gram171_left := by decide +kernel

private def box27034_4_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram171_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram171_right : Option (Grid 12) := box27034_4_gram171_rightRows.map Grid.ofRows
private theorem box27034_4_gram171_right_eq : splitChild? row27034Orientation.signs box27034_4_gram171_run0 0 0 0 6 (88303735957384) true = box27034_4_gram171_right := by decide +kernel

private def box27034_4_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram171_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_4_gram172_run0 : Option (Grid 12) := box27034_4_gram172_run0Rows.map Grid.ofRows
private theorem box27034_4_gram172_run0_eq : (box27034_4_gram171_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_4_gram172_run0 := by decide +kernel

private theorem box27034_4_gram172_run : box27034_4_gram171_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_4_gram172_run0 :=
  box27034_4_gram172_run0_eq

private def box27034_4_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram172_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram172_left : Option (Grid 12) := box27034_4_gram172_leftRows.map Grid.ofRows
private theorem box27034_4_gram172_left_eq : splitChild? row27034Orientation.signs box27034_4_gram172_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram172_left := by decide +kernel

private def box27034_4_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram172_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram172_right : Option (Grid 12) := box27034_4_gram172_rightRows.map Grid.ofRows
private theorem box27034_4_gram172_right_eq : splitChild? row27034Orientation.signs box27034_4_gram172_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram172_right := by decide +kernel

private def box27034_4_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram172_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_4_gram173_run0 : Option (Grid 12) := box27034_4_gram173_run0Rows.map Grid.ofRows
private theorem box27034_4_gram173_run0_eq : (box27034_4_gram172_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_4_gram173_run0 := by decide +kernel

private theorem box27034_4_gram173_run : box27034_4_gram172_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_4_gram173_run0 :=
  box27034_4_gram173_run0_eq

def box27034_4_gram173 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_4_gram173_checked : box27034_4_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram172_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram173_run (by decide +kernel)

private def box27034_4_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_4_gram174_run0 : Option (Grid 12) := box27034_4_gram174_run0Rows.map Grid.ofRows
private theorem box27034_4_gram174_run0_eq : (box27034_4_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_4_gram174_run0 := by decide +kernel

private theorem box27034_4_gram174_run : box27034_4_gram172_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_4_gram174_run0 :=
  box27034_4_gram174_run0_eq

def box27034_4_gram174 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_4_gram174_checked : box27034_4_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram172_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram174_run (by decide +kernel)

def box27034_4_gram172 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-135236266643703) box27034_4_gram173 box27034_4_gram174
private theorem box27034_4_gram172_checked : box27034_4_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram172_run box27034_4_gram172_left_eq box27034_4_gram172_right_eq box27034_4_gram173_checked box27034_4_gram174_checked

private def box27034_4_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram171_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_4_gram175_run0 : Option (Grid 12) := box27034_4_gram175_run0Rows.map Grid.ofRows
private theorem box27034_4_gram175_run0_eq : (box27034_4_gram171_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_4_gram175_run0 := by decide +kernel

private theorem box27034_4_gram175_run : box27034_4_gram171_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_4_gram175_run0 :=
  box27034_4_gram175_run0_eq

private def box27034_4_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram175_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram175_left : Option (Grid 12) := box27034_4_gram175_leftRows.map Grid.ofRows
private theorem box27034_4_gram175_left_eq : splitChild? row27034Orientation.signs box27034_4_gram175_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram175_left := by decide +kernel

private def box27034_4_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram175_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram175_right : Option (Grid 12) := box27034_4_gram175_rightRows.map Grid.ofRows
private theorem box27034_4_gram175_right_eq : splitChild? row27034Orientation.signs box27034_4_gram175_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram175_right := by decide +kernel

private def box27034_4_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram175_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_4_gram176_run0 : Option (Grid 12) := box27034_4_gram176_run0Rows.map Grid.ofRows
private theorem box27034_4_gram176_run0_eq : (box27034_4_gram175_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_4_gram176_run0 := by decide +kernel

private theorem box27034_4_gram176_run : box27034_4_gram175_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_4_gram176_run0 :=
  box27034_4_gram176_run0_eq

def box27034_4_gram176 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_4_gram176_checked : box27034_4_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram175_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram176_run (by decide +kernel)

private def box27034_4_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram175_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_4_gram177_run0 : Option (Grid 12) := box27034_4_gram177_run0Rows.map Grid.ofRows
private theorem box27034_4_gram177_run0_eq : (box27034_4_gram175_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_4_gram177_run0 := by decide +kernel

private theorem box27034_4_gram177_run : box27034_4_gram175_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_4_gram177_run0 :=
  box27034_4_gram177_run0_eq

def box27034_4_gram177 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_4_gram177_checked : box27034_4_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram175_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram177_run (by decide +kernel)

def box27034_4_gram175 : Tree 12 := .split 3 0x631061406120 4 6 (-135236266643703) box27034_4_gram176 box27034_4_gram177
private theorem box27034_4_gram175_checked : box27034_4_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram171_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram175_run box27034_4_gram175_left_eq box27034_4_gram175_right_eq box27034_4_gram176_checked box27034_4_gram177_checked

def box27034_4_gram171 : Tree 12 := .split 2 0xb140b310 0 6 (88303735957384) box27034_4_gram172 box27034_4_gram175
private theorem box27034_4_gram171_checked : box27034_4_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram167_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram171_run box27034_4_gram171_left_eq box27034_4_gram171_right_eq box27034_4_gram172_checked box27034_4_gram175_checked

def box27034_4_gram167 : Tree 12 := .split 0 0x0 0 11 (86885365301218) box27034_4_gram168 box27034_4_gram171
private theorem box27034_4_gram167_checked : box27034_4_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram151_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram167_run box27034_4_gram167_left_eq box27034_4_gram167_right_eq box27034_4_gram168_checked box27034_4_gram171_checked

def box27034_4_gram151 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box27034_4_gram152 box27034_4_gram167
private theorem box27034_4_gram151_checked : box27034_4_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram131_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram151_run box27034_4_gram151_left_eq box27034_4_gram151_right_eq box27034_4_gram152_checked box27034_4_gram167_checked

def box27034_4_gram131 : Tree 12 := .split 0 0x0 0 6 (64837470614226) box27034_4_gram132 box27034_4_gram151
private theorem box27034_4_gram131_checked : box27034_4_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram131_run box27034_4_gram131_left_eq box27034_4_gram131_right_eq box27034_4_gram132_checked box27034_4_gram151_checked

def box27034_4_gram111 : Tree 12 := .split 2 0xb4966394 0 11 (63135425826827) box27034_4_gram112 box27034_4_gram131
private theorem box27034_4_gram111_checked : box27034_4_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram110_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram111_run box27034_4_gram111_left_eq box27034_4_gram111_right_eq box27034_4_gram112_checked box27034_4_gram131_checked

private def box27034_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram110_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_4_gram178_run0 : Option (Grid 12) := box27034_4_gram178_run0Rows.map Grid.ofRows
private theorem box27034_4_gram178_run0_eq : (box27034_4_gram110_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_4_gram178_run0 := by decide +kernel

private theorem box27034_4_gram178_run : box27034_4_gram110_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_4_gram178_run0 :=
  box27034_4_gram178_run0_eq

private def box27034_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram178_run0 0 0 0 11 (63135425826827) false).map Grid.toRows)
private def box27034_4_gram178_left : Option (Grid 12) := box27034_4_gram178_leftRows.map Grid.ofRows
private theorem box27034_4_gram178_left_eq : splitChild? row27034Orientation.signs box27034_4_gram178_run0 0 0 0 11 (63135425826827) false = box27034_4_gram178_left := by decide +kernel

private def box27034_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram178_run0 0 0 0 11 (63135425826827) true).map Grid.toRows)
private def box27034_4_gram178_right : Option (Grid 12) := box27034_4_gram178_rightRows.map Grid.ofRows
private theorem box27034_4_gram178_right_eq : splitChild? row27034Orientation.signs box27034_4_gram178_run0 0 0 0 11 (63135425826827) true = box27034_4_gram178_right := by decide +kernel

private def box27034_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram178_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_4_gram179_run0 : Option (Grid 12) := box27034_4_gram179_run0Rows.map Grid.ofRows
private theorem box27034_4_gram179_run0_eq : (box27034_4_gram178_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_4_gram179_run0 := by decide +kernel

private theorem box27034_4_gram179_run : box27034_4_gram178_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_4_gram179_run0 :=
  box27034_4_gram179_run0_eq

private def box27034_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram179_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram179_left : Option (Grid 12) := box27034_4_gram179_leftRows.map Grid.ofRows
private theorem box27034_4_gram179_left_eq : splitChild? row27034Orientation.signs box27034_4_gram179_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram179_left := by decide +kernel

private def box27034_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram179_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram179_right : Option (Grid 12) := box27034_4_gram179_rightRows.map Grid.ofRows
private theorem box27034_4_gram179_right_eq : splitChild? row27034Orientation.signs box27034_4_gram179_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram179_right := by decide +kernel

private def box27034_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram179_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_4_gram180_run0 : Option (Grid 12) := box27034_4_gram180_run0Rows.map Grid.ofRows
private theorem box27034_4_gram180_run0_eq : (box27034_4_gram179_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_4_gram180_run0 := by decide +kernel

private theorem box27034_4_gram180_run : box27034_4_gram179_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_4_gram180_run0 :=
  box27034_4_gram180_run0_eq

private def box27034_4_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram180_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram180_left : Option (Grid 12) := box27034_4_gram180_leftRows.map Grid.ofRows
private theorem box27034_4_gram180_left_eq : splitChild? row27034Orientation.signs box27034_4_gram180_run0 0 0 0 6 (64837470614226) false = box27034_4_gram180_left := by decide +kernel

private def box27034_4_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram180_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram180_right : Option (Grid 12) := box27034_4_gram180_rightRows.map Grid.ofRows
private theorem box27034_4_gram180_right_eq : splitChild? row27034Orientation.signs box27034_4_gram180_run0 0 0 0 6 (64837470614226) true = box27034_4_gram180_right := by decide +kernel

private def box27034_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram180_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320))).map Grid.toRows)
private def box27034_4_gram181_run0 : Option (Grid 12) := box27034_4_gram181_run0Rows.map Grid.ofRows
private theorem box27034_4_gram181_run0_eq : (box27034_4_gram180_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320)) = box27034_4_gram181_run0 := by decide +kernel

private theorem box27034_4_gram181_run : box27034_4_gram180_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320) = box27034_4_gram181_run0 :=
  box27034_4_gram181_run0_eq

def box27034_4_gram181 : Tree 12 := .close 8 0xb051b160614050b46143b46063406320
private theorem box27034_4_gram181_checked : box27034_4_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram180_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram181_run (by decide +kernel)

private def box27034_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram180_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_4_gram182_run0 : Option (Grid 12) := box27034_4_gram182_run0Rows.map Grid.ofRows
private theorem box27034_4_gram182_run0_eq : (box27034_4_gram180_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_4_gram182_run0 := by decide +kernel

private theorem box27034_4_gram182_run : box27034_4_gram180_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_4_gram182_run0 :=
  box27034_4_gram182_run0_eq

private def box27034_4_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram182_run0 0 0 0 11 (39385486352435) false).map Grid.toRows)
private def box27034_4_gram182_left : Option (Grid 12) := box27034_4_gram182_leftRows.map Grid.ofRows
private theorem box27034_4_gram182_left_eq : splitChild? row27034Orientation.signs box27034_4_gram182_run0 0 0 0 11 (39385486352435) false = box27034_4_gram182_left := by decide +kernel

private def box27034_4_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram182_run0 0 0 0 11 (39385486352435) true).map Grid.toRows)
private def box27034_4_gram182_right : Option (Grid 12) := box27034_4_gram182_rightRows.map Grid.ofRows
private theorem box27034_4_gram182_right_eq : splitChild? row27034Orientation.signs box27034_4_gram182_run0 0 0 0 11 (39385486352435) true = box27034_4_gram182_right := by decide +kernel

private def box27034_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram182_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_4_gram183_run0 : Option (Grid 12) := box27034_4_gram183_run0Rows.map Grid.ofRows
private theorem box27034_4_gram183_run0_eq : (box27034_4_gram182_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_4_gram183_run0 := by decide +kernel

private theorem box27034_4_gram183_run : box27034_4_gram182_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_4_gram183_run0 :=
  box27034_4_gram183_run0_eq

def box27034_4_gram183 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_4_gram183_checked : box27034_4_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram182_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram183_run (by decide +kernel)

private def box27034_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram182_right.bind (run row27034Orientation.signs 7 0x40b550b350b1b340b140b460b410))).map Grid.toRows)
private def box27034_4_gram184_run0 : Option (Grid 12) := box27034_4_gram184_run0Rows.map Grid.ofRows
private theorem box27034_4_gram184_run0_eq : (box27034_4_gram182_right.bind (run row27034Orientation.signs 7 0x40b550b350b1b340b140b460b410)) = box27034_4_gram184_run0 := by decide +kernel

private theorem box27034_4_gram184_run : box27034_4_gram182_right.bind (run row27034Orientation.signs 7 0x40b550b350b1b340b140b460b410) = box27034_4_gram184_run0 :=
  box27034_4_gram184_run0_eq

def box27034_4_gram184 : Tree 12 := .close 7 0x40b550b350b1b340b140b460b410
private theorem box27034_4_gram184_checked : box27034_4_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram182_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram184_run (by decide +kernel)

def box27034_4_gram182 : Tree 12 := .split 2 0x93646340 0 11 (39385486352435) box27034_4_gram183 box27034_4_gram184
private theorem box27034_4_gram182_checked : box27034_4_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram180_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram182_run box27034_4_gram182_left_eq box27034_4_gram182_right_eq box27034_4_gram183_checked box27034_4_gram184_checked

def box27034_4_gram180 : Tree 12 := .split 1 0xb496 0 6 (64837470614226) box27034_4_gram181 box27034_4_gram182
private theorem box27034_4_gram180_checked : box27034_4_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram180_run box27034_4_gram180_left_eq box27034_4_gram180_right_eq box27034_4_gram181_checked box27034_4_gram182_checked

private def box27034_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram179_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_4_gram185_run0 : Option (Grid 12) := box27034_4_gram185_run0Rows.map Grid.ofRows
private theorem box27034_4_gram185_run0_eq : (box27034_4_gram179_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_4_gram185_run0 := by decide +kernel

private theorem box27034_4_gram185_run : box27034_4_gram179_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_4_gram185_run0 :=
  box27034_4_gram185_run0_eq

private def box27034_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram185_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram185_left : Option (Grid 12) := box27034_4_gram185_leftRows.map Grid.ofRows
private theorem box27034_4_gram185_left_eq : splitChild? row27034Orientation.signs box27034_4_gram185_run0 0 0 0 6 (64837470614226) false = box27034_4_gram185_left := by decide +kernel

private def box27034_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram185_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram185_right : Option (Grid 12) := box27034_4_gram185_rightRows.map Grid.ofRows
private theorem box27034_4_gram185_right_eq : splitChild? row27034Orientation.signs box27034_4_gram185_run0 0 0 0 6 (64837470614226) true = box27034_4_gram185_right := by decide +kernel

private def box27034_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram185_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310))).map Grid.toRows)
private def box27034_4_gram186_run0 : Option (Grid 12) := box27034_4_gram186_run0Rows.map Grid.ofRows
private theorem box27034_4_gram186_run0_eq : (box27034_4_gram185_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310)) = box27034_4_gram186_run0 := by decide +kernel

private theorem box27034_4_gram186_run : box27034_4_gram185_left.bind (run row27034Orientation.signs 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310) = box27034_4_gram186_run0 :=
  box27034_4_gram186_run0_eq

def box27034_4_gram186 : Tree 12 := .close 15 0xb54154b0b460b1606140b13060b4b064b46350b1b351b160634061406310
private theorem box27034_4_gram186_checked : box27034_4_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram186_run (by decide +kernel)

private def box27034_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram185_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310))).map Grid.toRows)
private def box27034_4_gram187_run0 : Option (Grid 12) := box27034_4_gram187_run0Rows.map Grid.ofRows
private theorem box27034_4_gram187_run0_eq : (box27034_4_gram185_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310)) = box27034_4_gram187_run0 := by decide +kernel

private theorem box27034_4_gram187_run : box27034_4_gram185_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310) = box27034_4_gram187_run0 :=
  box27034_4_gram187_run0_eq

def box27034_4_gram187 : Tree 12 := .close 10 0x54b0541050b45061b4606140b463614363406310
private theorem box27034_4_gram187_checked : box27034_4_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram185_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram187_run (by decide +kernel)

def box27034_4_gram185 : Tree 12 := .split 2 0x61436340 0 6 (64837470614226) box27034_4_gram186 box27034_4_gram187
private theorem box27034_4_gram185_checked : box27034_4_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram179_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram185_run box27034_4_gram185_left_eq box27034_4_gram185_right_eq box27034_4_gram186_checked box27034_4_gram187_checked

def box27034_4_gram179 : Tree 12 := .split 3 0xb430b410b310 4 6 (-64837470614227) box27034_4_gram180 box27034_4_gram185
private theorem box27034_4_gram179_checked : box27034_4_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram179_run box27034_4_gram179_left_eq box27034_4_gram179_right_eq box27034_4_gram180_checked box27034_4_gram185_checked

private def box27034_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram178_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_4_gram188_run0 : Option (Grid 12) := box27034_4_gram188_run0Rows.map Grid.ofRows
private theorem box27034_4_gram188_run0_eq : (box27034_4_gram178_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_4_gram188_run0 := by decide +kernel

private theorem box27034_4_gram188_run : box27034_4_gram178_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_4_gram188_run0 :=
  box27034_4_gram188_run0_eq

private def box27034_4_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram188_run0 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box27034_4_gram188_left : Option (Grid 12) := box27034_4_gram188_leftRows.map Grid.ofRows
private theorem box27034_4_gram188_left_eq : splitChild? row27034Orientation.signs box27034_4_gram188_run0 0 0 4 6 (-64837470614227) false = box27034_4_gram188_left := by decide +kernel

private def box27034_4_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram188_run0 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box27034_4_gram188_right : Option (Grid 12) := box27034_4_gram188_rightRows.map Grid.ofRows
private theorem box27034_4_gram188_right_eq : splitChild? row27034Orientation.signs box27034_4_gram188_run0 0 0 4 6 (-64837470614227) true = box27034_4_gram188_right := by decide +kernel

private theorem box27034_4_gram189_run : box27034_4_gram188_left.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram188_left :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram188_left

private def box27034_4_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram188_left 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram189_left : Option (Grid 12) := box27034_4_gram189_leftRows.map Grid.ofRows
private theorem box27034_4_gram189_left_eq : splitChild? row27034Orientation.signs box27034_4_gram188_left 0 0 0 6 (64837470614226) false = box27034_4_gram189_left := by decide +kernel

private def box27034_4_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram188_left 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram189_right : Option (Grid 12) := box27034_4_gram189_rightRows.map Grid.ofRows
private theorem box27034_4_gram189_right_eq : splitChild? row27034Orientation.signs box27034_4_gram188_left 0 0 0 6 (64837470614226) true = box27034_4_gram189_right := by decide +kernel

private def box27034_4_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram189_left.bind (run row27034Orientation.signs 14 0xb054b043504154b0b460b463506161406310614365b0634061406320))).map Grid.toRows)
private def box27034_4_gram190_run0 : Option (Grid 12) := box27034_4_gram190_run0Rows.map Grid.ofRows
private theorem box27034_4_gram190_run0_eq : (box27034_4_gram189_left.bind (run row27034Orientation.signs 14 0xb054b043504154b0b460b463506161406310614365b0634061406320)) = box27034_4_gram190_run0 := by decide +kernel

private theorem box27034_4_gram190_run : box27034_4_gram189_left.bind (run row27034Orientation.signs 14 0xb054b043504154b0b460b463506161406310614365b0634061406320) = box27034_4_gram190_run0 :=
  box27034_4_gram190_run0_eq

def box27034_4_gram190 : Tree 12 := .close 14 0xb054b043504154b0b460b463506161406310614365b0634061406320
private theorem box27034_4_gram190_checked : box27034_4_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram189_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram190_run (by decide +kernel)

private def box27034_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram189_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_4_gram191_run0 : Option (Grid 12) := box27034_4_gram191_run0Rows.map Grid.ofRows
private theorem box27034_4_gram191_run0_eq : (box27034_4_gram189_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_4_gram191_run0 := by decide +kernel

private theorem box27034_4_gram191_run : box27034_4_gram189_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_4_gram191_run0 :=
  box27034_4_gram191_run0_eq

private def box27034_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram191_run0 0 0 0 11 (86885365301218) false).map Grid.toRows)
private def box27034_4_gram191_left : Option (Grid 12) := box27034_4_gram191_leftRows.map Grid.ofRows
private theorem box27034_4_gram191_left_eq : splitChild? row27034Orientation.signs box27034_4_gram191_run0 0 0 0 11 (86885365301218) false = box27034_4_gram191_left := by decide +kernel

private def box27034_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram191_run0 0 0 0 11 (86885365301218) true).map Grid.toRows)
private def box27034_4_gram191_right : Option (Grid 12) := box27034_4_gram191_rightRows.map Grid.ofRows
private theorem box27034_4_gram191_right_eq : splitChild? row27034Orientation.signs box27034_4_gram191_run0 0 0 0 11 (86885365301218) true = box27034_4_gram191_right := by decide +kernel

private def box27034_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram191_left.bind (run row27034Orientation.signs 7 0x61436320321021b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram192_run0 : Option (Grid 12) := box27034_4_gram192_run0Rows.map Grid.ofRows
private theorem box27034_4_gram192_run0_eq : (box27034_4_gram191_left.bind (run row27034Orientation.signs 7 0x61436320321021b0b260b430b130)) = box27034_4_gram192_run0 := by decide +kernel

private theorem box27034_4_gram192_run : box27034_4_gram191_left.bind (run row27034Orientation.signs 7 0x61436320321021b0b260b430b130) = box27034_4_gram192_run0 :=
  box27034_4_gram192_run0_eq

private def box27034_4_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram192_run0 0 0 0 6 (88303735957384) false).map Grid.toRows)
private def box27034_4_gram192_left : Option (Grid 12) := box27034_4_gram192_leftRows.map Grid.ofRows
private theorem box27034_4_gram192_left_eq : splitChild? row27034Orientation.signs box27034_4_gram192_run0 0 0 0 6 (88303735957384) false = box27034_4_gram192_left := by decide +kernel

private def box27034_4_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram192_run0 0 0 0 6 (88303735957384) true).map Grid.toRows)
private def box27034_4_gram192_right : Option (Grid 12) := box27034_4_gram192_rightRows.map Grid.ofRows
private theorem box27034_4_gram192_right_eq : splitChild? row27034Orientation.signs box27034_4_gram192_run0 0 0 0 6 (88303735957384) true = box27034_4_gram192_right := by decide +kernel

private def box27034_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram192_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310))).map Grid.toRows)
private def box27034_4_gram193_run0 : Option (Grid 12) := box27034_4_gram193_run0Rows.map Grid.ofRows
private theorem box27034_4_gram193_run0_eq : (box27034_4_gram192_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310)) = box27034_4_gram193_run0 := by decide +kernel

private theorem box27034_4_gram193_run : box27034_4_gram192_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310) = box27034_4_gram193_run0 :=
  box27034_4_gram193_run0_eq

def box27034_4_gram193 : Tree 12 := .close 11 0xb45154b0b460b160b1406140b064b463614363406310
private theorem box27034_4_gram193_checked : box27034_4_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram193_run (by decide +kernel)

private def box27034_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram192_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120))).map Grid.toRows)
private def box27034_4_gram194_run0 : Option (Grid 12) := box27034_4_gram194_run0Rows.map Grid.ofRows
private theorem box27034_4_gram194_run0_eq : (box27034_4_gram192_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120)) = box27034_4_gram194_run0 := by decide +kernel

private theorem box27034_4_gram194_run : box27034_4_gram192_right.bind (run row27034Orientation.signs 11 0x50b4506154b0b4606140b46361436340631065b06120) = box27034_4_gram194_run0 :=
  box27034_4_gram194_run0_eq

def box27034_4_gram194 : Tree 12 := .close 11 0x50b4506154b0b4606140b46361436340631065b06120
private theorem box27034_4_gram194_checked : box27034_4_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram194_run (by decide +kernel)

def box27034_4_gram192 : Tree 12 := .split 7 0x61436320321021b0b260b430b130 0 6 (88303735957384) box27034_4_gram193 box27034_4_gram194
private theorem box27034_4_gram192_checked : box27034_4_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram191_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram192_run box27034_4_gram192_left_eq box27034_4_gram192_right_eq box27034_4_gram193_checked box27034_4_gram194_checked

private def box27034_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram191_right.bind (run row27034Orientation.signs 16 0xb064b46363406310614363106143631061436320321061b021b0b260b430b130))).map Grid.toRows)
private def box27034_4_gram195_run0 : Option (Grid 12) := box27034_4_gram195_run0Rows.map Grid.ofRows
private theorem box27034_4_gram195_run0_eq : (box27034_4_gram191_right.bind (run row27034Orientation.signs 16 0xb064b46363406310614363106143631061436320321061b021b0b260b430b130)) = box27034_4_gram195_run0 := by decide +kernel

private theorem box27034_4_gram195_run : box27034_4_gram191_right.bind (run row27034Orientation.signs 16 0xb064b46363406310614363106143631061436320321061b021b0b260b430b130) = box27034_4_gram195_run0 :=
  box27034_4_gram195_run0_eq

def box27034_4_gram195 : Tree 12 := .close 16 0xb064b46363406310614363106143631061436320321061b021b0b260b430b130
private theorem box27034_4_gram195_checked : box27034_4_gram195.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram195_run (by decide +kernel)

def box27034_4_gram191 : Tree 12 := .split 1 0x6340 0 11 (86885365301218) box27034_4_gram192 box27034_4_gram195
private theorem box27034_4_gram191_checked : box27034_4_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram189_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram191_run box27034_4_gram191_left_eq box27034_4_gram191_right_eq box27034_4_gram192_checked box27034_4_gram195_checked

def box27034_4_gram189 : Tree 12 := .split 0 0x0 0 6 (64837470614226) box27034_4_gram190 box27034_4_gram191
private theorem box27034_4_gram189_checked : box27034_4_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram188_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram189_run box27034_4_gram189_left_eq box27034_4_gram189_right_eq box27034_4_gram190_checked box27034_4_gram191_checked

private def box27034_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram188_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_4_gram196_run0 : Option (Grid 12) := box27034_4_gram196_run0Rows.map Grid.ofRows
private theorem box27034_4_gram196_run0_eq : (box27034_4_gram188_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_4_gram196_run0 := by decide +kernel

private theorem box27034_4_gram196_run : box27034_4_gram188_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_4_gram196_run0 :=
  box27034_4_gram196_run0_eq

private def box27034_4_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram196_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box27034_4_gram196_left : Option (Grid 12) := box27034_4_gram196_leftRows.map Grid.ofRows
private theorem box27034_4_gram196_left_eq : splitChild? row27034Orientation.signs box27034_4_gram196_run0 0 0 0 6 (64837470614226) false = box27034_4_gram196_left := by decide +kernel

private def box27034_4_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram196_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box27034_4_gram196_right : Option (Grid 12) := box27034_4_gram196_rightRows.map Grid.ofRows
private theorem box27034_4_gram196_right_eq : splitChild? row27034Orientation.signs box27034_4_gram196_run0 0 0 0 6 (64837470614226) true = box27034_4_gram196_right := by decide +kernel

private def box27034_4_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram196_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_4_gram197_run0 : Option (Grid 12) := box27034_4_gram197_run0Rows.map Grid.ofRows
private theorem box27034_4_gram197_run0_eq : (box27034_4_gram196_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_4_gram197_run0 := by decide +kernel

private theorem box27034_4_gram197_run : box27034_4_gram196_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_4_gram197_run0 :=
  box27034_4_gram197_run0_eq

def box27034_4_gram197 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_4_gram197_checked : box27034_4_gram197.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram196_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram197_run (by decide +kernel)

private def box27034_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram196_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_4_gram198_run0 : Option (Grid 12) := box27034_4_gram198_run0Rows.map Grid.ofRows
private theorem box27034_4_gram198_run0_eq : (box27034_4_gram196_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_4_gram198_run0 := by decide +kernel

private theorem box27034_4_gram198_run : box27034_4_gram196_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_4_gram198_run0 :=
  box27034_4_gram198_run0_eq

def box27034_4_gram198 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_4_gram198_checked : box27034_4_gram198.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram196_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram198_run (by decide +kernel)

def box27034_4_gram196 : Tree 12 := .split 2 0x61436340 0 6 (64837470614226) box27034_4_gram197 box27034_4_gram198
private theorem box27034_4_gram196_checked : box27034_4_gram196.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram188_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram196_run box27034_4_gram196_left_eq box27034_4_gram196_right_eq box27034_4_gram197_checked box27034_4_gram198_checked

def box27034_4_gram188 : Tree 12 := .split 2 0xb430b310 4 6 (-64837470614227) box27034_4_gram189 box27034_4_gram196
private theorem box27034_4_gram188_checked : box27034_4_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram178_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram188_run box27034_4_gram188_left_eq box27034_4_gram188_right_eq box27034_4_gram189_checked box27034_4_gram196_checked

def box27034_4_gram178 : Tree 12 := .split 1 0x6140 0 11 (63135425826827) box27034_4_gram179 box27034_4_gram188
private theorem box27034_4_gram178_checked : box27034_4_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram178_run box27034_4_gram178_left_eq box27034_4_gram178_right_eq box27034_4_gram179_checked box27034_4_gram188_checked

def box27034_4_gram110 : Tree 12 := .split 1 0x6320 4 6 (-111770001300544) box27034_4_gram111 box27034_4_gram178
theorem box27034_4_gram110_checked : box27034_4_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram109_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram110_run box27034_4_gram110_left_eq box27034_4_gram110_right_eq box27034_4_gram111_checked box27034_4_gram178_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
