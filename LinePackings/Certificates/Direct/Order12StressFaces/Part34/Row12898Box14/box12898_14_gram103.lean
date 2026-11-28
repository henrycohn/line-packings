module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram41_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_14_gram103_run0 : Option (Grid 12) := box12898_14_gram103_run0Rows.map Grid.ofRows
private theorem box12898_14_gram103_run0_eq : (box12898_14_gram41_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_14_gram103_run0 := by decide +kernel

private theorem box12898_14_gram103_run : box12898_14_gram41_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_14_gram103_run0 :=
  box12898_14_gram103_run0_eq

private def box12898_14_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram103_run0 0 0 7 8 (142318875308991) false).map Grid.toRows)
private def box12898_14_gram103_left : Option (Grid 12) := box12898_14_gram103_leftRows.map Grid.ofRows
private theorem box12898_14_gram103_left_eq : splitChild? row12898Orientation.signs box12898_14_gram103_run0 0 0 7 8 (142318875308991) false = box12898_14_gram103_left := by decide +kernel

private def box12898_14_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram103_run0 0 0 7 8 (142318875308991) true).map Grid.toRows)
private def box12898_14_gram103_right : Option (Grid 12) := box12898_14_gram103_rightRows.map Grid.ofRows
private theorem box12898_14_gram103_right_eq : splitChild? row12898Orientation.signs box12898_14_gram103_run0 0 0 7 8 (142318875308991) true = box12898_14_gram103_right := by decide +kernel

private theorem box12898_14_gram104_run : box12898_14_gram103_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram103_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram103_left

private def box12898_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram103_left 0 0 6 7 (96485009565133) false).map Grid.toRows)
private def box12898_14_gram104_left : Option (Grid 12) := box12898_14_gram104_leftRows.map Grid.ofRows
private theorem box12898_14_gram104_left_eq : splitChild? row12898Orientation.signs box12898_14_gram103_left 0 0 6 7 (96485009565133) false = box12898_14_gram104_left := by decide +kernel

private def box12898_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram103_left 0 0 6 7 (96485009565133) true).map Grid.toRows)
private def box12898_14_gram104_right : Option (Grid 12) := box12898_14_gram104_rightRows.map Grid.ofRows
private theorem box12898_14_gram104_right_eq : splitChild? row12898Orientation.signs box12898_14_gram103_left 0 0 6 7 (96485009565133) true = box12898_14_gram104_right := by decide +kernel

private theorem box12898_14_gram105_run : box12898_14_gram104_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram104_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram104_left

private def box12898_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram104_left 0 0 7 8 (129784328976885) false).map Grid.toRows)
private def box12898_14_gram105_left : Option (Grid 12) := box12898_14_gram105_leftRows.map Grid.ofRows
private theorem box12898_14_gram105_left_eq : splitChild? row12898Orientation.signs box12898_14_gram104_left 0 0 7 8 (129784328976885) false = box12898_14_gram105_left := by decide +kernel

private def box12898_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram104_left 0 0 7 8 (129784328976885) true).map Grid.toRows)
private def box12898_14_gram105_right : Option (Grid 12) := box12898_14_gram105_rightRows.map Grid.ofRows
private theorem box12898_14_gram105_right_eq : splitChild? row12898Orientation.signs box12898_14_gram104_left 0 0 7 8 (129784328976885) true = box12898_14_gram105_right := by decide +kernel

private def box12898_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram105_left.bind (run row12898Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box12898_14_gram106_run0 : Option (Grid 12) := box12898_14_gram106_run0Rows.map Grid.ofRows
private theorem box12898_14_gram106_run0_eq : (box12898_14_gram105_left.bind (run row12898Orientation.signs 2 0xb3878173)) = box12898_14_gram106_run0 := by decide +kernel

private theorem box12898_14_gram106_run : box12898_14_gram105_left.bind (run row12898Orientation.signs 2 0xb3878173) = box12898_14_gram106_run0 :=
  box12898_14_gram106_run0_eq

private def box12898_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram106_run0 0 0 6 7 (85200568347396) false).map Grid.toRows)
private def box12898_14_gram106_left : Option (Grid 12) := box12898_14_gram106_leftRows.map Grid.ofRows
private theorem box12898_14_gram106_left_eq : splitChild? row12898Orientation.signs box12898_14_gram106_run0 0 0 6 7 (85200568347396) false = box12898_14_gram106_left := by decide +kernel

private def box12898_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram106_run0 0 0 6 7 (85200568347396) true).map Grid.toRows)
private def box12898_14_gram106_right : Option (Grid 12) := box12898_14_gram106_rightRows.map Grid.ofRows
private theorem box12898_14_gram106_right_eq : splitChild? row12898Orientation.signs box12898_14_gram106_run0 0 0 6 7 (85200568347396) true = box12898_14_gram106_right := by decide +kernel

private def box12898_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram106_left.bind (run row12898Orientation.signs 32 0x217672636032213032102176726332102176726321303210213032102176603161a761989176619891766198917661989783918393b6729581a3b6879786a376))).map Grid.toRows)
private def box12898_14_gram107_run0 : Option (Grid 12) := box12898_14_gram107_run0Rows.map Grid.ofRows
private theorem box12898_14_gram107_run0_eq : (box12898_14_gram106_left.bind (run row12898Orientation.signs 32 0x217672636032213032102176726332102176726321303210213032102176603161a761989176619891766198917661989783918393b6729581a3b6879786a376)) = box12898_14_gram107_run0 := by decide +kernel

private theorem box12898_14_gram107_run : box12898_14_gram106_left.bind (run row12898Orientation.signs 32 0x217672636032213032102176726332102176726321303210213032102176603161a761989176619891766198917661989783918393b6729581a3b6879786a376) = box12898_14_gram107_run0 :=
  box12898_14_gram107_run0_eq

private def box12898_14_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram107_run0 0 0 7 8 (123517055810832) false).map Grid.toRows)
private def box12898_14_gram107_left : Option (Grid 12) := box12898_14_gram107_leftRows.map Grid.ofRows
private theorem box12898_14_gram107_left_eq : splitChild? row12898Orientation.signs box12898_14_gram107_run0 0 0 7 8 (123517055810832) false = box12898_14_gram107_left := by decide +kernel

private def box12898_14_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram107_run0 0 0 7 8 (123517055810832) true).map Grid.toRows)
private def box12898_14_gram107_right : Option (Grid 12) := box12898_14_gram107_rightRows.map Grid.ofRows
private theorem box12898_14_gram107_right_eq : splitChild? row12898Orientation.signs box12898_14_gram107_run0 0 0 7 8 (123517055810832) true = box12898_14_gram107_right := by decide +kernel

private def box12898_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram107_left.bind (run row12898Orientation.signs 10 0x63212130321061a771a621636132213061203210))).map Grid.toRows)
private def box12898_14_gram108_run0 : Option (Grid 12) := box12898_14_gram108_run0Rows.map Grid.ofRows
private theorem box12898_14_gram108_run0_eq : (box12898_14_gram107_left.bind (run row12898Orientation.signs 10 0x63212130321061a771a621636132213061203210)) = box12898_14_gram108_run0 := by decide +kernel

private theorem box12898_14_gram108_run : box12898_14_gram107_left.bind (run row12898Orientation.signs 10 0x63212130321061a771a621636132213061203210) = box12898_14_gram108_run0 :=
  box12898_14_gram108_run0_eq

def box12898_14_gram108 : Tree 12 := .close 10 0x63212130321061a771a621636132213061203210
private theorem box12898_14_gram108_checked : box12898_14_gram108.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram107_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram108_run (by decide +kernel)

private def box12898_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram107_right.bind (run row12898Orientation.signs 10 0x63212130321063b8b38721636132213061203210))).map Grid.toRows)
private def box12898_14_gram109_run0 : Option (Grid 12) := box12898_14_gram109_run0Rows.map Grid.ofRows
private theorem box12898_14_gram109_run0_eq : (box12898_14_gram107_right.bind (run row12898Orientation.signs 10 0x63212130321063b8b38721636132213061203210)) = box12898_14_gram109_run0 := by decide +kernel

private theorem box12898_14_gram109_run : box12898_14_gram107_right.bind (run row12898Orientation.signs 10 0x63212130321063b8b38721636132213061203210) = box12898_14_gram109_run0 :=
  box12898_14_gram109_run0_eq

def box12898_14_gram109 : Tree 12 := .close 10 0x63212130321063b8b38721636132213061203210
private theorem box12898_14_gram109_checked : box12898_14_gram109.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram107_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram109_run (by decide +kernel)

def box12898_14_gram107 : Tree 12 := .split 32 0x217672636032213032102176726332102176726321303210213032102176603161a761989176619891766198917661989783918393b6729581a3b6879786a376 7 8 (123517055810832) box12898_14_gram108 box12898_14_gram109
private theorem box12898_14_gram107_checked : box12898_14_gram107.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram106_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram107_run box12898_14_gram107_left_eq box12898_14_gram107_right_eq box12898_14_gram108_checked box12898_14_gram109_checked

private def box12898_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram106_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram110_run0 : Option (Grid 12) := box12898_14_gram110_run0Rows.map Grid.ofRows
private theorem box12898_14_gram110_run0_eq : (box12898_14_gram106_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram110_run0 := by decide +kernel

private theorem box12898_14_gram110_run : box12898_14_gram106_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram110_run0 :=
  box12898_14_gram110_run0_eq

def box12898_14_gram110 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram110_checked : box12898_14_gram110.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram110_run (by decide +kernel)

def box12898_14_gram106 : Tree 12 := .split 2 0xb3878173 6 7 (85200568347396) box12898_14_gram107 box12898_14_gram110
private theorem box12898_14_gram106_checked : box12898_14_gram106.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram106_run box12898_14_gram106_left_eq box12898_14_gram106_right_eq box12898_14_gram107_checked box12898_14_gram110_checked

private def box12898_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram105_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram111_run0 : Option (Grid 12) := box12898_14_gram111_run0Rows.map Grid.ofRows
private theorem box12898_14_gram111_run0_eq : (box12898_14_gram105_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram111_run0 := by decide +kernel

private theorem box12898_14_gram111_run : box12898_14_gram105_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram111_run0 :=
  box12898_14_gram111_run0_eq

def box12898_14_gram111 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram111_checked : box12898_14_gram111.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram111_run (by decide +kernel)

def box12898_14_gram105 : Tree 12 := .split 0 0x0 7 8 (129784328976885) box12898_14_gram106 box12898_14_gram111
private theorem box12898_14_gram105_checked : box12898_14_gram105.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram105_run box12898_14_gram105_left_eq box12898_14_gram105_right_eq box12898_14_gram106_checked box12898_14_gram111_checked

private def box12898_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram104_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram112_run0 : Option (Grid 12) := box12898_14_gram112_run0Rows.map Grid.ofRows
private theorem box12898_14_gram112_run0_eq : (box12898_14_gram104_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram112_run0 := by decide +kernel

private theorem box12898_14_gram112_run : box12898_14_gram104_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram112_run0 :=
  box12898_14_gram112_run0_eq

def box12898_14_gram112 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram112_checked : box12898_14_gram112.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram112_run (by decide +kernel)

def box12898_14_gram104 : Tree 12 := .split 0 0x0 6 7 (96485009565133) box12898_14_gram105 box12898_14_gram112
private theorem box12898_14_gram104_checked : box12898_14_gram104.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram103_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram104_run box12898_14_gram104_left_eq box12898_14_gram104_right_eq box12898_14_gram105_checked box12898_14_gram112_checked

private def box12898_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram103_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram113_run0 : Option (Grid 12) := box12898_14_gram113_run0Rows.map Grid.ofRows
private theorem box12898_14_gram113_run0_eq : (box12898_14_gram103_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram113_run0 := by decide +kernel

private theorem box12898_14_gram113_run : box12898_14_gram103_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram113_run0 :=
  box12898_14_gram113_run0_eq

def box12898_14_gram113 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram113_checked : box12898_14_gram113.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram103_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram113_run (by decide +kernel)

def box12898_14_gram103 : Tree 12 := .split 2 0x61737263 7 8 (142318875308991) box12898_14_gram104 box12898_14_gram113
theorem box12898_14_gram103_checked : box12898_14_gram103.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram103_run box12898_14_gram103_left_eq box12898_14_gram103_right_eq box12898_14_gram104_checked box12898_14_gram113_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
