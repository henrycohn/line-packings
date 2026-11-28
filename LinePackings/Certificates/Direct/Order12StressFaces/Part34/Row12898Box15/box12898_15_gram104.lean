module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box15.Bounds

/-! # Gram checks for row 12898 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12898_15_gram104_run : box12898_15_gram44_right.bind (run row12898Orientation.signs 0 0x0) = box12898_15_gram44_right :=
  run_from_zero row12898Orientation.signs 0 box12898_15_gram44_right

private def box12898_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram44_right 0 0 6 7 (51250357586154) false).map Grid.toRows)
private def box12898_15_gram104_left : Option (Grid 12) := box12898_15_gram104_leftRows.map Grid.ofRows
private theorem box12898_15_gram104_left_eq : splitChild? row12898Orientation.signs box12898_15_gram44_right 0 0 6 7 (51250357586154) false = box12898_15_gram104_left := by decide +kernel

private def box12898_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram44_right 0 0 6 7 (51250357586154) true).map Grid.toRows)
private def box12898_15_gram104_right : Option (Grid 12) := box12898_15_gram104_rightRows.map Grid.ofRows
private theorem box12898_15_gram104_right_eq : splitChild? row12898Orientation.signs box12898_15_gram44_right 0 0 6 7 (51250357586154) true = box12898_15_gram104_right := by decide +kernel

private def box12898_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram104_left.bind (run row12898Orientation.signs 3 0x61a79786a876))).map Grid.toRows)
private def box12898_15_gram105_run0 : Option (Grid 12) := box12898_15_gram105_run0Rows.map Grid.ofRows
private theorem box12898_15_gram105_run0_eq : (box12898_15_gram104_left.bind (run row12898Orientation.signs 3 0x61a79786a876)) = box12898_15_gram105_run0 := by decide +kernel

private theorem box12898_15_gram105_run : box12898_15_gram104_left.bind (run row12898Orientation.signs 3 0x61a79786a876) = box12898_15_gram105_run0 :=
  box12898_15_gram105_run0_eq

private def box12898_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram105_run0 0 0 7 8 (179929657764210) false).map Grid.toRows)
private def box12898_15_gram105_left : Option (Grid 12) := box12898_15_gram105_leftRows.map Grid.ofRows
private theorem box12898_15_gram105_left_eq : splitChild? row12898Orientation.signs box12898_15_gram105_run0 0 0 7 8 (179929657764210) false = box12898_15_gram105_left := by decide +kernel

private def box12898_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram105_run0 0 0 7 8 (179929657764210) true).map Grid.toRows)
private def box12898_15_gram105_right : Option (Grid 12) := box12898_15_gram105_rightRows.map Grid.ofRows
private theorem box12898_15_gram105_right_eq : splitChild? row12898Orientation.signs box12898_15_gram105_run0 0 0 7 8 (179929657764210) true = box12898_15_gram105_right := by decide +kernel

private def box12898_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram105_left.bind (run row12898Orientation.signs 27 0x64a86498849664a864988496978364a8649884969376978364a8649884969376978364a8649893b68496b68363b864a8b687b3878496))).map Grid.toRows)
private def box12898_15_gram106_run0 : Option (Grid 12) := box12898_15_gram106_run0Rows.map Grid.ofRows
private theorem box12898_15_gram106_run0_eq : (box12898_15_gram105_left.bind (run row12898Orientation.signs 27 0x64a86498849664a864988496978364a8649884969376978364a8649884969376978364a8649893b68496b68363b864a8b687b3878496)) = box12898_15_gram106_run0 := by decide +kernel

private theorem box12898_15_gram106_run : box12898_15_gram105_left.bind (run row12898Orientation.signs 27 0x64a86498849664a864988496978364a8649884969376978364a8649884969376978364a8649893b68496b68363b864a8b687b3878496) = box12898_15_gram106_run0 :=
  box12898_15_gram106_run0_eq

private def box12898_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram106_run0 0 0 6 7 (40563364769878) false).map Grid.toRows)
private def box12898_15_gram106_left : Option (Grid 12) := box12898_15_gram106_leftRows.map Grid.ofRows
private theorem box12898_15_gram106_left_eq : splitChild? row12898Orientation.signs box12898_15_gram106_run0 0 0 6 7 (40563364769878) false = box12898_15_gram106_left := by decide +kernel

private def box12898_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_15_gram106_run0 0 0 6 7 (40563364769878) true).map Grid.toRows)
private def box12898_15_gram106_right : Option (Grid 12) := box12898_15_gram106_rightRows.map Grid.ofRows
private theorem box12898_15_gram106_right_eq : splitChild? row12898Orientation.signs box12898_15_gram106_run0 0 0 6 7 (40563364769878) true = box12898_15_gram106_right := by decide +kernel

private def box12898_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram106_left.bind (run row12898Orientation.signs 22 0x31202176619472633210649821a68496a2769176a294619472b964a8649861a772a68496a986a87691766194))).map Grid.toRows)
private def box12898_15_gram107_run0 : Option (Grid 12) := box12898_15_gram107_run0Rows.map Grid.ofRows
private theorem box12898_15_gram107_run0_eq : (box12898_15_gram106_left.bind (run row12898Orientation.signs 22 0x31202176619472633210649821a68496a2769176a294619472b964a8649861a772a68496a986a87691766194)) = box12898_15_gram107_run0 := by decide +kernel

private theorem box12898_15_gram107_run : box12898_15_gram106_left.bind (run row12898Orientation.signs 22 0x31202176619472633210649821a68496a2769176a294619472b964a8649861a772a68496a986a87691766194) = box12898_15_gram107_run0 :=
  box12898_15_gram107_run0_eq

def box12898_15_gram107 : Tree 12 := .close 22 0x31202176619472633210649821a68496a2769176a294619472b964a8649861a772a68496a986a87691766194
private theorem box12898_15_gram107_checked : box12898_15_gram107.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram106_left = true :=
  Tree.checkToFrom_close_eq box12898_15_gram107_run (by decide +kernel)

private def box12898_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram106_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram108_run0 : Option (Grid 12) := box12898_15_gram108_run0Rows.map Grid.ofRows
private theorem box12898_15_gram108_run0_eq : (box12898_15_gram106_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram108_run0 := by decide +kernel

private theorem box12898_15_gram108_run : box12898_15_gram106_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram108_run0 :=
  box12898_15_gram108_run0_eq

def box12898_15_gram108 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram108_checked : box12898_15_gram108.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram108_run (by decide +kernel)

def box12898_15_gram106 : Tree 12 := .split 27 0x64a86498849664a864988496978364a8649884969376978364a8649884969376978364a8649893b68496b68363b864a8b687b3878496 6 7 (40563364769878) box12898_15_gram107 box12898_15_gram108
private theorem box12898_15_gram106_checked : box12898_15_gram106.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram105_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram106_run box12898_15_gram106_left_eq box12898_15_gram106_right_eq box12898_15_gram107_checked box12898_15_gram108_checked

private def box12898_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram105_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram109_run0 : Option (Grid 12) := box12898_15_gram109_run0Rows.map Grid.ofRows
private theorem box12898_15_gram109_run0_eq : (box12898_15_gram105_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram109_run0 := by decide +kernel

private theorem box12898_15_gram109_run : box12898_15_gram105_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram109_run0 :=
  box12898_15_gram109_run0_eq

def box12898_15_gram109 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram109_checked : box12898_15_gram109.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram105_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram109_run (by decide +kernel)

def box12898_15_gram105 : Tree 12 := .split 3 0x61a79786a876 7 8 (179929657764210) box12898_15_gram106 box12898_15_gram109
private theorem box12898_15_gram105_checked : box12898_15_gram105.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram104_left = true :=
  Tree.checkToFrom_split_eq box12898_15_gram105_run box12898_15_gram105_left_eq box12898_15_gram105_right_eq box12898_15_gram106_checked box12898_15_gram109_checked

private def box12898_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_15_gram104_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_15_gram110_run0 : Option (Grid 12) := box12898_15_gram110_run0Rows.map Grid.ofRows
private theorem box12898_15_gram110_run0_eq : (box12898_15_gram104_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_15_gram110_run0 := by decide +kernel

private theorem box12898_15_gram110_run : box12898_15_gram104_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_15_gram110_run0 :=
  box12898_15_gram110_run0_eq

def box12898_15_gram110 : Tree 12 := .close 1 0x8076
private theorem box12898_15_gram110_checked : box12898_15_gram110.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram104_right = true :=
  Tree.checkToFrom_close_eq box12898_15_gram110_run (by decide +kernel)

def box12898_15_gram104 : Tree 12 := .split 0 0x0 6 7 (51250357586154) box12898_15_gram105 box12898_15_gram110
theorem box12898_15_gram104_checked : box12898_15_gram104.checkToFrom row12898Orientation.signs (fun _ => false) box12898_15_gram44_right = true :=
  Tree.checkToFrom_split_eq box12898_15_gram104_run box12898_15_gram104_left_eq box12898_15_gram104_right_eq box12898_15_gram105_checked box12898_15_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
