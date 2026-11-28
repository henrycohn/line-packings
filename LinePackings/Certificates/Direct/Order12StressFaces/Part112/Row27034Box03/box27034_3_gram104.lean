module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box03.Bounds

/-! # Gram checks for row 27034 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram103_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_3_gram104_run0 : Option (Grid 12) := box27034_3_gram104_run0Rows.map Grid.ofRows
private theorem box27034_3_gram104_run0_eq : (box27034_3_gram103_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_3_gram104_run0 := by decide +kernel

private theorem box27034_3_gram104_run : box27034_3_gram103_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_3_gram104_run0 :=
  box27034_3_gram104_run0_eq

private def box27034_3_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram104_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box27034_3_gram104_left : Option (Grid 12) := box27034_3_gram104_leftRows.map Grid.ofRows
private theorem box27034_3_gram104_left_eq : splitChild? row27034Orientation.signs box27034_3_gram104_run0 0 0 4 6 (-111046945961444) false = box27034_3_gram104_left := by decide +kernel

private def box27034_3_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram104_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box27034_3_gram104_right : Option (Grid 12) := box27034_3_gram104_rightRows.map Grid.ofRows
private theorem box27034_3_gram104_right_eq : splitChild? row27034Orientation.signs box27034_3_gram104_run0 0 0 4 6 (-111046945961444) true = box27034_3_gram104_right := by decide +kernel

private def box27034_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram105_run0 : Option (Grid 12) := box27034_3_gram105_run0Rows.map Grid.ofRows
private theorem box27034_3_gram105_run0_eq : (box27034_3_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram105_run0 := by decide +kernel

private theorem box27034_3_gram105_run : box27034_3_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram105_run0 :=
  box27034_3_gram105_run0_eq

private def box27034_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram105_run0 0 0 0 11 (62473175381809) false).map Grid.toRows)
private def box27034_3_gram105_left : Option (Grid 12) := box27034_3_gram105_leftRows.map Grid.ofRows
private theorem box27034_3_gram105_left_eq : splitChild? row27034Orientation.signs box27034_3_gram105_run0 0 0 0 11 (62473175381809) false = box27034_3_gram105_left := by decide +kernel

private def box27034_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram105_run0 0 0 0 11 (62473175381809) true).map Grid.toRows)
private def box27034_3_gram105_right : Option (Grid 12) := box27034_3_gram105_rightRows.map Grid.ofRows
private theorem box27034_3_gram105_right_eq : splitChild? row27034Orientation.signs box27034_3_gram105_run0 0 0 0 11 (62473175381809) true = box27034_3_gram105_right := by decide +kernel

private def box27034_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram105_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram106_run0 : Option (Grid 12) := box27034_3_gram106_run0Rows.map Grid.ofRows
private theorem box27034_3_gram106_run0_eq : (box27034_3_gram105_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram106_run0 := by decide +kernel

private theorem box27034_3_gram106_run : box27034_3_gram105_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram106_run0 :=
  box27034_3_gram106_run0_eq

private def box27034_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram106_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram106_left : Option (Grid 12) := box27034_3_gram106_leftRows.map Grid.ofRows
private theorem box27034_3_gram106_left_eq : splitChild? row27034Orientation.signs box27034_3_gram106_run0 0 0 0 6 (63937605559042) false = box27034_3_gram106_left := by decide +kernel

private def box27034_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram106_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram106_right : Option (Grid 12) := box27034_3_gram106_rightRows.map Grid.ofRows
private theorem box27034_3_gram106_right_eq : splitChild? row27034Orientation.signs box27034_3_gram106_run0 0 0 0 6 (63937605559042) true = box27034_3_gram106_right := by decide +kernel

private def box27034_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram106_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_3_gram107_run0 : Option (Grid 12) := box27034_3_gram107_run0Rows.map Grid.ofRows
private theorem box27034_3_gram107_run0_eq : (box27034_3_gram106_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_3_gram107_run0 := by decide +kernel

private theorem box27034_3_gram107_run : box27034_3_gram106_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_3_gram107_run0 :=
  box27034_3_gram107_run0_eq

private def box27034_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram107_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram107_left : Option (Grid 12) := box27034_3_gram107_leftRows.map Grid.ofRows
private theorem box27034_3_gram107_left_eq : splitChild? row27034Orientation.signs box27034_3_gram107_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram107_left := by decide +kernel

private def box27034_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram107_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram107_right : Option (Grid 12) := box27034_3_gram107_rightRows.map Grid.ofRows
private theorem box27034_3_gram107_right_eq : splitChild? row27034Orientation.signs box27034_3_gram107_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram107_right := by decide +kernel

private def box27034_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram107_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_3_gram108_run0 : Option (Grid 12) := box27034_3_gram108_run0Rows.map Grid.ofRows
private theorem box27034_3_gram108_run0_eq : (box27034_3_gram107_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_3_gram108_run0 := by decide +kernel

private theorem box27034_3_gram108_run : box27034_3_gram107_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_3_gram108_run0 :=
  box27034_3_gram108_run0_eq

def box27034_3_gram108 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_3_gram108_checked : box27034_3_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram107_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram108_run (by decide +kernel)

private def box27034_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram107_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_3_gram109_run0 : Option (Grid 12) := box27034_3_gram109_run0Rows.map Grid.ofRows
private theorem box27034_3_gram109_run0_eq : (box27034_3_gram107_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460)) = box27034_3_gram109_run0 := by decide +kernel

private theorem box27034_3_gram109_run : box27034_3_gram107_right.bind (run row27034Orientation.signs 6 0xb46064b9b496b96464b0b460) = box27034_3_gram109_run0 :=
  box27034_3_gram109_run0_eq

def box27034_3_gram109 : Tree 12 := .close 6 0xb46064b9b496b96464b0b460
private theorem box27034_3_gram109_checked : box27034_3_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram107_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram109_run (by decide +kernel)

def box27034_3_gram107 : Tree 12 := .split 1 0x90b6 4 6 (-158156286363845) box27034_3_gram108 box27034_3_gram109
private theorem box27034_3_gram107_checked : box27034_3_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram106_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram107_run box27034_3_gram107_left_eq box27034_3_gram107_right_eq box27034_3_gram108_checked box27034_3_gram109_checked

private theorem box27034_3_gram110_run : box27034_3_gram106_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram106_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram106_right

private def box27034_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram106_right 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram110_left : Option (Grid 12) := box27034_3_gram110_leftRows.map Grid.ofRows
private theorem box27034_3_gram110_left_eq : splitChild? row27034Orientation.signs box27034_3_gram106_right 0 0 4 6 (-158156286363845) false = box27034_3_gram110_left := by decide +kernel

private def box27034_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram106_right 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram110_right : Option (Grid 12) := box27034_3_gram110_rightRows.map Grid.ofRows
private theorem box27034_3_gram110_right_eq : splitChild? row27034Orientation.signs box27034_3_gram106_right 0 0 4 6 (-158156286363845) true = box27034_3_gram110_right := by decide +kernel

private def box27034_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram111_run0 : Option (Grid 12) := box27034_3_gram111_run0Rows.map Grid.ofRows
private theorem box27034_3_gram111_run0_eq : (box27034_3_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram111_run0 := by decide +kernel

private theorem box27034_3_gram111_run : box27034_3_gram110_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram111_run0 :=
  box27034_3_gram111_run0_eq

private def box27034_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram111_run0 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram111_left : Option (Grid 12) := box27034_3_gram111_leftRows.map Grid.ofRows
private theorem box27034_3_gram111_left_eq : splitChild? row27034Orientation.signs box27034_3_gram111_run0 0 0 0 11 (38674433484403) false = box27034_3_gram111_left := by decide +kernel

private def box27034_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram111_run0 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram111_right : Option (Grid 12) := box27034_3_gram111_rightRows.map Grid.ofRows
private theorem box27034_3_gram111_right_eq : splitChild? row27034Orientation.signs box27034_3_gram111_run0 0 0 0 11 (38674433484403) true = box27034_3_gram111_right := by decide +kernel

private theorem box27034_3_gram112_run : box27034_3_gram111_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram111_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram111_left

private def box27034_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram111_left 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram112_left : Option (Grid 12) := box27034_3_gram112_leftRows.map Grid.ofRows
private theorem box27034_3_gram112_left_eq : splitChild? row27034Orientation.signs box27034_3_gram111_left 0 0 0 6 (87492275760242) false = box27034_3_gram112_left := by decide +kernel

private def box27034_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram111_left 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram112_right : Option (Grid 12) := box27034_3_gram112_rightRows.map Grid.ofRows
private theorem box27034_3_gram112_right_eq : splitChild? row27034Orientation.signs box27034_3_gram111_left 0 0 0 6 (87492275760242) true = box27034_3_gram112_right := by decide +kernel

private def box27034_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram112_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_3_gram113_run0 : Option (Grid 12) := box27034_3_gram113_run0Rows.map Grid.ofRows
private theorem box27034_3_gram113_run0_eq : (box27034_3_gram112_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_3_gram113_run0 := by decide +kernel

private theorem box27034_3_gram113_run : box27034_3_gram112_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_3_gram113_run0 :=
  box27034_3_gram113_run0_eq

def box27034_3_gram113 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_3_gram113_checked : box27034_3_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram112_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram113_run (by decide +kernel)

private def box27034_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram112_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_3_gram114_run0 : Option (Grid 12) := box27034_3_gram114_run0Rows.map Grid.ofRows
private theorem box27034_3_gram114_run0_eq : (box27034_3_gram112_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_3_gram114_run0 := by decide +kernel

private theorem box27034_3_gram114_run : box27034_3_gram112_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_3_gram114_run0 :=
  box27034_3_gram114_run0_eq

private def box27034_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram114_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram114_left : Option (Grid 12) := box27034_3_gram114_leftRows.map Grid.ofRows
private theorem box27034_3_gram114_left_eq : splitChild? row27034Orientation.signs box27034_3_gram114_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram114_left := by decide +kernel

private def box27034_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram114_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram114_right : Option (Grid 12) := box27034_3_gram114_rightRows.map Grid.ofRows
private theorem box27034_3_gram114_right_eq : splitChild? row27034Orientation.signs box27034_3_gram114_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram114_right := by decide +kernel

private def box27034_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram114_left.bind (run row27034Orientation.signs 7 0xb094b964906292b690b6b496b964))).map Grid.toRows)
private def box27034_3_gram115_run0 : Option (Grid 12) := box27034_3_gram115_run0Rows.map Grid.ofRows
private theorem box27034_3_gram115_run0_eq : (box27034_3_gram114_left.bind (run row27034Orientation.signs 7 0xb094b964906292b690b6b496b964)) = box27034_3_gram115_run0 := by decide +kernel

private theorem box27034_3_gram115_run : box27034_3_gram114_left.bind (run row27034Orientation.signs 7 0xb094b964906292b690b6b496b964) = box27034_3_gram115_run0 :=
  box27034_3_gram115_run0_eq

def box27034_3_gram115 : Tree 12 := .close 7 0xb094b964906292b690b6b496b964
private theorem box27034_3_gram115_checked : box27034_3_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram114_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram115_run (by decide +kernel)

private def box27034_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram114_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_3_gram116_run0 : Option (Grid 12) := box27034_3_gram116_run0Rows.map Grid.ofRows
private theorem box27034_3_gram116_run0_eq : (box27034_3_gram114_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_3_gram116_run0 := by decide +kernel

private theorem box27034_3_gram116_run : box27034_3_gram114_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_3_gram116_run0 :=
  box27034_3_gram116_run0_eq

def box27034_3_gram116 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_3_gram116_checked : box27034_3_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram116_run (by decide +kernel)

def box27034_3_gram114 : Tree 12 := .split 2 0xb460b260 4 6 (-181710956565045) box27034_3_gram115 box27034_3_gram116
private theorem box27034_3_gram114_checked : box27034_3_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram114_run box27034_3_gram114_left_eq box27034_3_gram114_right_eq box27034_3_gram115_checked box27034_3_gram116_checked

def box27034_3_gram112 : Tree 12 := .split 0 0x0 0 6 (87492275760242) box27034_3_gram113 box27034_3_gram114
private theorem box27034_3_gram112_checked : box27034_3_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram111_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram112_run box27034_3_gram112_left_eq box27034_3_gram112_right_eq box27034_3_gram113_checked box27034_3_gram114_checked

private def box27034_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram111_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram117_run0 : Option (Grid 12) := box27034_3_gram117_run0Rows.map Grid.ofRows
private theorem box27034_3_gram117_run0_eq : (box27034_3_gram111_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram117_run0 := by decide +kernel

private theorem box27034_3_gram117_run : box27034_3_gram111_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram117_run0 :=
  box27034_3_gram117_run0_eq

private def box27034_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram117_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram117_left : Option (Grid 12) := box27034_3_gram117_leftRows.map Grid.ofRows
private theorem box27034_3_gram117_left_eq : splitChild? row27034Orientation.signs box27034_3_gram117_run0 0 0 0 6 (87492275760242) false = box27034_3_gram117_left := by decide +kernel

private def box27034_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram117_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram117_right : Option (Grid 12) := box27034_3_gram117_rightRows.map Grid.ofRows
private theorem box27034_3_gram117_right_eq : splitChild? row27034Orientation.signs box27034_3_gram117_run0 0 0 0 6 (87492275760242) true = box27034_3_gram117_right := by decide +kernel

private def box27034_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram117_left.bind (run row27034Orientation.signs 9 0xb094b964904390b6b496936464b0b4606340))).map Grid.toRows)
private def box27034_3_gram118_run0 : Option (Grid 12) := box27034_3_gram118_run0Rows.map Grid.ofRows
private theorem box27034_3_gram118_run0_eq : (box27034_3_gram117_left.bind (run row27034Orientation.signs 9 0xb094b964904390b6b496936464b0b4606340)) = box27034_3_gram118_run0 := by decide +kernel

private theorem box27034_3_gram118_run : box27034_3_gram117_left.bind (run row27034Orientation.signs 9 0xb094b964904390b6b496936464b0b4606340) = box27034_3_gram118_run0 :=
  box27034_3_gram118_run0_eq

def box27034_3_gram118 : Tree 12 := .close 9 0xb094b964904390b6b496936464b0b4606340
private theorem box27034_3_gram118_checked : box27034_3_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram117_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram118_run (by decide +kernel)

private def box27034_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram117_right.bind (run row27034Orientation.signs 5 0x90b69364b460b2606340))).map Grid.toRows)
private def box27034_3_gram119_run0 : Option (Grid 12) := box27034_3_gram119_run0Rows.map Grid.ofRows
private theorem box27034_3_gram119_run0_eq : (box27034_3_gram117_right.bind (run row27034Orientation.signs 5 0x90b69364b460b2606340)) = box27034_3_gram119_run0 := by decide +kernel

private theorem box27034_3_gram119_run : box27034_3_gram117_right.bind (run row27034Orientation.signs 5 0x90b69364b460b2606340) = box27034_3_gram119_run0 :=
  box27034_3_gram119_run0_eq

private def box27034_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram119_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram119_left : Option (Grid 12) := box27034_3_gram119_leftRows.map Grid.ofRows
private theorem box27034_3_gram119_left_eq : splitChild? row27034Orientation.signs box27034_3_gram119_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram119_left := by decide +kernel

private def box27034_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram119_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram119_right : Option (Grid 12) := box27034_3_gram119_rightRows.map Grid.ofRows
private theorem box27034_3_gram119_right_eq : splitChild? row27034Orientation.signs box27034_3_gram119_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram119_right := by decide +kernel

private def box27034_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram119_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964))).map Grid.toRows)
private def box27034_3_gram120_run0 : Option (Grid 12) := box27034_3_gram120_run0Rows.map Grid.ofRows
private theorem box27034_3_gram120_run0_eq : (box27034_3_gram119_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964)) = box27034_3_gram120_run0 := by decide +kernel

private theorem box27034_3_gram120_run : box27034_3_gram119_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964) = box27034_3_gram120_run0 :=
  box27034_3_gram120_run0_eq

def box27034_3_gram120 : Tree 12 := .close 6 0xb094b964906292b6b496b964
private theorem box27034_3_gram120_checked : box27034_3_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram119_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram120_run (by decide +kernel)

private def box27034_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram119_right.bind (run row27034Orientation.signs 7 0xb094b9649063b94242b0b4606340))).map Grid.toRows)
private def box27034_3_gram121_run0 : Option (Grid 12) := box27034_3_gram121_run0Rows.map Grid.ofRows
private theorem box27034_3_gram121_run0_eq : (box27034_3_gram119_right.bind (run row27034Orientation.signs 7 0xb094b9649063b94242b0b4606340)) = box27034_3_gram121_run0 := by decide +kernel

private theorem box27034_3_gram121_run : box27034_3_gram119_right.bind (run row27034Orientation.signs 7 0xb094b9649063b94242b0b4606340) = box27034_3_gram121_run0 :=
  box27034_3_gram121_run0_eq

def box27034_3_gram121 : Tree 12 := .close 7 0xb094b9649063b94242b0b4606340
private theorem box27034_3_gram121_checked : box27034_3_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram119_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram121_run (by decide +kernel)

def box27034_3_gram119 : Tree 12 := .split 5 0x90b69364b460b2606340 4 6 (-181710956565045) box27034_3_gram120 box27034_3_gram121
private theorem box27034_3_gram119_checked : box27034_3_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram117_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram119_run box27034_3_gram119_left_eq box27034_3_gram119_right_eq box27034_3_gram120_checked box27034_3_gram121_checked

def box27034_3_gram117 : Tree 12 := .split 1 0xb410 0 6 (87492275760242) box27034_3_gram118 box27034_3_gram119
private theorem box27034_3_gram117_checked : box27034_3_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram117_run box27034_3_gram117_left_eq box27034_3_gram117_right_eq box27034_3_gram118_checked box27034_3_gram119_checked

def box27034_3_gram111 : Tree 12 := .split 2 0xb4966394 0 11 (38674433484403) box27034_3_gram112 box27034_3_gram117
private theorem box27034_3_gram111_checked : box27034_3_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram111_run box27034_3_gram111_left_eq box27034_3_gram111_right_eq box27034_3_gram112_checked box27034_3_gram117_checked

private theorem box27034_3_gram122_run : box27034_3_gram110_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram110_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram110_right

private def box27034_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram110_right 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram122_left : Option (Grid 12) := box27034_3_gram122_leftRows.map Grid.ofRows
private theorem box27034_3_gram122_left_eq : splitChild? row27034Orientation.signs box27034_3_gram110_right 0 0 0 11 (38674433484403) false = box27034_3_gram122_left := by decide +kernel

private def box27034_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram110_right 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram122_right : Option (Grid 12) := box27034_3_gram122_rightRows.map Grid.ofRows
private theorem box27034_3_gram122_right_eq : splitChild? row27034Orientation.signs box27034_3_gram110_right 0 0 0 11 (38674433484403) true = box27034_3_gram122_right := by decide +kernel

private def box27034_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram122_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260))).map Grid.toRows)
private def box27034_3_gram123_run0 : Option (Grid 12) := box27034_3_gram123_run0Rows.map Grid.ofRows
private theorem box27034_3_gram123_run0_eq : (box27034_3_gram122_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260)) = box27034_3_gram123_run0 := by decide +kernel

private theorem box27034_3_gram123_run : box27034_3_gram122_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260) = box27034_3_gram123_run0 :=
  box27034_3_gram123_run0_eq

def box27034_3_gram123 : Tree 12 := .close 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260
private theorem box27034_3_gram123_checked : box27034_3_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram123_run (by decide +kernel)

private def box27034_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram122_right.bind (run row27034Orientation.signs 14 0x429692b342b032b0b9649364b460b340634064b963b4b964b460b260))).map Grid.toRows)
private def box27034_3_gram124_run0 : Option (Grid 12) := box27034_3_gram124_run0Rows.map Grid.ofRows
private theorem box27034_3_gram124_run0_eq : (box27034_3_gram122_right.bind (run row27034Orientation.signs 14 0x429692b342b032b0b9649364b460b340634064b963b4b964b460b260)) = box27034_3_gram124_run0 := by decide +kernel

private theorem box27034_3_gram124_run : box27034_3_gram122_right.bind (run row27034Orientation.signs 14 0x429692b342b032b0b9649364b460b340634064b963b4b964b460b260) = box27034_3_gram124_run0 :=
  box27034_3_gram124_run0_eq

def box27034_3_gram124 : Tree 12 := .close 14 0x429692b342b032b0b9649364b460b340634064b963b4b964b460b260
private theorem box27034_3_gram124_checked : box27034_3_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram124_run (by decide +kernel)

def box27034_3_gram122 : Tree 12 := .split 0 0x0 0 11 (38674433484403) box27034_3_gram123 box27034_3_gram124
private theorem box27034_3_gram122_checked : box27034_3_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram122_run box27034_3_gram122_left_eq box27034_3_gram122_right_eq box27034_3_gram123_checked box27034_3_gram124_checked

def box27034_3_gram110 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram111 box27034_3_gram122
private theorem box27034_3_gram110_checked : box27034_3_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram106_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram110_run box27034_3_gram110_left_eq box27034_3_gram110_right_eq box27034_3_gram111_checked box27034_3_gram122_checked

def box27034_3_gram106 : Tree 12 := .split 1 0xb410 0 6 (63937605559042) box27034_3_gram107 box27034_3_gram110
private theorem box27034_3_gram106_checked : box27034_3_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram106_run box27034_3_gram106_left_eq box27034_3_gram106_right_eq box27034_3_gram107_checked box27034_3_gram110_checked

private theorem box27034_3_gram125_run : box27034_3_gram105_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram105_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram105_right

private def box27034_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram105_right 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram125_left : Option (Grid 12) := box27034_3_gram125_leftRows.map Grid.ofRows
private theorem box27034_3_gram125_left_eq : splitChild? row27034Orientation.signs box27034_3_gram105_right 0 0 0 6 (63937605559042) false = box27034_3_gram125_left := by decide +kernel

private def box27034_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram105_right 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram125_right : Option (Grid 12) := box27034_3_gram125_rightRows.map Grid.ofRows
private theorem box27034_3_gram125_right_eq : splitChild? row27034Orientation.signs box27034_3_gram105_right 0 0 0 6 (63937605559042) true = box27034_3_gram125_right := by decide +kernel

private def box27034_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram125_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_3_gram126_run0 : Option (Grid 12) := box27034_3_gram126_run0Rows.map Grid.ofRows
private theorem box27034_3_gram126_run0_eq : (box27034_3_gram125_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_3_gram126_run0 := by decide +kernel

private theorem box27034_3_gram126_run : box27034_3_gram125_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_3_gram126_run0 :=
  box27034_3_gram126_run0_eq

private def box27034_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram126_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram126_left : Option (Grid 12) := box27034_3_gram126_leftRows.map Grid.ofRows
private theorem box27034_3_gram126_left_eq : splitChild? row27034Orientation.signs box27034_3_gram126_run0 0 0 4 6 (-158156286363845) false = box27034_3_gram126_left := by decide +kernel

private def box27034_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram126_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram126_right : Option (Grid 12) := box27034_3_gram126_rightRows.map Grid.ofRows
private theorem box27034_3_gram126_right_eq : splitChild? row27034Orientation.signs box27034_3_gram126_run0 0 0 4 6 (-158156286363845) true = box27034_3_gram126_right := by decide +kernel

private def box27034_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram126_left.bind (run row27034Orientation.signs 4 0x90439364b4966394))).map Grid.toRows)
private def box27034_3_gram127_run0 : Option (Grid 12) := box27034_3_gram127_run0Rows.map Grid.ofRows
private theorem box27034_3_gram127_run0_eq : (box27034_3_gram126_left.bind (run row27034Orientation.signs 4 0x90439364b4966394)) = box27034_3_gram127_run0 := by decide +kernel

private theorem box27034_3_gram127_run : box27034_3_gram126_left.bind (run row27034Orientation.signs 4 0x90439364b4966394) = box27034_3_gram127_run0 :=
  box27034_3_gram127_run0_eq

private def box27034_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram127_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram127_left : Option (Grid 12) := box27034_3_gram127_leftRows.map Grid.ofRows
private theorem box27034_3_gram127_left_eq : splitChild? row27034Orientation.signs box27034_3_gram127_run0 0 0 0 11 (86271917279215) false = box27034_3_gram127_left := by decide +kernel

private def box27034_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram127_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram127_right : Option (Grid 12) := box27034_3_gram127_rightRows.map Grid.ofRows
private theorem box27034_3_gram127_right_eq : splitChild? row27034Orientation.signs box27034_3_gram127_run0 0 0 0 11 (86271917279215) true = box27034_3_gram127_right := by decide +kernel

private def box27034_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram127_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_3_gram128_run0 : Option (Grid 12) := box27034_3_gram128_run0Rows.map Grid.ofRows
private theorem box27034_3_gram128_run0_eq : (box27034_3_gram127_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_3_gram128_run0 := by decide +kernel

private theorem box27034_3_gram128_run : box27034_3_gram127_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_3_gram128_run0 :=
  box27034_3_gram128_run0_eq

private def box27034_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram128_run0 0 0 0 6 (40382935357842) false).map Grid.toRows)
private def box27034_3_gram128_left : Option (Grid 12) := box27034_3_gram128_leftRows.map Grid.ofRows
private theorem box27034_3_gram128_left_eq : splitChild? row27034Orientation.signs box27034_3_gram128_run0 0 0 0 6 (40382935357842) false = box27034_3_gram128_left := by decide +kernel

private def box27034_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram128_run0 0 0 0 6 (40382935357842) true).map Grid.toRows)
private def box27034_3_gram128_right : Option (Grid 12) := box27034_3_gram128_rightRows.map Grid.ofRows
private theorem box27034_3_gram128_right_eq : splitChild? row27034Orientation.signs box27034_3_gram128_run0 0 0 0 6 (40382935357842) true = box27034_3_gram128_right := by decide +kernel

private def box27034_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram128_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460))).map Grid.toRows)
private def box27034_3_gram129_run0 : Option (Grid 12) := box27034_3_gram129_run0Rows.map Grid.ofRows
private theorem box27034_3_gram129_run0_eq : (box27034_3_gram128_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460)) = box27034_3_gram129_run0 := by decide +kernel

private theorem box27034_3_gram129_run : box27034_3_gram128_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460) = box27034_3_gram129_run0 :=
  box27034_3_gram129_run0_eq

def box27034_3_gram129 : Tree 12 := .close 5 0xb094b964b06464b0b460
private theorem box27034_3_gram129_checked : box27034_3_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram129_run (by decide +kernel)

private def box27034_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram128_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_3_gram130_run0 : Option (Grid 12) := box27034_3_gram130_run0Rows.map Grid.ofRows
private theorem box27034_3_gram130_run0_eq : (box27034_3_gram128_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_3_gram130_run0 := by decide +kernel

private theorem box27034_3_gram130_run : box27034_3_gram128_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_3_gram130_run0 :=
  box27034_3_gram130_run0_eq

def box27034_3_gram130 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_3_gram130_checked : box27034_3_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram130_run (by decide +kernel)

def box27034_3_gram128 : Tree 12 := .split 2 0x90b6b410 0 6 (40382935357842) box27034_3_gram129 box27034_3_gram130
private theorem box27034_3_gram128_checked : box27034_3_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram127_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram128_run box27034_3_gram128_left_eq box27034_3_gram128_right_eq box27034_3_gram129_checked box27034_3_gram130_checked

private def box27034_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram127_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram131_run0 : Option (Grid 12) := box27034_3_gram131_run0Rows.map Grid.ofRows
private theorem box27034_3_gram131_run0_eq : (box27034_3_gram127_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram131_run0 := by decide +kernel

private theorem box27034_3_gram131_run : box27034_3_gram127_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram131_run0 :=
  box27034_3_gram131_run0_eq

private def box27034_3_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_run0 0 0 0 6 (40382935357842) false).map Grid.toRows)
private def box27034_3_gram131_left : Option (Grid 12) := box27034_3_gram131_leftRows.map Grid.ofRows
private theorem box27034_3_gram131_left_eq : splitChild? row27034Orientation.signs box27034_3_gram131_run0 0 0 0 6 (40382935357842) false = box27034_3_gram131_left := by decide +kernel

private def box27034_3_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_run0 0 0 0 6 (40382935357842) true).map Grid.toRows)
private def box27034_3_gram131_right : Option (Grid 12) := box27034_3_gram131_rightRows.map Grid.ofRows
private theorem box27034_3_gram131_right_eq : splitChild? row27034Orientation.signs box27034_3_gram131_run0 0 0 0 6 (40382935357842) true = box27034_3_gram131_right := by decide +kernel

private theorem box27034_3_gram132_run : box27034_3_gram131_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram131_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram131_left

private def box27034_3_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_left 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram132_left : Option (Grid 12) := box27034_3_gram132_leftRows.map Grid.ofRows
private theorem box27034_3_gram132_left_eq : splitChild? row27034Orientation.signs box27034_3_gram131_left 0 0 4 6 (-181710956565045) false = box27034_3_gram132_left := by decide +kernel

private def box27034_3_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_left 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram132_right : Option (Grid 12) := box27034_3_gram132_rightRows.map Grid.ofRows
private theorem box27034_3_gram132_right_eq : splitChild? row27034Orientation.signs box27034_3_gram131_left 0 0 4 6 (-181710956565045) true = box27034_3_gram132_right := by decide +kernel

private def box27034_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram132_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_3_gram133_run0 : Option (Grid 12) := box27034_3_gram133_run0Rows.map Grid.ofRows
private theorem box27034_3_gram133_run0_eq : (box27034_3_gram132_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_3_gram133_run0 := by decide +kernel

private theorem box27034_3_gram133_run : box27034_3_gram132_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_3_gram133_run0 :=
  box27034_3_gram133_run0_eq

def box27034_3_gram133 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_3_gram133_checked : box27034_3_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram132_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram133_run (by decide +kernel)

private def box27034_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram132_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_3_gram134_run0 : Option (Grid 12) := box27034_3_gram134_run0Rows.map Grid.ofRows
private theorem box27034_3_gram134_run0_eq : (box27034_3_gram132_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_3_gram134_run0 := by decide +kernel

private theorem box27034_3_gram134_run : box27034_3_gram132_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_3_gram134_run0 :=
  box27034_3_gram134_run0_eq

def box27034_3_gram134 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_3_gram134_checked : box27034_3_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram132_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram134_run (by decide +kernel)

def box27034_3_gram132 : Tree 12 := .split 0 0x0 4 6 (-181710956565045) box27034_3_gram133 box27034_3_gram134
private theorem box27034_3_gram132_checked : box27034_3_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram131_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram132_run box27034_3_gram132_left_eq box27034_3_gram132_right_eq box27034_3_gram133_checked box27034_3_gram134_checked

private theorem box27034_3_gram135_run : box27034_3_gram131_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram131_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram131_right

private def box27034_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_right 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram135_left : Option (Grid 12) := box27034_3_gram135_leftRows.map Grid.ofRows
private theorem box27034_3_gram135_left_eq : splitChild? row27034Orientation.signs box27034_3_gram131_right 0 0 4 6 (-181710956565045) false = box27034_3_gram135_left := by decide +kernel

private def box27034_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram131_right 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram135_right : Option (Grid 12) := box27034_3_gram135_rightRows.map Grid.ofRows
private theorem box27034_3_gram135_right_eq : splitChild? row27034Orientation.signs box27034_3_gram131_right 0 0 4 6 (-181710956565045) true = box27034_3_gram135_right := by decide +kernel

private def box27034_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram135_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_3_gram136_run0 : Option (Grid 12) := box27034_3_gram136_run0Rows.map Grid.ofRows
private theorem box27034_3_gram136_run0_eq : (box27034_3_gram135_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_3_gram136_run0 := by decide +kernel

private theorem box27034_3_gram136_run : box27034_3_gram135_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_3_gram136_run0 :=
  box27034_3_gram136_run0_eq

def box27034_3_gram136 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_3_gram136_checked : box27034_3_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram135_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram136_run (by decide +kernel)

private def box27034_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_3_gram137_run0 : Option (Grid 12) := box27034_3_gram137_run0Rows.map Grid.ofRows
private theorem box27034_3_gram137_run0_eq : (box27034_3_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_3_gram137_run0 := by decide +kernel

private theorem box27034_3_gram137_run : box27034_3_gram135_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_3_gram137_run0 :=
  box27034_3_gram137_run0_eq

def box27034_3_gram137 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_3_gram137_checked : box27034_3_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram137_run (by decide +kernel)

def box27034_3_gram135 : Tree 12 := .split 0 0x0 4 6 (-181710956565045) box27034_3_gram136 box27034_3_gram137
private theorem box27034_3_gram135_checked : box27034_3_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram131_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram135_run box27034_3_gram135_left_eq box27034_3_gram135_right_eq box27034_3_gram136_checked box27034_3_gram137_checked

def box27034_3_gram131 : Tree 12 := .split 1 0xb410 0 6 (40382935357842) box27034_3_gram132 box27034_3_gram135
private theorem box27034_3_gram131_checked : box27034_3_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram127_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram131_run box27034_3_gram131_left_eq box27034_3_gram131_right_eq box27034_3_gram132_checked box27034_3_gram135_checked

def box27034_3_gram127 : Tree 12 := .split 4 0x90439364b4966394 0 11 (86271917279215) box27034_3_gram128 box27034_3_gram131
private theorem box27034_3_gram127_checked : box27034_3_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram127_run box27034_3_gram127_left_eq box27034_3_gram127_right_eq box27034_3_gram128_checked box27034_3_gram131_checked

private theorem box27034_3_gram138_run : box27034_3_gram126_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram126_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram126_right

private def box27034_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram126_right 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram138_left : Option (Grid 12) := box27034_3_gram138_leftRows.map Grid.ofRows
private theorem box27034_3_gram138_left_eq : splitChild? row27034Orientation.signs box27034_3_gram126_right 0 0 0 11 (86271917279215) false = box27034_3_gram138_left := by decide +kernel

private def box27034_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram126_right 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram138_right : Option (Grid 12) := box27034_3_gram138_rightRows.map Grid.ofRows
private theorem box27034_3_gram138_right_eq : splitChild? row27034Orientation.signs box27034_3_gram126_right 0 0 0 11 (86271917279215) true = box27034_3_gram138_right := by decide +kernel

private def box27034_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram138_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram139_run0 : Option (Grid 12) := box27034_3_gram139_run0Rows.map Grid.ofRows
private theorem box27034_3_gram139_run0_eq : (box27034_3_gram138_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram139_run0 := by decide +kernel

private theorem box27034_3_gram139_run : box27034_3_gram138_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram139_run0 :=
  box27034_3_gram139_run0_eq

private def box27034_3_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram139_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram139_left : Option (Grid 12) := box27034_3_gram139_leftRows.map Grid.ofRows
private theorem box27034_3_gram139_left_eq : splitChild? row27034Orientation.signs box27034_3_gram139_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram139_left := by decide +kernel

private def box27034_3_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram139_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram139_right : Option (Grid 12) := box27034_3_gram139_rightRows.map Grid.ofRows
private theorem box27034_3_gram139_right_eq : splitChild? row27034Orientation.signs box27034_3_gram139_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram139_right := by decide +kernel

private def box27034_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram139_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_3_gram140_run0 : Option (Grid 12) := box27034_3_gram140_run0Rows.map Grid.ofRows
private theorem box27034_3_gram140_run0_eq : (box27034_3_gram139_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_3_gram140_run0 := by decide +kernel

private theorem box27034_3_gram140_run : box27034_3_gram139_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_3_gram140_run0 :=
  box27034_3_gram140_run0_eq

def box27034_3_gram140 : Tree 12 := .close 2 0xb496b460
private theorem box27034_3_gram140_checked : box27034_3_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram139_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram140_run (by decide +kernel)

private def box27034_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram139_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_3_gram141_run0 : Option (Grid 12) := box27034_3_gram141_run0Rows.map Grid.ofRows
private theorem box27034_3_gram141_run0_eq : (box27034_3_gram139_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_3_gram141_run0 := by decide +kernel

private theorem box27034_3_gram141_run : box27034_3_gram139_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_3_gram141_run0 :=
  box27034_3_gram141_run0_eq

def box27034_3_gram141 : Tree 12 := .close 2 0xb064b460
private theorem box27034_3_gram141_checked : box27034_3_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram139_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram141_run (by decide +kernel)

def box27034_3_gram139 : Tree 12 := .split 1 0xb410 4 6 (-134601616162645) box27034_3_gram140 box27034_3_gram141
private theorem box27034_3_gram139_checked : box27034_3_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram138_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram139_run box27034_3_gram139_left_eq box27034_3_gram139_right_eq box27034_3_gram140_checked box27034_3_gram141_checked

private def box27034_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram138_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_3_gram142_run0 : Option (Grid 12) := box27034_3_gram142_run0Rows.map Grid.ofRows
private theorem box27034_3_gram142_run0_eq : (box27034_3_gram138_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_3_gram142_run0 := by decide +kernel

private theorem box27034_3_gram142_run : box27034_3_gram138_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_3_gram142_run0 :=
  box27034_3_gram142_run0_eq

private def box27034_3_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram142_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram142_left : Option (Grid 12) := box27034_3_gram142_leftRows.map Grid.ofRows
private theorem box27034_3_gram142_left_eq : splitChild? row27034Orientation.signs box27034_3_gram142_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram142_left := by decide +kernel

private def box27034_3_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram142_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram142_right : Option (Grid 12) := box27034_3_gram142_rightRows.map Grid.ofRows
private theorem box27034_3_gram142_right_eq : splitChild? row27034Orientation.signs box27034_3_gram142_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram142_right := by decide +kernel

private def box27034_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram142_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_3_gram143_run0 : Option (Grid 12) := box27034_3_gram143_run0Rows.map Grid.ofRows
private theorem box27034_3_gram143_run0_eq : (box27034_3_gram142_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_3_gram143_run0 := by decide +kernel

private theorem box27034_3_gram143_run : box27034_3_gram142_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_3_gram143_run0 :=
  box27034_3_gram143_run0_eq

def box27034_3_gram143 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_3_gram143_checked : box27034_3_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram142_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram143_run (by decide +kernel)

private def box27034_3_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram142_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340))).map Grid.toRows)
private def box27034_3_gram144_run0 : Option (Grid 12) := box27034_3_gram144_run0Rows.map Grid.ofRows
private theorem box27034_3_gram144_run0_eq : (box27034_3_gram142_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340)) = box27034_3_gram144_run0 := by decide +kernel

private theorem box27034_3_gram144_run : box27034_3_gram142_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340) = box27034_3_gram144_run0 :=
  box27034_3_gram144_run0_eq

def box27034_3_gram144 : Tree 12 := .close 6 0x40b6b4636340631061436340
private theorem box27034_3_gram144_checked : box27034_3_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram142_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram144_run (by decide +kernel)

def box27034_3_gram142 : Tree 12 := .split 1 0xb310 4 6 (-134601616162645) box27034_3_gram143 box27034_3_gram144
private theorem box27034_3_gram142_checked : box27034_3_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram142_run box27034_3_gram142_left_eq box27034_3_gram142_right_eq box27034_3_gram143_checked box27034_3_gram144_checked

def box27034_3_gram138 : Tree 12 := .split 0 0x0 0 11 (86271917279215) box27034_3_gram139 box27034_3_gram142
private theorem box27034_3_gram138_checked : box27034_3_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram126_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram138_run box27034_3_gram138_left_eq box27034_3_gram138_right_eq box27034_3_gram139_checked box27034_3_gram142_checked

def box27034_3_gram126 : Tree 12 := .split 1 0x6140 4 6 (-158156286363845) box27034_3_gram127 box27034_3_gram138
private theorem box27034_3_gram126_checked : box27034_3_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram126_run box27034_3_gram126_left_eq box27034_3_gram126_right_eq box27034_3_gram127_checked box27034_3_gram138_checked

private theorem box27034_3_gram145_run : box27034_3_gram125_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram125_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram125_right

private def box27034_3_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram125_right 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box27034_3_gram145_left : Option (Grid 12) := box27034_3_gram145_leftRows.map Grid.ofRows
private theorem box27034_3_gram145_left_eq : splitChild? row27034Orientation.signs box27034_3_gram125_right 0 0 4 6 (-158156286363845) false = box27034_3_gram145_left := by decide +kernel

private def box27034_3_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram125_right 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box27034_3_gram145_right : Option (Grid 12) := box27034_3_gram145_rightRows.map Grid.ofRows
private theorem box27034_3_gram145_right_eq : splitChild? row27034Orientation.signs box27034_3_gram125_right 0 0 4 6 (-158156286363845) true = box27034_3_gram145_right := by decide +kernel

private def box27034_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram145_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_3_gram146_run0 : Option (Grid 12) := box27034_3_gram146_run0Rows.map Grid.ofRows
private theorem box27034_3_gram146_run0_eq : (box27034_3_gram145_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_3_gram146_run0 := by decide +kernel

private theorem box27034_3_gram146_run : box27034_3_gram145_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_3_gram146_run0 :=
  box27034_3_gram146_run0_eq

private def box27034_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram146_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram146_left : Option (Grid 12) := box27034_3_gram146_leftRows.map Grid.ofRows
private theorem box27034_3_gram146_left_eq : splitChild? row27034Orientation.signs box27034_3_gram146_run0 0 0 0 11 (86271917279215) false = box27034_3_gram146_left := by decide +kernel

private def box27034_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram146_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram146_right : Option (Grid 12) := box27034_3_gram146_rightRows.map Grid.ofRows
private theorem box27034_3_gram146_right_eq : splitChild? row27034Orientation.signs box27034_3_gram146_run0 0 0 0 11 (86271917279215) true = box27034_3_gram146_right := by decide +kernel

private def box27034_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram146_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram147_run0 : Option (Grid 12) := box27034_3_gram147_run0Rows.map Grid.ofRows
private theorem box27034_3_gram147_run0_eq : (box27034_3_gram146_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram147_run0 := by decide +kernel

private theorem box27034_3_gram147_run : box27034_3_gram146_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram147_run0 :=
  box27034_3_gram147_run0_eq

private def box27034_3_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram147_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram147_left : Option (Grid 12) := box27034_3_gram147_leftRows.map Grid.ofRows
private theorem box27034_3_gram147_left_eq : splitChild? row27034Orientation.signs box27034_3_gram147_run0 0 0 0 6 (87492275760242) false = box27034_3_gram147_left := by decide +kernel

private def box27034_3_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram147_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram147_right : Option (Grid 12) := box27034_3_gram147_rightRows.map Grid.ofRows
private theorem box27034_3_gram147_right_eq : splitChild? row27034Orientation.signs box27034_3_gram147_run0 0 0 0 6 (87492275760242) true = box27034_3_gram147_right := by decide +kernel

private def box27034_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram147_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_3_gram148_run0 : Option (Grid 12) := box27034_3_gram148_run0Rows.map Grid.ofRows
private theorem box27034_3_gram148_run0_eq : (box27034_3_gram147_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_3_gram148_run0 := by decide +kernel

private theorem box27034_3_gram148_run : box27034_3_gram147_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_3_gram148_run0 :=
  box27034_3_gram148_run0_eq

private def box27034_3_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram148_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram148_left : Option (Grid 12) := box27034_3_gram148_leftRows.map Grid.ofRows
private theorem box27034_3_gram148_left_eq : splitChild? row27034Orientation.signs box27034_3_gram148_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram148_left := by decide +kernel

private def box27034_3_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram148_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram148_right : Option (Grid 12) := box27034_3_gram148_rightRows.map Grid.ofRows
private theorem box27034_3_gram148_right_eq : splitChild? row27034Orientation.signs box27034_3_gram148_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram148_right := by decide +kernel

private def box27034_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram148_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460))).map Grid.toRows)
private def box27034_3_gram149_run0 : Option (Grid 12) := box27034_3_gram149_run0Rows.map Grid.ofRows
private theorem box27034_3_gram149_run0_eq : (box27034_3_gram148_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460)) = box27034_3_gram149_run0 := by decide +kernel

private theorem box27034_3_gram149_run : box27034_3_gram148_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460) = box27034_3_gram149_run0 :=
  box27034_3_gram149_run0_eq

def box27034_3_gram149 : Tree 12 := .close 4 0x109690b4b964b460
private theorem box27034_3_gram149_checked : box27034_3_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram148_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram149_run (by decide +kernel)

private def box27034_3_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram148_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_3_gram150_run0 : Option (Grid 12) := box27034_3_gram150_run0Rows.map Grid.ofRows
private theorem box27034_3_gram150_run0_eq : (box27034_3_gram148_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_3_gram150_run0 := by decide +kernel

private theorem box27034_3_gram150_run : box27034_3_gram148_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_3_gram150_run0 :=
  box27034_3_gram150_run0_eq

def box27034_3_gram150 : Tree 12 := .close 1 0xb460
private theorem box27034_3_gram150_checked : box27034_3_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram148_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram150_run (by decide +kernel)

def box27034_3_gram148 : Tree 12 := .split 1 0x90b6 4 6 (-181710956565045) box27034_3_gram149 box27034_3_gram150
private theorem box27034_3_gram148_checked : box27034_3_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram147_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram148_run box27034_3_gram148_left_eq box27034_3_gram148_right_eq box27034_3_gram149_checked box27034_3_gram150_checked

private def box27034_3_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram147_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_3_gram151_run0 : Option (Grid 12) := box27034_3_gram151_run0Rows.map Grid.ofRows
private theorem box27034_3_gram151_run0_eq : (box27034_3_gram147_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_3_gram151_run0 := by decide +kernel

private theorem box27034_3_gram151_run : box27034_3_gram147_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_3_gram151_run0 :=
  box27034_3_gram151_run0_eq

private def box27034_3_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram151_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram151_left : Option (Grid 12) := box27034_3_gram151_leftRows.map Grid.ofRows
private theorem box27034_3_gram151_left_eq : splitChild? row27034Orientation.signs box27034_3_gram151_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram151_left := by decide +kernel

private def box27034_3_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram151_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram151_right : Option (Grid 12) := box27034_3_gram151_rightRows.map Grid.ofRows
private theorem box27034_3_gram151_right_eq : splitChild? row27034Orientation.signs box27034_3_gram151_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram151_right := by decide +kernel

private def box27034_3_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram151_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340))).map Grid.toRows)
private def box27034_3_gram152_run0 : Option (Grid 12) := box27034_3_gram152_run0Rows.map Grid.ofRows
private theorem box27034_3_gram152_run0_eq : (box27034_3_gram151_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340)) = box27034_3_gram152_run0 := by decide +kernel

private theorem box27034_3_gram152_run : box27034_3_gram151_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340) = box27034_3_gram152_run0 :=
  box27034_3_gram152_run0_eq

def box27034_3_gram152 : Tree 12 := .close 15 0x6094906490439062923132109364914321b06340b140b496639493646340
private theorem box27034_3_gram152_checked : box27034_3_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram151_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram152_run (by decide +kernel)

private def box27034_3_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram151_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_3_gram153_run0 : Option (Grid 12) := box27034_3_gram153_run0Rows.map Grid.ofRows
private theorem box27034_3_gram153_run0_eq : (box27034_3_gram151_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_3_gram153_run0 := by decide +kernel

private theorem box27034_3_gram153_run : box27034_3_gram151_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_3_gram153_run0 :=
  box27034_3_gram153_run0_eq

def box27034_3_gram153 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_3_gram153_checked : box27034_3_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram151_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram153_run (by decide +kernel)

def box27034_3_gram151 : Tree 12 := .split 1 0xb260 4 6 (-181710956565045) box27034_3_gram152 box27034_3_gram153
private theorem box27034_3_gram151_checked : box27034_3_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram147_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram151_run box27034_3_gram151_left_eq box27034_3_gram151_right_eq box27034_3_gram152_checked box27034_3_gram153_checked

def box27034_3_gram147 : Tree 12 := .split 1 0xb410 0 6 (87492275760242) box27034_3_gram148 box27034_3_gram151
private theorem box27034_3_gram147_checked : box27034_3_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram146_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram147_run box27034_3_gram147_left_eq box27034_3_gram147_right_eq box27034_3_gram148_checked box27034_3_gram151_checked

private def box27034_3_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram146_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_3_gram154_run0 : Option (Grid 12) := box27034_3_gram154_run0Rows.map Grid.ofRows
private theorem box27034_3_gram154_run0_eq : (box27034_3_gram146_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_3_gram154_run0 := by decide +kernel

private theorem box27034_3_gram154_run : box27034_3_gram146_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_3_gram154_run0 :=
  box27034_3_gram154_run0_eq

private def box27034_3_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram154_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram154_left : Option (Grid 12) := box27034_3_gram154_leftRows.map Grid.ofRows
private theorem box27034_3_gram154_left_eq : splitChild? row27034Orientation.signs box27034_3_gram154_run0 0 0 0 6 (87492275760242) false = box27034_3_gram154_left := by decide +kernel

private def box27034_3_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram154_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram154_right : Option (Grid 12) := box27034_3_gram154_rightRows.map Grid.ofRows
private theorem box27034_3_gram154_right_eq : splitChild? row27034Orientation.signs box27034_3_gram154_run0 0 0 0 6 (87492275760242) true = box27034_3_gram154_right := by decide +kernel

private theorem box27034_3_gram155_run : box27034_3_gram154_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram154_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram154_left

private def box27034_3_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram154_left 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram155_left : Option (Grid 12) := box27034_3_gram155_leftRows.map Grid.ofRows
private theorem box27034_3_gram155_left_eq : splitChild? row27034Orientation.signs box27034_3_gram154_left 0 0 4 6 (-181710956565045) false = box27034_3_gram155_left := by decide +kernel

private def box27034_3_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram154_left 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram155_right : Option (Grid 12) := box27034_3_gram155_rightRows.map Grid.ofRows
private theorem box27034_3_gram155_right_eq : splitChild? row27034Orientation.signs box27034_3_gram154_left 0 0 4 6 (-181710956565045) true = box27034_3_gram155_right := by decide +kernel

private def box27034_3_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram155_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_3_gram156_run0 : Option (Grid 12) := box27034_3_gram156_run0Rows.map Grid.ofRows
private theorem box27034_3_gram156_run0_eq : (box27034_3_gram155_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_3_gram156_run0 := by decide +kernel

private theorem box27034_3_gram156_run : box27034_3_gram155_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_3_gram156_run0 :=
  box27034_3_gram156_run0_eq

def box27034_3_gram156 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_3_gram156_checked : box27034_3_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram155_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram156_run (by decide +kernel)

private def box27034_3_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram155_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_3_gram157_run0 : Option (Grid 12) := box27034_3_gram157_run0Rows.map Grid.ofRows
private theorem box27034_3_gram157_run0_eq : (box27034_3_gram155_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_3_gram157_run0 := by decide +kernel

private theorem box27034_3_gram157_run : box27034_3_gram155_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_3_gram157_run0 :=
  box27034_3_gram157_run0_eq

def box27034_3_gram157 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_3_gram157_checked : box27034_3_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram155_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram157_run (by decide +kernel)

def box27034_3_gram155 : Tree 12 := .split 0 0x0 4 6 (-181710956565045) box27034_3_gram156 box27034_3_gram157
private theorem box27034_3_gram155_checked : box27034_3_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram154_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram155_run box27034_3_gram155_left_eq box27034_3_gram155_right_eq box27034_3_gram156_checked box27034_3_gram157_checked

private def box27034_3_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram154_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_3_gram158_run0 : Option (Grid 12) := box27034_3_gram158_run0Rows.map Grid.ofRows
private theorem box27034_3_gram158_run0_eq : (box27034_3_gram154_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_3_gram158_run0 := by decide +kernel

private theorem box27034_3_gram158_run : box27034_3_gram154_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_3_gram158_run0 :=
  box27034_3_gram158_run0_eq

private def box27034_3_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram158_run0 0 0 4 6 (-181710956565045) false).map Grid.toRows)
private def box27034_3_gram158_left : Option (Grid 12) := box27034_3_gram158_leftRows.map Grid.ofRows
private theorem box27034_3_gram158_left_eq : splitChild? row27034Orientation.signs box27034_3_gram158_run0 0 0 4 6 (-181710956565045) false = box27034_3_gram158_left := by decide +kernel

private def box27034_3_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram158_run0 0 0 4 6 (-181710956565045) true).map Grid.toRows)
private def box27034_3_gram158_right : Option (Grid 12) := box27034_3_gram158_rightRows.map Grid.ofRows
private theorem box27034_3_gram158_right_eq : splitChild? row27034Orientation.signs box27034_3_gram158_run0 0 0 4 6 (-181710956565045) true = box27034_3_gram158_right := by decide +kernel

private def box27034_3_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram158_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340))).map Grid.toRows)
private def box27034_3_gram159_run0 : Option (Grid 12) := box27034_3_gram159_run0Rows.map Grid.ofRows
private theorem box27034_3_gram159_run0_eq : (box27034_3_gram158_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340)) = box27034_3_gram159_run0 := by decide +kernel

private theorem box27034_3_gram159_run : box27034_3_gram158_left.bind (run row27034Orientation.signs 15 0x6094906490439062923132109364914321b06340b140b496639493646340) = box27034_3_gram159_run0 :=
  box27034_3_gram159_run0_eq

def box27034_3_gram159 : Tree 12 := .close 15 0x6094906490439062923132109364914321b06340b140b496639493646340
private theorem box27034_3_gram159_checked : box27034_3_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram159_run (by decide +kernel)

private def box27034_3_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram158_right.bind (run row27034Orientation.signs 21 0x914393b2b3929162b942b261324142b061b021b0b460b260b140614092b6b9649364b064b46361436340))).map Grid.toRows)
private def box27034_3_gram160_run0 : Option (Grid 12) := box27034_3_gram160_run0Rows.map Grid.ofRows
private theorem box27034_3_gram160_run0_eq : (box27034_3_gram158_right.bind (run row27034Orientation.signs 21 0x914393b2b3929162b942b261324142b061b021b0b460b260b140614092b6b9649364b064b46361436340)) = box27034_3_gram160_run0 := by decide +kernel

private theorem box27034_3_gram160_run : box27034_3_gram158_right.bind (run row27034Orientation.signs 21 0x914393b2b3929162b942b261324142b061b021b0b460b260b140614092b6b9649364b064b46361436340) = box27034_3_gram160_run0 :=
  box27034_3_gram160_run0_eq

def box27034_3_gram160 : Tree 12 := .close 21 0x914393b2b3929162b942b261324142b061b021b0b460b260b140614092b6b9649364b064b46361436340
private theorem box27034_3_gram160_checked : box27034_3_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram160_run (by decide +kernel)

def box27034_3_gram158 : Tree 12 := .split 1 0xb260 4 6 (-181710956565045) box27034_3_gram159 box27034_3_gram160
private theorem box27034_3_gram158_checked : box27034_3_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram154_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram158_run box27034_3_gram158_left_eq box27034_3_gram158_right_eq box27034_3_gram159_checked box27034_3_gram160_checked

def box27034_3_gram154 : Tree 12 := .split 1 0xb310 0 6 (87492275760242) box27034_3_gram155 box27034_3_gram158
private theorem box27034_3_gram154_checked : box27034_3_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram146_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram154_run box27034_3_gram154_left_eq box27034_3_gram154_right_eq box27034_3_gram155_checked box27034_3_gram158_checked

def box27034_3_gram146 : Tree 12 := .split 2 0xb4966394 0 11 (86271917279215) box27034_3_gram147 box27034_3_gram154
private theorem box27034_3_gram146_checked : box27034_3_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram145_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram146_run box27034_3_gram146_left_eq box27034_3_gram146_right_eq box27034_3_gram147_checked box27034_3_gram154_checked

private theorem box27034_3_gram161_run : box27034_3_gram145_right.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram145_right :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram145_right

private def box27034_3_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram145_right 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram161_left : Option (Grid 12) := box27034_3_gram161_leftRows.map Grid.ofRows
private theorem box27034_3_gram161_left_eq : splitChild? row27034Orientation.signs box27034_3_gram145_right 0 0 0 11 (86271917279215) false = box27034_3_gram161_left := by decide +kernel

private def box27034_3_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram145_right 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram161_right : Option (Grid 12) := box27034_3_gram161_rightRows.map Grid.ofRows
private theorem box27034_3_gram161_right_eq : splitChild? row27034Orientation.signs box27034_3_gram145_right 0 0 0 11 (86271917279215) true = box27034_3_gram161_right := by decide +kernel

private def box27034_3_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram161_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_3_gram162_run0 : Option (Grid 12) := box27034_3_gram162_run0Rows.map Grid.ofRows
private theorem box27034_3_gram162_run0_eq : (box27034_3_gram161_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_3_gram162_run0 := by decide +kernel

private theorem box27034_3_gram162_run : box27034_3_gram161_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_3_gram162_run0 :=
  box27034_3_gram162_run0_eq

private def box27034_3_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram162_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram162_left : Option (Grid 12) := box27034_3_gram162_leftRows.map Grid.ofRows
private theorem box27034_3_gram162_left_eq : splitChild? row27034Orientation.signs box27034_3_gram162_run0 0 0 0 6 (87492275760242) false = box27034_3_gram162_left := by decide +kernel

private def box27034_3_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram162_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram162_right : Option (Grid 12) := box27034_3_gram162_rightRows.map Grid.ofRows
private theorem box27034_3_gram162_right_eq : splitChild? row27034Orientation.signs box27034_3_gram162_run0 0 0 0 6 (87492275760242) true = box27034_3_gram162_right := by decide +kernel

private def box27034_3_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram162_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460))).map Grid.toRows)
private def box27034_3_gram163_run0 : Option (Grid 12) := box27034_3_gram163_run0Rows.map Grid.ofRows
private theorem box27034_3_gram163_run0_eq : (box27034_3_gram162_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460)) = box27034_3_gram163_run0 := by decide +kernel

private theorem box27034_3_gram163_run : box27034_3_gram162_left.bind (run row27034Orientation.signs 4 0x40b6b49664b0b460) = box27034_3_gram163_run0 :=
  box27034_3_gram163_run0_eq

def box27034_3_gram163 : Tree 12 := .close 4 0x40b6b49664b0b460
private theorem box27034_3_gram163_checked : box27034_3_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram163_run (by decide +kernel)

private def box27034_3_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram162_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120))).map Grid.toRows)
private def box27034_3_gram164_run0 : Option (Grid 12) := box27034_3_gram164_run0Rows.map Grid.ofRows
private theorem box27034_3_gram164_run0_eq : (box27034_3_gram162_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120)) = box27034_3_gram164_run0 := by decide +kernel

private theorem box27034_3_gram164_run : box27034_3_gram162_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120) = box27034_3_gram164_run0 :=
  box27034_3_gram164_run0_eq

private def box27034_3_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram164_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram164_left : Option (Grid 12) := box27034_3_gram164_leftRows.map Grid.ofRows
private theorem box27034_3_gram164_left_eq : splitChild? row27034Orientation.signs box27034_3_gram164_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram164_left := by decide +kernel

private def box27034_3_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram164_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram164_right : Option (Grid 12) := box27034_3_gram164_rightRows.map Grid.ofRows
private theorem box27034_3_gram164_right_eq : splitChild? row27034Orientation.signs box27034_3_gram164_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram164_right := by decide +kernel

private def box27034_3_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram164_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_3_gram165_run0 : Option (Grid 12) := box27034_3_gram165_run0Rows.map Grid.ofRows
private theorem box27034_3_gram165_run0_eq : (box27034_3_gram164_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_3_gram165_run0 := by decide +kernel

private theorem box27034_3_gram165_run : box27034_3_gram164_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_3_gram165_run0 :=
  box27034_3_gram165_run0_eq

def box27034_3_gram165 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_3_gram165_checked : box27034_3_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram164_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram165_run (by decide +kernel)

private def box27034_3_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram164_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_3_gram166_run0 : Option (Grid 12) := box27034_3_gram166_run0Rows.map Grid.ofRows
private theorem box27034_3_gram166_run0_eq : (box27034_3_gram164_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_3_gram166_run0 := by decide +kernel

private theorem box27034_3_gram166_run : box27034_3_gram164_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_3_gram166_run0 :=
  box27034_3_gram166_run0_eq

def box27034_3_gram166 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_3_gram166_checked : box27034_3_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram164_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram166_run (by decide +kernel)

def box27034_3_gram164 : Tree 12 := .split 5 0x631090b6b26061406120 4 6 (-134601616162645) box27034_3_gram165 box27034_3_gram166
private theorem box27034_3_gram164_checked : box27034_3_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram162_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram164_run box27034_3_gram164_left_eq box27034_3_gram164_right_eq box27034_3_gram165_checked box27034_3_gram166_checked

def box27034_3_gram162 : Tree 12 := .split 1 0xb410 0 6 (87492275760242) box27034_3_gram163 box27034_3_gram164
private theorem box27034_3_gram162_checked : box27034_3_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram162_run box27034_3_gram162_left_eq box27034_3_gram162_right_eq box27034_3_gram163_checked box27034_3_gram164_checked

private def box27034_3_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram161_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_3_gram167_run0 : Option (Grid 12) := box27034_3_gram167_run0Rows.map Grid.ofRows
private theorem box27034_3_gram167_run0_eq : (box27034_3_gram161_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_3_gram167_run0 := by decide +kernel

private theorem box27034_3_gram167_run : box27034_3_gram161_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_3_gram167_run0 :=
  box27034_3_gram167_run0_eq

private def box27034_3_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram167_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram167_left : Option (Grid 12) := box27034_3_gram167_leftRows.map Grid.ofRows
private theorem box27034_3_gram167_left_eq : splitChild? row27034Orientation.signs box27034_3_gram167_run0 0 0 0 6 (87492275760242) false = box27034_3_gram167_left := by decide +kernel

private def box27034_3_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram167_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram167_right : Option (Grid 12) := box27034_3_gram167_rightRows.map Grid.ofRows
private theorem box27034_3_gram167_right_eq : splitChild? row27034Orientation.signs box27034_3_gram167_run0 0 0 0 6 (87492275760242) true = box27034_3_gram167_right := by decide +kernel

private def box27034_3_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram167_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_3_gram168_run0 : Option (Grid 12) := box27034_3_gram168_run0Rows.map Grid.ofRows
private theorem box27034_3_gram168_run0_eq : (box27034_3_gram167_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_3_gram168_run0 := by decide +kernel

private theorem box27034_3_gram168_run : box27034_3_gram167_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_3_gram168_run0 :=
  box27034_3_gram168_run0_eq

private def box27034_3_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram168_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram168_left : Option (Grid 12) := box27034_3_gram168_leftRows.map Grid.ofRows
private theorem box27034_3_gram168_left_eq : splitChild? row27034Orientation.signs box27034_3_gram168_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram168_left := by decide +kernel

private def box27034_3_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram168_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram168_right : Option (Grid 12) := box27034_3_gram168_rightRows.map Grid.ofRows
private theorem box27034_3_gram168_right_eq : splitChild? row27034Orientation.signs box27034_3_gram168_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram168_right := by decide +kernel

private def box27034_3_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram168_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_3_gram169_run0 : Option (Grid 12) := box27034_3_gram169_run0Rows.map Grid.ofRows
private theorem box27034_3_gram169_run0_eq : (box27034_3_gram168_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_3_gram169_run0 := by decide +kernel

private theorem box27034_3_gram169_run : box27034_3_gram168_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_3_gram169_run0 :=
  box27034_3_gram169_run0_eq

def box27034_3_gram169 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_3_gram169_checked : box27034_3_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram168_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram169_run (by decide +kernel)

private def box27034_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram168_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_3_gram170_run0 : Option (Grid 12) := box27034_3_gram170_run0Rows.map Grid.ofRows
private theorem box27034_3_gram170_run0_eq : (box27034_3_gram168_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_3_gram170_run0 := by decide +kernel

private theorem box27034_3_gram170_run : box27034_3_gram168_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_3_gram170_run0 :=
  box27034_3_gram170_run0_eq

def box27034_3_gram170 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_3_gram170_checked : box27034_3_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram168_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram170_run (by decide +kernel)

def box27034_3_gram168 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-134601616162645) box27034_3_gram169 box27034_3_gram170
private theorem box27034_3_gram168_checked : box27034_3_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram167_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram168_run box27034_3_gram168_left_eq box27034_3_gram168_right_eq box27034_3_gram169_checked box27034_3_gram170_checked

private def box27034_3_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram167_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_3_gram171_run0 : Option (Grid 12) := box27034_3_gram171_run0Rows.map Grid.ofRows
private theorem box27034_3_gram171_run0_eq : (box27034_3_gram167_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_3_gram171_run0 := by decide +kernel

private theorem box27034_3_gram171_run : box27034_3_gram167_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_3_gram171_run0 :=
  box27034_3_gram171_run0_eq

private def box27034_3_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram171_run0 0 0 4 6 (-134601616162645) false).map Grid.toRows)
private def box27034_3_gram171_left : Option (Grid 12) := box27034_3_gram171_leftRows.map Grid.ofRows
private theorem box27034_3_gram171_left_eq : splitChild? row27034Orientation.signs box27034_3_gram171_run0 0 0 4 6 (-134601616162645) false = box27034_3_gram171_left := by decide +kernel

private def box27034_3_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram171_run0 0 0 4 6 (-134601616162645) true).map Grid.toRows)
private def box27034_3_gram171_right : Option (Grid 12) := box27034_3_gram171_rightRows.map Grid.ofRows
private theorem box27034_3_gram171_right_eq : splitChild? row27034Orientation.signs box27034_3_gram171_run0 0 0 4 6 (-134601616162645) true = box27034_3_gram171_right := by decide +kernel

private def box27034_3_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram171_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_3_gram172_run0 : Option (Grid 12) := box27034_3_gram172_run0Rows.map Grid.ofRows
private theorem box27034_3_gram172_run0_eq : (box27034_3_gram171_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_3_gram172_run0 := by decide +kernel

private theorem box27034_3_gram172_run : box27034_3_gram171_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_3_gram172_run0 :=
  box27034_3_gram172_run0_eq

def box27034_3_gram172 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_3_gram172_checked : box27034_3_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram171_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram172_run (by decide +kernel)

private def box27034_3_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram171_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_3_gram173_run0 : Option (Grid 12) := box27034_3_gram173_run0Rows.map Grid.ofRows
private theorem box27034_3_gram173_run0_eq : (box27034_3_gram171_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_3_gram173_run0 := by decide +kernel

private theorem box27034_3_gram173_run : box27034_3_gram171_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_3_gram173_run0 :=
  box27034_3_gram173_run0_eq

def box27034_3_gram173 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_3_gram173_checked : box27034_3_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram173_run (by decide +kernel)

def box27034_3_gram171 : Tree 12 := .split 3 0x631061406120 4 6 (-134601616162645) box27034_3_gram172 box27034_3_gram173
private theorem box27034_3_gram171_checked : box27034_3_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram167_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram171_run box27034_3_gram171_left_eq box27034_3_gram171_right_eq box27034_3_gram172_checked box27034_3_gram173_checked

def box27034_3_gram167 : Tree 12 := .split 2 0xb140b310 0 6 (87492275760242) box27034_3_gram168 box27034_3_gram171
private theorem box27034_3_gram167_checked : box27034_3_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram167_run box27034_3_gram167_left_eq box27034_3_gram167_right_eq box27034_3_gram168_checked box27034_3_gram171_checked

def box27034_3_gram161 : Tree 12 := .split 0 0x0 0 11 (86271917279215) box27034_3_gram162 box27034_3_gram167
private theorem box27034_3_gram161_checked : box27034_3_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram145_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram161_run box27034_3_gram161_left_eq box27034_3_gram161_right_eq box27034_3_gram162_checked box27034_3_gram167_checked

def box27034_3_gram145 : Tree 12 := .split 0 0x0 4 6 (-158156286363845) box27034_3_gram146 box27034_3_gram161
private theorem box27034_3_gram145_checked : box27034_3_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram145_run box27034_3_gram145_left_eq box27034_3_gram145_right_eq box27034_3_gram146_checked box27034_3_gram161_checked

def box27034_3_gram125 : Tree 12 := .split 0 0x0 0 6 (63937605559042) box27034_3_gram126 box27034_3_gram145
private theorem box27034_3_gram125_checked : box27034_3_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram125_run box27034_3_gram125_left_eq box27034_3_gram125_right_eq box27034_3_gram126_checked box27034_3_gram145_checked

def box27034_3_gram105 : Tree 12 := .split 2 0xb4966394 0 11 (62473175381809) box27034_3_gram106 box27034_3_gram125
private theorem box27034_3_gram105_checked : box27034_3_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram104_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram105_run box27034_3_gram105_left_eq box27034_3_gram105_right_eq box27034_3_gram106_checked box27034_3_gram125_checked

private def box27034_3_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram104_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_3_gram174_run0 : Option (Grid 12) := box27034_3_gram174_run0Rows.map Grid.ofRows
private theorem box27034_3_gram174_run0_eq : (box27034_3_gram104_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_3_gram174_run0 := by decide +kernel

private theorem box27034_3_gram174_run : box27034_3_gram104_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_3_gram174_run0 :=
  box27034_3_gram174_run0_eq

private def box27034_3_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram174_run0 0 0 0 11 (62473175381809) false).map Grid.toRows)
private def box27034_3_gram174_left : Option (Grid 12) := box27034_3_gram174_leftRows.map Grid.ofRows
private theorem box27034_3_gram174_left_eq : splitChild? row27034Orientation.signs box27034_3_gram174_run0 0 0 0 11 (62473175381809) false = box27034_3_gram174_left := by decide +kernel

private def box27034_3_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram174_run0 0 0 0 11 (62473175381809) true).map Grid.toRows)
private def box27034_3_gram174_right : Option (Grid 12) := box27034_3_gram174_rightRows.map Grid.ofRows
private theorem box27034_3_gram174_right_eq : splitChild? row27034Orientation.signs box27034_3_gram174_run0 0 0 0 11 (62473175381809) true = box27034_3_gram174_right := by decide +kernel

private def box27034_3_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram174_left.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_3_gram175_run0 : Option (Grid 12) := box27034_3_gram175_run0Rows.map Grid.ofRows
private theorem box27034_3_gram175_run0_eq : (box27034_3_gram174_left.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_3_gram175_run0 := by decide +kernel

private theorem box27034_3_gram175_run : box27034_3_gram174_left.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_3_gram175_run0 :=
  box27034_3_gram175_run0_eq

private def box27034_3_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram175_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram175_left : Option (Grid 12) := box27034_3_gram175_leftRows.map Grid.ofRows
private theorem box27034_3_gram175_left_eq : splitChild? row27034Orientation.signs box27034_3_gram175_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram175_left := by decide +kernel

private def box27034_3_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram175_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram175_right : Option (Grid 12) := box27034_3_gram175_rightRows.map Grid.ofRows
private theorem box27034_3_gram175_right_eq : splitChild? row27034Orientation.signs box27034_3_gram175_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram175_right := by decide +kernel

private def box27034_3_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram175_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_3_gram176_run0 : Option (Grid 12) := box27034_3_gram176_run0Rows.map Grid.ofRows
private theorem box27034_3_gram176_run0_eq : (box27034_3_gram175_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_3_gram176_run0 := by decide +kernel

private theorem box27034_3_gram176_run : box27034_3_gram175_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_3_gram176_run0 :=
  box27034_3_gram176_run0_eq

private def box27034_3_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram176_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram176_left : Option (Grid 12) := box27034_3_gram176_leftRows.map Grid.ofRows
private theorem box27034_3_gram176_left_eq : splitChild? row27034Orientation.signs box27034_3_gram176_run0 0 0 0 6 (63937605559042) false = box27034_3_gram176_left := by decide +kernel

private def box27034_3_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram176_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram176_right : Option (Grid 12) := box27034_3_gram176_rightRows.map Grid.ofRows
private theorem box27034_3_gram176_right_eq : splitChild? row27034Orientation.signs box27034_3_gram176_run0 0 0 0 6 (63937605559042) true = box27034_3_gram176_right := by decide +kernel

private def box27034_3_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram176_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320))).map Grid.toRows)
private def box27034_3_gram177_run0 : Option (Grid 12) := box27034_3_gram177_run0Rows.map Grid.ofRows
private theorem box27034_3_gram177_run0_eq : (box27034_3_gram176_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320)) = box27034_3_gram177_run0 := by decide +kernel

private theorem box27034_3_gram177_run : box27034_3_gram176_left.bind (run row27034Orientation.signs 8 0xb051b160614050b46143b46063406320) = box27034_3_gram177_run0 :=
  box27034_3_gram177_run0_eq

def box27034_3_gram177 : Tree 12 := .close 8 0xb051b160614050b46143b46063406320
private theorem box27034_3_gram177_checked : box27034_3_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram177_run (by decide +kernel)

private def box27034_3_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram176_right.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_3_gram178_run0 : Option (Grid 12) := box27034_3_gram178_run0Rows.map Grid.ofRows
private theorem box27034_3_gram178_run0_eq : (box27034_3_gram176_right.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_3_gram178_run0 := by decide +kernel

private theorem box27034_3_gram178_run : box27034_3_gram176_right.bind (run row27034Orientation.signs 2 0x93646340) = box27034_3_gram178_run0 :=
  box27034_3_gram178_run0_eq

private def box27034_3_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram178_run0 0 0 0 11 (38674433484403) false).map Grid.toRows)
private def box27034_3_gram178_left : Option (Grid 12) := box27034_3_gram178_leftRows.map Grid.ofRows
private theorem box27034_3_gram178_left_eq : splitChild? row27034Orientation.signs box27034_3_gram178_run0 0 0 0 11 (38674433484403) false = box27034_3_gram178_left := by decide +kernel

private def box27034_3_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram178_run0 0 0 0 11 (38674433484403) true).map Grid.toRows)
private def box27034_3_gram178_right : Option (Grid 12) := box27034_3_gram178_rightRows.map Grid.ofRows
private theorem box27034_3_gram178_right_eq : splitChild? row27034Orientation.signs box27034_3_gram178_run0 0 0 0 11 (38674433484403) true = box27034_3_gram178_right := by decide +kernel

private def box27034_3_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram178_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_3_gram179_run0 : Option (Grid 12) := box27034_3_gram179_run0Rows.map Grid.ofRows
private theorem box27034_3_gram179_run0_eq : (box27034_3_gram178_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_3_gram179_run0 := by decide +kernel

private theorem box27034_3_gram179_run : box27034_3_gram178_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_3_gram179_run0 :=
  box27034_3_gram179_run0_eq

def box27034_3_gram179 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_3_gram179_checked : box27034_3_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram178_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram179_run (by decide +kernel)

private def box27034_3_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram178_right.bind (run row27034Orientation.signs 5 0x40b550b1b140b460b410))).map Grid.toRows)
private def box27034_3_gram180_run0 : Option (Grid 12) := box27034_3_gram180_run0Rows.map Grid.ofRows
private theorem box27034_3_gram180_run0_eq : (box27034_3_gram178_right.bind (run row27034Orientation.signs 5 0x40b550b1b140b460b410)) = box27034_3_gram180_run0 := by decide +kernel

private theorem box27034_3_gram180_run : box27034_3_gram178_right.bind (run row27034Orientation.signs 5 0x40b550b1b140b460b410) = box27034_3_gram180_run0 :=
  box27034_3_gram180_run0_eq

def box27034_3_gram180 : Tree 12 := .close 5 0x40b550b1b140b460b410
private theorem box27034_3_gram180_checked : box27034_3_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram180_run (by decide +kernel)

def box27034_3_gram178 : Tree 12 := .split 2 0x93646340 0 11 (38674433484403) box27034_3_gram179 box27034_3_gram180
private theorem box27034_3_gram178_checked : box27034_3_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram176_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram178_run box27034_3_gram178_left_eq box27034_3_gram178_right_eq box27034_3_gram179_checked box27034_3_gram180_checked

def box27034_3_gram176 : Tree 12 := .split 1 0xb496 0 6 (63937605559042) box27034_3_gram177 box27034_3_gram178
private theorem box27034_3_gram176_checked : box27034_3_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram175_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram176_run box27034_3_gram176_left_eq box27034_3_gram176_right_eq box27034_3_gram177_checked box27034_3_gram178_checked

private def box27034_3_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram175_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_3_gram181_run0 : Option (Grid 12) := box27034_3_gram181_run0Rows.map Grid.ofRows
private theorem box27034_3_gram181_run0_eq : (box27034_3_gram175_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_3_gram181_run0 := by decide +kernel

private theorem box27034_3_gram181_run : box27034_3_gram175_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_3_gram181_run0 :=
  box27034_3_gram181_run0_eq

private def box27034_3_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram181_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram181_left : Option (Grid 12) := box27034_3_gram181_leftRows.map Grid.ofRows
private theorem box27034_3_gram181_left_eq : splitChild? row27034Orientation.signs box27034_3_gram181_run0 0 0 0 6 (63937605559042) false = box27034_3_gram181_left := by decide +kernel

private def box27034_3_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram181_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram181_right : Option (Grid 12) := box27034_3_gram181_rightRows.map Grid.ofRows
private theorem box27034_3_gram181_right_eq : splitChild? row27034Orientation.signs box27034_3_gram181_run0 0 0 0 6 (63937605559042) true = box27034_3_gram181_right := by decide +kernel

private def box27034_3_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram181_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310))).map Grid.toRows)
private def box27034_3_gram182_run0 : Option (Grid 12) := box27034_3_gram182_run0Rows.map Grid.ofRows
private theorem box27034_3_gram182_run0_eq : (box27034_3_gram181_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310)) = box27034_3_gram182_run0 := by decide +kernel

private theorem box27034_3_gram182_run : box27034_3_gram181_left.bind (run row27034Orientation.signs 10 0xb45154b0b4605460b160b4635061634061406310) = box27034_3_gram182_run0 :=
  box27034_3_gram182_run0_eq

def box27034_3_gram182 : Tree 12 := .close 10 0xb45154b0b4605460b160b4635061634061406310
private theorem box27034_3_gram182_checked : box27034_3_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram181_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram182_run (by decide +kernel)

private def box27034_3_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram181_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310))).map Grid.toRows)
private def box27034_3_gram183_run0 : Option (Grid 12) := box27034_3_gram183_run0Rows.map Grid.ofRows
private theorem box27034_3_gram183_run0_eq : (box27034_3_gram181_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310)) = box27034_3_gram183_run0 := by decide +kernel

private theorem box27034_3_gram183_run : box27034_3_gram181_right.bind (run row27034Orientation.signs 10 0x54b0541050b45061b4606140b463614363406310) = box27034_3_gram183_run0 :=
  box27034_3_gram183_run0_eq

def box27034_3_gram183 : Tree 12 := .close 10 0x54b0541050b45061b4606140b463614363406310
private theorem box27034_3_gram183_checked : box27034_3_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram181_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram183_run (by decide +kernel)

def box27034_3_gram181 : Tree 12 := .split 2 0x61436340 0 6 (63937605559042) box27034_3_gram182 box27034_3_gram183
private theorem box27034_3_gram181_checked : box27034_3_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram175_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram181_run box27034_3_gram181_left_eq box27034_3_gram181_right_eq box27034_3_gram182_checked box27034_3_gram183_checked

def box27034_3_gram175 : Tree 12 := .split 3 0xb430b410b310 4 6 (-63937605559043) box27034_3_gram176 box27034_3_gram181
private theorem box27034_3_gram175_checked : box27034_3_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram174_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram175_run box27034_3_gram175_left_eq box27034_3_gram175_right_eq box27034_3_gram176_checked box27034_3_gram181_checked

private def box27034_3_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram174_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_3_gram184_run0 : Option (Grid 12) := box27034_3_gram184_run0Rows.map Grid.ofRows
private theorem box27034_3_gram184_run0_eq : (box27034_3_gram174_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_3_gram184_run0 := by decide +kernel

private theorem box27034_3_gram184_run : box27034_3_gram174_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_3_gram184_run0 :=
  box27034_3_gram184_run0_eq

private def box27034_3_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram184_run0 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box27034_3_gram184_left : Option (Grid 12) := box27034_3_gram184_leftRows.map Grid.ofRows
private theorem box27034_3_gram184_left_eq : splitChild? row27034Orientation.signs box27034_3_gram184_run0 0 0 4 6 (-63937605559043) false = box27034_3_gram184_left := by decide +kernel

private def box27034_3_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram184_run0 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box27034_3_gram184_right : Option (Grid 12) := box27034_3_gram184_rightRows.map Grid.ofRows
private theorem box27034_3_gram184_right_eq : splitChild? row27034Orientation.signs box27034_3_gram184_run0 0 0 4 6 (-63937605559043) true = box27034_3_gram184_right := by decide +kernel

private theorem box27034_3_gram185_run : box27034_3_gram184_left.bind (run row27034Orientation.signs 0 0x0) = box27034_3_gram184_left :=
  run_from_zero row27034Orientation.signs 0 box27034_3_gram184_left

private def box27034_3_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram184_left 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram185_left : Option (Grid 12) := box27034_3_gram185_leftRows.map Grid.ofRows
private theorem box27034_3_gram185_left_eq : splitChild? row27034Orientation.signs box27034_3_gram184_left 0 0 0 6 (63937605559042) false = box27034_3_gram185_left := by decide +kernel

private def box27034_3_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram184_left 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram185_right : Option (Grid 12) := box27034_3_gram185_rightRows.map Grid.ofRows
private theorem box27034_3_gram185_right_eq : splitChild? row27034Orientation.signs box27034_3_gram184_left 0 0 0 6 (63937605559042) true = box27034_3_gram185_right := by decide +kernel

private def box27034_3_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram185_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b463506161406310614365b0634061406320))).map Grid.toRows)
private def box27034_3_gram186_run0 : Option (Grid 12) := box27034_3_gram186_run0Rows.map Grid.ofRows
private theorem box27034_3_gram186_run0_eq : (box27034_3_gram185_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b463506161406310614365b0634061406320)) = box27034_3_gram186_run0 := by decide +kernel

private theorem box27034_3_gram186_run : box27034_3_gram185_left.bind (run row27034Orientation.signs 13 0xb054b04354b0b460b463506161406310614365b0634061406320) = box27034_3_gram186_run0 :=
  box27034_3_gram186_run0_eq

def box27034_3_gram186 : Tree 12 := .close 13 0xb054b04354b0b460b463506161406310614365b0634061406320
private theorem box27034_3_gram186_checked : box27034_3_gram186.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram185_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram186_run (by decide +kernel)

private def box27034_3_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram185_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_3_gram187_run0 : Option (Grid 12) := box27034_3_gram187_run0Rows.map Grid.ofRows
private theorem box27034_3_gram187_run0_eq : (box27034_3_gram185_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_3_gram187_run0 := by decide +kernel

private theorem box27034_3_gram187_run : box27034_3_gram185_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_3_gram187_run0 :=
  box27034_3_gram187_run0_eq

private def box27034_3_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram187_run0 0 0 0 11 (86271917279215) false).map Grid.toRows)
private def box27034_3_gram187_left : Option (Grid 12) := box27034_3_gram187_leftRows.map Grid.ofRows
private theorem box27034_3_gram187_left_eq : splitChild? row27034Orientation.signs box27034_3_gram187_run0 0 0 0 11 (86271917279215) false = box27034_3_gram187_left := by decide +kernel

private def box27034_3_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram187_run0 0 0 0 11 (86271917279215) true).map Grid.toRows)
private def box27034_3_gram187_right : Option (Grid 12) := box27034_3_gram187_rightRows.map Grid.ofRows
private theorem box27034_3_gram187_right_eq : splitChild? row27034Orientation.signs box27034_3_gram187_run0 0 0 0 11 (86271917279215) true = box27034_3_gram187_right := by decide +kernel

private def box27034_3_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram187_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130))).map Grid.toRows)
private def box27034_3_gram188_run0 : Option (Grid 12) := box27034_3_gram188_run0Rows.map Grid.ofRows
private theorem box27034_3_gram188_run0_eq : (box27034_3_gram187_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130)) = box27034_3_gram188_run0 := by decide +kernel

private theorem box27034_3_gram188_run : box27034_3_gram187_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130) = box27034_3_gram188_run0 :=
  box27034_3_gram188_run0_eq

private def box27034_3_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram188_run0 0 0 0 6 (87492275760242) false).map Grid.toRows)
private def box27034_3_gram188_left : Option (Grid 12) := box27034_3_gram188_leftRows.map Grid.ofRows
private theorem box27034_3_gram188_left_eq : splitChild? row27034Orientation.signs box27034_3_gram188_run0 0 0 0 6 (87492275760242) false = box27034_3_gram188_left := by decide +kernel

private def box27034_3_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram188_run0 0 0 0 6 (87492275760242) true).map Grid.toRows)
private def box27034_3_gram188_right : Option (Grid 12) := box27034_3_gram188_rightRows.map Grid.ofRows
private theorem box27034_3_gram188_right_eq : splitChild? row27034Orientation.signs box27034_3_gram188_run0 0 0 0 6 (87492275760242) true = box27034_3_gram188_right := by decide +kernel

private def box27034_3_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram188_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310))).map Grid.toRows)
private def box27034_3_gram189_run0 : Option (Grid 12) := box27034_3_gram189_run0Rows.map Grid.ofRows
private theorem box27034_3_gram189_run0_eq : (box27034_3_gram188_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310)) = box27034_3_gram189_run0 := by decide +kernel

private theorem box27034_3_gram189_run : box27034_3_gram188_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310) = box27034_3_gram189_run0 :=
  box27034_3_gram189_run0_eq

def box27034_3_gram189 : Tree 12 := .close 11 0xb45154b0b460b160b1406140b064b463614363406310
private theorem box27034_3_gram189_checked : box27034_3_gram189.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram188_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram189_run (by decide +kernel)

private def box27034_3_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram188_right.bind (run row27034Orientation.signs 14 0xb054b04354b150b154b0b460b1606140b46361436340631061b06120))).map Grid.toRows)
private def box27034_3_gram190_run0 : Option (Grid 12) := box27034_3_gram190_run0Rows.map Grid.ofRows
private theorem box27034_3_gram190_run0_eq : (box27034_3_gram188_right.bind (run row27034Orientation.signs 14 0xb054b04354b150b154b0b460b1606140b46361436340631061b06120)) = box27034_3_gram190_run0 := by decide +kernel

private theorem box27034_3_gram190_run : box27034_3_gram188_right.bind (run row27034Orientation.signs 14 0xb054b04354b150b154b0b460b1606140b46361436340631061b06120) = box27034_3_gram190_run0 :=
  box27034_3_gram190_run0_eq

def box27034_3_gram190 : Tree 12 := .close 14 0xb054b04354b150b154b0b460b1606140b46361436340631061b06120
private theorem box27034_3_gram190_checked : box27034_3_gram190.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram188_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram190_run (by decide +kernel)

def box27034_3_gram188 : Tree 12 := .split 4 0x614361b0b430b130 0 6 (87492275760242) box27034_3_gram189 box27034_3_gram190
private theorem box27034_3_gram188_checked : box27034_3_gram188.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram187_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram188_run box27034_3_gram188_left_eq box27034_3_gram188_right_eq box27034_3_gram189_checked box27034_3_gram190_checked

private def box27034_3_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram187_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b130))).map Grid.toRows)
private def box27034_3_gram191_run0 : Option (Grid 12) := box27034_3_gram191_run0Rows.map Grid.ofRows
private theorem box27034_3_gram191_run0_eq : (box27034_3_gram187_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b130)) = box27034_3_gram191_run0 := by decide +kernel

private theorem box27034_3_gram191_run : box27034_3_gram187_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b130) = box27034_3_gram191_run0 :=
  box27034_3_gram191_run0_eq

def box27034_3_gram191 : Tree 12 := .close 14 0xb064b463634063106143631061436320321061b021b0b260b430b130
private theorem box27034_3_gram191_checked : box27034_3_gram191.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram187_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram191_run (by decide +kernel)

def box27034_3_gram187 : Tree 12 := .split 1 0x6340 0 11 (86271917279215) box27034_3_gram188 box27034_3_gram191
private theorem box27034_3_gram187_checked : box27034_3_gram187.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram185_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram187_run box27034_3_gram187_left_eq box27034_3_gram187_right_eq box27034_3_gram188_checked box27034_3_gram191_checked

def box27034_3_gram185 : Tree 12 := .split 0 0x0 0 6 (63937605559042) box27034_3_gram186 box27034_3_gram187
private theorem box27034_3_gram185_checked : box27034_3_gram185.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram184_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram185_run box27034_3_gram185_left_eq box27034_3_gram185_right_eq box27034_3_gram186_checked box27034_3_gram187_checked

private def box27034_3_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram184_right.bind (run row27034Orientation.signs 2 0x61436340))).map Grid.toRows)
private def box27034_3_gram192_run0 : Option (Grid 12) := box27034_3_gram192_run0Rows.map Grid.ofRows
private theorem box27034_3_gram192_run0_eq : (box27034_3_gram184_right.bind (run row27034Orientation.signs 2 0x61436340)) = box27034_3_gram192_run0 := by decide +kernel

private theorem box27034_3_gram192_run : box27034_3_gram184_right.bind (run row27034Orientation.signs 2 0x61436340) = box27034_3_gram192_run0 :=
  box27034_3_gram192_run0_eq

private def box27034_3_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram192_run0 0 0 0 6 (63937605559042) false).map Grid.toRows)
private def box27034_3_gram192_left : Option (Grid 12) := box27034_3_gram192_leftRows.map Grid.ofRows
private theorem box27034_3_gram192_left_eq : splitChild? row27034Orientation.signs box27034_3_gram192_run0 0 0 0 6 (63937605559042) false = box27034_3_gram192_left := by decide +kernel

private def box27034_3_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_3_gram192_run0 0 0 0 6 (63937605559042) true).map Grid.toRows)
private def box27034_3_gram192_right : Option (Grid 12) := box27034_3_gram192_rightRows.map Grid.ofRows
private theorem box27034_3_gram192_right_eq : splitChild? row27034Orientation.signs box27034_3_gram192_run0 0 0 0 6 (63937605559042) true = box27034_3_gram192_right := by decide +kernel

private def box27034_3_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram192_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140))).map Grid.toRows)
private def box27034_3_gram193_run0 : Option (Grid 12) := box27034_3_gram193_run0Rows.map Grid.ofRows
private theorem box27034_3_gram193_run0_eq : (box27034_3_gram192_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140)) = box27034_3_gram193_run0 := by decide +kernel

private theorem box27034_3_gram193_run : box27034_3_gram192_left.bind (run row27034Orientation.signs 4 0x41b0b460b1606140) = box27034_3_gram193_run0 :=
  box27034_3_gram193_run0_eq

def box27034_3_gram193 : Tree 12 := .close 4 0x41b0b460b1606140
private theorem box27034_3_gram193_checked : box27034_3_gram193.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram192_left = true :=
  Tree.checkToFrom_close_eq box27034_3_gram193_run (by decide +kernel)

private def box27034_3_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_3_gram192_right.bind (run row27034Orientation.signs 4 0xb463b46063406310))).map Grid.toRows)
private def box27034_3_gram194_run0 : Option (Grid 12) := box27034_3_gram194_run0Rows.map Grid.ofRows
private theorem box27034_3_gram194_run0_eq : (box27034_3_gram192_right.bind (run row27034Orientation.signs 4 0xb463b46063406310)) = box27034_3_gram194_run0 := by decide +kernel

private theorem box27034_3_gram194_run : box27034_3_gram192_right.bind (run row27034Orientation.signs 4 0xb463b46063406310) = box27034_3_gram194_run0 :=
  box27034_3_gram194_run0_eq

def box27034_3_gram194 : Tree 12 := .close 4 0xb463b46063406310
private theorem box27034_3_gram194_checked : box27034_3_gram194.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram192_right = true :=
  Tree.checkToFrom_close_eq box27034_3_gram194_run (by decide +kernel)

def box27034_3_gram192 : Tree 12 := .split 2 0x61436340 0 6 (63937605559042) box27034_3_gram193 box27034_3_gram194
private theorem box27034_3_gram192_checked : box27034_3_gram192.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram184_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram192_run box27034_3_gram192_left_eq box27034_3_gram192_right_eq box27034_3_gram193_checked box27034_3_gram194_checked

def box27034_3_gram184 : Tree 12 := .split 2 0xb430b310 4 6 (-63937605559043) box27034_3_gram185 box27034_3_gram192
private theorem box27034_3_gram184_checked : box27034_3_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram174_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram184_run box27034_3_gram184_left_eq box27034_3_gram184_right_eq box27034_3_gram185_checked box27034_3_gram192_checked

def box27034_3_gram174 : Tree 12 := .split 1 0x6140 0 11 (62473175381809) box27034_3_gram175 box27034_3_gram184
private theorem box27034_3_gram174_checked : box27034_3_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram104_right = true :=
  Tree.checkToFrom_split_eq box27034_3_gram174_run box27034_3_gram174_left_eq box27034_3_gram174_right_eq box27034_3_gram175_checked box27034_3_gram184_checked

def box27034_3_gram104 : Tree 12 := .split 1 0x6320 4 6 (-111046945961444) box27034_3_gram105 box27034_3_gram174
theorem box27034_3_gram104_checked : box27034_3_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_3_gram103_left = true :=
  Tree.checkToFrom_split_eq box27034_3_gram104_run box27034_3_gram104_left_eq box27034_3_gram104_right_eq box27034_3_gram105_checked box27034_3_gram174_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
