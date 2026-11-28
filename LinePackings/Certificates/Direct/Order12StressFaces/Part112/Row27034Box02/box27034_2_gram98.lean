module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box02.Bounds

/-! # Gram checks for row 27034 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_2_gram98_run : box27034_2_gram97_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram97_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram97_left

private def box27034_2_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram97_left 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box27034_2_gram98_left : Option (Grid 12) := box27034_2_gram98_leftRows.map Grid.ofRows
private theorem box27034_2_gram98_left_eq : splitChild? row27034Orientation.signs box27034_2_gram97_left 0 0 4 6 (-110324860391599) false = box27034_2_gram98_left := by decide +kernel

private def box27034_2_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram97_left 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box27034_2_gram98_right : Option (Grid 12) := box27034_2_gram98_rightRows.map Grid.ofRows
private theorem box27034_2_gram98_right_eq : splitChild? row27034Orientation.signs box27034_2_gram97_left 0 0 4 6 (-110324860391599) true = box27034_2_gram98_right := by decide +kernel

private def box27034_2_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram98_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram99_run0 : Option (Grid 12) := box27034_2_gram99_run0Rows.map Grid.ofRows
private theorem box27034_2_gram99_run0_eq : (box27034_2_gram98_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram99_run0 := by decide +kernel

private theorem box27034_2_gram99_run : box27034_2_gram98_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram99_run0 :=
  box27034_2_gram99_run0_eq

private def box27034_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram99_run0 0 0 0 11 (61814350029589) false).map Grid.toRows)
private def box27034_2_gram99_left : Option (Grid 12) := box27034_2_gram99_leftRows.map Grid.ofRows
private theorem box27034_2_gram99_left_eq : splitChild? row27034Orientation.signs box27034_2_gram99_run0 0 0 0 11 (61814350029589) false = box27034_2_gram99_left := by decide +kernel

private def box27034_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram99_run0 0 0 0 11 (61814350029589) true).map Grid.toRows)
private def box27034_2_gram99_right : Option (Grid 12) := box27034_2_gram99_rightRows.map Grid.ofRows
private theorem box27034_2_gram99_right_eq : splitChild? row27034Orientation.signs box27034_2_gram99_run0 0 0 0 11 (61814350029589) true = box27034_2_gram99_right := by decide +kernel

private def box27034_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram99_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram100_run0 : Option (Grid 12) := box27034_2_gram100_run0Rows.map Grid.ofRows
private theorem box27034_2_gram100_run0_eq : (box27034_2_gram99_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram100_run0 := by decide +kernel

private theorem box27034_2_gram100_run : box27034_2_gram99_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram100_run0 :=
  box27034_2_gram100_run0_eq

private def box27034_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram100_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram100_left : Option (Grid 12) := box27034_2_gram100_leftRows.map Grid.ofRows
private theorem box27034_2_gram100_left_eq : splitChild? row27034Orientation.signs box27034_2_gram100_run0 0 0 0 6 (63039195157742) false = box27034_2_gram100_left := by decide +kernel

private def box27034_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram100_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram100_right : Option (Grid 12) := box27034_2_gram100_rightRows.map Grid.ofRows
private theorem box27034_2_gram100_right_eq : splitChild? row27034Orientation.signs box27034_2_gram100_run0 0 0 0 6 (63039195157742) true = box27034_2_gram100_right := by decide +kernel

private def box27034_2_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram100_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_2_gram101_run0 : Option (Grid 12) := box27034_2_gram101_run0Rows.map Grid.ofRows
private theorem box27034_2_gram101_run0_eq : (box27034_2_gram100_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_2_gram101_run0 := by decide +kernel

private theorem box27034_2_gram101_run : box27034_2_gram100_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_2_gram101_run0 :=
  box27034_2_gram101_run0_eq

private def box27034_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram101_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram101_left : Option (Grid 12) := box27034_2_gram101_leftRows.map Grid.ofRows
private theorem box27034_2_gram101_left_eq : splitChild? row27034Orientation.signs box27034_2_gram101_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram101_left := by decide +kernel

private def box27034_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram101_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram101_right : Option (Grid 12) := box27034_2_gram101_rightRows.map Grid.ofRows
private theorem box27034_2_gram101_right_eq : splitChild? row27034Orientation.signs box27034_2_gram101_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram101_right := by decide +kernel

private def box27034_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram101_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460))).map Grid.toRows)
private def box27034_2_gram102_run0 : Option (Grid 12) := box27034_2_gram102_run0Rows.map Grid.ofRows
private theorem box27034_2_gram102_run0_eq : (box27034_2_gram101_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460)) = box27034_2_gram102_run0 := by decide +kernel

private theorem box27034_2_gram102_run : box27034_2_gram101_left.bind (run row27034Orientation.signs 4 0xb496b940b496b460) = box27034_2_gram102_run0 :=
  box27034_2_gram102_run0_eq

def box27034_2_gram102 : Tree 12 := .close 4 0xb496b940b496b460
private theorem box27034_2_gram102_checked : box27034_2_gram102.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram101_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram102_run (by decide +kernel)

private def box27034_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram101_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460))).map Grid.toRows)
private def box27034_2_gram103_run0 : Option (Grid 12) := box27034_2_gram103_run0Rows.map Grid.ofRows
private theorem box27034_2_gram103_run0_eq : (box27034_2_gram101_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460)) = box27034_2_gram103_run0 := by decide +kernel

private theorem box27034_2_gram103_run : box27034_2_gram101_right.bind (run row27034Orientation.signs 6 0xb64064b9b496b96464b0b460) = box27034_2_gram103_run0 :=
  box27034_2_gram103_run0_eq

def box27034_2_gram103 : Tree 12 := .close 6 0xb64064b9b496b96464b0b460
private theorem box27034_2_gram103_checked : box27034_2_gram103.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram101_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram103_run (by decide +kernel)

def box27034_2_gram101 : Tree 12 := .split 1 0x90b6 4 6 (-157610525625456) box27034_2_gram102 box27034_2_gram103
private theorem box27034_2_gram101_checked : box27034_2_gram101.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram100_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram101_run box27034_2_gram101_left_eq box27034_2_gram101_right_eq box27034_2_gram102_checked box27034_2_gram103_checked

private theorem box27034_2_gram104_run : box27034_2_gram100_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram100_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram100_right

private def box27034_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram100_right 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram104_left : Option (Grid 12) := box27034_2_gram104_leftRows.map Grid.ofRows
private theorem box27034_2_gram104_left_eq : splitChild? row27034Orientation.signs box27034_2_gram100_right 0 0 4 6 (-157610525625456) false = box27034_2_gram104_left := by decide +kernel

private def box27034_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram100_right 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram104_right : Option (Grid 12) := box27034_2_gram104_rightRows.map Grid.ofRows
private theorem box27034_2_gram104_right_eq : splitChild? row27034Orientation.signs box27034_2_gram100_right 0 0 4 6 (-157610525625456) true = box27034_2_gram104_right := by decide +kernel

private def box27034_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram105_run0 : Option (Grid 12) := box27034_2_gram105_run0Rows.map Grid.ofRows
private theorem box27034_2_gram105_run0_eq : (box27034_2_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram105_run0 := by decide +kernel

private theorem box27034_2_gram105_run : box27034_2_gram104_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram105_run0 :=
  box27034_2_gram105_run0_eq

private def box27034_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_run0 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram105_left : Option (Grid 12) := box27034_2_gram105_leftRows.map Grid.ofRows
private theorem box27034_2_gram105_left_eq : splitChild? row27034Orientation.signs box27034_2_gram105_run0 0 0 0 11 (37967376557969) false = box27034_2_gram105_left := by decide +kernel

private def box27034_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_run0 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram105_right : Option (Grid 12) := box27034_2_gram105_rightRows.map Grid.ofRows
private theorem box27034_2_gram105_right_eq : splitChild? row27034Orientation.signs box27034_2_gram105_run0 0 0 0 11 (37967376557969) true = box27034_2_gram105_right := by decide +kernel

private theorem box27034_2_gram106_run : box27034_2_gram105_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram105_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram105_left

private def box27034_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_left 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram106_left : Option (Grid 12) := box27034_2_gram106_leftRows.map Grid.ofRows
private theorem box27034_2_gram106_left_eq : splitChild? row27034Orientation.signs box27034_2_gram105_left 0 0 0 6 (86682027774670) false = box27034_2_gram106_left := by decide +kernel

private def box27034_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_left 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram106_right : Option (Grid 12) := box27034_2_gram106_rightRows.map Grid.ofRows
private theorem box27034_2_gram106_right_eq : splitChild? row27034Orientation.signs box27034_2_gram105_left 0 0 0 6 (86682027774670) true = box27034_2_gram106_right := by decide +kernel

private def box27034_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram106_left.bind (run row27034Orientation.signs 12 0x429692b3b940b340324090b6b964936442b0b460b2606340))).map Grid.toRows)
private def box27034_2_gram107_run0 : Option (Grid 12) := box27034_2_gram107_run0Rows.map Grid.ofRows
private theorem box27034_2_gram107_run0_eq : (box27034_2_gram106_left.bind (run row27034Orientation.signs 12 0x429692b3b940b340324090b6b964936442b0b460b2606340)) = box27034_2_gram107_run0 := by decide +kernel

private theorem box27034_2_gram107_run : box27034_2_gram106_left.bind (run row27034Orientation.signs 12 0x429692b3b940b340324090b6b964936442b0b460b2606340) = box27034_2_gram107_run0 :=
  box27034_2_gram107_run0_eq

def box27034_2_gram107 : Tree 12 := .close 12 0x429692b3b940b340324090b6b964936442b0b460b2606340
private theorem box27034_2_gram107_checked : box27034_2_gram107.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram106_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram107_run (by decide +kernel)

private def box27034_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram106_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_2_gram108_run0 : Option (Grid 12) := box27034_2_gram108_run0Rows.map Grid.ofRows
private theorem box27034_2_gram108_run0_eq : (box27034_2_gram106_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_2_gram108_run0 := by decide +kernel

private theorem box27034_2_gram108_run : box27034_2_gram106_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_2_gram108_run0 :=
  box27034_2_gram108_run0_eq

private def box27034_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram108_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram108_left : Option (Grid 12) := box27034_2_gram108_leftRows.map Grid.ofRows
private theorem box27034_2_gram108_left_eq : splitChild? row27034Orientation.signs box27034_2_gram108_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram108_left := by decide +kernel

private def box27034_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram108_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram108_right : Option (Grid 12) := box27034_2_gram108_rightRows.map Grid.ofRows
private theorem box27034_2_gram108_right_eq : splitChild? row27034Orientation.signs box27034_2_gram108_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram108_right := by decide +kernel

private def box27034_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram108_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964))).map Grid.toRows)
private def box27034_2_gram109_run0 : Option (Grid 12) := box27034_2_gram109_run0Rows.map Grid.ofRows
private theorem box27034_2_gram109_run0_eq : (box27034_2_gram108_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964)) = box27034_2_gram109_run0 := by decide +kernel

private theorem box27034_2_gram109_run : box27034_2_gram108_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964) = box27034_2_gram109_run0 :=
  box27034_2_gram109_run0_eq

def box27034_2_gram109 : Tree 12 := .close 6 0xb094b964906292b6b496b964
private theorem box27034_2_gram109_checked : box27034_2_gram109.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram108_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram109_run (by decide +kernel)

private def box27034_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram108_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460))).map Grid.toRows)
private def box27034_2_gram110_run0 : Option (Grid 12) := box27034_2_gram110_run0Rows.map Grid.ofRows
private theorem box27034_2_gram110_run0_eq : (box27034_2_gram108_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460)) = box27034_2_gram110_run0 := by decide +kernel

private theorem box27034_2_gram110_run : box27034_2_gram108_right.bind (run row27034Orientation.signs 4 0xb294b96442b0b460) = box27034_2_gram110_run0 :=
  box27034_2_gram110_run0_eq

def box27034_2_gram110 : Tree 12 := .close 4 0xb294b96442b0b460
private theorem box27034_2_gram110_checked : box27034_2_gram110.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram110_run (by decide +kernel)

def box27034_2_gram108 : Tree 12 := .split 2 0xb460b260 4 6 (-181253358242384) box27034_2_gram109 box27034_2_gram110
private theorem box27034_2_gram108_checked : box27034_2_gram108.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram106_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram108_run box27034_2_gram108_left_eq box27034_2_gram108_right_eq box27034_2_gram109_checked box27034_2_gram110_checked

def box27034_2_gram106 : Tree 12 := .split 0 0x0 0 6 (86682027774670) box27034_2_gram107 box27034_2_gram108
private theorem box27034_2_gram106_checked : box27034_2_gram106.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram105_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram106_run box27034_2_gram106_left_eq box27034_2_gram106_right_eq box27034_2_gram107_checked box27034_2_gram108_checked

private theorem box27034_2_gram111_run : box27034_2_gram105_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram105_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram105_right

private def box27034_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_right 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram111_left : Option (Grid 12) := box27034_2_gram111_leftRows.map Grid.ofRows
private theorem box27034_2_gram111_left_eq : splitChild? row27034Orientation.signs box27034_2_gram105_right 0 0 0 6 (86682027774670) false = box27034_2_gram111_left := by decide +kernel

private def box27034_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram105_right 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram111_right : Option (Grid 12) := box27034_2_gram111_rightRows.map Grid.ofRows
private theorem box27034_2_gram111_right_eq : splitChild? row27034Orientation.signs box27034_2_gram105_right 0 0 0 6 (86682027774670) true = box27034_2_gram111_right := by decide +kernel

private def box27034_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram111_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460))).map Grid.toRows)
private def box27034_2_gram112_run0 : Option (Grid 12) := box27034_2_gram112_run0Rows.map Grid.ofRows
private theorem box27034_2_gram112_run0_eq : (box27034_2_gram111_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460)) = box27034_2_gram112_run0 := by decide +kernel

private theorem box27034_2_gram112_run : box27034_2_gram111_left.bind (run row27034Orientation.signs 6 0xb964b94090b6b49664b0b460) = box27034_2_gram112_run0 :=
  box27034_2_gram112_run0_eq

def box27034_2_gram112 : Tree 12 := .close 6 0xb964b94090b6b49664b0b460
private theorem box27034_2_gram112_checked : box27034_2_gram112.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram111_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram112_run (by decide +kernel)

private def box27034_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram111_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_2_gram113_run0 : Option (Grid 12) := box27034_2_gram113_run0Rows.map Grid.ofRows
private theorem box27034_2_gram113_run0_eq : (box27034_2_gram111_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_2_gram113_run0 := by decide +kernel

private theorem box27034_2_gram113_run : box27034_2_gram111_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_2_gram113_run0 :=
  box27034_2_gram113_run0_eq

private def box27034_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram113_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram113_left : Option (Grid 12) := box27034_2_gram113_leftRows.map Grid.ofRows
private theorem box27034_2_gram113_left_eq : splitChild? row27034Orientation.signs box27034_2_gram113_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram113_left := by decide +kernel

private def box27034_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram113_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram113_right : Option (Grid 12) := box27034_2_gram113_rightRows.map Grid.ofRows
private theorem box27034_2_gram113_right_eq : splitChild? row27034Orientation.signs box27034_2_gram113_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram113_right := by decide +kernel

private def box27034_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram113_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964))).map Grid.toRows)
private def box27034_2_gram114_run0 : Option (Grid 12) := box27034_2_gram114_run0Rows.map Grid.ofRows
private theorem box27034_2_gram114_run0_eq : (box27034_2_gram113_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964)) = box27034_2_gram114_run0 := by decide +kernel

private theorem box27034_2_gram114_run : box27034_2_gram113_left.bind (run row27034Orientation.signs 6 0xb094b964906292b6b496b964) = box27034_2_gram114_run0 :=
  box27034_2_gram114_run0_eq

def box27034_2_gram114 : Tree 12 := .close 6 0xb094b964906292b6b496b964
private theorem box27034_2_gram114_checked : box27034_2_gram114.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram113_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram114_run (by decide +kernel)

private def box27034_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram113_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_2_gram115_run0 : Option (Grid 12) := box27034_2_gram115_run0Rows.map Grid.ofRows
private theorem box27034_2_gram115_run0_eq : (box27034_2_gram113_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_2_gram115_run0 := by decide +kernel

private theorem box27034_2_gram115_run : box27034_2_gram113_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_2_gram115_run0 :=
  box27034_2_gram115_run0_eq

def box27034_2_gram115 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_2_gram115_checked : box27034_2_gram115.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram113_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram115_run (by decide +kernel)

def box27034_2_gram113 : Tree 12 := .split 2 0xb460b260 4 6 (-181253358242384) box27034_2_gram114 box27034_2_gram115
private theorem box27034_2_gram113_checked : box27034_2_gram113.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram111_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram113_run box27034_2_gram113_left_eq box27034_2_gram113_right_eq box27034_2_gram114_checked box27034_2_gram115_checked

def box27034_2_gram111 : Tree 12 := .split 0 0x0 0 6 (86682027774670) box27034_2_gram112 box27034_2_gram113
private theorem box27034_2_gram111_checked : box27034_2_gram111.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram105_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram111_run box27034_2_gram111_left_eq box27034_2_gram111_right_eq box27034_2_gram112_checked box27034_2_gram113_checked

def box27034_2_gram105 : Tree 12 := .split 2 0xb4966394 0 11 (37967376557969) box27034_2_gram106 box27034_2_gram111
private theorem box27034_2_gram105_checked : box27034_2_gram105.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram105_run box27034_2_gram105_left_eq box27034_2_gram105_right_eq box27034_2_gram106_checked box27034_2_gram111_checked

private theorem box27034_2_gram116_run : box27034_2_gram104_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram104_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram104_right

private def box27034_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram104_right 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram116_left : Option (Grid 12) := box27034_2_gram116_leftRows.map Grid.ofRows
private theorem box27034_2_gram116_left_eq : splitChild? row27034Orientation.signs box27034_2_gram104_right 0 0 0 11 (37967376557969) false = box27034_2_gram116_left := by decide +kernel

private def box27034_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram104_right 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram116_right : Option (Grid 12) := box27034_2_gram116_rightRows.map Grid.ofRows
private theorem box27034_2_gram116_right_eq : splitChild? row27034Orientation.signs box27034_2_gram104_right 0 0 0 11 (37967376557969) true = box27034_2_gram116_right := by decide +kernel

private def box27034_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram116_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260))).map Grid.toRows)
private def box27034_2_gram117_run0 : Option (Grid 12) := box27034_2_gram117_run0Rows.map Grid.ofRows
private theorem box27034_2_gram117_run0_eq : (box27034_2_gram116_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260)) = box27034_2_gram117_run0 := by decide +kernel

private theorem box27034_2_gram117_run : box27034_2_gram116_left.bind (run row27034Orientation.signs 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260) = box27034_2_gram117_run0 :=
  box27034_2_gram117_run0_eq

def box27034_2_gram117 : Tree 12 := .close 13 0x429692b393646340631032b061b0b340b140b96442b0b460b260
private theorem box27034_2_gram117_checked : box27034_2_gram117.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram116_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram117_run (by decide +kernel)

private def box27034_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram116_right.bind (run row27034Orientation.signs 12 0x429692b342b032b0b9649364b340634064b963b4b460b260))).map Grid.toRows)
private def box27034_2_gram118_run0 : Option (Grid 12) := box27034_2_gram118_run0Rows.map Grid.ofRows
private theorem box27034_2_gram118_run0_eq : (box27034_2_gram116_right.bind (run row27034Orientation.signs 12 0x429692b342b032b0b9649364b340634064b963b4b460b260)) = box27034_2_gram118_run0 := by decide +kernel

private theorem box27034_2_gram118_run : box27034_2_gram116_right.bind (run row27034Orientation.signs 12 0x429692b342b032b0b9649364b340634064b963b4b460b260) = box27034_2_gram118_run0 :=
  box27034_2_gram118_run0_eq

def box27034_2_gram118 : Tree 12 := .close 12 0x429692b342b032b0b9649364b340634064b963b4b460b260
private theorem box27034_2_gram118_checked : box27034_2_gram118.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram116_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram118_run (by decide +kernel)

def box27034_2_gram116 : Tree 12 := .split 0 0x0 0 11 (37967376557969) box27034_2_gram117 box27034_2_gram118
private theorem box27034_2_gram116_checked : box27034_2_gram116.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram104_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram116_run box27034_2_gram116_left_eq box27034_2_gram116_right_eq box27034_2_gram117_checked box27034_2_gram118_checked

def box27034_2_gram104 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram105 box27034_2_gram116
private theorem box27034_2_gram104_checked : box27034_2_gram104.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram100_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram104_run box27034_2_gram104_left_eq box27034_2_gram104_right_eq box27034_2_gram105_checked box27034_2_gram116_checked

def box27034_2_gram100 : Tree 12 := .split 1 0xb410 0 6 (63039195157742) box27034_2_gram101 box27034_2_gram104
private theorem box27034_2_gram100_checked : box27034_2_gram100.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram99_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram100_run box27034_2_gram100_left_eq box27034_2_gram100_right_eq box27034_2_gram101_checked box27034_2_gram104_checked

private theorem box27034_2_gram119_run : box27034_2_gram99_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram99_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram99_right

private def box27034_2_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram99_right 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram119_left : Option (Grid 12) := box27034_2_gram119_leftRows.map Grid.ofRows
private theorem box27034_2_gram119_left_eq : splitChild? row27034Orientation.signs box27034_2_gram99_right 0 0 0 6 (63039195157742) false = box27034_2_gram119_left := by decide +kernel

private def box27034_2_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram99_right 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram119_right : Option (Grid 12) := box27034_2_gram119_rightRows.map Grid.ofRows
private theorem box27034_2_gram119_right_eq : splitChild? row27034Orientation.signs box27034_2_gram99_right 0 0 0 6 (63039195157742) true = box27034_2_gram119_right := by decide +kernel

private def box27034_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram119_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_2_gram120_run0 : Option (Grid 12) := box27034_2_gram120_run0Rows.map Grid.ofRows
private theorem box27034_2_gram120_run0_eq : (box27034_2_gram119_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_2_gram120_run0 := by decide +kernel

private theorem box27034_2_gram120_run : box27034_2_gram119_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_2_gram120_run0 :=
  box27034_2_gram120_run0_eq

private def box27034_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram120_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram120_left : Option (Grid 12) := box27034_2_gram120_leftRows.map Grid.ofRows
private theorem box27034_2_gram120_left_eq : splitChild? row27034Orientation.signs box27034_2_gram120_run0 0 0 4 6 (-157610525625456) false = box27034_2_gram120_left := by decide +kernel

private def box27034_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram120_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram120_right : Option (Grid 12) := box27034_2_gram120_rightRows.map Grid.ofRows
private theorem box27034_2_gram120_right_eq : splitChild? row27034Orientation.signs box27034_2_gram120_run0 0 0 4 6 (-157610525625456) true = box27034_2_gram120_right := by decide +kernel

private def box27034_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram120_left.bind (run row27034Orientation.signs 4 0x90439364b4966394))).map Grid.toRows)
private def box27034_2_gram121_run0 : Option (Grid 12) := box27034_2_gram121_run0Rows.map Grid.ofRows
private theorem box27034_2_gram121_run0_eq : (box27034_2_gram120_left.bind (run row27034Orientation.signs 4 0x90439364b4966394)) = box27034_2_gram121_run0 := by decide +kernel

private theorem box27034_2_gram121_run : box27034_2_gram120_left.bind (run row27034Orientation.signs 4 0x90439364b4966394) = box27034_2_gram121_run0 :=
  box27034_2_gram121_run0_eq

private def box27034_2_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram121_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram121_left : Option (Grid 12) := box27034_2_gram121_leftRows.map Grid.ofRows
private theorem box27034_2_gram121_left_eq : splitChild? row27034Orientation.signs box27034_2_gram121_run0 0 0 0 11 (85661323501209) false = box27034_2_gram121_left := by decide +kernel

private def box27034_2_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram121_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram121_right : Option (Grid 12) := box27034_2_gram121_rightRows.map Grid.ofRows
private theorem box27034_2_gram121_right_eq : splitChild? row27034Orientation.signs box27034_2_gram121_run0 0 0 0 11 (85661323501209) true = box27034_2_gram121_right := by decide +kernel

private def box27034_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram121_left.bind (run row27034Orientation.signs 2 0x90b6b410))).map Grid.toRows)
private def box27034_2_gram122_run0 : Option (Grid 12) := box27034_2_gram122_run0Rows.map Grid.ofRows
private theorem box27034_2_gram122_run0_eq : (box27034_2_gram121_left.bind (run row27034Orientation.signs 2 0x90b6b410)) = box27034_2_gram122_run0 := by decide +kernel

private theorem box27034_2_gram122_run : box27034_2_gram121_left.bind (run row27034Orientation.signs 2 0x90b6b410) = box27034_2_gram122_run0 :=
  box27034_2_gram122_run0_eq

private def box27034_2_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram122_run0 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27034_2_gram122_left : Option (Grid 12) := box27034_2_gram122_leftRows.map Grid.ofRows
private theorem box27034_2_gram122_left_eq : splitChild? row27034Orientation.signs box27034_2_gram122_run0 0 0 0 6 (39396362540814) false = box27034_2_gram122_left := by decide +kernel

private def box27034_2_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram122_run0 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27034_2_gram122_right : Option (Grid 12) := box27034_2_gram122_rightRows.map Grid.ofRows
private theorem box27034_2_gram122_right_eq : splitChild? row27034Orientation.signs box27034_2_gram122_run0 0 0 0 6 (39396362540814) true = box27034_2_gram122_right := by decide +kernel

private def box27034_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram122_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460))).map Grid.toRows)
private def box27034_2_gram123_run0 : Option (Grid 12) := box27034_2_gram123_run0Rows.map Grid.ofRows
private theorem box27034_2_gram123_run0_eq : (box27034_2_gram122_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460)) = box27034_2_gram123_run0 := by decide +kernel

private theorem box27034_2_gram123_run : box27034_2_gram122_left.bind (run row27034Orientation.signs 5 0xb094b964b06464b0b460) = box27034_2_gram123_run0 :=
  box27034_2_gram123_run0_eq

def box27034_2_gram123 : Tree 12 := .close 5 0xb094b964b06464b0b460
private theorem box27034_2_gram123_checked : box27034_2_gram123.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram122_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram123_run (by decide +kernel)

private def box27034_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram122_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460))).map Grid.toRows)
private def box27034_2_gram124_run0 : Option (Grid 12) := box27034_2_gram124_run0Rows.map Grid.ofRows
private theorem box27034_2_gram124_run0_eq : (box27034_2_gram122_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460)) = box27034_2_gram124_run0 := by decide +kernel

private theorem box27034_2_gram124_run : box27034_2_gram122_right.bind (run row27034Orientation.signs 5 0x109690b4b96464b0b460) = box27034_2_gram124_run0 :=
  box27034_2_gram124_run0_eq

def box27034_2_gram124 : Tree 12 := .close 5 0x109690b4b96464b0b460
private theorem box27034_2_gram124_checked : box27034_2_gram124.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram122_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram124_run (by decide +kernel)

def box27034_2_gram122 : Tree 12 := .split 2 0x90b6b410 0 6 (39396362540814) box27034_2_gram123 box27034_2_gram124
private theorem box27034_2_gram122_checked : box27034_2_gram122.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram121_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram122_run box27034_2_gram122_left_eq box27034_2_gram122_right_eq box27034_2_gram123_checked box27034_2_gram124_checked

private theorem box27034_2_gram125_run : box27034_2_gram121_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram121_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram121_right

private def box27034_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram121_right 0 0 0 6 (39396362540814) false).map Grid.toRows)
private def box27034_2_gram125_left : Option (Grid 12) := box27034_2_gram125_leftRows.map Grid.ofRows
private theorem box27034_2_gram125_left_eq : splitChild? row27034Orientation.signs box27034_2_gram121_right 0 0 0 6 (39396362540814) false = box27034_2_gram125_left := by decide +kernel

private def box27034_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram121_right 0 0 0 6 (39396362540814) true).map Grid.toRows)
private def box27034_2_gram125_right : Option (Grid 12) := box27034_2_gram125_rightRows.map Grid.ofRows
private theorem box27034_2_gram125_right_eq : splitChild? row27034Orientation.signs box27034_2_gram121_right 0 0 0 6 (39396362540814) true = box27034_2_gram125_right := by decide +kernel

private theorem box27034_2_gram126_run : box27034_2_gram125_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram125_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram125_left

private def box27034_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram125_left 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram126_left : Option (Grid 12) := box27034_2_gram126_leftRows.map Grid.ofRows
private theorem box27034_2_gram126_left_eq : splitChild? row27034Orientation.signs box27034_2_gram125_left 0 0 4 6 (-181253358242384) false = box27034_2_gram126_left := by decide +kernel

private def box27034_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram125_left 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram126_right : Option (Grid 12) := box27034_2_gram126_rightRows.map Grid.ofRows
private theorem box27034_2_gram126_right_eq : splitChild? row27034Orientation.signs box27034_2_gram125_left 0 0 4 6 (-181253358242384) true = box27034_2_gram126_right := by decide +kernel

private def box27034_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram126_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_2_gram127_run0 : Option (Grid 12) := box27034_2_gram127_run0Rows.map Grid.ofRows
private theorem box27034_2_gram127_run0_eq : (box27034_2_gram126_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_2_gram127_run0 := by decide +kernel

private theorem box27034_2_gram127_run : box27034_2_gram126_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_2_gram127_run0 :=
  box27034_2_gram127_run0_eq

def box27034_2_gram127 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_2_gram127_checked : box27034_2_gram127.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram126_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram127_run (by decide +kernel)

private def box27034_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram126_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_2_gram128_run0 : Option (Grid 12) := box27034_2_gram128_run0Rows.map Grid.ofRows
private theorem box27034_2_gram128_run0_eq : (box27034_2_gram126_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_2_gram128_run0 := by decide +kernel

private theorem box27034_2_gram128_run : box27034_2_gram126_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_2_gram128_run0 :=
  box27034_2_gram128_run0_eq

def box27034_2_gram128 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_2_gram128_checked : box27034_2_gram128.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram126_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram128_run (by decide +kernel)

def box27034_2_gram126 : Tree 12 := .split 0 0x0 4 6 (-181253358242384) box27034_2_gram127 box27034_2_gram128
private theorem box27034_2_gram126_checked : box27034_2_gram126.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram125_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram126_run box27034_2_gram126_left_eq box27034_2_gram126_right_eq box27034_2_gram127_checked box27034_2_gram128_checked

private theorem box27034_2_gram129_run : box27034_2_gram125_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram125_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram125_right

private def box27034_2_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram125_right 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram129_left : Option (Grid 12) := box27034_2_gram129_leftRows.map Grid.ofRows
private theorem box27034_2_gram129_left_eq : splitChild? row27034Orientation.signs box27034_2_gram125_right 0 0 4 6 (-181253358242384) false = box27034_2_gram129_left := by decide +kernel

private def box27034_2_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram125_right 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram129_right : Option (Grid 12) := box27034_2_gram129_rightRows.map Grid.ofRows
private theorem box27034_2_gram129_right_eq : splitChild? row27034Orientation.signs box27034_2_gram125_right 0 0 4 6 (-181253358242384) true = box27034_2_gram129_right := by decide +kernel

private def box27034_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram129_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_2_gram130_run0 : Option (Grid 12) := box27034_2_gram130_run0Rows.map Grid.ofRows
private theorem box27034_2_gram130_run0_eq : (box27034_2_gram129_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_2_gram130_run0 := by decide +kernel

private theorem box27034_2_gram130_run : box27034_2_gram129_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_2_gram130_run0 :=
  box27034_2_gram130_run0_eq

def box27034_2_gram130 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_2_gram130_checked : box27034_2_gram130.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram129_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram130_run (by decide +kernel)

private def box27034_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram129_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_2_gram131_run0 : Option (Grid 12) := box27034_2_gram131_run0Rows.map Grid.ofRows
private theorem box27034_2_gram131_run0_eq : (box27034_2_gram129_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_2_gram131_run0 := by decide +kernel

private theorem box27034_2_gram131_run : box27034_2_gram129_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_2_gram131_run0 :=
  box27034_2_gram131_run0_eq

def box27034_2_gram131 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_2_gram131_checked : box27034_2_gram131.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram129_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram131_run (by decide +kernel)

def box27034_2_gram129 : Tree 12 := .split 0 0x0 4 6 (-181253358242384) box27034_2_gram130 box27034_2_gram131
private theorem box27034_2_gram129_checked : box27034_2_gram129.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram125_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram129_run box27034_2_gram129_left_eq box27034_2_gram129_right_eq box27034_2_gram130_checked box27034_2_gram131_checked

def box27034_2_gram125 : Tree 12 := .split 0 0x0 0 6 (39396362540814) box27034_2_gram126 box27034_2_gram129
private theorem box27034_2_gram125_checked : box27034_2_gram125.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram121_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram125_run box27034_2_gram125_left_eq box27034_2_gram125_right_eq box27034_2_gram126_checked box27034_2_gram129_checked

def box27034_2_gram121 : Tree 12 := .split 4 0x90439364b4966394 0 11 (85661323501209) box27034_2_gram122 box27034_2_gram125
private theorem box27034_2_gram121_checked : box27034_2_gram121.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram120_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram121_run box27034_2_gram121_left_eq box27034_2_gram121_right_eq box27034_2_gram122_checked box27034_2_gram125_checked

private theorem box27034_2_gram132_run : box27034_2_gram120_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram120_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram120_right

private def box27034_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram120_right 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram132_left : Option (Grid 12) := box27034_2_gram132_leftRows.map Grid.ofRows
private theorem box27034_2_gram132_left_eq : splitChild? row27034Orientation.signs box27034_2_gram120_right 0 0 0 11 (85661323501209) false = box27034_2_gram132_left := by decide +kernel

private def box27034_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram120_right 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram132_right : Option (Grid 12) := box27034_2_gram132_rightRows.map Grid.ofRows
private theorem box27034_2_gram132_right_eq : splitChild? row27034Orientation.signs box27034_2_gram120_right 0 0 0 11 (85661323501209) true = box27034_2_gram132_right := by decide +kernel

private def box27034_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram132_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram133_run0 : Option (Grid 12) := box27034_2_gram133_run0Rows.map Grid.ofRows
private theorem box27034_2_gram133_run0_eq : (box27034_2_gram132_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram133_run0 := by decide +kernel

private theorem box27034_2_gram133_run : box27034_2_gram132_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram133_run0 :=
  box27034_2_gram133_run0_eq

private def box27034_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram133_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram133_left : Option (Grid 12) := box27034_2_gram133_leftRows.map Grid.ofRows
private theorem box27034_2_gram133_left_eq : splitChild? row27034Orientation.signs box27034_2_gram133_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram133_left := by decide +kernel

private def box27034_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram133_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram133_right : Option (Grid 12) := box27034_2_gram133_rightRows.map Grid.ofRows
private theorem box27034_2_gram133_right_eq : splitChild? row27034Orientation.signs box27034_2_gram133_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram133_right := by decide +kernel

private def box27034_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram133_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_2_gram134_run0 : Option (Grid 12) := box27034_2_gram134_run0Rows.map Grid.ofRows
private theorem box27034_2_gram134_run0_eq : (box27034_2_gram133_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_2_gram134_run0 := by decide +kernel

private theorem box27034_2_gram134_run : box27034_2_gram133_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_2_gram134_run0 :=
  box27034_2_gram134_run0_eq

def box27034_2_gram134 : Tree 12 := .close 2 0xb496b460
private theorem box27034_2_gram134_checked : box27034_2_gram134.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram133_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram134_run (by decide +kernel)

private def box27034_2_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram133_right.bind (run row27034Orientation.signs 2 0xb064b460))).map Grid.toRows)
private def box27034_2_gram135_run0 : Option (Grid 12) := box27034_2_gram135_run0Rows.map Grid.ofRows
private theorem box27034_2_gram135_run0_eq : (box27034_2_gram133_right.bind (run row27034Orientation.signs 2 0xb064b460)) = box27034_2_gram135_run0 := by decide +kernel

private theorem box27034_2_gram135_run : box27034_2_gram133_right.bind (run row27034Orientation.signs 2 0xb064b460) = box27034_2_gram135_run0 :=
  box27034_2_gram135_run0_eq

def box27034_2_gram135 : Tree 12 := .close 2 0xb064b460
private theorem box27034_2_gram135_checked : box27034_2_gram135.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram133_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram135_run (by decide +kernel)

def box27034_2_gram133 : Tree 12 := .split 1 0xb410 4 6 (-133967693008528) box27034_2_gram134 box27034_2_gram135
private theorem box27034_2_gram133_checked : box27034_2_gram133.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram132_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram133_run box27034_2_gram133_left_eq box27034_2_gram133_right_eq box27034_2_gram134_checked box27034_2_gram135_checked

private def box27034_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram132_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_2_gram136_run0 : Option (Grid 12) := box27034_2_gram136_run0Rows.map Grid.ofRows
private theorem box27034_2_gram136_run0_eq : (box27034_2_gram132_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_2_gram136_run0 := by decide +kernel

private theorem box27034_2_gram136_run : box27034_2_gram132_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_2_gram136_run0 :=
  box27034_2_gram136_run0_eq

private def box27034_2_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram136_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram136_left : Option (Grid 12) := box27034_2_gram136_leftRows.map Grid.ofRows
private theorem box27034_2_gram136_left_eq : splitChild? row27034Orientation.signs box27034_2_gram136_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram136_left := by decide +kernel

private def box27034_2_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram136_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram136_right : Option (Grid 12) := box27034_2_gram136_rightRows.map Grid.ofRows
private theorem box27034_2_gram136_right_eq : splitChild? row27034Orientation.signs box27034_2_gram136_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram136_right := by decide +kernel

private def box27034_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram136_left.bind (run row27034Orientation.signs 3 0x64b0b460b496))).map Grid.toRows)
private def box27034_2_gram137_run0 : Option (Grid 12) := box27034_2_gram137_run0Rows.map Grid.ofRows
private theorem box27034_2_gram137_run0_eq : (box27034_2_gram136_left.bind (run row27034Orientation.signs 3 0x64b0b460b496)) = box27034_2_gram137_run0 := by decide +kernel

private theorem box27034_2_gram137_run : box27034_2_gram136_left.bind (run row27034Orientation.signs 3 0x64b0b460b496) = box27034_2_gram137_run0 :=
  box27034_2_gram137_run0_eq

def box27034_2_gram137 : Tree 12 := .close 3 0x64b0b460b496
private theorem box27034_2_gram137_checked : box27034_2_gram137.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram136_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram137_run (by decide +kernel)

private def box27034_2_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram136_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340))).map Grid.toRows)
private def box27034_2_gram138_run0 : Option (Grid 12) := box27034_2_gram138_run0Rows.map Grid.ofRows
private theorem box27034_2_gram138_run0_eq : (box27034_2_gram136_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340)) = box27034_2_gram138_run0 := by decide +kernel

private theorem box27034_2_gram138_run : box27034_2_gram136_right.bind (run row27034Orientation.signs 6 0x40b6b4636340631061436340) = box27034_2_gram138_run0 :=
  box27034_2_gram138_run0_eq

def box27034_2_gram138 : Tree 12 := .close 6 0x40b6b4636340631061436340
private theorem box27034_2_gram138_checked : box27034_2_gram138.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram136_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram138_run (by decide +kernel)

def box27034_2_gram136 : Tree 12 := .split 1 0xb310 4 6 (-133967693008528) box27034_2_gram137 box27034_2_gram138
private theorem box27034_2_gram136_checked : box27034_2_gram136.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram132_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram136_run box27034_2_gram136_left_eq box27034_2_gram136_right_eq box27034_2_gram137_checked box27034_2_gram138_checked

def box27034_2_gram132 : Tree 12 := .split 0 0x0 0 11 (85661323501209) box27034_2_gram133 box27034_2_gram136
private theorem box27034_2_gram132_checked : box27034_2_gram132.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram120_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram132_run box27034_2_gram132_left_eq box27034_2_gram132_right_eq box27034_2_gram133_checked box27034_2_gram136_checked

def box27034_2_gram120 : Tree 12 := .split 1 0x6140 4 6 (-157610525625456) box27034_2_gram121 box27034_2_gram132
private theorem box27034_2_gram120_checked : box27034_2_gram120.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram119_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram120_run box27034_2_gram120_left_eq box27034_2_gram120_right_eq box27034_2_gram121_checked box27034_2_gram132_checked

private theorem box27034_2_gram139_run : box27034_2_gram119_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram119_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram119_right

private def box27034_2_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram119_right 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box27034_2_gram139_left : Option (Grid 12) := box27034_2_gram139_leftRows.map Grid.ofRows
private theorem box27034_2_gram139_left_eq : splitChild? row27034Orientation.signs box27034_2_gram119_right 0 0 4 6 (-157610525625456) false = box27034_2_gram139_left := by decide +kernel

private def box27034_2_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram119_right 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box27034_2_gram139_right : Option (Grid 12) := box27034_2_gram139_rightRows.map Grid.ofRows
private theorem box27034_2_gram139_right_eq : splitChild? row27034Orientation.signs box27034_2_gram119_right 0 0 4 6 (-157610525625456) true = box27034_2_gram139_right := by decide +kernel

private def box27034_2_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram139_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_2_gram140_run0 : Option (Grid 12) := box27034_2_gram140_run0Rows.map Grid.ofRows
private theorem box27034_2_gram140_run0_eq : (box27034_2_gram139_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_2_gram140_run0 := by decide +kernel

private theorem box27034_2_gram140_run : box27034_2_gram139_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_2_gram140_run0 :=
  box27034_2_gram140_run0_eq

private def box27034_2_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram140_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram140_left : Option (Grid 12) := box27034_2_gram140_leftRows.map Grid.ofRows
private theorem box27034_2_gram140_left_eq : splitChild? row27034Orientation.signs box27034_2_gram140_run0 0 0 0 11 (85661323501209) false = box27034_2_gram140_left := by decide +kernel

private def box27034_2_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram140_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram140_right : Option (Grid 12) := box27034_2_gram140_rightRows.map Grid.ofRows
private theorem box27034_2_gram140_right_eq : splitChild? row27034Orientation.signs box27034_2_gram140_run0 0 0 0 11 (85661323501209) true = box27034_2_gram140_right := by decide +kernel

private def box27034_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram140_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram141_run0 : Option (Grid 12) := box27034_2_gram141_run0Rows.map Grid.ofRows
private theorem box27034_2_gram141_run0_eq : (box27034_2_gram140_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram141_run0 := by decide +kernel

private theorem box27034_2_gram141_run : box27034_2_gram140_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram141_run0 :=
  box27034_2_gram141_run0_eq

private def box27034_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram141_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram141_left : Option (Grid 12) := box27034_2_gram141_leftRows.map Grid.ofRows
private theorem box27034_2_gram141_left_eq : splitChild? row27034Orientation.signs box27034_2_gram141_run0 0 0 0 6 (86682027774670) false = box27034_2_gram141_left := by decide +kernel

private def box27034_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram141_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram141_right : Option (Grid 12) := box27034_2_gram141_rightRows.map Grid.ofRows
private theorem box27034_2_gram141_right_eq : splitChild? row27034Orientation.signs box27034_2_gram141_run0 0 0 0 6 (86682027774670) true = box27034_2_gram141_right := by decide +kernel

private def box27034_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram141_left.bind (run row27034Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box27034_2_gram142_run0 : Option (Grid 12) := box27034_2_gram142_run0Rows.map Grid.ofRows
private theorem box27034_2_gram142_run0_eq : (box27034_2_gram141_left.bind (run row27034Orientation.signs 1 0x90b6)) = box27034_2_gram142_run0 := by decide +kernel

private theorem box27034_2_gram142_run : box27034_2_gram141_left.bind (run row27034Orientation.signs 1 0x90b6) = box27034_2_gram142_run0 :=
  box27034_2_gram142_run0_eq

private def box27034_2_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram142_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram142_left : Option (Grid 12) := box27034_2_gram142_leftRows.map Grid.ofRows
private theorem box27034_2_gram142_left_eq : splitChild? row27034Orientation.signs box27034_2_gram142_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram142_left := by decide +kernel

private def box27034_2_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram142_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram142_right : Option (Grid 12) := box27034_2_gram142_rightRows.map Grid.ofRows
private theorem box27034_2_gram142_right_eq : splitChild? row27034Orientation.signs box27034_2_gram142_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram142_right := by decide +kernel

private def box27034_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram142_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460))).map Grid.toRows)
private def box27034_2_gram143_run0 : Option (Grid 12) := box27034_2_gram143_run0Rows.map Grid.ofRows
private theorem box27034_2_gram143_run0_eq : (box27034_2_gram142_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460)) = box27034_2_gram143_run0 := by decide +kernel

private theorem box27034_2_gram143_run : box27034_2_gram142_left.bind (run row27034Orientation.signs 4 0x109690b4b964b460) = box27034_2_gram143_run0 :=
  box27034_2_gram143_run0_eq

def box27034_2_gram143 : Tree 12 := .close 4 0x109690b4b964b460
private theorem box27034_2_gram143_checked : box27034_2_gram143.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram142_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram143_run (by decide +kernel)

private def box27034_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram142_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_2_gram144_run0 : Option (Grid 12) := box27034_2_gram144_run0Rows.map Grid.ofRows
private theorem box27034_2_gram144_run0_eq : (box27034_2_gram142_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_2_gram144_run0 := by decide +kernel

private theorem box27034_2_gram144_run : box27034_2_gram142_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_2_gram144_run0 :=
  box27034_2_gram144_run0_eq

def box27034_2_gram144 : Tree 12 := .close 1 0xb460
private theorem box27034_2_gram144_checked : box27034_2_gram144.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram142_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram144_run (by decide +kernel)

def box27034_2_gram142 : Tree 12 := .split 1 0x90b6 4 6 (-181253358242384) box27034_2_gram143 box27034_2_gram144
private theorem box27034_2_gram142_checked : box27034_2_gram142.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram141_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram142_run box27034_2_gram142_left_eq box27034_2_gram142_right_eq box27034_2_gram143_checked box27034_2_gram144_checked

private def box27034_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram141_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_2_gram145_run0 : Option (Grid 12) := box27034_2_gram145_run0Rows.map Grid.ofRows
private theorem box27034_2_gram145_run0_eq : (box27034_2_gram141_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_2_gram145_run0 := by decide +kernel

private theorem box27034_2_gram145_run : box27034_2_gram141_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_2_gram145_run0 :=
  box27034_2_gram145_run0_eq

private def box27034_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram145_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram145_left : Option (Grid 12) := box27034_2_gram145_leftRows.map Grid.ofRows
private theorem box27034_2_gram145_left_eq : splitChild? row27034Orientation.signs box27034_2_gram145_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram145_left := by decide +kernel

private def box27034_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram145_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram145_right : Option (Grid 12) := box27034_2_gram145_rightRows.map Grid.ofRows
private theorem box27034_2_gram145_right_eq : splitChild? row27034Orientation.signs box27034_2_gram145_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram145_right := by decide +kernel

private def box27034_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram145_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340))).map Grid.toRows)
private def box27034_2_gram146_run0 : Option (Grid 12) := box27034_2_gram146_run0Rows.map Grid.ofRows
private theorem box27034_2_gram146_run0_eq : (box27034_2_gram145_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340)) = box27034_2_gram146_run0 := by decide +kernel

private theorem box27034_2_gram146_run : box27034_2_gram145_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340) = box27034_2_gram146_run0 :=
  box27034_2_gram146_run0_eq

def box27034_2_gram146 : Tree 12 := .close 14 0x6094906490439062923132109364914321b0b140b496639493646340
private theorem box27034_2_gram146_checked : box27034_2_gram146.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram146_run (by decide +kernel)

private def box27034_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram145_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460))).map Grid.toRows)
private def box27034_2_gram147_run0 : Option (Grid 12) := box27034_2_gram147_run0Rows.map Grid.ofRows
private theorem box27034_2_gram147_run0_eq : (box27034_2_gram145_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460)) = box27034_2_gram147_run0 := by decide +kernel

private theorem box27034_2_gram147_run : box27034_2_gram145_right.bind (run row27034Orientation.signs 4 0xb964b94242b0b460) = box27034_2_gram147_run0 :=
  box27034_2_gram147_run0_eq

def box27034_2_gram147 : Tree 12 := .close 4 0xb964b94242b0b460
private theorem box27034_2_gram147_checked : box27034_2_gram147.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram147_run (by decide +kernel)

def box27034_2_gram145 : Tree 12 := .split 1 0xb260 4 6 (-181253358242384) box27034_2_gram146 box27034_2_gram147
private theorem box27034_2_gram145_checked : box27034_2_gram145.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram141_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram145_run box27034_2_gram145_left_eq box27034_2_gram145_right_eq box27034_2_gram146_checked box27034_2_gram147_checked

def box27034_2_gram141 : Tree 12 := .split 1 0xb410 0 6 (86682027774670) box27034_2_gram142 box27034_2_gram145
private theorem box27034_2_gram141_checked : box27034_2_gram141.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram140_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram141_run box27034_2_gram141_left_eq box27034_2_gram141_right_eq box27034_2_gram142_checked box27034_2_gram145_checked

private def box27034_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram140_right.bind (run row27034Orientation.signs 1 0xb310))).map Grid.toRows)
private def box27034_2_gram148_run0 : Option (Grid 12) := box27034_2_gram148_run0Rows.map Grid.ofRows
private theorem box27034_2_gram148_run0_eq : (box27034_2_gram140_right.bind (run row27034Orientation.signs 1 0xb310)) = box27034_2_gram148_run0 := by decide +kernel

private theorem box27034_2_gram148_run : box27034_2_gram140_right.bind (run row27034Orientation.signs 1 0xb310) = box27034_2_gram148_run0 :=
  box27034_2_gram148_run0_eq

private def box27034_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram148_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram148_left : Option (Grid 12) := box27034_2_gram148_leftRows.map Grid.ofRows
private theorem box27034_2_gram148_left_eq : splitChild? row27034Orientation.signs box27034_2_gram148_run0 0 0 0 6 (86682027774670) false = box27034_2_gram148_left := by decide +kernel

private def box27034_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram148_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram148_right : Option (Grid 12) := box27034_2_gram148_rightRows.map Grid.ofRows
private theorem box27034_2_gram148_right_eq : splitChild? row27034Orientation.signs box27034_2_gram148_run0 0 0 0 6 (86682027774670) true = box27034_2_gram148_right := by decide +kernel

private theorem box27034_2_gram149_run : box27034_2_gram148_left.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram148_left :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram148_left

private def box27034_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram148_left 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram149_left : Option (Grid 12) := box27034_2_gram149_leftRows.map Grid.ofRows
private theorem box27034_2_gram149_left_eq : splitChild? row27034Orientation.signs box27034_2_gram148_left 0 0 4 6 (-181253358242384) false = box27034_2_gram149_left := by decide +kernel

private def box27034_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram148_left 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram149_right : Option (Grid 12) := box27034_2_gram149_rightRows.map Grid.ofRows
private theorem box27034_2_gram149_right_eq : splitChild? row27034Orientation.signs box27034_2_gram148_left 0 0 4 6 (-181253358242384) true = box27034_2_gram149_right := by decide +kernel

private def box27034_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram149_left.bind (run row27034Orientation.signs 3 0xb041b460b496))).map Grid.toRows)
private def box27034_2_gram150_run0 : Option (Grid 12) := box27034_2_gram150_run0Rows.map Grid.ofRows
private theorem box27034_2_gram150_run0_eq : (box27034_2_gram149_left.bind (run row27034Orientation.signs 3 0xb041b460b496)) = box27034_2_gram150_run0 := by decide +kernel

private theorem box27034_2_gram150_run : box27034_2_gram149_left.bind (run row27034Orientation.signs 3 0xb041b460b496) = box27034_2_gram150_run0 :=
  box27034_2_gram150_run0_eq

def box27034_2_gram150 : Tree 12 := .close 3 0xb041b460b496
private theorem box27034_2_gram150_checked : box27034_2_gram150.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram149_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram150_run (by decide +kernel)

private def box27034_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_2_gram151_run0 : Option (Grid 12) := box27034_2_gram151_run0Rows.map Grid.ofRows
private theorem box27034_2_gram151_run0_eq : (box27034_2_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_2_gram151_run0 := by decide +kernel

private theorem box27034_2_gram151_run : box27034_2_gram149_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_2_gram151_run0 :=
  box27034_2_gram151_run0_eq

def box27034_2_gram151 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_2_gram151_checked : box27034_2_gram151.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram151_run (by decide +kernel)

def box27034_2_gram149 : Tree 12 := .split 0 0x0 4 6 (-181253358242384) box27034_2_gram150 box27034_2_gram151
private theorem box27034_2_gram149_checked : box27034_2_gram149.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram149_run box27034_2_gram149_left_eq box27034_2_gram149_right_eq box27034_2_gram150_checked box27034_2_gram151_checked

private def box27034_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram148_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_2_gram152_run0 : Option (Grid 12) := box27034_2_gram152_run0Rows.map Grid.ofRows
private theorem box27034_2_gram152_run0_eq : (box27034_2_gram148_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_2_gram152_run0 := by decide +kernel

private theorem box27034_2_gram152_run : box27034_2_gram148_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_2_gram152_run0 :=
  box27034_2_gram152_run0_eq

private def box27034_2_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram152_run0 0 0 4 6 (-181253358242384) false).map Grid.toRows)
private def box27034_2_gram152_left : Option (Grid 12) := box27034_2_gram152_leftRows.map Grid.ofRows
private theorem box27034_2_gram152_left_eq : splitChild? row27034Orientation.signs box27034_2_gram152_run0 0 0 4 6 (-181253358242384) false = box27034_2_gram152_left := by decide +kernel

private def box27034_2_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram152_run0 0 0 4 6 (-181253358242384) true).map Grid.toRows)
private def box27034_2_gram152_right : Option (Grid 12) := box27034_2_gram152_rightRows.map Grid.ofRows
private theorem box27034_2_gram152_right_eq : splitChild? row27034Orientation.signs box27034_2_gram152_run0 0 0 4 6 (-181253358242384) true = box27034_2_gram152_right := by decide +kernel

private def box27034_2_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram152_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340))).map Grid.toRows)
private def box27034_2_gram153_run0 : Option (Grid 12) := box27034_2_gram153_run0Rows.map Grid.ofRows
private theorem box27034_2_gram153_run0_eq : (box27034_2_gram152_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340)) = box27034_2_gram153_run0 := by decide +kernel

private theorem box27034_2_gram153_run : box27034_2_gram152_left.bind (run row27034Orientation.signs 14 0x6094906490439062923132109364914321b0b140b496639493646340) = box27034_2_gram153_run0 :=
  box27034_2_gram153_run0_eq

def box27034_2_gram153 : Tree 12 := .close 14 0x6094906490439062923132109364914321b0b140b496639493646340
private theorem box27034_2_gram153_checked : box27034_2_gram153.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram152_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram153_run (by decide +kernel)

private def box27034_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram152_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_2_gram154_run0 : Option (Grid 12) := box27034_2_gram154_run0Rows.map Grid.ofRows
private theorem box27034_2_gram154_run0_eq : (box27034_2_gram152_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_2_gram154_run0 := by decide +kernel

private theorem box27034_2_gram154_run : box27034_2_gram152_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_2_gram154_run0 :=
  box27034_2_gram154_run0_eq

def box27034_2_gram154 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_2_gram154_checked : box27034_2_gram154.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram152_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram154_run (by decide +kernel)

def box27034_2_gram152 : Tree 12 := .split 1 0xb260 4 6 (-181253358242384) box27034_2_gram153 box27034_2_gram154
private theorem box27034_2_gram152_checked : box27034_2_gram152.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram148_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram152_run box27034_2_gram152_left_eq box27034_2_gram152_right_eq box27034_2_gram153_checked box27034_2_gram154_checked

def box27034_2_gram148 : Tree 12 := .split 1 0xb310 0 6 (86682027774670) box27034_2_gram149 box27034_2_gram152
private theorem box27034_2_gram148_checked : box27034_2_gram148.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram140_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram148_run box27034_2_gram148_left_eq box27034_2_gram148_right_eq box27034_2_gram149_checked box27034_2_gram152_checked

def box27034_2_gram140 : Tree 12 := .split 2 0xb4966394 0 11 (85661323501209) box27034_2_gram141 box27034_2_gram148
private theorem box27034_2_gram140_checked : box27034_2_gram140.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram139_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram140_run box27034_2_gram140_left_eq box27034_2_gram140_right_eq box27034_2_gram141_checked box27034_2_gram148_checked

private theorem box27034_2_gram155_run : box27034_2_gram139_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram139_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram139_right

private def box27034_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram139_right 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram155_left : Option (Grid 12) := box27034_2_gram155_leftRows.map Grid.ofRows
private theorem box27034_2_gram155_left_eq : splitChild? row27034Orientation.signs box27034_2_gram139_right 0 0 0 11 (85661323501209) false = box27034_2_gram155_left := by decide +kernel

private def box27034_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram139_right 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram155_right : Option (Grid 12) := box27034_2_gram155_rightRows.map Grid.ofRows
private theorem box27034_2_gram155_right_eq : splitChild? row27034Orientation.signs box27034_2_gram139_right 0 0 0 11 (85661323501209) true = box27034_2_gram155_right := by decide +kernel

private def box27034_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram155_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_2_gram156_run0 : Option (Grid 12) := box27034_2_gram156_run0Rows.map Grid.ofRows
private theorem box27034_2_gram156_run0_eq : (box27034_2_gram155_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_2_gram156_run0 := by decide +kernel

private theorem box27034_2_gram156_run : box27034_2_gram155_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_2_gram156_run0 :=
  box27034_2_gram156_run0_eq

private def box27034_2_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram156_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram156_left : Option (Grid 12) := box27034_2_gram156_leftRows.map Grid.ofRows
private theorem box27034_2_gram156_left_eq : splitChild? row27034Orientation.signs box27034_2_gram156_run0 0 0 0 6 (86682027774670) false = box27034_2_gram156_left := by decide +kernel

private def box27034_2_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram156_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram156_right : Option (Grid 12) := box27034_2_gram156_rightRows.map Grid.ofRows
private theorem box27034_2_gram156_right_eq : splitChild? row27034Orientation.signs box27034_2_gram156_run0 0 0 0 6 (86682027774670) true = box27034_2_gram156_right := by decide +kernel

private def box27034_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram156_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260))).map Grid.toRows)
private def box27034_2_gram157_run0 : Option (Grid 12) := box27034_2_gram157_run0Rows.map Grid.ofRows
private theorem box27034_2_gram157_run0_eq : (box27034_2_gram156_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260)) = box27034_2_gram157_run0 := by decide +kernel

private theorem box27034_2_gram157_run : box27034_2_gram156_left.bind (run row27034Orientation.signs 6 0x4296926464b042b0b460b260) = box27034_2_gram157_run0 :=
  box27034_2_gram157_run0_eq

def box27034_2_gram157 : Tree 12 := .close 6 0x4296926464b042b0b460b260
private theorem box27034_2_gram157_checked : box27034_2_gram157.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram156_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram157_run (by decide +kernel)

private def box27034_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram156_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120))).map Grid.toRows)
private def box27034_2_gram158_run0 : Option (Grid 12) := box27034_2_gram158_run0Rows.map Grid.ofRows
private theorem box27034_2_gram158_run0_eq : (box27034_2_gram156_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120)) = box27034_2_gram158_run0 := by decide +kernel

private theorem box27034_2_gram158_run : box27034_2_gram156_right.bind (run row27034Orientation.signs 5 0x631090b6b26061406120) = box27034_2_gram158_run0 :=
  box27034_2_gram158_run0_eq

private def box27034_2_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram158_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram158_left : Option (Grid 12) := box27034_2_gram158_leftRows.map Grid.ofRows
private theorem box27034_2_gram158_left_eq : splitChild? row27034Orientation.signs box27034_2_gram158_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram158_left := by decide +kernel

private def box27034_2_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram158_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram158_right : Option (Grid 12) := box27034_2_gram158_rightRows.map Grid.ofRows
private theorem box27034_2_gram158_right_eq : splitChild? row27034Orientation.signs box27034_2_gram158_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram158_right := by decide +kernel

private def box27034_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram158_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460))).map Grid.toRows)
private def box27034_2_gram159_run0 : Option (Grid 12) := box27034_2_gram159_run0Rows.map Grid.ofRows
private theorem box27034_2_gram159_run0_eq : (box27034_2_gram158_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460)) = box27034_2_gram159_run0 := by decide +kernel

private theorem box27034_2_gram159_run : box27034_2_gram158_left.bind (run row27034Orientation.signs 4 0x4296926442b0b460) = box27034_2_gram159_run0 :=
  box27034_2_gram159_run0_eq

def box27034_2_gram159 : Tree 12 := .close 4 0x4296926442b0b460
private theorem box27034_2_gram159_checked : box27034_2_gram159.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram158_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram159_run (by decide +kernel)

private def box27034_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram158_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340))).map Grid.toRows)
private def box27034_2_gram160_run0 : Option (Grid 12) := box27034_2_gram160_run0Rows.map Grid.ofRows
private theorem box27034_2_gram160_run0_eq : (box27034_2_gram158_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340)) = box27034_2_gram160_run0 := by decide +kernel

private theorem box27034_2_gram160_run : box27034_2_gram158_right.bind (run row27034Orientation.signs 6 0x30949364906464b0b4606340) = box27034_2_gram160_run0 :=
  box27034_2_gram160_run0_eq

def box27034_2_gram160 : Tree 12 := .close 6 0x30949364906464b0b4606340
private theorem box27034_2_gram160_checked : box27034_2_gram160.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram158_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram160_run (by decide +kernel)

def box27034_2_gram158 : Tree 12 := .split 5 0x631090b6b26061406120 4 6 (-133967693008528) box27034_2_gram159 box27034_2_gram160
private theorem box27034_2_gram158_checked : box27034_2_gram158.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram156_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram158_run box27034_2_gram158_left_eq box27034_2_gram158_right_eq box27034_2_gram159_checked box27034_2_gram160_checked

def box27034_2_gram156 : Tree 12 := .split 1 0xb410 0 6 (86682027774670) box27034_2_gram157 box27034_2_gram158
private theorem box27034_2_gram156_checked : box27034_2_gram156.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram155_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram156_run box27034_2_gram156_left_eq box27034_2_gram156_right_eq box27034_2_gram157_checked box27034_2_gram158_checked

private def box27034_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram155_right.bind (run row27034Orientation.signs 2 0xb140b310))).map Grid.toRows)
private def box27034_2_gram161_run0 : Option (Grid 12) := box27034_2_gram161_run0Rows.map Grid.ofRows
private theorem box27034_2_gram161_run0_eq : (box27034_2_gram155_right.bind (run row27034Orientation.signs 2 0xb140b310)) = box27034_2_gram161_run0 := by decide +kernel

private theorem box27034_2_gram161_run : box27034_2_gram155_right.bind (run row27034Orientation.signs 2 0xb140b310) = box27034_2_gram161_run0 :=
  box27034_2_gram161_run0_eq

private def box27034_2_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram161_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram161_left : Option (Grid 12) := box27034_2_gram161_leftRows.map Grid.ofRows
private theorem box27034_2_gram161_left_eq : splitChild? row27034Orientation.signs box27034_2_gram161_run0 0 0 0 6 (86682027774670) false = box27034_2_gram161_left := by decide +kernel

private def box27034_2_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram161_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram161_right : Option (Grid 12) := box27034_2_gram161_rightRows.map Grid.ofRows
private theorem box27034_2_gram161_right_eq : splitChild? row27034Orientation.signs box27034_2_gram161_run0 0 0 0 6 (86682027774670) true = box27034_2_gram161_right := by decide +kernel

private def box27034_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram161_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260))).map Grid.toRows)
private def box27034_2_gram162_run0 : Option (Grid 12) := box27034_2_gram162_run0Rows.map Grid.ofRows
private theorem box27034_2_gram162_run0_eq : (box27034_2_gram161_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260)) = box27034_2_gram162_run0 := by decide +kernel

private theorem box27034_2_gram162_run : box27034_2_gram161_left.bind (run row27034Orientation.signs 5 0x42b0423121b0b2604260) = box27034_2_gram162_run0 :=
  box27034_2_gram162_run0_eq

private def box27034_2_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram162_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram162_left : Option (Grid 12) := box27034_2_gram162_leftRows.map Grid.ofRows
private theorem box27034_2_gram162_left_eq : splitChild? row27034Orientation.signs box27034_2_gram162_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram162_left := by decide +kernel

private def box27034_2_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram162_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram162_right : Option (Grid 12) := box27034_2_gram162_rightRows.map Grid.ofRows
private theorem box27034_2_gram162_right_eq : splitChild? row27034Orientation.signs box27034_2_gram162_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram162_right := by decide +kernel

private def box27034_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram162_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260))).map Grid.toRows)
private def box27034_2_gram163_run0 : Option (Grid 12) := box27034_2_gram163_run0Rows.map Grid.ofRows
private theorem box27034_2_gram163_run0_eq : (box27034_2_gram162_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260)) = box27034_2_gram163_run0 := by decide +kernel

private theorem box27034_2_gram163_run : box27034_2_gram162_left.bind (run row27034Orientation.signs 4 0x642042b6b4964260) = box27034_2_gram163_run0 :=
  box27034_2_gram163_run0_eq

def box27034_2_gram163 : Tree 12 := .close 4 0x642042b6b4964260
private theorem box27034_2_gram163_checked : box27034_2_gram163.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram162_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram163_run (by decide +kernel)

private def box27034_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_2_gram164_run0 : Option (Grid 12) := box27034_2_gram164_run0Rows.map Grid.ofRows
private theorem box27034_2_gram164_run0_eq : (box27034_2_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_2_gram164_run0 := by decide +kernel

private theorem box27034_2_gram164_run : box27034_2_gram162_right.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_2_gram164_run0 :=
  box27034_2_gram164_run0_eq

def box27034_2_gram164 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_2_gram164_checked : box27034_2_gram164.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram162_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram164_run (by decide +kernel)

def box27034_2_gram162 : Tree 12 := .split 5 0x42b0423121b0b2604260 4 6 (-133967693008528) box27034_2_gram163 box27034_2_gram164
private theorem box27034_2_gram162_checked : box27034_2_gram162.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram161_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram162_run box27034_2_gram162_left_eq box27034_2_gram162_right_eq box27034_2_gram163_checked box27034_2_gram164_checked

private def box27034_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram161_right.bind (run row27034Orientation.signs 3 0x631061406120))).map Grid.toRows)
private def box27034_2_gram165_run0 : Option (Grid 12) := box27034_2_gram165_run0Rows.map Grid.ofRows
private theorem box27034_2_gram165_run0_eq : (box27034_2_gram161_right.bind (run row27034Orientation.signs 3 0x631061406120)) = box27034_2_gram165_run0 := by decide +kernel

private theorem box27034_2_gram165_run : box27034_2_gram161_right.bind (run row27034Orientation.signs 3 0x631061406120) = box27034_2_gram165_run0 :=
  box27034_2_gram165_run0_eq

private def box27034_2_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram165_run0 0 0 4 6 (-133967693008528) false).map Grid.toRows)
private def box27034_2_gram165_left : Option (Grid 12) := box27034_2_gram165_leftRows.map Grid.ofRows
private theorem box27034_2_gram165_left_eq : splitChild? row27034Orientation.signs box27034_2_gram165_run0 0 0 4 6 (-133967693008528) false = box27034_2_gram165_left := by decide +kernel

private def box27034_2_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram165_run0 0 0 4 6 (-133967693008528) true).map Grid.toRows)
private def box27034_2_gram165_right : Option (Grid 12) := box27034_2_gram165_rightRows.map Grid.ofRows
private theorem box27034_2_gram165_right_eq : splitChild? row27034Orientation.signs box27034_2_gram165_run0 0 0 4 6 (-133967693008528) true = box27034_2_gram165_right := by decide +kernel

private def box27034_2_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram165_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394))).map Grid.toRows)
private def box27034_2_gram166_run0 : Option (Grid 12) := box27034_2_gram166_run0Rows.map Grid.ofRows
private theorem box27034_2_gram166_run0_eq : (box27034_2_gram165_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394)) = box27034_2_gram166_run0 := by decide +kernel

private theorem box27034_2_gram166_run : box27034_2_gram165_left.bind (run row27034Orientation.signs 5 0xb064b4636340b4966394) = box27034_2_gram166_run0 :=
  box27034_2_gram166_run0_eq

def box27034_2_gram166 : Tree 12 := .close 5 0xb064b4636340b4966394
private theorem box27034_2_gram166_checked : box27034_2_gram166.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram165_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram166_run (by decide +kernel)

private def box27034_2_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram165_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_2_gram167_run0 : Option (Grid 12) := box27034_2_gram167_run0Rows.map Grid.ofRows
private theorem box27034_2_gram167_run0_eq : (box27034_2_gram165_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_2_gram167_run0 := by decide +kernel

private theorem box27034_2_gram167_run : box27034_2_gram165_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_2_gram167_run0 :=
  box27034_2_gram167_run0_eq

def box27034_2_gram167 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_2_gram167_checked : box27034_2_gram167.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram165_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram167_run (by decide +kernel)

def box27034_2_gram165 : Tree 12 := .split 3 0x631061406120 4 6 (-133967693008528) box27034_2_gram166 box27034_2_gram167
private theorem box27034_2_gram165_checked : box27034_2_gram165.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram161_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram165_run box27034_2_gram165_left_eq box27034_2_gram165_right_eq box27034_2_gram166_checked box27034_2_gram167_checked

def box27034_2_gram161 : Tree 12 := .split 2 0xb140b310 0 6 (86682027774670) box27034_2_gram162 box27034_2_gram165
private theorem box27034_2_gram161_checked : box27034_2_gram161.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram161_run box27034_2_gram161_left_eq box27034_2_gram161_right_eq box27034_2_gram162_checked box27034_2_gram165_checked

def box27034_2_gram155 : Tree 12 := .split 0 0x0 0 11 (85661323501209) box27034_2_gram156 box27034_2_gram161
private theorem box27034_2_gram155_checked : box27034_2_gram155.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram139_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram155_run box27034_2_gram155_left_eq box27034_2_gram155_right_eq box27034_2_gram156_checked box27034_2_gram161_checked

def box27034_2_gram139 : Tree 12 := .split 0 0x0 4 6 (-157610525625456) box27034_2_gram140 box27034_2_gram155
private theorem box27034_2_gram139_checked : box27034_2_gram139.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram119_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram139_run box27034_2_gram139_left_eq box27034_2_gram139_right_eq box27034_2_gram140_checked box27034_2_gram155_checked

def box27034_2_gram119 : Tree 12 := .split 0 0x0 0 6 (63039195157742) box27034_2_gram120 box27034_2_gram139
private theorem box27034_2_gram119_checked : box27034_2_gram119.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram119_run box27034_2_gram119_left_eq box27034_2_gram119_right_eq box27034_2_gram120_checked box27034_2_gram139_checked

def box27034_2_gram99 : Tree 12 := .split 2 0xb4966394 0 11 (61814350029589) box27034_2_gram100 box27034_2_gram119
private theorem box27034_2_gram99_checked : box27034_2_gram99.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram98_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram99_run box27034_2_gram99_left_eq box27034_2_gram99_right_eq box27034_2_gram100_checked box27034_2_gram119_checked

private theorem box27034_2_gram168_run : box27034_2_gram98_right.bind (run row27034Orientation.signs 0 0x0) = box27034_2_gram98_right :=
  run_from_zero row27034Orientation.signs 0 box27034_2_gram98_right

private def box27034_2_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram98_right 0 0 0 11 (61814350029589) false).map Grid.toRows)
private def box27034_2_gram168_left : Option (Grid 12) := box27034_2_gram168_leftRows.map Grid.ofRows
private theorem box27034_2_gram168_left_eq : splitChild? row27034Orientation.signs box27034_2_gram98_right 0 0 0 11 (61814350029589) false = box27034_2_gram168_left := by decide +kernel

private def box27034_2_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram98_right 0 0 0 11 (61814350029589) true).map Grid.toRows)
private def box27034_2_gram168_right : Option (Grid 12) := box27034_2_gram168_rightRows.map Grid.ofRows
private theorem box27034_2_gram168_right_eq : splitChild? row27034Orientation.signs box27034_2_gram98_right 0 0 0 11 (61814350029589) true = box27034_2_gram168_right := by decide +kernel

private def box27034_2_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram168_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_2_gram169_run0 : Option (Grid 12) := box27034_2_gram169_run0Rows.map Grid.ofRows
private theorem box27034_2_gram169_run0_eq : (box27034_2_gram168_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_2_gram169_run0 := by decide +kernel

private theorem box27034_2_gram169_run : box27034_2_gram168_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_2_gram169_run0 :=
  box27034_2_gram169_run0_eq

private def box27034_2_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram169_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram169_left : Option (Grid 12) := box27034_2_gram169_leftRows.map Grid.ofRows
private theorem box27034_2_gram169_left_eq : splitChild? row27034Orientation.signs box27034_2_gram169_run0 0 0 0 6 (63039195157742) false = box27034_2_gram169_left := by decide +kernel

private def box27034_2_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram169_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram169_right : Option (Grid 12) := box27034_2_gram169_rightRows.map Grid.ofRows
private theorem box27034_2_gram169_right_eq : splitChild? row27034Orientation.signs box27034_2_gram169_run0 0 0 0 6 (63039195157742) true = box27034_2_gram169_right := by decide +kernel

private def box27034_2_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram169_left.bind (run row27034Orientation.signs 17 0x40b55463506165b064b0b460b41050b1b16061406143634063106143634061406320))).map Grid.toRows)
private def box27034_2_gram170_run0 : Option (Grid 12) := box27034_2_gram170_run0Rows.map Grid.ofRows
private theorem box27034_2_gram170_run0_eq : (box27034_2_gram169_left.bind (run row27034Orientation.signs 17 0x40b55463506165b064b0b460b41050b1b16061406143634063106143634061406320)) = box27034_2_gram170_run0 := by decide +kernel

private theorem box27034_2_gram170_run : box27034_2_gram169_left.bind (run row27034Orientation.signs 17 0x40b55463506165b064b0b460b41050b1b16061406143634063106143634061406320) = box27034_2_gram170_run0 :=
  box27034_2_gram170_run0_eq

def box27034_2_gram170 : Tree 12 := .close 17 0x40b55463506165b064b0b460b41050b1b16061406143634063106143634061406320
private theorem box27034_2_gram170_checked : box27034_2_gram170.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram169_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram170_run (by decide +kernel)

private def box27034_2_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram169_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_2_gram171_run0 : Option (Grid 12) := box27034_2_gram171_run0Rows.map Grid.ofRows
private theorem box27034_2_gram171_run0_eq : (box27034_2_gram169_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_2_gram171_run0 := by decide +kernel

private theorem box27034_2_gram171_run : box27034_2_gram169_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_2_gram171_run0 :=
  box27034_2_gram171_run0_eq

private def box27034_2_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram171_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram171_left : Option (Grid 12) := box27034_2_gram171_leftRows.map Grid.ofRows
private theorem box27034_2_gram171_left_eq : splitChild? row27034Orientation.signs box27034_2_gram171_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram171_left := by decide +kernel

private def box27034_2_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram171_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram171_right : Option (Grid 12) := box27034_2_gram171_rightRows.map Grid.ofRows
private theorem box27034_2_gram171_right_eq : splitChild? row27034Orientation.signs box27034_2_gram171_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram171_right := by decide +kernel

private def box27034_2_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram171_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_2_gram172_run0 : Option (Grid 12) := box27034_2_gram172_run0Rows.map Grid.ofRows
private theorem box27034_2_gram172_run0_eq : (box27034_2_gram171_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_2_gram172_run0 := by decide +kernel

private theorem box27034_2_gram172_run : box27034_2_gram171_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_2_gram172_run0 :=
  box27034_2_gram172_run0_eq

private def box27034_2_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram172_run0 0 0 0 11 (37967376557969) false).map Grid.toRows)
private def box27034_2_gram172_left : Option (Grid 12) := box27034_2_gram172_leftRows.map Grid.ofRows
private theorem box27034_2_gram172_left_eq : splitChild? row27034Orientation.signs box27034_2_gram172_run0 0 0 0 11 (37967376557969) false = box27034_2_gram172_left := by decide +kernel

private def box27034_2_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram172_run0 0 0 0 11 (37967376557969) true).map Grid.toRows)
private def box27034_2_gram172_right : Option (Grid 12) := box27034_2_gram172_rightRows.map Grid.ofRows
private theorem box27034_2_gram172_right_eq : splitChild? row27034Orientation.signs box27034_2_gram172_run0 0 0 0 11 (37967376557969) true = box27034_2_gram172_right := by decide +kernel

private def box27034_2_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram172_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410))).map Grid.toRows)
private def box27034_2_gram173_run0 : Option (Grid 12) := box27034_2_gram173_run0Rows.map Grid.ofRows
private theorem box27034_2_gram173_run0_eq : (box27034_2_gram172_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410)) = box27034_2_gram173_run0 := by decide +kernel

private theorem box27034_2_gram173_run : box27034_2_gram172_left.bind (run row27034Orientation.signs 10 0x6420429692b332b0b340b96442b0b460b260b410) = box27034_2_gram173_run0 :=
  box27034_2_gram173_run0_eq

def box27034_2_gram173 : Tree 12 := .close 10 0x6420429692b332b0b340b96442b0b460b260b410
private theorem box27034_2_gram173_checked : box27034_2_gram173.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram172_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram173_run (by decide +kernel)

private def box27034_2_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram172_right.bind (run row27034Orientation.signs 6 0x40b550b1b140b460b430b410))).map Grid.toRows)
private def box27034_2_gram174_run0 : Option (Grid 12) := box27034_2_gram174_run0Rows.map Grid.ofRows
private theorem box27034_2_gram174_run0_eq : (box27034_2_gram172_right.bind (run row27034Orientation.signs 6 0x40b550b1b140b460b430b410)) = box27034_2_gram174_run0 := by decide +kernel

private theorem box27034_2_gram174_run : box27034_2_gram172_right.bind (run row27034Orientation.signs 6 0x40b550b1b140b460b430b410) = box27034_2_gram174_run0 :=
  box27034_2_gram174_run0_eq

def box27034_2_gram174 : Tree 12 := .close 6 0x40b550b1b140b460b430b410
private theorem box27034_2_gram174_checked : box27034_2_gram174.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram172_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram174_run (by decide +kernel)

def box27034_2_gram172 : Tree 12 := .split 2 0x93646340 0 11 (37967376557969) box27034_2_gram173 box27034_2_gram174
private theorem box27034_2_gram172_checked : box27034_2_gram172.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram171_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram172_run box27034_2_gram172_left_eq box27034_2_gram172_right_eq box27034_2_gram173_checked box27034_2_gram174_checked

private def box27034_2_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram171_right.bind (run row27034Orientation.signs 10 0x53b0b34050b4b0435061b4606140b46361436340))).map Grid.toRows)
private def box27034_2_gram175_run0 : Option (Grid 12) := box27034_2_gram175_run0Rows.map Grid.ofRows
private theorem box27034_2_gram175_run0_eq : (box27034_2_gram171_right.bind (run row27034Orientation.signs 10 0x53b0b34050b4b0435061b4606140b46361436340)) = box27034_2_gram175_run0 := by decide +kernel

private theorem box27034_2_gram175_run : box27034_2_gram171_right.bind (run row27034Orientation.signs 10 0x53b0b34050b4b0435061b4606140b46361436340) = box27034_2_gram175_run0 :=
  box27034_2_gram175_run0_eq

def box27034_2_gram175 : Tree 12 := .close 10 0x53b0b34050b4b0435061b4606140b46361436340
private theorem box27034_2_gram175_checked : box27034_2_gram175.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram171_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram175_run (by decide +kernel)

def box27034_2_gram171 : Tree 12 := .split 1 0x6320 4 6 (-63039195157743) box27034_2_gram172 box27034_2_gram175
private theorem box27034_2_gram171_checked : box27034_2_gram171.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram169_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram171_run box27034_2_gram171_left_eq box27034_2_gram171_right_eq box27034_2_gram172_checked box27034_2_gram175_checked

def box27034_2_gram169 : Tree 12 := .split 2 0xb430b310 0 6 (63039195157742) box27034_2_gram170 box27034_2_gram171
private theorem box27034_2_gram169_checked : box27034_2_gram169.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram168_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram169_run box27034_2_gram169_left_eq box27034_2_gram169_right_eq box27034_2_gram170_checked box27034_2_gram171_checked

private def box27034_2_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram168_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_2_gram176_run0 : Option (Grid 12) := box27034_2_gram176_run0Rows.map Grid.ofRows
private theorem box27034_2_gram176_run0_eq : (box27034_2_gram168_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_2_gram176_run0 := by decide +kernel

private theorem box27034_2_gram176_run : box27034_2_gram168_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_2_gram176_run0 :=
  box27034_2_gram176_run0_eq

private def box27034_2_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram176_run0 0 0 0 6 (63039195157742) false).map Grid.toRows)
private def box27034_2_gram176_left : Option (Grid 12) := box27034_2_gram176_leftRows.map Grid.ofRows
private theorem box27034_2_gram176_left_eq : splitChild? row27034Orientation.signs box27034_2_gram176_run0 0 0 0 6 (63039195157742) false = box27034_2_gram176_left := by decide +kernel

private def box27034_2_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram176_run0 0 0 0 6 (63039195157742) true).map Grid.toRows)
private def box27034_2_gram176_right : Option (Grid 12) := box27034_2_gram176_rightRows.map Grid.ofRows
private theorem box27034_2_gram176_right_eq : splitChild? row27034Orientation.signs box27034_2_gram176_run0 0 0 0 6 (63039195157742) true = box27034_2_gram176_right := by decide +kernel

private def box27034_2_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram176_left.bind (run row27034Orientation.signs 17 0xb054b043504154b0b460506164b06140b463614363406310614365b061b063406320))).map Grid.toRows)
private def box27034_2_gram177_run0 : Option (Grid 12) := box27034_2_gram177_run0Rows.map Grid.ofRows
private theorem box27034_2_gram177_run0_eq : (box27034_2_gram176_left.bind (run row27034Orientation.signs 17 0xb054b043504154b0b460506164b06140b463614363406310614365b061b063406320)) = box27034_2_gram177_run0 := by decide +kernel

private theorem box27034_2_gram177_run : box27034_2_gram176_left.bind (run row27034Orientation.signs 17 0xb054b043504154b0b460506164b06140b463614363406310614365b061b063406320) = box27034_2_gram177_run0 :=
  box27034_2_gram177_run0_eq

def box27034_2_gram177 : Tree 12 := .close 17 0xb054b043504154b0b460506164b06140b463614363406310614365b061b063406320
private theorem box27034_2_gram177_checked : box27034_2_gram177.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram176_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram177_run (by decide +kernel)

private def box27034_2_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram176_right.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_2_gram178_run0 : Option (Grid 12) := box27034_2_gram178_run0Rows.map Grid.ofRows
private theorem box27034_2_gram178_run0_eq : (box27034_2_gram176_right.bind (run row27034Orientation.signs 1 0x6320)) = box27034_2_gram178_run0 := by decide +kernel

private theorem box27034_2_gram178_run : box27034_2_gram176_right.bind (run row27034Orientation.signs 1 0x6320) = box27034_2_gram178_run0 :=
  box27034_2_gram178_run0_eq

private def box27034_2_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram178_run0 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box27034_2_gram178_left : Option (Grid 12) := box27034_2_gram178_leftRows.map Grid.ofRows
private theorem box27034_2_gram178_left_eq : splitChild? row27034Orientation.signs box27034_2_gram178_run0 0 0 4 6 (-63039195157743) false = box27034_2_gram178_left := by decide +kernel

private def box27034_2_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram178_run0 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box27034_2_gram178_right : Option (Grid 12) := box27034_2_gram178_rightRows.map Grid.ofRows
private theorem box27034_2_gram178_right_eq : splitChild? row27034Orientation.signs box27034_2_gram178_run0 0 0 4 6 (-63039195157743) true = box27034_2_gram178_right := by decide +kernel

private def box27034_2_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram178_left.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_2_gram179_run0 : Option (Grid 12) := box27034_2_gram179_run0Rows.map Grid.ofRows
private theorem box27034_2_gram179_run0_eq : (box27034_2_gram178_left.bind (run row27034Orientation.signs 1 0x6340)) = box27034_2_gram179_run0 := by decide +kernel

private theorem box27034_2_gram179_run : box27034_2_gram178_left.bind (run row27034Orientation.signs 1 0x6340) = box27034_2_gram179_run0 :=
  box27034_2_gram179_run0_eq

private def box27034_2_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram179_run0 0 0 0 11 (85661323501209) false).map Grid.toRows)
private def box27034_2_gram179_left : Option (Grid 12) := box27034_2_gram179_leftRows.map Grid.ofRows
private theorem box27034_2_gram179_left_eq : splitChild? row27034Orientation.signs box27034_2_gram179_run0 0 0 0 11 (85661323501209) false = box27034_2_gram179_left := by decide +kernel

private def box27034_2_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram179_run0 0 0 0 11 (85661323501209) true).map Grid.toRows)
private def box27034_2_gram179_right : Option (Grid 12) := box27034_2_gram179_rightRows.map Grid.ofRows
private theorem box27034_2_gram179_right_eq : splitChild? row27034Orientation.signs box27034_2_gram179_run0 0 0 0 11 (85661323501209) true = box27034_2_gram179_right := by decide +kernel

private def box27034_2_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram179_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130))).map Grid.toRows)
private def box27034_2_gram180_run0 : Option (Grid 12) := box27034_2_gram180_run0Rows.map Grid.ofRows
private theorem box27034_2_gram180_run0_eq : (box27034_2_gram179_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130)) = box27034_2_gram180_run0 := by decide +kernel

private theorem box27034_2_gram180_run : box27034_2_gram179_left.bind (run row27034Orientation.signs 4 0x614361b0b430b130) = box27034_2_gram180_run0 :=
  box27034_2_gram180_run0_eq

private def box27034_2_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram180_run0 0 0 0 6 (86682027774670) false).map Grid.toRows)
private def box27034_2_gram180_left : Option (Grid 12) := box27034_2_gram180_leftRows.map Grid.ofRows
private theorem box27034_2_gram180_left_eq : splitChild? row27034Orientation.signs box27034_2_gram180_run0 0 0 0 6 (86682027774670) false = box27034_2_gram180_left := by decide +kernel

private def box27034_2_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_2_gram180_run0 0 0 0 6 (86682027774670) true).map Grid.toRows)
private def box27034_2_gram180_right : Option (Grid 12) := box27034_2_gram180_rightRows.map Grid.ofRows
private theorem box27034_2_gram180_right_eq : splitChild? row27034Orientation.signs box27034_2_gram180_run0 0 0 0 6 (86682027774670) true = box27034_2_gram180_right := by decide +kernel

private def box27034_2_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram180_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310))).map Grid.toRows)
private def box27034_2_gram181_run0 : Option (Grid 12) := box27034_2_gram181_run0Rows.map Grid.ofRows
private theorem box27034_2_gram181_run0_eq : (box27034_2_gram180_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310)) = box27034_2_gram181_run0 := by decide +kernel

private theorem box27034_2_gram181_run : box27034_2_gram180_left.bind (run row27034Orientation.signs 11 0xb45154b0b460b160b1406140b064b463614363406310) = box27034_2_gram181_run0 :=
  box27034_2_gram181_run0_eq

def box27034_2_gram181 : Tree 12 := .close 11 0xb45154b0b460b160b1406140b064b463614363406310
private theorem box27034_2_gram181_checked : box27034_2_gram181.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram180_left = true :=
  Tree.checkToFrom_close_eq box27034_2_gram181_run (by decide +kernel)

private def box27034_2_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram180_right.bind (run row27034Orientation.signs 13 0xb054b043504354b154b0b460b1606140b4636143634063106120))).map Grid.toRows)
private def box27034_2_gram182_run0 : Option (Grid 12) := box27034_2_gram182_run0Rows.map Grid.ofRows
private theorem box27034_2_gram182_run0_eq : (box27034_2_gram180_right.bind (run row27034Orientation.signs 13 0xb054b043504354b154b0b460b1606140b4636143634063106120)) = box27034_2_gram182_run0 := by decide +kernel

private theorem box27034_2_gram182_run : box27034_2_gram180_right.bind (run row27034Orientation.signs 13 0xb054b043504354b154b0b460b1606140b4636143634063106120) = box27034_2_gram182_run0 :=
  box27034_2_gram182_run0_eq

def box27034_2_gram182 : Tree 12 := .close 13 0xb054b043504354b154b0b460b1606140b4636143634063106120
private theorem box27034_2_gram182_checked : box27034_2_gram182.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram180_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram182_run (by decide +kernel)

def box27034_2_gram180 : Tree 12 := .split 4 0x614361b0b430b130 0 6 (86682027774670) box27034_2_gram181 box27034_2_gram182
private theorem box27034_2_gram180_checked : box27034_2_gram180.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram179_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram180_run box27034_2_gram180_left_eq box27034_2_gram180_right_eq box27034_2_gram181_checked box27034_2_gram182_checked

private def box27034_2_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram179_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b310))).map Grid.toRows)
private def box27034_2_gram183_run0 : Option (Grid 12) := box27034_2_gram183_run0Rows.map Grid.ofRows
private theorem box27034_2_gram183_run0_eq : (box27034_2_gram179_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b310)) = box27034_2_gram183_run0 := by decide +kernel

private theorem box27034_2_gram183_run : box27034_2_gram179_right.bind (run row27034Orientation.signs 14 0xb064b463634063106143631061436320321061b021b0b260b430b310) = box27034_2_gram183_run0 :=
  box27034_2_gram183_run0_eq

def box27034_2_gram183 : Tree 12 := .close 14 0xb064b463634063106143631061436320321061b021b0b260b430b310
private theorem box27034_2_gram183_checked : box27034_2_gram183.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram179_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram183_run (by decide +kernel)

def box27034_2_gram179 : Tree 12 := .split 1 0x6340 0 11 (85661323501209) box27034_2_gram180 box27034_2_gram183
private theorem box27034_2_gram179_checked : box27034_2_gram179.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram178_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram179_run box27034_2_gram179_left_eq box27034_2_gram179_right_eq box27034_2_gram180_checked box27034_2_gram183_checked

private def box27034_2_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_2_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340))).map Grid.toRows)
private def box27034_2_gram184_run0 : Option (Grid 12) := box27034_2_gram184_run0Rows.map Grid.ofRows
private theorem box27034_2_gram184_run0_eq : (box27034_2_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340)) = box27034_2_gram184_run0 := by decide +kernel

private theorem box27034_2_gram184_run : box27034_2_gram178_right.bind (run row27034Orientation.signs 3 0xb463b4606340) = box27034_2_gram184_run0 :=
  box27034_2_gram184_run0_eq

def box27034_2_gram184 : Tree 12 := .close 3 0xb463b4606340
private theorem box27034_2_gram184_checked : box27034_2_gram184.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram178_right = true :=
  Tree.checkToFrom_close_eq box27034_2_gram184_run (by decide +kernel)

def box27034_2_gram178 : Tree 12 := .split 1 0x6320 4 6 (-63039195157743) box27034_2_gram179 box27034_2_gram184
private theorem box27034_2_gram178_checked : box27034_2_gram178.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram176_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram178_run box27034_2_gram178_left_eq box27034_2_gram178_right_eq box27034_2_gram179_checked box27034_2_gram184_checked

def box27034_2_gram176 : Tree 12 := .split 2 0xb430b310 0 6 (63039195157742) box27034_2_gram177 box27034_2_gram178
private theorem box27034_2_gram176_checked : box27034_2_gram176.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram168_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram176_run box27034_2_gram176_left_eq box27034_2_gram176_right_eq box27034_2_gram177_checked box27034_2_gram178_checked

def box27034_2_gram168 : Tree 12 := .split 0 0x0 0 11 (61814350029589) box27034_2_gram169 box27034_2_gram176
private theorem box27034_2_gram168_checked : box27034_2_gram168.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram98_right = true :=
  Tree.checkToFrom_split_eq box27034_2_gram168_run box27034_2_gram168_left_eq box27034_2_gram168_right_eq box27034_2_gram169_checked box27034_2_gram176_checked

def box27034_2_gram98 : Tree 12 := .split 0 0x0 4 6 (-110324860391599) box27034_2_gram99 box27034_2_gram168
theorem box27034_2_gram98_checked : box27034_2_gram98.checkToFrom row27034Orientation.signs (fun _ => false) box27034_2_gram97_left = true :=
  Tree.checkToFrom_split_eq box27034_2_gram98_run box27034_2_gram98_left_eq box27034_2_gram98_right_eq box27034_2_gram99_checked box27034_2_gram168_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
