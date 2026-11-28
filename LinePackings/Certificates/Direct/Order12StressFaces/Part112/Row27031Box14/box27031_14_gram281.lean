module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box14.Bounds

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_14_gram281_run : box27031_14_gram203_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram203_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram203_right

private def box27031_14_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram203_right 0 0 0 10 (-69947537724179) false).map Grid.toRows)
private def box27031_14_gram281_left : Option (Grid 12) := box27031_14_gram281_leftRows.map Grid.ofRows
private theorem box27031_14_gram281_left_eq : splitChild? row27031Orientation.signs box27031_14_gram203_right 0 0 0 10 (-69947537724179) false = box27031_14_gram281_left := by decide +kernel

private def box27031_14_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram203_right 0 0 0 10 (-69947537724179) true).map Grid.toRows)
private def box27031_14_gram281_right : Option (Grid 12) := box27031_14_gram281_rightRows.map Grid.ofRows
private theorem box27031_14_gram281_right_eq : splitChild? row27031Orientation.signs box27031_14_gram203_right 0 0 0 10 (-69947537724179) true = box27031_14_gram281_right := by decide +kernel

private theorem box27031_14_gram282_run : box27031_14_gram281_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram281_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram281_left

private def box27031_14_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram281_left 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram282_left : Option (Grid 12) := box27031_14_gram282_leftRows.map Grid.ofRows
private theorem box27031_14_gram282_left_eq : splitChild? row27031Orientation.signs box27031_14_gram281_left 0 0 0 7 (164191656871557) false = box27031_14_gram282_left := by decide +kernel

private def box27031_14_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram281_left 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram282_right : Option (Grid 12) := box27031_14_gram282_rightRows.map Grid.ofRows
private theorem box27031_14_gram282_right_eq : splitChild? row27031Orientation.signs box27031_14_gram281_left 0 0 0 7 (164191656871557) true = box27031_14_gram282_right := by decide +kernel

private theorem box27031_14_gram283_run : box27031_14_gram282_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram282_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram282_left

private def box27031_14_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram282_left 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram283_left : Option (Grid 12) := box27031_14_gram283_leftRows.map Grid.ofRows
private theorem box27031_14_gram283_left_eq : splitChild? row27031Orientation.signs box27031_14_gram282_left 0 0 4 7 (-73916127129659) false = box27031_14_gram283_left := by decide +kernel

private def box27031_14_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram282_left 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram283_right : Option (Grid 12) := box27031_14_gram283_rightRows.map Grid.ofRows
private theorem box27031_14_gram283_right_eq : splitChild? row27031Orientation.signs box27031_14_gram282_left 0 0 4 7 (-73916127129659) true = box27031_14_gram283_right := by decide +kernel

private def box27031_14_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram283_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_14_gram284_run0 : Option (Grid 12) := box27031_14_gram284_run0Rows.map Grid.ofRows
private theorem box27031_14_gram284_run0_eq : (box27031_14_gram283_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_14_gram284_run0 := by decide +kernel

private theorem box27031_14_gram284_run : box27031_14_gram283_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_14_gram284_run0 :=
  box27031_14_gram284_run0_eq

private def box27031_14_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram284_run0 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram284_left : Option (Grid 12) := box27031_14_gram284_leftRows.map Grid.ofRows
private theorem box27031_14_gram284_left_eq : splitChild? row27031Orientation.signs box27031_14_gram284_run0 0 0 0 10 (-93177851727234) false = box27031_14_gram284_left := by decide +kernel

private def box27031_14_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram284_run0 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram284_right : Option (Grid 12) := box27031_14_gram284_rightRows.map Grid.ofRows
private theorem box27031_14_gram284_right_eq : splitChild? row27031Orientation.signs box27031_14_gram284_run0 0 0 0 10 (-93177851727234) true = box27031_14_gram284_right := by decide +kernel

private def box27031_14_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram284_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_14_gram285_run0 : Option (Grid 12) := box27031_14_gram285_run0Rows.map Grid.ofRows
private theorem box27031_14_gram285_run0_eq : (box27031_14_gram284_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_14_gram285_run0 := by decide +kernel

private theorem box27031_14_gram285_run : box27031_14_gram284_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_14_gram285_run0 :=
  box27031_14_gram285_run0_eq

private def box27031_14_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram285_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram285_left : Option (Grid 12) := box27031_14_gram285_leftRows.map Grid.ofRows
private theorem box27031_14_gram285_left_eq : splitChild? row27031Orientation.signs box27031_14_gram285_run0 0 0 0 7 (141622774436082) false = box27031_14_gram285_left := by decide +kernel

private def box27031_14_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram285_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram285_right : Option (Grid 12) := box27031_14_gram285_rightRows.map Grid.ofRows
private theorem box27031_14_gram285_right_eq : splitChild? row27031Orientation.signs box27031_14_gram285_run0 0 0 0 7 (141622774436082) true = box27031_14_gram285_right := by decide +kernel

private def box27031_14_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram285_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_14_gram286_run0 : Option (Grid 12) := box27031_14_gram286_run0Rows.map Grid.ofRows
private theorem box27031_14_gram286_run0_eq : (box27031_14_gram285_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_14_gram286_run0 := by decide +kernel

private theorem box27031_14_gram286_run : box27031_14_gram285_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_14_gram286_run0 :=
  box27031_14_gram286_run0_eq

def box27031_14_gram286 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_14_gram286_checked : box27031_14_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram285_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram286_run (by decide +kernel)

private def box27031_14_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram285_right.bind (run row27031Orientation.signs 20 0xa094a974907292a1a971a04174a0a470a1302130a32090a7a9749174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_14_gram287_run0 : Option (Grid 12) := box27031_14_gram287_run0Rows.map Grid.ofRows
private theorem box27031_14_gram287_run0_eq : (box27031_14_gram285_right.bind (run row27031Orientation.signs 20 0xa094a974907292a1a971a04174a0a470a1302130a32090a7a9749174a47132a0a270714071307320)) = box27031_14_gram287_run0 := by decide +kernel

private theorem box27031_14_gram287_run : box27031_14_gram285_right.bind (run row27031Orientation.signs 20 0xa094a974907292a1a971a04174a0a470a1302130a32090a7a9749174a47132a0a270714071307320) = box27031_14_gram287_run0 :=
  box27031_14_gram287_run0_eq

def box27031_14_gram287 : Tree 12 := .close 20 0xa094a974907292a1a971a04174a0a470a1302130a32090a7a9749174a47132a0a270714071307320
private theorem box27031_14_gram287_checked : box27031_14_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram285_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram287_run (by decide +kernel)

def box27031_14_gram285 : Tree 12 := .split 3 0xa430a130a410 0 7 (141622774436082) box27031_14_gram286 box27031_14_gram287
private theorem box27031_14_gram285_checked : box27031_14_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram284_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram285_run box27031_14_gram285_left_eq box27031_14_gram285_right_eq box27031_14_gram286_checked box27031_14_gram287_checked

private def box27031_14_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram284_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_14_gram288_run0 : Option (Grid 12) := box27031_14_gram288_run0Rows.map Grid.ofRows
private theorem box27031_14_gram288_run0_eq : (box27031_14_gram284_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_14_gram288_run0 := by decide +kernel

private theorem box27031_14_gram288_run : box27031_14_gram284_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_14_gram288_run0 :=
  box27031_14_gram288_run0_eq

private def box27031_14_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram288_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram288_left : Option (Grid 12) := box27031_14_gram288_leftRows.map Grid.ofRows
private theorem box27031_14_gram288_left_eq : splitChild? row27031Orientation.signs box27031_14_gram288_run0 0 0 0 7 (141622774436082) false = box27031_14_gram288_left := by decide +kernel

private def box27031_14_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram288_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram288_right : Option (Grid 12) := box27031_14_gram288_rightRows.map Grid.ofRows
private theorem box27031_14_gram288_right_eq : splitChild? row27031Orientation.signs box27031_14_gram288_run0 0 0 0 7 (141622774436082) true = box27031_14_gram288_right := by decide +kernel

private def box27031_14_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram288_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_14_gram289_run0 : Option (Grid 12) := box27031_14_gram289_run0Rows.map Grid.ofRows
private theorem box27031_14_gram289_run0_eq : (box27031_14_gram288_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_14_gram289_run0 := by decide +kernel

private theorem box27031_14_gram289_run : box27031_14_gram288_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_14_gram289_run0 :=
  box27031_14_gram289_run0_eq

def box27031_14_gram289 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_14_gram289_checked : box27031_14_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram288_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram289_run (by decide +kernel)

private def box27031_14_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram288_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_14_gram290_run0 : Option (Grid 12) := box27031_14_gram290_run0Rows.map Grid.ofRows
private theorem box27031_14_gram290_run0_eq : (box27031_14_gram288_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320)) = box27031_14_gram290_run0 := by decide +kernel

private theorem box27031_14_gram290_run : box27031_14_gram288_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320) = box27031_14_gram290_run0 :=
  box27031_14_gram290_run0_eq

def box27031_14_gram290 : Tree 12 := .close 10 0x74204297927442a0a470a471a270714071307320
private theorem box27031_14_gram290_checked : box27031_14_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram288_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram290_run (by decide +kernel)

def box27031_14_gram288 : Tree 12 := .split 2 0xa130a410 0 7 (141622774436082) box27031_14_gram289 box27031_14_gram290
private theorem box27031_14_gram288_checked : box27031_14_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram284_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram288_run box27031_14_gram288_left_eq box27031_14_gram288_right_eq box27031_14_gram289_checked box27031_14_gram290_checked

def box27031_14_gram284 : Tree 12 := .split 1 0x7340 0 10 (-93177851727234) box27031_14_gram285 box27031_14_gram288
private theorem box27031_14_gram284_checked : box27031_14_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram283_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram284_run box27031_14_gram284_left_eq box27031_14_gram284_right_eq box27031_14_gram285_checked box27031_14_gram288_checked

private theorem box27031_14_gram291_run : box27031_14_gram283_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram283_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram283_right

private def box27031_14_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram283_right 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram291_left : Option (Grid 12) := box27031_14_gram291_leftRows.map Grid.ofRows
private theorem box27031_14_gram291_left_eq : splitChild? row27031Orientation.signs box27031_14_gram283_right 0 0 0 10 (-93177851727234) false = box27031_14_gram291_left := by decide +kernel

private def box27031_14_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram283_right 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram291_right : Option (Grid 12) := box27031_14_gram291_rightRows.map Grid.ofRows
private theorem box27031_14_gram291_right_eq : splitChild? row27031Orientation.signs box27031_14_gram283_right 0 0 0 10 (-93177851727234) true = box27031_14_gram291_right := by decide +kernel

private def box27031_14_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram291_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410))).map Grid.toRows)
private def box27031_14_gram292_run0 : Option (Grid 12) := box27031_14_gram292_run0Rows.map Grid.ofRows
private theorem box27031_14_gram292_run0_eq : (box27031_14_gram291_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410)) = box27031_14_gram292_run0 := by decide +kernel

private theorem box27031_14_gram292_run : box27031_14_gram291_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410) = box27031_14_gram292_run0 :=
  box27031_14_gram292_run0_eq

def box27031_14_gram292 : Tree 12 := .close 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410
private theorem box27031_14_gram292_checked : box27031_14_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram292_run (by decide +kernel)

private def box27031_14_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram291_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_14_gram293_run0 : Option (Grid 12) := box27031_14_gram293_run0Rows.map Grid.ofRows
private theorem box27031_14_gram293_run0_eq : (box27031_14_gram291_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_14_gram293_run0 := by decide +kernel

private theorem box27031_14_gram293_run : box27031_14_gram291_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_14_gram293_run0 :=
  box27031_14_gram293_run0_eq

private def box27031_14_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram293_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram293_left : Option (Grid 12) := box27031_14_gram293_leftRows.map Grid.ofRows
private theorem box27031_14_gram293_left_eq : splitChild? row27031Orientation.signs box27031_14_gram293_run0 0 0 0 7 (141622774436082) false = box27031_14_gram293_left := by decide +kernel

private def box27031_14_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram293_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram293_right : Option (Grid 12) := box27031_14_gram293_rightRows.map Grid.ofRows
private theorem box27031_14_gram293_right_eq : splitChild? row27031Orientation.signs box27031_14_gram293_run0 0 0 0 7 (141622774436082) true = box27031_14_gram293_right := by decide +kernel

private def box27031_14_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram293_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_14_gram294_run0 : Option (Grid 12) := box27031_14_gram294_run0Rows.map Grid.ofRows
private theorem box27031_14_gram294_run0_eq : (box27031_14_gram293_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_14_gram294_run0 := by decide +kernel

private theorem box27031_14_gram294_run : box27031_14_gram293_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_14_gram294_run0 :=
  box27031_14_gram294_run0_eq

def box27031_14_gram294 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_14_gram294_checked : box27031_14_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram293_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram294_run (by decide +kernel)

private def box27031_14_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram293_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320))).map Grid.toRows)
private def box27031_14_gram295_run0 : Option (Grid 12) := box27031_14_gram295_run0Rows.map Grid.ofRows
private theorem box27031_14_gram295_run0_eq : (box27031_14_gram293_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320)) = box27031_14_gram295_run0 := by decide +kernel

private theorem box27031_14_gram295_run : box27031_14_gram293_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320) = box27031_14_gram295_run0 :=
  box27031_14_gram295_run0_eq

def box27031_14_gram295 : Tree 12 := .close 5 0xa074a471714071307320
private theorem box27031_14_gram295_checked : box27031_14_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram293_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram295_run (by decide +kernel)

def box27031_14_gram293 : Tree 12 := .split 3 0xa430a130a410 0 7 (141622774436082) box27031_14_gram294 box27031_14_gram295
private theorem box27031_14_gram293_checked : box27031_14_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram291_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram293_run box27031_14_gram293_left_eq box27031_14_gram293_right_eq box27031_14_gram294_checked box27031_14_gram295_checked

def box27031_14_gram291 : Tree 12 := .split 0 0x0 0 10 (-93177851727234) box27031_14_gram292 box27031_14_gram293
private theorem box27031_14_gram291_checked : box27031_14_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram283_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram291_run box27031_14_gram291_left_eq box27031_14_gram291_right_eq box27031_14_gram292_checked box27031_14_gram293_checked

def box27031_14_gram283 : Tree 12 := .split 0 0x0 4 7 (-73916127129659) box27031_14_gram284 box27031_14_gram291
private theorem box27031_14_gram283_checked : box27031_14_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram282_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram283_run box27031_14_gram283_left_eq box27031_14_gram283_right_eq box27031_14_gram284_checked box27031_14_gram291_checked

private def box27031_14_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram282_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_14_gram296_run0 : Option (Grid 12) := box27031_14_gram296_run0Rows.map Grid.ofRows
private theorem box27031_14_gram296_run0_eq : (box27031_14_gram282_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_14_gram296_run0 := by decide +kernel

private theorem box27031_14_gram296_run : box27031_14_gram282_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_14_gram296_run0 :=
  box27031_14_gram296_run0_eq

private def box27031_14_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram296_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram296_left : Option (Grid 12) := box27031_14_gram296_leftRows.map Grid.ofRows
private theorem box27031_14_gram296_left_eq : splitChild? row27031Orientation.signs box27031_14_gram296_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram296_left := by decide +kernel

private def box27031_14_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram296_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram296_right : Option (Grid 12) := box27031_14_gram296_rightRows.map Grid.ofRows
private theorem box27031_14_gram296_right_eq : splitChild? row27031Orientation.signs box27031_14_gram296_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram296_right := by decide +kernel

private def box27031_14_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram296_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_14_gram297_run0 : Option (Grid 12) := box27031_14_gram297_run0Rows.map Grid.ofRows
private theorem box27031_14_gram297_run0_eq : (box27031_14_gram296_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_14_gram297_run0 := by decide +kernel

private theorem box27031_14_gram297_run : box27031_14_gram296_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_14_gram297_run0 :=
  box27031_14_gram297_run0_eq

private def box27031_14_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram297_run0 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram297_left : Option (Grid 12) := box27031_14_gram297_leftRows.map Grid.ofRows
private theorem box27031_14_gram297_left_eq : splitChild? row27031Orientation.signs box27031_14_gram297_run0 0 0 0 10 (-93177851727234) false = box27031_14_gram297_left := by decide +kernel

private def box27031_14_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram297_run0 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram297_right : Option (Grid 12) := box27031_14_gram297_rightRows.map Grid.ofRows
private theorem box27031_14_gram297_right_eq : splitChild? row27031Orientation.signs box27031_14_gram297_run0 0 0 0 10 (-93177851727234) true = box27031_14_gram297_right := by decide +kernel

private def box27031_14_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram297_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_14_gram298_run0 : Option (Grid 12) := box27031_14_gram298_run0Rows.map Grid.ofRows
private theorem box27031_14_gram298_run0_eq : (box27031_14_gram297_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_14_gram298_run0 := by decide +kernel

private theorem box27031_14_gram298_run : box27031_14_gram297_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_14_gram298_run0 :=
  box27031_14_gram298_run0_eq

private def box27031_14_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram298_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram298_left : Option (Grid 12) := box27031_14_gram298_leftRows.map Grid.ofRows
private theorem box27031_14_gram298_left_eq : splitChild? row27031Orientation.signs box27031_14_gram298_run0 0 0 0 7 (186760539307031) false = box27031_14_gram298_left := by decide +kernel

private def box27031_14_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram298_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram298_right : Option (Grid 12) := box27031_14_gram298_rightRows.map Grid.ofRows
private theorem box27031_14_gram298_right_eq : splitChild? row27031Orientation.signs box27031_14_gram298_run0 0 0 0 7 (186760539307031) true = box27031_14_gram298_right := by decide +kernel

private def box27031_14_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram298_left.bind (run row27031Orientation.signs 18 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130))).map Grid.toRows)
private def box27031_14_gram299_run0 : Option (Grid 12) := box27031_14_gram299_run0Rows.map Grid.ofRows
private theorem box27031_14_gram299_run0_eq : (box27031_14_gram298_left.bind (run row27031Orientation.signs 18 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130)) = box27031_14_gram299_run0 := by decide +kernel

private theorem box27031_14_gram299_run : box27031_14_gram298_left.bind (run row27031Orientation.signs 18 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130) = box27031_14_gram299_run0 :=
  box27031_14_gram299_run0_eq

def box27031_14_gram299 : Tree 12 := .close 18 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130
private theorem box27031_14_gram299_checked : box27031_14_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram298_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram299_run (by decide +kernel)

private def box27031_14_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram298_right.bind (run row27031Orientation.signs 7 0x213032a07130a320a27073407320))).map Grid.toRows)
private def box27031_14_gram300_run0 : Option (Grid 12) := box27031_14_gram300_run0Rows.map Grid.ofRows
private theorem box27031_14_gram300_run0_eq : (box27031_14_gram298_right.bind (run row27031Orientation.signs 7 0x213032a07130a320a27073407320)) = box27031_14_gram300_run0 := by decide +kernel

private theorem box27031_14_gram300_run : box27031_14_gram298_right.bind (run row27031Orientation.signs 7 0x213032a07130a320a27073407320) = box27031_14_gram300_run0 :=
  box27031_14_gram300_run0_eq

private def box27031_14_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram300_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram300_left : Option (Grid 12) := box27031_14_gram300_leftRows.map Grid.ofRows
private theorem box27031_14_gram300_left_eq : splitChild? row27031Orientation.signs box27031_14_gram300_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram300_left := by decide +kernel

private def box27031_14_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram300_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram300_right : Option (Grid 12) := box27031_14_gram300_rightRows.map Grid.ofRows
private theorem box27031_14_gram300_right_eq : splitChild? row27031Orientation.signs box27031_14_gram300_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram300_right := by decide +kernel

private def box27031_14_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram300_left.bind (run row27031Orientation.signs 14 0x4210429721439231423132a0a340a420429791749231719493749174))).map Grid.toRows)
private def box27031_14_gram301_run0 : Option (Grid 12) := box27031_14_gram301_run0Rows.map Grid.ofRows
private theorem box27031_14_gram301_run0_eq : (box27031_14_gram300_left.bind (run row27031Orientation.signs 14 0x4210429721439231423132a0a340a420429791749231719493749174)) = box27031_14_gram301_run0 := by decide +kernel

private theorem box27031_14_gram301_run : box27031_14_gram300_left.bind (run row27031Orientation.signs 14 0x4210429721439231423132a0a340a420429791749231719493749174) = box27031_14_gram301_run0 :=
  box27031_14_gram301_run0_eq

def box27031_14_gram301 : Tree 12 := .close 14 0x4210429721439231423132a0a340a420429791749231719493749174
private theorem box27031_14_gram301_checked : box27031_14_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram300_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram301_run (by decide +kernel)

private def box27031_14_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram300_right.bind (run row27031Orientation.signs 11 0x4297923142a021a0a470a430a13093749174a3707340))).map Grid.toRows)
private def box27031_14_gram302_run0 : Option (Grid 12) := box27031_14_gram302_run0Rows.map Grid.ofRows
private theorem box27031_14_gram302_run0_eq : (box27031_14_gram300_right.bind (run row27031Orientation.signs 11 0x4297923142a021a0a470a430a13093749174a3707340)) = box27031_14_gram302_run0 := by decide +kernel

private theorem box27031_14_gram302_run : box27031_14_gram300_right.bind (run row27031Orientation.signs 11 0x4297923142a021a0a470a430a13093749174a3707340) = box27031_14_gram302_run0 :=
  box27031_14_gram302_run0_eq

def box27031_14_gram302 : Tree 12 := .close 11 0x4297923142a021a0a470a430a13093749174a3707340
private theorem box27031_14_gram302_checked : box27031_14_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram300_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram302_run (by decide +kernel)

def box27031_14_gram300 : Tree 12 := .split 7 0x213032a07130a320a27073407320 4 7 (-96485009565134) box27031_14_gram301 box27031_14_gram302
private theorem box27031_14_gram300_checked : box27031_14_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram300_run box27031_14_gram300_left_eq box27031_14_gram300_right_eq box27031_14_gram301_checked box27031_14_gram302_checked

def box27031_14_gram298 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (186760539307031) box27031_14_gram299 box27031_14_gram300
private theorem box27031_14_gram298_checked : box27031_14_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram297_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram298_run box27031_14_gram298_left_eq box27031_14_gram298_right_eq box27031_14_gram299_checked box27031_14_gram300_checked

private def box27031_14_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram297_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310))).map Grid.toRows)
private def box27031_14_gram303_run0 : Option (Grid 12) := box27031_14_gram303_run0Rows.map Grid.ofRows
private theorem box27031_14_gram303_run0_eq : (box27031_14_gram297_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310)) = box27031_14_gram303_run0 := by decide +kernel

private theorem box27031_14_gram303_run : box27031_14_gram297_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310) = box27031_14_gram303_run0 :=
  box27031_14_gram303_run0_eq

private def box27031_14_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram303_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram303_left : Option (Grid 12) := box27031_14_gram303_leftRows.map Grid.ofRows
private theorem box27031_14_gram303_left_eq : splitChild? row27031Orientation.signs box27031_14_gram303_run0 0 0 0 7 (186760539307031) false = box27031_14_gram303_left := by decide +kernel

private def box27031_14_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram303_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram303_right : Option (Grid 12) := box27031_14_gram303_rightRows.map Grid.ofRows
private theorem box27031_14_gram303_right_eq : splitChild? row27031Orientation.signs box27031_14_gram303_run0 0 0 0 7 (186760539307031) true = box27031_14_gram303_right := by decide +kernel

private def box27031_14_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram303_left.bind (run row27031Orientation.signs 16 0x7420429792a1a971a140917442a0a4707140a4307130213032a0a370a2707340))).map Grid.toRows)
private def box27031_14_gram304_run0 : Option (Grid 12) := box27031_14_gram304_run0Rows.map Grid.ofRows
private theorem box27031_14_gram304_run0_eq : (box27031_14_gram303_left.bind (run row27031Orientation.signs 16 0x7420429792a1a971a140917442a0a4707140a4307130213032a0a370a2707340)) = box27031_14_gram304_run0 := by decide +kernel

private theorem box27031_14_gram304_run : box27031_14_gram303_left.bind (run row27031Orientation.signs 16 0x7420429792a1a971a140917442a0a4707140a4307130213032a0a370a2707340) = box27031_14_gram304_run0 :=
  box27031_14_gram304_run0_eq

def box27031_14_gram304 : Tree 12 := .close 16 0x7420429792a1a971a140917442a0a4707140a4307130213032a0a370a2707340
private theorem box27031_14_gram304_checked : box27031_14_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram303_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram304_run (by decide +kernel)

private def box27031_14_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram303_right.bind (run row27031Orientation.signs 8 0x713070a2a27070a242a0a27073407320))).map Grid.toRows)
private def box27031_14_gram305_run0 : Option (Grid 12) := box27031_14_gram305_run0Rows.map Grid.ofRows
private theorem box27031_14_gram305_run0_eq : (box27031_14_gram303_right.bind (run row27031Orientation.signs 8 0x713070a2a27070a242a0a27073407320)) = box27031_14_gram305_run0 := by decide +kernel

private theorem box27031_14_gram305_run : box27031_14_gram303_right.bind (run row27031Orientation.signs 8 0x713070a2a27070a242a0a27073407320) = box27031_14_gram305_run0 :=
  box27031_14_gram305_run0_eq

private def box27031_14_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram305_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram305_left : Option (Grid 12) := box27031_14_gram305_leftRows.map Grid.ofRows
private theorem box27031_14_gram305_left_eq : splitChild? row27031Orientation.signs box27031_14_gram305_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram305_left := by decide +kernel

private def box27031_14_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram305_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram305_right : Option (Grid 12) := box27031_14_gram305_rightRows.map Grid.ofRows
private theorem box27031_14_gram305_right_eq : splitChild? row27031Orientation.signs box27031_14_gram305_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram305_right := by decide +kernel

private def box27031_14_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram305_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270))).map Grid.toRows)
private def box27031_14_gram306_run0 : Option (Grid 12) := box27031_14_gram306_run0Rows.map Grid.ofRows
private theorem box27031_14_gram306_run0_eq : (box27031_14_gram305_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270)) = box27031_14_gram306_run0 := by decide +kernel

private theorem box27031_14_gram306_run : box27031_14_gram305_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270) = box27031_14_gram306_run0 :=
  box27031_14_gram306_run0_eq

def box27031_14_gram306 : Tree 12 := .close 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270
private theorem box27031_14_gram306_checked : box27031_14_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram305_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram306_run (by decide +kernel)

private def box27031_14_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram305_right.bind (run row27031Orientation.signs 15 0x4297923132a0a3402130a4204297937492749174a4714270327073407140))).map Grid.toRows)
private def box27031_14_gram307_run0 : Option (Grid 12) := box27031_14_gram307_run0Rows.map Grid.ofRows
private theorem box27031_14_gram307_run0_eq : (box27031_14_gram305_right.bind (run row27031Orientation.signs 15 0x4297923132a0a3402130a4204297937492749174a4714270327073407140)) = box27031_14_gram307_run0 := by decide +kernel

private theorem box27031_14_gram307_run : box27031_14_gram305_right.bind (run row27031Orientation.signs 15 0x4297923132a0a3402130a4204297937492749174a4714270327073407140) = box27031_14_gram307_run0 :=
  box27031_14_gram307_run0_eq

def box27031_14_gram307 : Tree 12 := .close 15 0x4297923132a0a3402130a4204297937492749174a4714270327073407140
private theorem box27031_14_gram307_checked : box27031_14_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram305_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram307_run (by decide +kernel)

def box27031_14_gram305 : Tree 12 := .split 8 0x713070a2a27070a242a0a27073407320 4 7 (-96485009565134) box27031_14_gram306 box27031_14_gram307
private theorem box27031_14_gram305_checked : box27031_14_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram305_run box27031_14_gram305_left_eq box27031_14_gram305_right_eq box27031_14_gram306_checked box27031_14_gram307_checked

def box27031_14_gram303 : Tree 12 := .split 5 0x423032a0a270a430a310 0 7 (186760539307031) box27031_14_gram304 box27031_14_gram305
private theorem box27031_14_gram303_checked : box27031_14_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram297_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram303_run box27031_14_gram303_left_eq box27031_14_gram303_right_eq box27031_14_gram304_checked box27031_14_gram305_checked

def box27031_14_gram297 : Tree 12 := .split 1 0x7340 0 10 (-93177851727234) box27031_14_gram298 box27031_14_gram303
private theorem box27031_14_gram297_checked : box27031_14_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram296_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram297_run box27031_14_gram297_left_eq box27031_14_gram297_right_eq box27031_14_gram298_checked box27031_14_gram303_checked

private theorem box27031_14_gram308_run : box27031_14_gram296_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram296_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram296_right

private def box27031_14_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram296_right 0 0 0 10 (-93177851727234) false).map Grid.toRows)
private def box27031_14_gram308_left : Option (Grid 12) := box27031_14_gram308_leftRows.map Grid.ofRows
private theorem box27031_14_gram308_left_eq : splitChild? row27031Orientation.signs box27031_14_gram296_right 0 0 0 10 (-93177851727234) false = box27031_14_gram308_left := by decide +kernel

private def box27031_14_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram296_right 0 0 0 10 (-93177851727234) true).map Grid.toRows)
private def box27031_14_gram308_right : Option (Grid 12) := box27031_14_gram308_rightRows.map Grid.ofRows
private theorem box27031_14_gram308_right_eq : splitChild? row27031Orientation.signs box27031_14_gram296_right 0 0 0 10 (-93177851727234) true = box27031_14_gram308_right := by decide +kernel

private def box27031_14_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_14_gram309_run0 : Option (Grid 12) := box27031_14_gram309_run0Rows.map Grid.ofRows
private theorem box27031_14_gram309_run0_eq : (box27031_14_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_14_gram309_run0 := by decide +kernel

private theorem box27031_14_gram309_run : box27031_14_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_14_gram309_run0 :=
  box27031_14_gram309_run0_eq

private def box27031_14_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram309_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram309_left : Option (Grid 12) := box27031_14_gram309_leftRows.map Grid.ofRows
private theorem box27031_14_gram309_left_eq : splitChild? row27031Orientation.signs box27031_14_gram309_run0 0 0 0 7 (186760539307031) false = box27031_14_gram309_left := by decide +kernel

private def box27031_14_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram309_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram309_right : Option (Grid 12) := box27031_14_gram309_rightRows.map Grid.ofRows
private theorem box27031_14_gram309_right_eq : splitChild? row27031Orientation.signs box27031_14_gram309_run0 0 0 0 7 (186760539307031) true = box27031_14_gram309_right := by decide +kernel

private def box27031_14_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_14_gram310_run0 : Option (Grid 12) := box27031_14_gram310_run0Rows.map Grid.ofRows
private theorem box27031_14_gram310_run0_eq : (box27031_14_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_14_gram310_run0 := by decide +kernel

private theorem box27031_14_gram310_run : box27031_14_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_14_gram310_run0 :=
  box27031_14_gram310_run0_eq

def box27031_14_gram310 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_14_gram310_checked : box27031_14_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram310_run (by decide +kernel)

private def box27031_14_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram309_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_14_gram311_run0 : Option (Grid 12) := box27031_14_gram311_run0Rows.map Grid.ofRows
private theorem box27031_14_gram311_run0_eq : (box27031_14_gram309_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320)) = box27031_14_gram311_run0 := by decide +kernel

private theorem box27031_14_gram311_run : box27031_14_gram309_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320) = box27031_14_gram311_run0 :=
  box27031_14_gram311_run0_eq

def box27031_14_gram311 : Tree 12 := .close 11 0x74204297927474a042a0a470a430a370a27073407320
private theorem box27031_14_gram311_checked : box27031_14_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram309_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram311_run (by decide +kernel)

def box27031_14_gram309 : Tree 12 := .split 2 0xa130a410 0 7 (186760539307031) box27031_14_gram310 box27031_14_gram311
private theorem box27031_14_gram309_checked : box27031_14_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram308_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram309_run box27031_14_gram309_left_eq box27031_14_gram309_right_eq box27031_14_gram310_checked box27031_14_gram311_checked

private def box27031_14_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_14_gram312_run0 : Option (Grid 12) := box27031_14_gram312_run0Rows.map Grid.ofRows
private theorem box27031_14_gram312_run0_eq : (box27031_14_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_14_gram312_run0 := by decide +kernel

private theorem box27031_14_gram312_run : box27031_14_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_14_gram312_run0 :=
  box27031_14_gram312_run0_eq

private def box27031_14_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram312_run0 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram312_left : Option (Grid 12) := box27031_14_gram312_leftRows.map Grid.ofRows
private theorem box27031_14_gram312_left_eq : splitChild? row27031Orientation.signs box27031_14_gram312_run0 0 0 0 7 (186760539307031) false = box27031_14_gram312_left := by decide +kernel

private def box27031_14_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram312_run0 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram312_right : Option (Grid 12) := box27031_14_gram312_rightRows.map Grid.ofRows
private theorem box27031_14_gram312_right_eq : splitChild? row27031Orientation.signs box27031_14_gram312_run0 0 0 0 7 (186760539307031) true = box27031_14_gram312_right := by decide +kernel

private def box27031_14_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_14_gram313_run0 : Option (Grid 12) := box27031_14_gram313_run0Rows.map Grid.ofRows
private theorem box27031_14_gram313_run0_eq : (box27031_14_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_14_gram313_run0 := by decide +kernel

private theorem box27031_14_gram313_run : box27031_14_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_14_gram313_run0 :=
  box27031_14_gram313_run0_eq

def box27031_14_gram313 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_14_gram313_checked : box27031_14_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram313_run (by decide +kernel)

private def box27031_14_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram312_right.bind (run row27031Orientation.signs 8 0x42a0a470a430a37070a2a27073407320))).map Grid.toRows)
private def box27031_14_gram314_run0 : Option (Grid 12) := box27031_14_gram314_run0Rows.map Grid.ofRows
private theorem box27031_14_gram314_run0_eq : (box27031_14_gram312_right.bind (run row27031Orientation.signs 8 0x42a0a470a430a37070a2a27073407320)) = box27031_14_gram314_run0 := by decide +kernel

private theorem box27031_14_gram314_run : box27031_14_gram312_right.bind (run row27031Orientation.signs 8 0x42a0a470a430a37070a2a27073407320) = box27031_14_gram314_run0 :=
  box27031_14_gram314_run0_eq

private def box27031_14_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram314_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box27031_14_gram314_left : Option (Grid 12) := box27031_14_gram314_leftRows.map Grid.ofRows
private theorem box27031_14_gram314_left_eq : splitChild? row27031Orientation.signs box27031_14_gram314_run0 0 0 4 7 (-51347244694185) false = box27031_14_gram314_left := by decide +kernel

private def box27031_14_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram314_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box27031_14_gram314_right : Option (Grid 12) := box27031_14_gram314_rightRows.map Grid.ofRows
private theorem box27031_14_gram314_right_eq : splitChild? row27031Orientation.signs box27031_14_gram314_run0 0 0 4 7 (-51347244694185) true = box27031_14_gram314_right := by decide +kernel

private def box27031_14_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram314_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_14_gram315_run0 : Option (Grid 12) := box27031_14_gram315_run0Rows.map Grid.ofRows
private theorem box27031_14_gram315_run0_eq : (box27031_14_gram314_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_14_gram315_run0 := by decide +kernel

private theorem box27031_14_gram315_run : box27031_14_gram314_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_14_gram315_run0 :=
  box27031_14_gram315_run0_eq

def box27031_14_gram315 : Tree 12 := .close 2 0x42979274
private theorem box27031_14_gram315_checked : box27031_14_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram314_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram315_run (by decide +kernel)

private def box27031_14_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram314_right.bind (run row27031Orientation.signs 4 0x7420429742a0a470))).map Grid.toRows)
private def box27031_14_gram316_run0 : Option (Grid 12) := box27031_14_gram316_run0Rows.map Grid.ofRows
private theorem box27031_14_gram316_run0_eq : (box27031_14_gram314_right.bind (run row27031Orientation.signs 4 0x7420429742a0a470)) = box27031_14_gram316_run0 := by decide +kernel

private theorem box27031_14_gram316_run : box27031_14_gram314_right.bind (run row27031Orientation.signs 4 0x7420429742a0a470) = box27031_14_gram316_run0 :=
  box27031_14_gram316_run0_eq

def box27031_14_gram316 : Tree 12 := .close 4 0x7420429742a0a470
private theorem box27031_14_gram316_checked : box27031_14_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram314_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram316_run (by decide +kernel)

def box27031_14_gram314 : Tree 12 := .split 8 0x42a0a470a430a37070a2a27073407320 4 7 (-51347244694185) box27031_14_gram315 box27031_14_gram316
private theorem box27031_14_gram314_checked : box27031_14_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram312_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram314_run box27031_14_gram314_left_eq box27031_14_gram314_right_eq box27031_14_gram315_checked box27031_14_gram316_checked

def box27031_14_gram312 : Tree 12 := .split 2 0xa130a410 0 7 (186760539307031) box27031_14_gram313 box27031_14_gram314
private theorem box27031_14_gram312_checked : box27031_14_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram308_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram312_run box27031_14_gram312_left_eq box27031_14_gram312_right_eq box27031_14_gram313_checked box27031_14_gram314_checked

def box27031_14_gram308 : Tree 12 := .split 0 0x0 0 10 (-93177851727234) box27031_14_gram309 box27031_14_gram312
private theorem box27031_14_gram308_checked : box27031_14_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram296_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram308_run box27031_14_gram308_left_eq box27031_14_gram308_right_eq box27031_14_gram309_checked box27031_14_gram312_checked

def box27031_14_gram296 : Tree 12 := .split 1 0x7320 4 7 (-73916127129659) box27031_14_gram297 box27031_14_gram308
private theorem box27031_14_gram296_checked : box27031_14_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram282_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram296_run box27031_14_gram296_left_eq box27031_14_gram296_right_eq box27031_14_gram297_checked box27031_14_gram308_checked

def box27031_14_gram282 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box27031_14_gram283 box27031_14_gram296
private theorem box27031_14_gram282_checked : box27031_14_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram281_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram282_run box27031_14_gram282_left_eq box27031_14_gram282_right_eq box27031_14_gram283_checked box27031_14_gram296_checked

private theorem box27031_14_gram317_run : box27031_14_gram281_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram281_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram281_right

private def box27031_14_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram281_right 0 0 0 7 (164191656871557) false).map Grid.toRows)
private def box27031_14_gram317_left : Option (Grid 12) := box27031_14_gram317_leftRows.map Grid.ofRows
private theorem box27031_14_gram317_left_eq : splitChild? row27031Orientation.signs box27031_14_gram281_right 0 0 0 7 (164191656871557) false = box27031_14_gram317_left := by decide +kernel

private def box27031_14_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram281_right 0 0 0 7 (164191656871557) true).map Grid.toRows)
private def box27031_14_gram317_right : Option (Grid 12) := box27031_14_gram317_rightRows.map Grid.ofRows
private theorem box27031_14_gram317_right_eq : splitChild? row27031Orientation.signs box27031_14_gram281_right 0 0 0 7 (164191656871557) true = box27031_14_gram317_right := by decide +kernel

private theorem box27031_14_gram318_run : box27031_14_gram317_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram317_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram317_left

private def box27031_14_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram317_left 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram318_left : Option (Grid 12) := box27031_14_gram318_leftRows.map Grid.ofRows
private theorem box27031_14_gram318_left_eq : splitChild? row27031Orientation.signs box27031_14_gram317_left 0 0 4 7 (-73916127129659) false = box27031_14_gram318_left := by decide +kernel

private def box27031_14_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram317_left 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram318_right : Option (Grid 12) := box27031_14_gram318_rightRows.map Grid.ofRows
private theorem box27031_14_gram318_right_eq : splitChild? row27031Orientation.signs box27031_14_gram317_left 0 0 4 7 (-73916127129659) true = box27031_14_gram318_right := by decide +kernel

private def box27031_14_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram318_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_14_gram319_run0 : Option (Grid 12) := box27031_14_gram319_run0Rows.map Grid.ofRows
private theorem box27031_14_gram319_run0_eq : (box27031_14_gram318_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_14_gram319_run0 := by decide +kernel

private theorem box27031_14_gram319_run : box27031_14_gram318_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_14_gram319_run0 :=
  box27031_14_gram319_run0_eq

private def box27031_14_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram319_run0 0 0 0 10 (-46717223721125) false).map Grid.toRows)
private def box27031_14_gram319_left : Option (Grid 12) := box27031_14_gram319_leftRows.map Grid.ofRows
private theorem box27031_14_gram319_left_eq : splitChild? row27031Orientation.signs box27031_14_gram319_run0 0 0 0 10 (-46717223721125) false = box27031_14_gram319_left := by decide +kernel

private def box27031_14_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram319_run0 0 0 0 10 (-46717223721125) true).map Grid.toRows)
private def box27031_14_gram319_right : Option (Grid 12) := box27031_14_gram319_rightRows.map Grid.ofRows
private theorem box27031_14_gram319_right_eq : splitChild? row27031Orientation.signs box27031_14_gram319_run0 0 0 0 10 (-46717223721125) true = box27031_14_gram319_right := by decide +kernel

private def box27031_14_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram319_left.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_14_gram320_run0 : Option (Grid 12) := box27031_14_gram320_run0Rows.map Grid.ofRows
private theorem box27031_14_gram320_run0_eq : (box27031_14_gram319_left.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_14_gram320_run0 := by decide +kernel

private theorem box27031_14_gram320_run : box27031_14_gram319_left.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_14_gram320_run0 :=
  box27031_14_gram320_run0_eq

private def box27031_14_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram320_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram320_left : Option (Grid 12) := box27031_14_gram320_leftRows.map Grid.ofRows
private theorem box27031_14_gram320_left_eq : splitChild? row27031Orientation.signs box27031_14_gram320_run0 0 0 0 7 (141622774436082) false = box27031_14_gram320_left := by decide +kernel

private def box27031_14_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram320_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram320_right : Option (Grid 12) := box27031_14_gram320_rightRows.map Grid.ofRows
private theorem box27031_14_gram320_right_eq : splitChild? row27031Orientation.signs box27031_14_gram320_run0 0 0 0 7 (141622774436082) true = box27031_14_gram320_right := by decide +kernel

private def box27031_14_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_14_gram321_run0 : Option (Grid 12) := box27031_14_gram321_run0Rows.map Grid.ofRows
private theorem box27031_14_gram321_run0_eq : (box27031_14_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_14_gram321_run0 := by decide +kernel

private theorem box27031_14_gram321_run : box27031_14_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_14_gram321_run0 :=
  box27031_14_gram321_run0_eq

def box27031_14_gram321 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_14_gram321_checked : box27031_14_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram320_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram321_run (by decide +kernel)

private def box27031_14_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram320_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_14_gram322_run0 : Option (Grid 12) := box27031_14_gram322_run0Rows.map Grid.ofRows
private theorem box27031_14_gram322_run0_eq : (box27031_14_gram320_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_14_gram322_run0 := by decide +kernel

private theorem box27031_14_gram322_run : box27031_14_gram320_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_14_gram322_run0 :=
  box27031_14_gram322_run0_eq

def box27031_14_gram322 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_14_gram322_checked : box27031_14_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram320_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram322_run (by decide +kernel)

def box27031_14_gram320 : Tree 12 := .split 2 0xa430a410 0 7 (141622774436082) box27031_14_gram321 box27031_14_gram322
private theorem box27031_14_gram320_checked : box27031_14_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram319_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram320_run box27031_14_gram320_left_eq box27031_14_gram320_right_eq box27031_14_gram321_checked box27031_14_gram322_checked

private def box27031_14_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram319_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_14_gram323_run0 : Option (Grid 12) := box27031_14_gram323_run0Rows.map Grid.ofRows
private theorem box27031_14_gram323_run0_eq : (box27031_14_gram319_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_14_gram323_run0 := by decide +kernel

private theorem box27031_14_gram323_run : box27031_14_gram319_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_14_gram323_run0 :=
  box27031_14_gram323_run0_eq

private def box27031_14_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram323_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram323_left : Option (Grid 12) := box27031_14_gram323_leftRows.map Grid.ofRows
private theorem box27031_14_gram323_left_eq : splitChild? row27031Orientation.signs box27031_14_gram323_run0 0 0 0 7 (141622774436082) false = box27031_14_gram323_left := by decide +kernel

private def box27031_14_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram323_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram323_right : Option (Grid 12) := box27031_14_gram323_rightRows.map Grid.ofRows
private theorem box27031_14_gram323_right_eq : splitChild? row27031Orientation.signs box27031_14_gram323_run0 0 0 0 7 (141622774436082) true = box27031_14_gram323_right := by decide +kernel

private def box27031_14_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram323_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130))).map Grid.toRows)
private def box27031_14_gram324_run0 : Option (Grid 12) := box27031_14_gram324_run0Rows.map Grid.ofRows
private theorem box27031_14_gram324_run0_eq : (box27031_14_gram323_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130)) = box27031_14_gram324_run0 := by decide +kernel

private theorem box27031_14_gram324_run : box27031_14_gram323_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130) = box27031_14_gram324_run0 :=
  box27031_14_gram324_run0_eq

def box27031_14_gram324 : Tree 12 := .close 11 0x429792a1a97121a0a140917442a0a470a27071407130
private theorem box27031_14_gram324_checked : box27031_14_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram323_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram324_run (by decide +kernel)

private def box27031_14_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram323_right.bind (run row27031Orientation.signs 9 0x72407420429792744297927442a0a470a270))).map Grid.toRows)
private def box27031_14_gram325_run0 : Option (Grid 12) := box27031_14_gram325_run0Rows.map Grid.ofRows
private theorem box27031_14_gram325_run0_eq : (box27031_14_gram323_right.bind (run row27031Orientation.signs 9 0x72407420429792744297927442a0a470a270)) = box27031_14_gram325_run0 := by decide +kernel

private theorem box27031_14_gram325_run : box27031_14_gram323_right.bind (run row27031Orientation.signs 9 0x72407420429792744297927442a0a470a270) = box27031_14_gram325_run0 :=
  box27031_14_gram325_run0_eq

def box27031_14_gram325 : Tree 12 := .close 9 0x72407420429792744297927442a0a470a270
private theorem box27031_14_gram325_checked : box27031_14_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram323_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram325_run (by decide +kernel)

def box27031_14_gram323 : Tree 12 := .split 1 0xa430 0 7 (141622774436082) box27031_14_gram324 box27031_14_gram325
private theorem box27031_14_gram323_checked : box27031_14_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram319_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram323_run box27031_14_gram323_left_eq box27031_14_gram323_right_eq box27031_14_gram324_checked box27031_14_gram325_checked

def box27031_14_gram319 : Tree 12 := .split 1 0x7340 0 10 (-46717223721125) box27031_14_gram320 box27031_14_gram323
private theorem box27031_14_gram319_checked : box27031_14_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram318_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram319_run box27031_14_gram319_left_eq box27031_14_gram319_right_eq box27031_14_gram320_checked box27031_14_gram323_checked

private theorem box27031_14_gram326_run : box27031_14_gram318_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram318_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram318_right

private def box27031_14_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram318_right 0 0 0 10 (-46717223721125) false).map Grid.toRows)
private def box27031_14_gram326_left : Option (Grid 12) := box27031_14_gram326_leftRows.map Grid.ofRows
private theorem box27031_14_gram326_left_eq : splitChild? row27031Orientation.signs box27031_14_gram318_right 0 0 0 10 (-46717223721125) false = box27031_14_gram326_left := by decide +kernel

private def box27031_14_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram318_right 0 0 0 10 (-46717223721125) true).map Grid.toRows)
private def box27031_14_gram326_right : Option (Grid 12) := box27031_14_gram326_rightRows.map Grid.ofRows
private theorem box27031_14_gram326_right_eq : splitChild? row27031Orientation.signs box27031_14_gram318_right 0 0 0 10 (-46717223721125) true = box27031_14_gram326_right := by decide +kernel

private def box27031_14_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram326_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_14_gram327_run0 : Option (Grid 12) := box27031_14_gram327_run0Rows.map Grid.ofRows
private theorem box27031_14_gram327_run0_eq : (box27031_14_gram326_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_14_gram327_run0 := by decide +kernel

private theorem box27031_14_gram327_run : box27031_14_gram326_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_14_gram327_run0 :=
  box27031_14_gram327_run0_eq

private def box27031_14_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram327_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram327_left : Option (Grid 12) := box27031_14_gram327_leftRows.map Grid.ofRows
private theorem box27031_14_gram327_left_eq : splitChild? row27031Orientation.signs box27031_14_gram327_run0 0 0 0 7 (141622774436082) false = box27031_14_gram327_left := by decide +kernel

private def box27031_14_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram327_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram327_right : Option (Grid 12) := box27031_14_gram327_rightRows.map Grid.ofRows
private theorem box27031_14_gram327_right_eq : splitChild? row27031Orientation.signs box27031_14_gram327_run0 0 0 0 7 (141622774436082) true = box27031_14_gram327_right := by decide +kernel

private def box27031_14_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram327_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270))).map Grid.toRows)
private def box27031_14_gram328_run0 : Option (Grid 12) := box27031_14_gram328_run0Rows.map Grid.ofRows
private theorem box27031_14_gram328_run0_eq : (box27031_14_gram327_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270)) = box27031_14_gram328_run0 := by decide +kernel

private theorem box27031_14_gram328_run : box27031_14_gram327_left.bind (run row27031Orientation.signs 6 0x4297927474a042a0a470a270) = box27031_14_gram328_run0 :=
  box27031_14_gram328_run0_eq

def box27031_14_gram328 : Tree 12 := .close 6 0x4297927474a042a0a470a270
private theorem box27031_14_gram328_checked : box27031_14_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram327_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram328_run (by decide +kernel)

private def box27031_14_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram327_right.bind (run row27031Orientation.signs 24 0xa094a9749074907292a174a0a480a9749174804384a021a0a14080a374a0a470a3707340a4717341a270714071307320))).map Grid.toRows)
private def box27031_14_gram329_run0 : Option (Grid 12) := box27031_14_gram329_run0Rows.map Grid.ofRows
private theorem box27031_14_gram329_run0_eq : (box27031_14_gram327_right.bind (run row27031Orientation.signs 24 0xa094a9749074907292a174a0a480a9749174804384a021a0a14080a374a0a470a3707340a4717341a270714071307320)) = box27031_14_gram329_run0 := by decide +kernel

private theorem box27031_14_gram329_run : box27031_14_gram327_right.bind (run row27031Orientation.signs 24 0xa094a9749074907292a174a0a480a9749174804384a021a0a14080a374a0a470a3707340a4717341a270714071307320) = box27031_14_gram329_run0 :=
  box27031_14_gram329_run0_eq

def box27031_14_gram329 : Tree 12 := .close 24 0xa094a9749074907292a174a0a480a9749174804384a021a0a14080a374a0a470a3707340a4717341a270714071307320
private theorem box27031_14_gram329_checked : box27031_14_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram327_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram329_run (by decide +kernel)

def box27031_14_gram327 : Tree 12 := .split 3 0xa430a130a410 0 7 (141622774436082) box27031_14_gram328 box27031_14_gram329
private theorem box27031_14_gram327_checked : box27031_14_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram326_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram327_run box27031_14_gram327_left_eq box27031_14_gram327_right_eq box27031_14_gram328_checked box27031_14_gram329_checked

private def box27031_14_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram326_right.bind (run row27031Orientation.signs 4 0x80a3a430a410a310))).map Grid.toRows)
private def box27031_14_gram330_run0 : Option (Grid 12) := box27031_14_gram330_run0Rows.map Grid.ofRows
private theorem box27031_14_gram330_run0_eq : (box27031_14_gram326_right.bind (run row27031Orientation.signs 4 0x80a3a430a410a310)) = box27031_14_gram330_run0 := by decide +kernel

private theorem box27031_14_gram330_run : box27031_14_gram326_right.bind (run row27031Orientation.signs 4 0x80a3a430a410a310) = box27031_14_gram330_run0 :=
  box27031_14_gram330_run0_eq

private def box27031_14_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram330_run0 0 0 0 7 (141622774436082) false).map Grid.toRows)
private def box27031_14_gram330_left : Option (Grid 12) := box27031_14_gram330_leftRows.map Grid.ofRows
private theorem box27031_14_gram330_left_eq : splitChild? row27031Orientation.signs box27031_14_gram330_run0 0 0 0 7 (141622774436082) false = box27031_14_gram330_left := by decide +kernel

private def box27031_14_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram330_run0 0 0 0 7 (141622774436082) true).map Grid.toRows)
private def box27031_14_gram330_right : Option (Grid 12) := box27031_14_gram330_rightRows.map Grid.ofRows
private theorem box27031_14_gram330_right_eq : splitChild? row27031Orientation.signs box27031_14_gram330_run0 0 0 0 7 (141622774436082) true = box27031_14_gram330_right := by decide +kernel

private def box27031_14_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram330_left.bind (run row27031Orientation.signs 21 0x908490749843907284a074a0a4808074807387a17340a14093749274734187a042a0a470a27071407130))).map Grid.toRows)
private def box27031_14_gram331_run0 : Option (Grid 12) := box27031_14_gram331_run0Rows.map Grid.ofRows
private theorem box27031_14_gram331_run0_eq : (box27031_14_gram330_left.bind (run row27031Orientation.signs 21 0x908490749843907284a074a0a4808074807387a17340a14093749274734187a042a0a470a27071407130)) = box27031_14_gram331_run0 := by decide +kernel

private theorem box27031_14_gram331_run : box27031_14_gram330_left.bind (run row27031Orientation.signs 21 0x908490749843907284a074a0a4808074807387a17340a14093749274734187a042a0a470a27071407130) = box27031_14_gram331_run0 :=
  box27031_14_gram331_run0_eq

def box27031_14_gram331 : Tree 12 := .close 21 0x908490749843907284a074a0a4808074807387a17340a14093749274734187a042a0a470a27071407130
private theorem box27031_14_gram331_checked : box27031_14_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram331_run (by decide +kernel)

private def box27031_14_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram330_right.bind (run row27031Orientation.signs 21 0x3194918098408143804398a084a0a480a94090a7a974a483804384a080a39072a340927442a0a470a270))).map Grid.toRows)
private def box27031_14_gram332_run0 : Option (Grid 12) := box27031_14_gram332_run0Rows.map Grid.ofRows
private theorem box27031_14_gram332_run0_eq : (box27031_14_gram330_right.bind (run row27031Orientation.signs 21 0x3194918098408143804398a084a0a480a94090a7a974a483804384a080a39072a340927442a0a470a270)) = box27031_14_gram332_run0 := by decide +kernel

private theorem box27031_14_gram332_run : box27031_14_gram330_right.bind (run row27031Orientation.signs 21 0x3194918098408143804398a084a0a480a94090a7a974a483804384a080a39072a340927442a0a470a270) = box27031_14_gram332_run0 :=
  box27031_14_gram332_run0_eq

def box27031_14_gram332 : Tree 12 := .close 21 0x3194918098408143804398a084a0a480a94090a7a974a483804384a080a39072a340927442a0a470a270
private theorem box27031_14_gram332_checked : box27031_14_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram332_run (by decide +kernel)

def box27031_14_gram330 : Tree 12 := .split 4 0x80a3a430a410a310 0 7 (141622774436082) box27031_14_gram331 box27031_14_gram332
private theorem box27031_14_gram330_checked : box27031_14_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram326_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram330_run box27031_14_gram330_left_eq box27031_14_gram330_right_eq box27031_14_gram331_checked box27031_14_gram332_checked

def box27031_14_gram326 : Tree 12 := .split 0 0x0 0 10 (-46717223721125) box27031_14_gram327 box27031_14_gram330
private theorem box27031_14_gram326_checked : box27031_14_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram318_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram326_run box27031_14_gram326_left_eq box27031_14_gram326_right_eq box27031_14_gram327_checked box27031_14_gram330_checked

def box27031_14_gram318 : Tree 12 := .split 0 0x0 4 7 (-73916127129659) box27031_14_gram319 box27031_14_gram326
private theorem box27031_14_gram318_checked : box27031_14_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram317_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram318_run box27031_14_gram318_left_eq box27031_14_gram318_right_eq box27031_14_gram319_checked box27031_14_gram326_checked

private def box27031_14_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram317_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_14_gram333_run0 : Option (Grid 12) := box27031_14_gram333_run0Rows.map Grid.ofRows
private theorem box27031_14_gram333_run0_eq : (box27031_14_gram317_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_14_gram333_run0 := by decide +kernel

private theorem box27031_14_gram333_run : box27031_14_gram317_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_14_gram333_run0 :=
  box27031_14_gram333_run0_eq

private def box27031_14_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_run0 0 0 4 7 (-73916127129659) false).map Grid.toRows)
private def box27031_14_gram333_left : Option (Grid 12) := box27031_14_gram333_leftRows.map Grid.ofRows
private theorem box27031_14_gram333_left_eq : splitChild? row27031Orientation.signs box27031_14_gram333_run0 0 0 4 7 (-73916127129659) false = box27031_14_gram333_left := by decide +kernel

private def box27031_14_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_run0 0 0 4 7 (-73916127129659) true).map Grid.toRows)
private def box27031_14_gram333_right : Option (Grid 12) := box27031_14_gram333_rightRows.map Grid.ofRows
private theorem box27031_14_gram333_right_eq : splitChild? row27031Orientation.signs box27031_14_gram333_run0 0 0 4 7 (-73916127129659) true = box27031_14_gram333_right := by decide +kernel

private theorem box27031_14_gram334_run : box27031_14_gram333_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram333_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram333_left

private def box27031_14_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_left 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram334_left : Option (Grid 12) := box27031_14_gram334_leftRows.map Grid.ofRows
private theorem box27031_14_gram334_left_eq : splitChild? row27031Orientation.signs box27031_14_gram333_left 0 0 0 7 (186760539307031) false = box27031_14_gram334_left := by decide +kernel

private def box27031_14_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_left 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram334_right : Option (Grid 12) := box27031_14_gram334_rightRows.map Grid.ofRows
private theorem box27031_14_gram334_right_eq : splitChild? row27031Orientation.signs box27031_14_gram333_left 0 0 0 7 (186760539307031) true = box27031_14_gram334_right := by decide +kernel

private def box27031_14_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram334_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340))).map Grid.toRows)
private def box27031_14_gram335_run0 : Option (Grid 12) := box27031_14_gram335_run0Rows.map Grid.ofRows
private theorem box27031_14_gram335_run0_eq : (box27031_14_gram334_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340)) = box27031_14_gram335_run0 := by decide +kernel

private theorem box27031_14_gram335_run : box27031_14_gram334_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340) = box27031_14_gram335_run0 :=
  box27031_14_gram335_run0_eq

private def box27031_14_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram335_run0 0 0 4 7 (-96485009565134) false).map Grid.toRows)
private def box27031_14_gram335_left : Option (Grid 12) := box27031_14_gram335_leftRows.map Grid.ofRows
private theorem box27031_14_gram335_left_eq : splitChild? row27031Orientation.signs box27031_14_gram335_run0 0 0 4 7 (-96485009565134) false = box27031_14_gram335_left := by decide +kernel

private def box27031_14_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram335_run0 0 0 4 7 (-96485009565134) true).map Grid.toRows)
private def box27031_14_gram335_right : Option (Grid 12) := box27031_14_gram335_rightRows.map Grid.ofRows
private theorem box27031_14_gram335_right_eq : splitChild? row27031Orientation.signs box27031_14_gram335_run0 0 0 4 7 (-96485009565134) true = box27031_14_gram335_right := by decide +kernel

private def box27031_14_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram335_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340))).map Grid.toRows)
private def box27031_14_gram336_run0 : Option (Grid 12) := box27031_14_gram336_run0Rows.map Grid.ofRows
private theorem box27031_14_gram336_run0_eq : (box27031_14_gram335_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340)) = box27031_14_gram336_run0 := by decide +kernel

private theorem box27031_14_gram336_run : box27031_14_gram335_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340) = box27031_14_gram336_run0 :=
  box27031_14_gram336_run0_eq

def box27031_14_gram336 : Tree 12 := .close 9 0x742042979231213093749174427032707340
private theorem box27031_14_gram336_checked : box27031_14_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram335_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram336_run (by decide +kernel)

private def box27031_14_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram335_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_14_gram337_run0 : Option (Grid 12) := box27031_14_gram337_run0Rows.map Grid.ofRows
private theorem box27031_14_gram337_run0_eq : (box27031_14_gram335_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_14_gram337_run0 := by decide +kernel

private theorem box27031_14_gram337_run : box27031_14_gram335_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_14_gram337_run0 :=
  box27031_14_gram337_run0_eq

def box27031_14_gram337 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_14_gram337_checked : box27031_14_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram335_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram337_run (by decide +kernel)

def box27031_14_gram335 : Tree 12 := .split 7 0x42a0a270a4304230713032707340 4 7 (-96485009565134) box27031_14_gram336 box27031_14_gram337
private theorem box27031_14_gram335_checked : box27031_14_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram334_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram335_run box27031_14_gram335_left_eq box27031_14_gram335_right_eq box27031_14_gram336_checked box27031_14_gram337_checked

private def box27031_14_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram334_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a2709374917470a2a072a270734071407130213070a2a072a27032707340a43070a2a072a270))).map Grid.toRows)
private def box27031_14_gram338_run0 : Option (Grid 12) := box27031_14_gram338_run0Rows.map Grid.ofRows
private theorem box27031_14_gram338_run0_eq : (box27031_14_gram334_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a2709374917470a2a072a270734071407130213070a2a072a27032707340a43070a2a072a270)) = box27031_14_gram338_run0 := by decide +kernel

private theorem box27031_14_gram338_run : box27031_14_gram334_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a2709374917470a2a072a270734071407130213070a2a072a27032707340a43070a2a072a270) = box27031_14_gram338_run0 :=
  box27031_14_gram338_run0_eq

def box27031_14_gram338 : Tree 12 := .close 26 0x4297923142a032a021a0a470a370a2709374917470a2a072a270734071407130213070a2a072a27032707340a43070a2a072a270
private theorem box27031_14_gram338_checked : box27031_14_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram334_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram338_run (by decide +kernel)

def box27031_14_gram334 : Tree 12 := .split 0 0x0 0 7 (186760539307031) box27031_14_gram335 box27031_14_gram338
private theorem box27031_14_gram334_checked : box27031_14_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram333_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram334_run box27031_14_gram334_left_eq box27031_14_gram334_right_eq box27031_14_gram335_checked box27031_14_gram338_checked

private theorem box27031_14_gram339_run : box27031_14_gram333_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram333_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram333_right

private def box27031_14_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_right 0 0 0 7 (186760539307031) false).map Grid.toRows)
private def box27031_14_gram339_left : Option (Grid 12) := box27031_14_gram339_leftRows.map Grid.ofRows
private theorem box27031_14_gram339_left_eq : splitChild? row27031Orientation.signs box27031_14_gram333_right 0 0 0 7 (186760539307031) false = box27031_14_gram339_left := by decide +kernel

private def box27031_14_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram333_right 0 0 0 7 (186760539307031) true).map Grid.toRows)
private def box27031_14_gram339_right : Option (Grid 12) := box27031_14_gram339_rightRows.map Grid.ofRows
private theorem box27031_14_gram339_right_eq : splitChild? row27031Orientation.signs box27031_14_gram333_right 0 0 0 7 (186760539307031) true = box27031_14_gram339_right := by decide +kernel

private def box27031_14_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram339_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_14_gram340_run0 : Option (Grid 12) := box27031_14_gram340_run0Rows.map Grid.ofRows
private theorem box27031_14_gram340_run0_eq : (box27031_14_gram339_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_14_gram340_run0 := by decide +kernel

private theorem box27031_14_gram340_run : box27031_14_gram339_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_14_gram340_run0 :=
  box27031_14_gram340_run0_eq

private def box27031_14_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram340_run0 0 0 4 7 (-51347244694185) false).map Grid.toRows)
private def box27031_14_gram340_left : Option (Grid 12) := box27031_14_gram340_leftRows.map Grid.ofRows
private theorem box27031_14_gram340_left_eq : splitChild? row27031Orientation.signs box27031_14_gram340_run0 0 0 4 7 (-51347244694185) false = box27031_14_gram340_left := by decide +kernel

private def box27031_14_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram340_run0 0 0 4 7 (-51347244694185) true).map Grid.toRows)
private def box27031_14_gram340_right : Option (Grid 12) := box27031_14_gram340_rightRows.map Grid.ofRows
private theorem box27031_14_gram340_right_eq : splitChild? row27031Orientation.signs box27031_14_gram340_run0 0 0 4 7 (-51347244694185) true = box27031_14_gram340_right := by decide +kernel

private def box27031_14_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram340_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_14_gram341_run0 : Option (Grid 12) := box27031_14_gram341_run0Rows.map Grid.ofRows
private theorem box27031_14_gram341_run0_eq : (box27031_14_gram340_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_14_gram341_run0 := by decide +kernel

private theorem box27031_14_gram341_run : box27031_14_gram340_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_14_gram341_run0 :=
  box27031_14_gram341_run0_eq

def box27031_14_gram341 : Tree 12 := .close 3 0x429792744270
private theorem box27031_14_gram341_checked : box27031_14_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram340_left = true :=
  Tree.checkToFrom_close_eq box27031_14_gram341_run (by decide +kernel)

private def box27031_14_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram340_right.bind (run row27031Orientation.signs 5 0x74204297742042974270))).map Grid.toRows)
private def box27031_14_gram342_run0 : Option (Grid 12) := box27031_14_gram342_run0Rows.map Grid.ofRows
private theorem box27031_14_gram342_run0_eq : (box27031_14_gram340_right.bind (run row27031Orientation.signs 5 0x74204297742042974270)) = box27031_14_gram342_run0 := by decide +kernel

private theorem box27031_14_gram342_run : box27031_14_gram340_right.bind (run row27031Orientation.signs 5 0x74204297742042974270) = box27031_14_gram342_run0 :=
  box27031_14_gram342_run0_eq

def box27031_14_gram342 : Tree 12 := .close 5 0x74204297742042974270
private theorem box27031_14_gram342_checked : box27031_14_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram340_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram342_run (by decide +kernel)

def box27031_14_gram340 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-51347244694185) box27031_14_gram341 box27031_14_gram342
private theorem box27031_14_gram340_checked : box27031_14_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram339_left = true :=
  Tree.checkToFrom_split_eq box27031_14_gram340_run box27031_14_gram340_left_eq box27031_14_gram340_right_eq box27031_14_gram341_checked box27031_14_gram342_checked

private def box27031_14_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram339_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270))).map Grid.toRows)
private def box27031_14_gram343_run0 : Option (Grid 12) := box27031_14_gram343_run0Rows.map Grid.ofRows
private theorem box27031_14_gram343_run0_eq : (box27031_14_gram339_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270)) = box27031_14_gram343_run0 := by decide +kernel

private theorem box27031_14_gram343_run : box27031_14_gram339_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270) = box27031_14_gram343_run0 :=
  box27031_14_gram343_run0_eq

def box27031_14_gram343 : Tree 12 := .close 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270
private theorem box27031_14_gram343_checked : box27031_14_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram339_right = true :=
  Tree.checkToFrom_close_eq box27031_14_gram343_run (by decide +kernel)

def box27031_14_gram339 : Tree 12 := .split 0 0x0 0 7 (186760539307031) box27031_14_gram340 box27031_14_gram343
private theorem box27031_14_gram339_checked : box27031_14_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram333_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram339_run box27031_14_gram339_left_eq box27031_14_gram339_right_eq box27031_14_gram340_checked box27031_14_gram343_checked

def box27031_14_gram333 : Tree 12 := .split 1 0x7320 4 7 (-73916127129659) box27031_14_gram334 box27031_14_gram339
private theorem box27031_14_gram333_checked : box27031_14_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram317_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram333_run box27031_14_gram333_left_eq box27031_14_gram333_right_eq box27031_14_gram334_checked box27031_14_gram339_checked

def box27031_14_gram317 : Tree 12 := .split 0 0x0 0 7 (164191656871557) box27031_14_gram318 box27031_14_gram333
private theorem box27031_14_gram317_checked : box27031_14_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram281_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram317_run box27031_14_gram317_left_eq box27031_14_gram317_right_eq box27031_14_gram318_checked box27031_14_gram333_checked

def box27031_14_gram281 : Tree 12 := .split 0 0x0 0 10 (-69947537724179) box27031_14_gram282 box27031_14_gram317
theorem box27031_14_gram281_checked : box27031_14_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_14_gram203_right = true :=
  Tree.checkToFrom_split_eq box27031_14_gram281_run box27031_14_gram281_left_eq box27031_14_gram281_right_eq box27031_14_gram282_checked box27031_14_gram317_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
