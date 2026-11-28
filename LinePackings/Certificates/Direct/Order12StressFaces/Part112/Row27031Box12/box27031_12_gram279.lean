module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_12_gram279_run : box27031_12_gram199_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram199_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram199_right

private def box27031_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram199_right 0 0 0 10 (-68557402938540) false).map Grid.toRows)
private def box27031_12_gram279_left : Option (Grid 12) := box27031_12_gram279_leftRows.map Grid.ofRows
private theorem box27031_12_gram279_left_eq : splitChild? row27031Orientation.signs box27031_12_gram199_right 0 0 0 10 (-68557402938540) false = box27031_12_gram279_left := by decide +kernel

private def box27031_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram199_right 0 0 0 10 (-68557402938540) true).map Grid.toRows)
private def box27031_12_gram279_right : Option (Grid 12) := box27031_12_gram279_rightRows.map Grid.ofRows
private theorem box27031_12_gram279_right_eq : splitChild? row27031Orientation.signs box27031_12_gram199_right 0 0 0 10 (-68557402938540) true = box27031_12_gram279_right := by decide +kernel

private theorem box27031_12_gram280_run : box27031_12_gram279_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram279_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram279_left

private def box27031_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram279_left 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram280_left : Option (Grid 12) := box27031_12_gram280_leftRows.map Grid.ofRows
private theorem box27031_12_gram280_left_eq : splitChild? row27031Orientation.signs box27031_12_gram279_left 0 0 0 7 (163089952817594) false = box27031_12_gram280_left := by decide +kernel

private def box27031_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram279_left 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram280_right : Option (Grid 12) := box27031_12_gram280_rightRows.map Grid.ofRows
private theorem box27031_12_gram280_right_eq : splitChild? row27031Orientation.signs box27031_12_gram279_left 0 0 0 7 (163089952817594) true = box27031_12_gram280_right := by decide +kernel

private theorem box27031_12_gram281_run : box27031_12_gram280_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram280_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram280_left

private def box27031_12_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram280_left 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram281_left : Option (Grid 12) := box27031_12_gram281_leftRows.map Grid.ofRows
private theorem box27031_12_gram281_left_eq : splitChild? row27031Orientation.signs box27031_12_gram280_left 0 0 4 7 (-72088758595504) false = box27031_12_gram281_left := by decide +kernel

private def box27031_12_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram280_left 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram281_right : Option (Grid 12) := box27031_12_gram281_rightRows.map Grid.ofRows
private theorem box27031_12_gram281_right_eq : splitChild? row27031Orientation.signs box27031_12_gram280_left 0 0 4 7 (-72088758595504) true = box27031_12_gram281_right := by decide +kernel

private def box27031_12_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram281_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_12_gram282_run0 : Option (Grid 12) := box27031_12_gram282_run0Rows.map Grid.ofRows
private theorem box27031_12_gram282_run0_eq : (box27031_12_gram281_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_12_gram282_run0 := by decide +kernel

private theorem box27031_12_gram282_run : box27031_12_gram281_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_12_gram282_run0 :=
  box27031_12_gram282_run0_eq

private def box27031_12_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram282_run0 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram282_left : Option (Grid 12) := box27031_12_gram282_leftRows.map Grid.ofRows
private theorem box27031_12_gram282_left_eq : splitChild? row27031Orientation.signs box27031_12_gram282_run0 0 0 0 10 (-91896260770224) false = box27031_12_gram282_left := by decide +kernel

private def box27031_12_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram282_run0 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram282_right : Option (Grid 12) := box27031_12_gram282_rightRows.map Grid.ofRows
private theorem box27031_12_gram282_right_eq : splitChild? row27031Orientation.signs box27031_12_gram282_run0 0 0 0 10 (-91896260770224) true = box27031_12_gram282_right := by decide +kernel

private def box27031_12_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram282_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_12_gram283_run0 : Option (Grid 12) := box27031_12_gram283_run0Rows.map Grid.ofRows
private theorem box27031_12_gram283_run0_eq : (box27031_12_gram282_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_12_gram283_run0 := by decide +kernel

private theorem box27031_12_gram283_run : box27031_12_gram282_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_12_gram283_run0 :=
  box27031_12_gram283_run0_eq

private def box27031_12_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram283_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram283_left : Option (Grid 12) := box27031_12_gram283_leftRows.map Grid.ofRows
private theorem box27031_12_gram283_left_eq : splitChild? row27031Orientation.signs box27031_12_gram283_run0 0 0 0 7 (140339654262071) false = box27031_12_gram283_left := by decide +kernel

private def box27031_12_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram283_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram283_right : Option (Grid 12) := box27031_12_gram283_rightRows.map Grid.ofRows
private theorem box27031_12_gram283_right_eq : splitChild? row27031Orientation.signs box27031_12_gram283_run0 0 0 0 7 (140339654262071) true = box27031_12_gram283_right := by decide +kernel

private def box27031_12_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram283_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_12_gram284_run0 : Option (Grid 12) := box27031_12_gram284_run0Rows.map Grid.ofRows
private theorem box27031_12_gram284_run0_eq : (box27031_12_gram283_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_12_gram284_run0 := by decide +kernel

private theorem box27031_12_gram284_run : box27031_12_gram283_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_12_gram284_run0 :=
  box27031_12_gram284_run0_eq

def box27031_12_gram284 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_12_gram284_checked : box27031_12_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram283_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram284_run (by decide +kernel)

private def box27031_12_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram283_right.bind (run row27031Orientation.signs 18 0xa094a9749074907292a1a97174a0a470a1302130a3209174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_12_gram285_run0 : Option (Grid 12) := box27031_12_gram285_run0Rows.map Grid.ofRows
private theorem box27031_12_gram285_run0_eq : (box27031_12_gram283_right.bind (run row27031Orientation.signs 18 0xa094a9749074907292a1a97174a0a470a1302130a3209174a47132a0a270714071307320)) = box27031_12_gram285_run0 := by decide +kernel

private theorem box27031_12_gram285_run : box27031_12_gram283_right.bind (run row27031Orientation.signs 18 0xa094a9749074907292a1a97174a0a470a1302130a3209174a47132a0a270714071307320) = box27031_12_gram285_run0 :=
  box27031_12_gram285_run0_eq

def box27031_12_gram285 : Tree 12 := .close 18 0xa094a9749074907292a1a97174a0a470a1302130a3209174a47132a0a270714071307320
private theorem box27031_12_gram285_checked : box27031_12_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram283_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram285_run (by decide +kernel)

def box27031_12_gram283 : Tree 12 := .split 3 0xa430a130a410 0 7 (140339654262071) box27031_12_gram284 box27031_12_gram285
private theorem box27031_12_gram283_checked : box27031_12_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram282_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram283_run box27031_12_gram283_left_eq box27031_12_gram283_right_eq box27031_12_gram284_checked box27031_12_gram285_checked

private def box27031_12_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram282_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram286_run0 : Option (Grid 12) := box27031_12_gram286_run0Rows.map Grid.ofRows
private theorem box27031_12_gram286_run0_eq : (box27031_12_gram282_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram286_run0 := by decide +kernel

private theorem box27031_12_gram286_run : box27031_12_gram282_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram286_run0 :=
  box27031_12_gram286_run0_eq

private def box27031_12_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram286_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram286_left : Option (Grid 12) := box27031_12_gram286_leftRows.map Grid.ofRows
private theorem box27031_12_gram286_left_eq : splitChild? row27031Orientation.signs box27031_12_gram286_run0 0 0 0 7 (140339654262071) false = box27031_12_gram286_left := by decide +kernel

private def box27031_12_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram286_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram286_right : Option (Grid 12) := box27031_12_gram286_rightRows.map Grid.ofRows
private theorem box27031_12_gram286_right_eq : splitChild? row27031Orientation.signs box27031_12_gram286_run0 0 0 0 7 (140339654262071) true = box27031_12_gram286_right := by decide +kernel

private def box27031_12_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_12_gram287_run0 : Option (Grid 12) := box27031_12_gram287_run0Rows.map Grid.ofRows
private theorem box27031_12_gram287_run0_eq : (box27031_12_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_12_gram287_run0 := by decide +kernel

private theorem box27031_12_gram287_run : box27031_12_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_12_gram287_run0 :=
  box27031_12_gram287_run0_eq

def box27031_12_gram287 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_12_gram287_checked : box27031_12_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram286_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram287_run (by decide +kernel)

private def box27031_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_12_gram288_run0 : Option (Grid 12) := box27031_12_gram288_run0Rows.map Grid.ofRows
private theorem box27031_12_gram288_run0_eq : (box27031_12_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_12_gram288_run0 := by decide +kernel

private theorem box27031_12_gram288_run : box27031_12_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_12_gram288_run0 :=
  box27031_12_gram288_run0_eq

def box27031_12_gram288 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_12_gram288_checked : box27031_12_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram286_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram288_run (by decide +kernel)

def box27031_12_gram286 : Tree 12 := .split 2 0xa130a410 0 7 (140339654262071) box27031_12_gram287 box27031_12_gram288
private theorem box27031_12_gram286_checked : box27031_12_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram282_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram286_run box27031_12_gram286_left_eq box27031_12_gram286_right_eq box27031_12_gram287_checked box27031_12_gram288_checked

def box27031_12_gram282 : Tree 12 := .split 1 0x7340 0 10 (-91896260770224) box27031_12_gram283 box27031_12_gram286
private theorem box27031_12_gram282_checked : box27031_12_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram281_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram282_run box27031_12_gram282_left_eq box27031_12_gram282_right_eq box27031_12_gram283_checked box27031_12_gram286_checked

private theorem box27031_12_gram289_run : box27031_12_gram281_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram281_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram281_right

private def box27031_12_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram281_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram289_left : Option (Grid 12) := box27031_12_gram289_leftRows.map Grid.ofRows
private theorem box27031_12_gram289_left_eq : splitChild? row27031Orientation.signs box27031_12_gram281_right 0 0 0 10 (-91896260770224) false = box27031_12_gram289_left := by decide +kernel

private def box27031_12_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram281_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram289_right : Option (Grid 12) := box27031_12_gram289_rightRows.map Grid.ofRows
private theorem box27031_12_gram289_right_eq : splitChild? row27031Orientation.signs box27031_12_gram281_right 0 0 0 10 (-91896260770224) true = box27031_12_gram289_right := by decide +kernel

private def box27031_12_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram289_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_12_gram290_run0 : Option (Grid 12) := box27031_12_gram290_run0Rows.map Grid.ofRows
private theorem box27031_12_gram290_run0_eq : (box27031_12_gram289_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_12_gram290_run0 := by decide +kernel

private theorem box27031_12_gram290_run : box27031_12_gram289_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_12_gram290_run0 :=
  box27031_12_gram290_run0_eq

def box27031_12_gram290 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_12_gram290_checked : box27031_12_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram289_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram290_run (by decide +kernel)

private def box27031_12_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram289_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310))).map Grid.toRows)
private def box27031_12_gram291_run0 : Option (Grid 12) := box27031_12_gram291_run0Rows.map Grid.ofRows
private theorem box27031_12_gram291_run0_eq : (box27031_12_gram289_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310)) = box27031_12_gram291_run0 := by decide +kernel

private theorem box27031_12_gram291_run : box27031_12_gram289_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310) = box27031_12_gram291_run0 :=
  box27031_12_gram291_run0_eq

private def box27031_12_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram291_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram291_left : Option (Grid 12) := box27031_12_gram291_leftRows.map Grid.ofRows
private theorem box27031_12_gram291_left_eq : splitChild? row27031Orientation.signs box27031_12_gram291_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram291_left := by decide +kernel

private def box27031_12_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram291_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram291_right : Option (Grid 12) := box27031_12_gram291_rightRows.map Grid.ofRows
private theorem box27031_12_gram291_right_eq : splitChild? row27031Orientation.signs box27031_12_gram291_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram291_right := by decide +kernel

private def box27031_12_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram291_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram292_run0 : Option (Grid 12) := box27031_12_gram292_run0Rows.map Grid.ofRows
private theorem box27031_12_gram292_run0_eq : (box27031_12_gram291_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram292_run0 := by decide +kernel

private theorem box27031_12_gram292_run : box27031_12_gram291_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram292_run0 :=
  box27031_12_gram292_run0_eq

def box27031_12_gram292 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram292_checked : box27031_12_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram292_run (by decide +kernel)

private def box27031_12_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram291_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_12_gram293_run0 : Option (Grid 12) := box27031_12_gram293_run0Rows.map Grid.ofRows
private theorem box27031_12_gram293_run0_eq : (box27031_12_gram291_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_12_gram293_run0 := by decide +kernel

private theorem box27031_12_gram293_run : box27031_12_gram291_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_12_gram293_run0 :=
  box27031_12_gram293_run0_eq

def box27031_12_gram293 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_12_gram293_checked : box27031_12_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram291_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram293_run (by decide +kernel)

def box27031_12_gram291 : Tree 12 := .split 7 0x42a0423032a0a270a430a410a310 4 7 (-49338460039981) box27031_12_gram292 box27031_12_gram293
private theorem box27031_12_gram291_checked : box27031_12_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram289_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram291_run box27031_12_gram291_left_eq box27031_12_gram291_right_eq box27031_12_gram292_checked box27031_12_gram293_checked

def box27031_12_gram289 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram290 box27031_12_gram291
private theorem box27031_12_gram289_checked : box27031_12_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram281_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram289_run box27031_12_gram289_left_eq box27031_12_gram289_right_eq box27031_12_gram290_checked box27031_12_gram291_checked

def box27031_12_gram281 : Tree 12 := .split 0 0x0 4 7 (-72088758595504) box27031_12_gram282 box27031_12_gram289
private theorem box27031_12_gram281_checked : box27031_12_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram280_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram281_run box27031_12_gram281_left_eq box27031_12_gram281_right_eq box27031_12_gram282_checked box27031_12_gram289_checked

private def box27031_12_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram280_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram294_run0 : Option (Grid 12) := box27031_12_gram294_run0Rows.map Grid.ofRows
private theorem box27031_12_gram294_run0_eq : (box27031_12_gram280_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram294_run0 := by decide +kernel

private theorem box27031_12_gram294_run : box27031_12_gram280_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram294_run0 :=
  box27031_12_gram294_run0_eq

private def box27031_12_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram294_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram294_left : Option (Grid 12) := box27031_12_gram294_leftRows.map Grid.ofRows
private theorem box27031_12_gram294_left_eq : splitChild? row27031Orientation.signs box27031_12_gram294_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram294_left := by decide +kernel

private def box27031_12_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram294_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram294_right : Option (Grid 12) := box27031_12_gram294_rightRows.map Grid.ofRows
private theorem box27031_12_gram294_right_eq : splitChild? row27031Orientation.signs box27031_12_gram294_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram294_right := by decide +kernel

private def box27031_12_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram294_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_12_gram295_run0 : Option (Grid 12) := box27031_12_gram295_run0Rows.map Grid.ofRows
private theorem box27031_12_gram295_run0_eq : (box27031_12_gram294_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_12_gram295_run0 := by decide +kernel

private theorem box27031_12_gram295_run : box27031_12_gram294_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_12_gram295_run0 :=
  box27031_12_gram295_run0_eq

private def box27031_12_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram295_run0 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram295_left : Option (Grid 12) := box27031_12_gram295_leftRows.map Grid.ofRows
private theorem box27031_12_gram295_left_eq : splitChild? row27031Orientation.signs box27031_12_gram295_run0 0 0 0 10 (-91896260770224) false = box27031_12_gram295_left := by decide +kernel

private def box27031_12_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram295_run0 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram295_right : Option (Grid 12) := box27031_12_gram295_rightRows.map Grid.ofRows
private theorem box27031_12_gram295_right_eq : splitChild? row27031Orientation.signs box27031_12_gram295_run0 0 0 0 10 (-91896260770224) true = box27031_12_gram295_right := by decide +kernel

private def box27031_12_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram295_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_12_gram296_run0 : Option (Grid 12) := box27031_12_gram296_run0Rows.map Grid.ofRows
private theorem box27031_12_gram296_run0_eq : (box27031_12_gram295_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_12_gram296_run0 := by decide +kernel

private theorem box27031_12_gram296_run : box27031_12_gram295_left.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_12_gram296_run0 :=
  box27031_12_gram296_run0_eq

private def box27031_12_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram296_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram296_left : Option (Grid 12) := box27031_12_gram296_leftRows.map Grid.ofRows
private theorem box27031_12_gram296_left_eq : splitChild? row27031Orientation.signs box27031_12_gram296_run0 0 0 0 7 (185840251373117) false = box27031_12_gram296_left := by decide +kernel

private def box27031_12_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram296_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram296_right : Option (Grid 12) := box27031_12_gram296_rightRows.map Grid.ofRows
private theorem box27031_12_gram296_right_eq : splitChild? row27031Orientation.signs box27031_12_gram296_run0 0 0 0 7 (185840251373117) true = box27031_12_gram296_right := by decide +kernel

private def box27031_12_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram296_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a27073407130))).map Grid.toRows)
private def box27031_12_gram297_run0 : Option (Grid 12) := box27031_12_gram297_run0Rows.map Grid.ofRows
private theorem box27031_12_gram297_run0_eq : (box27031_12_gram296_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a27073407130)) = box27031_12_gram297_run0 := by decide +kernel

private theorem box27031_12_gram297_run : box27031_12_gram296_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a27073407130) = box27031_12_gram297_run0 :=
  box27031_12_gram297_run0_eq

def box27031_12_gram297 : Tree 12 := .close 17 0x7420429792a1a97142a0a4707140a430a13071302130917432a0a370a27073407130
private theorem box27031_12_gram297_checked : box27031_12_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram296_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram297_run (by decide +kernel)

private def box27031_12_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram296_right.bind (run row27031Orientation.signs 9 0x213042a032a0a4307130a320a27073407320))).map Grid.toRows)
private def box27031_12_gram298_run0 : Option (Grid 12) := box27031_12_gram298_run0Rows.map Grid.ofRows
private theorem box27031_12_gram298_run0_eq : (box27031_12_gram296_right.bind (run row27031Orientation.signs 9 0x213042a032a0a4307130a320a27073407320)) = box27031_12_gram298_run0 := by decide +kernel

private theorem box27031_12_gram298_run : box27031_12_gram296_right.bind (run row27031Orientation.signs 9 0x213042a032a0a4307130a320a27073407320) = box27031_12_gram298_run0 :=
  box27031_12_gram298_run0_eq

private def box27031_12_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram298_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram298_left : Option (Grid 12) := box27031_12_gram298_leftRows.map Grid.ofRows
private theorem box27031_12_gram298_left_eq : splitChild? row27031Orientation.signs box27031_12_gram298_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram298_left := by decide +kernel

private def box27031_12_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram298_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram298_right : Option (Grid 12) := box27031_12_gram298_rightRows.map Grid.ofRows
private theorem box27031_12_gram298_right_eq : splitChild? row27031Orientation.signs box27031_12_gram298_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram298_right := by decide +kernel

private def box27031_12_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram298_left.bind (run row27031Orientation.signs 8 0x43212140429792319374917442707140))).map Grid.toRows)
private def box27031_12_gram299_run0 : Option (Grid 12) := box27031_12_gram299_run0Rows.map Grid.ofRows
private theorem box27031_12_gram299_run0_eq : (box27031_12_gram298_left.bind (run row27031Orientation.signs 8 0x43212140429792319374917442707140)) = box27031_12_gram299_run0 := by decide +kernel

private theorem box27031_12_gram299_run : box27031_12_gram298_left.bind (run row27031Orientation.signs 8 0x43212140429792319374917442707140) = box27031_12_gram299_run0 :=
  box27031_12_gram299_run0_eq

def box27031_12_gram299 : Tree 12 := .close 8 0x43212140429792319374917442707140
private theorem box27031_12_gram299_checked : box27031_12_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram298_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram299_run (by decide +kernel)

private def box27031_12_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram298_right.bind (run row27031Orientation.signs 4 0x7240429792744270))).map Grid.toRows)
private def box27031_12_gram300_run0 : Option (Grid 12) := box27031_12_gram300_run0Rows.map Grid.ofRows
private theorem box27031_12_gram300_run0_eq : (box27031_12_gram298_right.bind (run row27031Orientation.signs 4 0x7240429792744270)) = box27031_12_gram300_run0 := by decide +kernel

private theorem box27031_12_gram300_run : box27031_12_gram298_right.bind (run row27031Orientation.signs 4 0x7240429792744270) = box27031_12_gram300_run0 :=
  box27031_12_gram300_run0_eq

def box27031_12_gram300 : Tree 12 := .close 4 0x7240429792744270
private theorem box27031_12_gram300_checked : box27031_12_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram298_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram300_run (by decide +kernel)

def box27031_12_gram298 : Tree 12 := .split 9 0x213042a032a0a4307130a320a27073407320 4 7 (-94839057151027) box27031_12_gram299 box27031_12_gram300
private theorem box27031_12_gram298_checked : box27031_12_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram296_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram298_run box27031_12_gram298_left_eq box27031_12_gram298_right_eq box27031_12_gram299_checked box27031_12_gram300_checked

def box27031_12_gram296 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (185840251373117) box27031_12_gram297 box27031_12_gram298
private theorem box27031_12_gram296_checked : box27031_12_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram295_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram296_run box27031_12_gram296_left_eq box27031_12_gram296_right_eq box27031_12_gram297_checked box27031_12_gram298_checked

private def box27031_12_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram295_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310))).map Grid.toRows)
private def box27031_12_gram301_run0 : Option (Grid 12) := box27031_12_gram301_run0Rows.map Grid.ofRows
private theorem box27031_12_gram301_run0_eq : (box27031_12_gram295_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310)) = box27031_12_gram301_run0 := by decide +kernel

private theorem box27031_12_gram301_run : box27031_12_gram295_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310) = box27031_12_gram301_run0 :=
  box27031_12_gram301_run0_eq

private def box27031_12_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram301_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram301_left : Option (Grid 12) := box27031_12_gram301_leftRows.map Grid.ofRows
private theorem box27031_12_gram301_left_eq : splitChild? row27031Orientation.signs box27031_12_gram301_run0 0 0 0 7 (185840251373117) false = box27031_12_gram301_left := by decide +kernel

private def box27031_12_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram301_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram301_right : Option (Grid 12) := box27031_12_gram301_rightRows.map Grid.ofRows
private theorem box27031_12_gram301_right_eq : splitChild? row27031Orientation.signs box27031_12_gram301_run0 0 0 0 7 (185840251373117) true = box27031_12_gram301_right := by decide +kernel

private def box27031_12_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram301_left.bind (run row27031Orientation.signs 13 0x429792a1a971a1402140917442a0a470a4307130a370a2707340))).map Grid.toRows)
private def box27031_12_gram302_run0 : Option (Grid 12) := box27031_12_gram302_run0Rows.map Grid.ofRows
private theorem box27031_12_gram302_run0_eq : (box27031_12_gram301_left.bind (run row27031Orientation.signs 13 0x429792a1a971a1402140917442a0a470a4307130a370a2707340)) = box27031_12_gram302_run0 := by decide +kernel

private theorem box27031_12_gram302_run : box27031_12_gram301_left.bind (run row27031Orientation.signs 13 0x429792a1a971a1402140917442a0a470a4307130a370a2707340) = box27031_12_gram302_run0 :=
  box27031_12_gram302_run0_eq

def box27031_12_gram302 : Tree 12 := .close 13 0x429792a1a971a1402140917442a0a470a4307130a370a2707340
private theorem box27031_12_gram302_checked : box27031_12_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram301_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram302_run (by decide +kernel)

private def box27031_12_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram301_right.bind (run row27031Orientation.signs 4 0x713070a2a2707320))).map Grid.toRows)
private def box27031_12_gram303_run0 : Option (Grid 12) := box27031_12_gram303_run0Rows.map Grid.ofRows
private theorem box27031_12_gram303_run0_eq : (box27031_12_gram301_right.bind (run row27031Orientation.signs 4 0x713070a2a2707320)) = box27031_12_gram303_run0 := by decide +kernel

private theorem box27031_12_gram303_run : box27031_12_gram301_right.bind (run row27031Orientation.signs 4 0x713070a2a2707320) = box27031_12_gram303_run0 :=
  box27031_12_gram303_run0_eq

private def box27031_12_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram303_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram303_left : Option (Grid 12) := box27031_12_gram303_leftRows.map Grid.ofRows
private theorem box27031_12_gram303_left_eq : splitChild? row27031Orientation.signs box27031_12_gram303_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram303_left := by decide +kernel

private def box27031_12_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram303_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram303_right : Option (Grid 12) := box27031_12_gram303_rightRows.map Grid.ofRows
private theorem box27031_12_gram303_right_eq : splitChild? row27031Orientation.signs box27031_12_gram303_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram303_right := by decide +kernel

private def box27031_12_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram303_left.bind (run row27031Orientation.signs 20 0x421042972143923132a0a340a42042979174923132a0a3407130213093749174a470327073407140))).map Grid.toRows)
private def box27031_12_gram304_run0 : Option (Grid 12) := box27031_12_gram304_run0Rows.map Grid.ofRows
private theorem box27031_12_gram304_run0_eq : (box27031_12_gram303_left.bind (run row27031Orientation.signs 20 0x421042972143923132a0a340a42042979174923132a0a3407130213093749174a470327073407140)) = box27031_12_gram304_run0 := by decide +kernel

private theorem box27031_12_gram304_run : box27031_12_gram303_left.bind (run row27031Orientation.signs 20 0x421042972143923132a0a340a42042979174923132a0a3407130213093749174a470327073407140) = box27031_12_gram304_run0 :=
  box27031_12_gram304_run0_eq

def box27031_12_gram304 : Tree 12 := .close 20 0x421042972143923132a0a340a42042979174923132a0a3407130213093749174a470327073407140
private theorem box27031_12_gram304_checked : box27031_12_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram303_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram304_run (by decide +kernel)

private def box27031_12_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram303_right.bind (run row27031Orientation.signs 4 0x7240429792744270))).map Grid.toRows)
private def box27031_12_gram305_run0 : Option (Grid 12) := box27031_12_gram305_run0Rows.map Grid.ofRows
private theorem box27031_12_gram305_run0_eq : (box27031_12_gram303_right.bind (run row27031Orientation.signs 4 0x7240429792744270)) = box27031_12_gram305_run0 := by decide +kernel

private theorem box27031_12_gram305_run : box27031_12_gram303_right.bind (run row27031Orientation.signs 4 0x7240429792744270) = box27031_12_gram305_run0 :=
  box27031_12_gram305_run0_eq

def box27031_12_gram305 : Tree 12 := .close 4 0x7240429792744270
private theorem box27031_12_gram305_checked : box27031_12_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram303_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram305_run (by decide +kernel)

def box27031_12_gram303 : Tree 12 := .split 4 0x713070a2a2707320 4 7 (-94839057151027) box27031_12_gram304 box27031_12_gram305
private theorem box27031_12_gram303_checked : box27031_12_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram301_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram303_run box27031_12_gram303_left_eq box27031_12_gram303_right_eq box27031_12_gram304_checked box27031_12_gram305_checked

def box27031_12_gram301 : Tree 12 := .split 6 0x42314230213032a0a270a310 0 7 (185840251373117) box27031_12_gram302 box27031_12_gram303
private theorem box27031_12_gram301_checked : box27031_12_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram295_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram301_run box27031_12_gram301_left_eq box27031_12_gram301_right_eq box27031_12_gram302_checked box27031_12_gram303_checked

def box27031_12_gram295 : Tree 12 := .split 1 0x7340 0 10 (-91896260770224) box27031_12_gram296 box27031_12_gram301
private theorem box27031_12_gram295_checked : box27031_12_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram294_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram295_run box27031_12_gram295_left_eq box27031_12_gram295_right_eq box27031_12_gram296_checked box27031_12_gram301_checked

private theorem box27031_12_gram306_run : box27031_12_gram294_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram294_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram294_right

private def box27031_12_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram294_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram306_left : Option (Grid 12) := box27031_12_gram306_leftRows.map Grid.ofRows
private theorem box27031_12_gram306_left_eq : splitChild? row27031Orientation.signs box27031_12_gram294_right 0 0 0 10 (-91896260770224) false = box27031_12_gram306_left := by decide +kernel

private def box27031_12_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram294_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram306_right : Option (Grid 12) := box27031_12_gram306_rightRows.map Grid.ofRows
private theorem box27031_12_gram306_right_eq : splitChild? row27031Orientation.signs box27031_12_gram294_right 0 0 0 10 (-91896260770224) true = box27031_12_gram306_right := by decide +kernel

private def box27031_12_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram306_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram307_run0 : Option (Grid 12) := box27031_12_gram307_run0Rows.map Grid.ofRows
private theorem box27031_12_gram307_run0_eq : (box27031_12_gram306_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram307_run0 := by decide +kernel

private theorem box27031_12_gram307_run : box27031_12_gram306_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram307_run0 :=
  box27031_12_gram307_run0_eq

private def box27031_12_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram307_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram307_left : Option (Grid 12) := box27031_12_gram307_leftRows.map Grid.ofRows
private theorem box27031_12_gram307_left_eq : splitChild? row27031Orientation.signs box27031_12_gram307_run0 0 0 0 7 (185840251373117) false = box27031_12_gram307_left := by decide +kernel

private def box27031_12_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram307_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram307_right : Option (Grid 12) := box27031_12_gram307_rightRows.map Grid.ofRows
private theorem box27031_12_gram307_right_eq : splitChild? row27031Orientation.signs box27031_12_gram307_run0 0 0 0 7 (185840251373117) true = box27031_12_gram307_right := by decide +kernel

private def box27031_12_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram307_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_12_gram308_run0 : Option (Grid 12) := box27031_12_gram308_run0Rows.map Grid.ofRows
private theorem box27031_12_gram308_run0_eq : (box27031_12_gram307_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_12_gram308_run0 := by decide +kernel

private theorem box27031_12_gram308_run : box27031_12_gram307_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_12_gram308_run0 :=
  box27031_12_gram308_run0_eq

def box27031_12_gram308 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_12_gram308_checked : box27031_12_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram307_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram308_run (by decide +kernel)

private def box27031_12_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram307_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_12_gram309_run0 : Option (Grid 12) := box27031_12_gram309_run0Rows.map Grid.ofRows
private theorem box27031_12_gram309_run0_eq : (box27031_12_gram307_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320)) = box27031_12_gram309_run0 := by decide +kernel

private theorem box27031_12_gram309_run : box27031_12_gram307_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320) = box27031_12_gram309_run0 :=
  box27031_12_gram309_run0_eq

def box27031_12_gram309 : Tree 12 := .close 10 0x4297927474a042a0a470a430a370a27073407320
private theorem box27031_12_gram309_checked : box27031_12_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram307_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram309_run (by decide +kernel)

def box27031_12_gram307 : Tree 12 := .split 2 0xa130a410 0 7 (185840251373117) box27031_12_gram308 box27031_12_gram309
private theorem box27031_12_gram307_checked : box27031_12_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram306_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram307_run box27031_12_gram307_left_eq box27031_12_gram307_right_eq box27031_12_gram308_checked box27031_12_gram309_checked

private def box27031_12_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram306_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_12_gram310_run0 : Option (Grid 12) := box27031_12_gram310_run0Rows.map Grid.ofRows
private theorem box27031_12_gram310_run0_eq : (box27031_12_gram306_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_12_gram310_run0 := by decide +kernel

private theorem box27031_12_gram310_run : box27031_12_gram306_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_12_gram310_run0 :=
  box27031_12_gram310_run0_eq

private def box27031_12_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram310_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram310_left : Option (Grid 12) := box27031_12_gram310_leftRows.map Grid.ofRows
private theorem box27031_12_gram310_left_eq : splitChild? row27031Orientation.signs box27031_12_gram310_run0 0 0 0 7 (185840251373117) false = box27031_12_gram310_left := by decide +kernel

private def box27031_12_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram310_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram310_right : Option (Grid 12) := box27031_12_gram310_rightRows.map Grid.ofRows
private theorem box27031_12_gram310_right_eq : splitChild? row27031Orientation.signs box27031_12_gram310_run0 0 0 0 7 (185840251373117) true = box27031_12_gram310_right := by decide +kernel

private def box27031_12_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram310_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_12_gram311_run0 : Option (Grid 12) := box27031_12_gram311_run0Rows.map Grid.ofRows
private theorem box27031_12_gram311_run0_eq : (box27031_12_gram310_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_12_gram311_run0 := by decide +kernel

private theorem box27031_12_gram311_run : box27031_12_gram310_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_12_gram311_run0 :=
  box27031_12_gram311_run0_eq

def box27031_12_gram311 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_12_gram311_checked : box27031_12_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram310_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram311_run (by decide +kernel)

private def box27031_12_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram310_right.bind (run row27031Orientation.signs 7 0x42a0a470a270a430a37073407320))).map Grid.toRows)
private def box27031_12_gram312_run0 : Option (Grid 12) := box27031_12_gram312_run0Rows.map Grid.ofRows
private theorem box27031_12_gram312_run0_eq : (box27031_12_gram310_right.bind (run row27031Orientation.signs 7 0x42a0a470a270a430a37073407320)) = box27031_12_gram312_run0 := by decide +kernel

private theorem box27031_12_gram312_run : box27031_12_gram310_right.bind (run row27031Orientation.signs 7 0x42a0a470a270a430a37073407320) = box27031_12_gram312_run0 :=
  box27031_12_gram312_run0_eq

private def box27031_12_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram312_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram312_left : Option (Grid 12) := box27031_12_gram312_leftRows.map Grid.ofRows
private theorem box27031_12_gram312_left_eq : splitChild? row27031Orientation.signs box27031_12_gram312_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram312_left := by decide +kernel

private def box27031_12_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram312_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram312_right : Option (Grid 12) := box27031_12_gram312_rightRows.map Grid.ofRows
private theorem box27031_12_gram312_right_eq : splitChild? row27031Orientation.signs box27031_12_gram312_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram312_right := by decide +kernel

private def box27031_12_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram312_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_12_gram313_run0 : Option (Grid 12) := box27031_12_gram313_run0Rows.map Grid.ofRows
private theorem box27031_12_gram313_run0_eq : (box27031_12_gram312_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_12_gram313_run0 := by decide +kernel

private theorem box27031_12_gram313_run : box27031_12_gram312_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_12_gram313_run0 :=
  box27031_12_gram313_run0_eq

def box27031_12_gram313 : Tree 12 := .close 2 0x42979274
private theorem box27031_12_gram313_checked : box27031_12_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram313_run (by decide +kernel)

private def box27031_12_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram312_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_12_gram314_run0 : Option (Grid 12) := box27031_12_gram314_run0Rows.map Grid.ofRows
private theorem box27031_12_gram314_run0_eq : (box27031_12_gram312_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_12_gram314_run0 := by decide +kernel

private theorem box27031_12_gram314_run : box27031_12_gram312_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_12_gram314_run0 :=
  box27031_12_gram314_run0_eq

def box27031_12_gram314 : Tree 12 := .close 2 0x74204297
private theorem box27031_12_gram314_checked : box27031_12_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram312_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram314_run (by decide +kernel)

def box27031_12_gram312 : Tree 12 := .split 7 0x42a0a470a270a430a37073407320 4 7 (-49338460039981) box27031_12_gram313 box27031_12_gram314
private theorem box27031_12_gram312_checked : box27031_12_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram310_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram312_run box27031_12_gram312_left_eq box27031_12_gram312_right_eq box27031_12_gram313_checked box27031_12_gram314_checked

def box27031_12_gram310 : Tree 12 := .split 2 0xa130a410 0 7 (185840251373117) box27031_12_gram311 box27031_12_gram312
private theorem box27031_12_gram310_checked : box27031_12_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram306_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram310_run box27031_12_gram310_left_eq box27031_12_gram310_right_eq box27031_12_gram311_checked box27031_12_gram312_checked

def box27031_12_gram306 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram307 box27031_12_gram310
private theorem box27031_12_gram306_checked : box27031_12_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram294_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram306_run box27031_12_gram306_left_eq box27031_12_gram306_right_eq box27031_12_gram307_checked box27031_12_gram310_checked

def box27031_12_gram294 : Tree 12 := .split 1 0x7320 4 7 (-72088758595504) box27031_12_gram295 box27031_12_gram306
private theorem box27031_12_gram294_checked : box27031_12_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram280_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram294_run box27031_12_gram294_left_eq box27031_12_gram294_right_eq box27031_12_gram295_checked box27031_12_gram306_checked

def box27031_12_gram280 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27031_12_gram281 box27031_12_gram294
private theorem box27031_12_gram280_checked : box27031_12_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram279_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram280_run box27031_12_gram280_left_eq box27031_12_gram280_right_eq box27031_12_gram281_checked box27031_12_gram294_checked

private theorem box27031_12_gram315_run : box27031_12_gram279_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram279_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram279_right

private def box27031_12_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram279_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram315_left : Option (Grid 12) := box27031_12_gram315_leftRows.map Grid.ofRows
private theorem box27031_12_gram315_left_eq : splitChild? row27031Orientation.signs box27031_12_gram279_right 0 0 0 7 (163089952817594) false = box27031_12_gram315_left := by decide +kernel

private def box27031_12_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram279_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram315_right : Option (Grid 12) := box27031_12_gram315_rightRows.map Grid.ofRows
private theorem box27031_12_gram315_right_eq : splitChild? row27031Orientation.signs box27031_12_gram279_right 0 0 0 7 (163089952817594) true = box27031_12_gram315_right := by decide +kernel

private def box27031_12_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram315_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_12_gram316_run0 : Option (Grid 12) := box27031_12_gram316_run0Rows.map Grid.ofRows
private theorem box27031_12_gram316_run0_eq : (box27031_12_gram315_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_12_gram316_run0 := by decide +kernel

private theorem box27031_12_gram316_run : box27031_12_gram315_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_12_gram316_run0 :=
  box27031_12_gram316_run0_eq

private def box27031_12_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram316_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram316_left : Option (Grid 12) := box27031_12_gram316_leftRows.map Grid.ofRows
private theorem box27031_12_gram316_left_eq : splitChild? row27031Orientation.signs box27031_12_gram316_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram316_left := by decide +kernel

private def box27031_12_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram316_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram316_right : Option (Grid 12) := box27031_12_gram316_rightRows.map Grid.ofRows
private theorem box27031_12_gram316_right_eq : splitChild? row27031Orientation.signs box27031_12_gram316_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram316_right := by decide +kernel

private def box27031_12_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram316_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_12_gram317_run0 : Option (Grid 12) := box27031_12_gram317_run0Rows.map Grid.ofRows
private theorem box27031_12_gram317_run0_eq : (box27031_12_gram316_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_12_gram317_run0 := by decide +kernel

private theorem box27031_12_gram317_run : box27031_12_gram316_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_12_gram317_run0 :=
  box27031_12_gram317_run0_eq

private def box27031_12_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram317_run0 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram317_left : Option (Grid 12) := box27031_12_gram317_leftRows.map Grid.ofRows
private theorem box27031_12_gram317_left_eq : splitChild? row27031Orientation.signs box27031_12_gram317_run0 0 0 0 10 (-45218545106857) false = box27031_12_gram317_left := by decide +kernel

private def box27031_12_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram317_run0 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram317_right : Option (Grid 12) := box27031_12_gram317_rightRows.map Grid.ofRows
private theorem box27031_12_gram317_right_eq : splitChild? row27031Orientation.signs box27031_12_gram317_run0 0 0 0 10 (-45218545106857) true = box27031_12_gram317_right := by decide +kernel

private def box27031_12_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram317_left.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_12_gram318_run0 : Option (Grid 12) := box27031_12_gram318_run0Rows.map Grid.ofRows
private theorem box27031_12_gram318_run0_eq : (box27031_12_gram317_left.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_12_gram318_run0 := by decide +kernel

private theorem box27031_12_gram318_run : box27031_12_gram317_left.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_12_gram318_run0 :=
  box27031_12_gram318_run0_eq

private def box27031_12_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram318_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram318_left : Option (Grid 12) := box27031_12_gram318_leftRows.map Grid.ofRows
private theorem box27031_12_gram318_left_eq : splitChild? row27031Orientation.signs box27031_12_gram318_run0 0 0 0 7 (140339654262071) false = box27031_12_gram318_left := by decide +kernel

private def box27031_12_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram318_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram318_right : Option (Grid 12) := box27031_12_gram318_rightRows.map Grid.ofRows
private theorem box27031_12_gram318_right_eq : splitChild? row27031Orientation.signs box27031_12_gram318_run0 0 0 0 7 (140339654262071) true = box27031_12_gram318_right := by decide +kernel

private def box27031_12_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram318_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram319_run0 : Option (Grid 12) := box27031_12_gram319_run0Rows.map Grid.ofRows
private theorem box27031_12_gram319_run0_eq : (box27031_12_gram318_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_12_gram319_run0 := by decide +kernel

private theorem box27031_12_gram319_run : box27031_12_gram318_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_12_gram319_run0 :=
  box27031_12_gram319_run0_eq

def box27031_12_gram319 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_12_gram319_checked : box27031_12_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram318_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram319_run (by decide +kernel)

private def box27031_12_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram318_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram320_run0 : Option (Grid 12) := box27031_12_gram320_run0Rows.map Grid.ofRows
private theorem box27031_12_gram320_run0_eq : (box27031_12_gram318_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_12_gram320_run0 := by decide +kernel

private theorem box27031_12_gram320_run : box27031_12_gram318_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_12_gram320_run0 :=
  box27031_12_gram320_run0_eq

def box27031_12_gram320 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_12_gram320_checked : box27031_12_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram318_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram320_run (by decide +kernel)

def box27031_12_gram318 : Tree 12 := .split 2 0xa430a410 0 7 (140339654262071) box27031_12_gram319 box27031_12_gram320
private theorem box27031_12_gram318_checked : box27031_12_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram317_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram318_run box27031_12_gram318_left_eq box27031_12_gram318_right_eq box27031_12_gram319_checked box27031_12_gram320_checked

private def box27031_12_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram317_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram321_run0 : Option (Grid 12) := box27031_12_gram321_run0Rows.map Grid.ofRows
private theorem box27031_12_gram321_run0_eq : (box27031_12_gram317_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram321_run0 := by decide +kernel

private theorem box27031_12_gram321_run : box27031_12_gram317_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram321_run0 :=
  box27031_12_gram321_run0_eq

private def box27031_12_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram321_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram321_left : Option (Grid 12) := box27031_12_gram321_leftRows.map Grid.ofRows
private theorem box27031_12_gram321_left_eq : splitChild? row27031Orientation.signs box27031_12_gram321_run0 0 0 0 7 (140339654262071) false = box27031_12_gram321_left := by decide +kernel

private def box27031_12_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram321_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram321_right : Option (Grid 12) := box27031_12_gram321_rightRows.map Grid.ofRows
private theorem box27031_12_gram321_right_eq : splitChild? row27031Orientation.signs box27031_12_gram321_run0 0 0 0 7 (140339654262071) true = box27031_12_gram321_right := by decide +kernel

private def box27031_12_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram321_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130))).map Grid.toRows)
private def box27031_12_gram322_run0 : Option (Grid 12) := box27031_12_gram322_run0Rows.map Grid.ofRows
private theorem box27031_12_gram322_run0_eq : (box27031_12_gram321_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130)) = box27031_12_gram322_run0 := by decide +kernel

private theorem box27031_12_gram322_run : box27031_12_gram321_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130) = box27031_12_gram322_run0 :=
  box27031_12_gram322_run0_eq

def box27031_12_gram322 : Tree 12 := .close 11 0x429792a1a97121a0a140917442a0a470a27071407130
private theorem box27031_12_gram322_checked : box27031_12_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram321_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram322_run (by decide +kernel)

private def box27031_12_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram321_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram323_run0 : Option (Grid 12) := box27031_12_gram323_run0Rows.map Grid.ofRows
private theorem box27031_12_gram323_run0_eq : (box27031_12_gram321_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270)) = box27031_12_gram323_run0 := by decide +kernel

private theorem box27031_12_gram323_run : box27031_12_gram321_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270) = box27031_12_gram323_run0 :=
  box27031_12_gram323_run0_eq

def box27031_12_gram323 : Tree 12 := .close 7 0x724074204297927442a0a470a270
private theorem box27031_12_gram323_checked : box27031_12_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram321_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram323_run (by decide +kernel)

def box27031_12_gram321 : Tree 12 := .split 1 0xa430 0 7 (140339654262071) box27031_12_gram322 box27031_12_gram323
private theorem box27031_12_gram321_checked : box27031_12_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram317_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram321_run box27031_12_gram321_left_eq box27031_12_gram321_right_eq box27031_12_gram322_checked box27031_12_gram323_checked

def box27031_12_gram317 : Tree 12 := .split 1 0x7340 0 10 (-45218545106857) box27031_12_gram318 box27031_12_gram321
private theorem box27031_12_gram317_checked : box27031_12_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram316_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram317_run box27031_12_gram317_left_eq box27031_12_gram317_right_eq box27031_12_gram318_checked box27031_12_gram321_checked

private theorem box27031_12_gram324_run : box27031_12_gram316_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram316_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram316_right

private def box27031_12_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram316_right 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram324_left : Option (Grid 12) := box27031_12_gram324_leftRows.map Grid.ofRows
private theorem box27031_12_gram324_left_eq : splitChild? row27031Orientation.signs box27031_12_gram316_right 0 0 0 10 (-45218545106857) false = box27031_12_gram324_left := by decide +kernel

private def box27031_12_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram316_right 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram324_right : Option (Grid 12) := box27031_12_gram324_rightRows.map Grid.ofRows
private theorem box27031_12_gram324_right_eq : splitChild? row27031Orientation.signs box27031_12_gram316_right 0 0 0 10 (-45218545106857) true = box27031_12_gram324_right := by decide +kernel

private def box27031_12_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram324_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_12_gram325_run0 : Option (Grid 12) := box27031_12_gram325_run0Rows.map Grid.ofRows
private theorem box27031_12_gram325_run0_eq : (box27031_12_gram324_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_12_gram325_run0 := by decide +kernel

private theorem box27031_12_gram325_run : box27031_12_gram324_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_12_gram325_run0 :=
  box27031_12_gram325_run0_eq

private def box27031_12_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram325_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram325_left : Option (Grid 12) := box27031_12_gram325_leftRows.map Grid.ofRows
private theorem box27031_12_gram325_left_eq : splitChild? row27031Orientation.signs box27031_12_gram325_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram325_left := by decide +kernel

private def box27031_12_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram325_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram325_right : Option (Grid 12) := box27031_12_gram325_rightRows.map Grid.ofRows
private theorem box27031_12_gram325_right_eq : splitChild? row27031Orientation.signs box27031_12_gram325_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram325_right := by decide +kernel

private def box27031_12_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram325_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_12_gram326_run0 : Option (Grid 12) := box27031_12_gram326_run0Rows.map Grid.ofRows
private theorem box27031_12_gram326_run0_eq : (box27031_12_gram325_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_12_gram326_run0 := by decide +kernel

private theorem box27031_12_gram326_run : box27031_12_gram325_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_12_gram326_run0 :=
  box27031_12_gram326_run0_eq

private def box27031_12_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram326_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram326_left : Option (Grid 12) := box27031_12_gram326_leftRows.map Grid.ofRows
private theorem box27031_12_gram326_left_eq : splitChild? row27031Orientation.signs box27031_12_gram326_run0 0 0 0 7 (140339654262071) false = box27031_12_gram326_left := by decide +kernel

private def box27031_12_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram326_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram326_right : Option (Grid 12) := box27031_12_gram326_rightRows.map Grid.ofRows
private theorem box27031_12_gram326_right_eq : splitChild? row27031Orientation.signs box27031_12_gram326_run0 0 0 0 7 (140339654262071) true = box27031_12_gram326_right := by decide +kernel

private def box27031_12_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram326_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270))).map Grid.toRows)
private def box27031_12_gram327_run0 : Option (Grid 12) := box27031_12_gram327_run0Rows.map Grid.ofRows
private theorem box27031_12_gram327_run0_eq : (box27031_12_gram326_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270)) = box27031_12_gram327_run0 := by decide +kernel

private theorem box27031_12_gram327_run : box27031_12_gram326_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270) = box27031_12_gram327_run0 :=
  box27031_12_gram327_run0_eq

def box27031_12_gram327 : Tree 12 := .close 7 0xa294a974927474a042a0a470a270
private theorem box27031_12_gram327_checked : box27031_12_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram326_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram327_run (by decide +kernel)

private def box27031_12_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram326_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram328_run0 : Option (Grid 12) := box27031_12_gram328_run0Rows.map Grid.ofRows
private theorem box27031_12_gram328_run0_eq : (box27031_12_gram326_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram328_run0 := by decide +kernel

private theorem box27031_12_gram328_run : box27031_12_gram326_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram328_run0 :=
  box27031_12_gram328_run0_eq

def box27031_12_gram328 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram328_checked : box27031_12_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram326_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram328_run (by decide +kernel)

def box27031_12_gram326 : Tree 12 := .split 1 0x4297 0 7 (140339654262071) box27031_12_gram327 box27031_12_gram328
private theorem box27031_12_gram326_checked : box27031_12_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram325_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram326_run box27031_12_gram326_left_eq box27031_12_gram326_right_eq box27031_12_gram327_checked box27031_12_gram328_checked

private def box27031_12_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram325_right.bind (run row27031Orientation.signs 14 0xa074704274a042a0a470a270a410a074a47171407130429773417140))).map Grid.toRows)
private def box27031_12_gram329_run0 : Option (Grid 12) := box27031_12_gram329_run0Rows.map Grid.ofRows
private theorem box27031_12_gram329_run0_eq : (box27031_12_gram325_right.bind (run row27031Orientation.signs 14 0xa074704274a042a0a470a270a410a074a47171407130429773417140)) = box27031_12_gram329_run0 := by decide +kernel

private theorem box27031_12_gram329_run : box27031_12_gram325_right.bind (run row27031Orientation.signs 14 0xa074704274a042a0a470a270a410a074a47171407130429773417140) = box27031_12_gram329_run0 :=
  box27031_12_gram329_run0_eq

def box27031_12_gram329 : Tree 12 := .close 14 0xa074704274a042a0a470a270a410a074a47171407130429773417140
private theorem box27031_12_gram329_checked : box27031_12_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram325_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram329_run (by decide +kernel)

def box27031_12_gram325 : Tree 12 := .split 3 0xa430a130a410 4 7 (-49338460039981) box27031_12_gram326 box27031_12_gram329
private theorem box27031_12_gram325_checked : box27031_12_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram324_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram325_run box27031_12_gram325_left_eq box27031_12_gram325_right_eq box27031_12_gram326_checked box27031_12_gram329_checked

private def box27031_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram324_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a310))).map Grid.toRows)
private def box27031_12_gram330_run0 : Option (Grid 12) := box27031_12_gram330_run0Rows.map Grid.ofRows
private theorem box27031_12_gram330_run0_eq : (box27031_12_gram324_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a310)) = box27031_12_gram330_run0 := by decide +kernel

private theorem box27031_12_gram330_run : box27031_12_gram324_right.bind (run row27031Orientation.signs 5 0x80a3a270a430a130a310) = box27031_12_gram330_run0 :=
  box27031_12_gram330_run0_eq

private def box27031_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram330_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram330_left : Option (Grid 12) := box27031_12_gram330_leftRows.map Grid.ofRows
private theorem box27031_12_gram330_left_eq : splitChild? row27031Orientation.signs box27031_12_gram330_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram330_left := by decide +kernel

private def box27031_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram330_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram330_right : Option (Grid 12) := box27031_12_gram330_rightRows.map Grid.ofRows
private theorem box27031_12_gram330_right_eq : splitChild? row27031Orientation.signs box27031_12_gram330_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram330_right := by decide +kernel

private theorem box27031_12_gram331_run : box27031_12_gram330_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram330_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram330_left

private def box27031_12_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram330_left 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram331_left : Option (Grid 12) := box27031_12_gram331_leftRows.map Grid.ofRows
private theorem box27031_12_gram331_left_eq : splitChild? row27031Orientation.signs box27031_12_gram330_left 0 0 0 7 (140339654262071) false = box27031_12_gram331_left := by decide +kernel

private def box27031_12_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram330_left 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram331_right : Option (Grid 12) := box27031_12_gram331_rightRows.map Grid.ofRows
private theorem box27031_12_gram331_right_eq : splitChild? row27031Orientation.signs box27031_12_gram330_left 0 0 0 7 (140339654262071) true = box27031_12_gram331_right := by decide +kernel

private def box27031_12_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram331_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram332_run0 : Option (Grid 12) := box27031_12_gram332_run0Rows.map Grid.ofRows
private theorem box27031_12_gram332_run0_eq : (box27031_12_gram331_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram332_run0 := by decide +kernel

private theorem box27031_12_gram332_run : box27031_12_gram331_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram332_run0 :=
  box27031_12_gram332_run0_eq

def box27031_12_gram332 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram332_checked : box27031_12_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram331_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram332_run (by decide +kernel)

private def box27031_12_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram331_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram333_run0 : Option (Grid 12) := box27031_12_gram333_run0Rows.map Grid.ofRows
private theorem box27031_12_gram333_run0_eq : (box27031_12_gram331_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram333_run0 := by decide +kernel

private theorem box27031_12_gram333_run : box27031_12_gram331_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram333_run0 :=
  box27031_12_gram333_run0_eq

def box27031_12_gram333 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram333_checked : box27031_12_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram331_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram333_run (by decide +kernel)

def box27031_12_gram331 : Tree 12 := .split 0 0x0 0 7 (140339654262071) box27031_12_gram332 box27031_12_gram333
private theorem box27031_12_gram331_checked : box27031_12_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram330_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram331_run box27031_12_gram331_left_eq box27031_12_gram331_right_eq box27031_12_gram332_checked box27031_12_gram333_checked

private def box27031_12_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram330_right.bind (run row27031Orientation.signs 17 0xa074704274a0a4808043704284a042a0a4708043a471847171407130429773417140))).map Grid.toRows)
private def box27031_12_gram334_run0 : Option (Grid 12) := box27031_12_gram334_run0Rows.map Grid.ofRows
private theorem box27031_12_gram334_run0_eq : (box27031_12_gram330_right.bind (run row27031Orientation.signs 17 0xa074704274a0a4808043704284a042a0a4708043a471847171407130429773417140)) = box27031_12_gram334_run0 := by decide +kernel

private theorem box27031_12_gram334_run : box27031_12_gram330_right.bind (run row27031Orientation.signs 17 0xa074704274a0a4808043704284a042a0a4708043a471847171407130429773417140) = box27031_12_gram334_run0 :=
  box27031_12_gram334_run0_eq

def box27031_12_gram334 : Tree 12 := .close 17 0xa074704274a0a4808043704284a042a0a4708043a471847171407130429773417140
private theorem box27031_12_gram334_checked : box27031_12_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram334_run (by decide +kernel)

def box27031_12_gram330 : Tree 12 := .split 5 0x80a3a270a430a130a310 4 7 (-49338460039981) box27031_12_gram331 box27031_12_gram334
private theorem box27031_12_gram330_checked : box27031_12_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram324_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram330_run box27031_12_gram330_left_eq box27031_12_gram330_right_eq box27031_12_gram331_checked box27031_12_gram334_checked

def box27031_12_gram324 : Tree 12 := .split 0 0x0 0 10 (-45218545106857) box27031_12_gram325 box27031_12_gram330
private theorem box27031_12_gram324_checked : box27031_12_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram316_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram324_run box27031_12_gram324_left_eq box27031_12_gram324_right_eq box27031_12_gram325_checked box27031_12_gram330_checked

def box27031_12_gram316 : Tree 12 := .split 2 0x73407120 4 7 (-72088758595504) box27031_12_gram317 box27031_12_gram324
private theorem box27031_12_gram316_checked : box27031_12_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram315_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram316_run box27031_12_gram316_left_eq box27031_12_gram316_right_eq box27031_12_gram317_checked box27031_12_gram324_checked

private def box27031_12_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram315_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram335_run0 : Option (Grid 12) := box27031_12_gram335_run0Rows.map Grid.ofRows
private theorem box27031_12_gram335_run0_eq : (box27031_12_gram315_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram335_run0 := by decide +kernel

private theorem box27031_12_gram335_run : box27031_12_gram315_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram335_run0 :=
  box27031_12_gram335_run0_eq

private def box27031_12_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_run0 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27031_12_gram335_left : Option (Grid 12) := box27031_12_gram335_leftRows.map Grid.ofRows
private theorem box27031_12_gram335_left_eq : splitChild? row27031Orientation.signs box27031_12_gram335_run0 0 0 4 7 (-72088758595504) false = box27031_12_gram335_left := by decide +kernel

private def box27031_12_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_run0 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27031_12_gram335_right : Option (Grid 12) := box27031_12_gram335_rightRows.map Grid.ofRows
private theorem box27031_12_gram335_right_eq : splitChild? row27031Orientation.signs box27031_12_gram335_run0 0 0 4 7 (-72088758595504) true = box27031_12_gram335_right := by decide +kernel

private theorem box27031_12_gram336_run : box27031_12_gram335_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram335_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram335_left

private def box27031_12_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_left 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram336_left : Option (Grid 12) := box27031_12_gram336_leftRows.map Grid.ofRows
private theorem box27031_12_gram336_left_eq : splitChild? row27031Orientation.signs box27031_12_gram335_left 0 0 0 7 (185840251373117) false = box27031_12_gram336_left := by decide +kernel

private def box27031_12_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_left 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram336_right : Option (Grid 12) := box27031_12_gram336_rightRows.map Grid.ofRows
private theorem box27031_12_gram336_right_eq : splitChild? row27031Orientation.signs box27031_12_gram335_left 0 0 0 7 (185840251373117) true = box27031_12_gram336_right := by decide +kernel

private def box27031_12_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram336_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340))).map Grid.toRows)
private def box27031_12_gram337_run0 : Option (Grid 12) := box27031_12_gram337_run0Rows.map Grid.ofRows
private theorem box27031_12_gram337_run0_eq : (box27031_12_gram336_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340)) = box27031_12_gram337_run0 := by decide +kernel

private theorem box27031_12_gram337_run : box27031_12_gram336_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340) = box27031_12_gram337_run0 :=
  box27031_12_gram337_run0_eq

private def box27031_12_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram337_run0 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27031_12_gram337_left : Option (Grid 12) := box27031_12_gram337_leftRows.map Grid.ofRows
private theorem box27031_12_gram337_left_eq : splitChild? row27031Orientation.signs box27031_12_gram337_run0 0 0 4 7 (-94839057151027) false = box27031_12_gram337_left := by decide +kernel

private def box27031_12_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram337_run0 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27031_12_gram337_right : Option (Grid 12) := box27031_12_gram337_rightRows.map Grid.ofRows
private theorem box27031_12_gram337_right_eq : splitChild? row27031Orientation.signs box27031_12_gram337_run0 0 0 4 7 (-94839057151027) true = box27031_12_gram337_right := by decide +kernel

private def box27031_12_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram337_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_12_gram338_run0 : Option (Grid 12) := box27031_12_gram338_run0Rows.map Grid.ofRows
private theorem box27031_12_gram338_run0_eq : (box27031_12_gram337_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140)) = box27031_12_gram338_run0 := by decide +kernel

private theorem box27031_12_gram338_run : box27031_12_gram337_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140) = box27031_12_gram338_run0 :=
  box27031_12_gram338_run0_eq

def box27031_12_gram338 : Tree 12 := .close 9 0x429792312130937491744270327073407140
private theorem box27031_12_gram338_checked : box27031_12_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram337_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram338_run (by decide +kernel)

private def box27031_12_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram337_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_12_gram339_run0 : Option (Grid 12) := box27031_12_gram339_run0Rows.map Grid.ofRows
private theorem box27031_12_gram339_run0_eq : (box27031_12_gram337_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_12_gram339_run0 := by decide +kernel

private theorem box27031_12_gram339_run : box27031_12_gram337_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_12_gram339_run0 :=
  box27031_12_gram339_run0_eq

def box27031_12_gram339 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_12_gram339_checked : box27031_12_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram337_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram339_run (by decide +kernel)

def box27031_12_gram337 : Tree 12 := .split 7 0x42a0a270a4304230713032707340 4 7 (-94839057151027) box27031_12_gram338 box27031_12_gram339
private theorem box27031_12_gram337_checked : box27031_12_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram336_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram337_run box27031_12_gram337_left_eq box27031_12_gram337_right_eq box27031_12_gram338_checked box27031_12_gram339_checked

private def box27031_12_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram336_right.bind (run row27031Orientation.signs 26 0x9742927192313240714021407420429793749274917442a0a470a270327073407140a430713070a2a072a270734070a2a072a270))).map Grid.toRows)
private def box27031_12_gram340_run0 : Option (Grid 12) := box27031_12_gram340_run0Rows.map Grid.ofRows
private theorem box27031_12_gram340_run0_eq : (box27031_12_gram336_right.bind (run row27031Orientation.signs 26 0x9742927192313240714021407420429793749274917442a0a470a270327073407140a430713070a2a072a270734070a2a072a270)) = box27031_12_gram340_run0 := by decide +kernel

private theorem box27031_12_gram340_run : box27031_12_gram336_right.bind (run row27031Orientation.signs 26 0x9742927192313240714021407420429793749274917442a0a470a270327073407140a430713070a2a072a270734070a2a072a270) = box27031_12_gram340_run0 :=
  box27031_12_gram340_run0_eq

def box27031_12_gram340 : Tree 12 := .close 26 0x9742927192313240714021407420429793749274917442a0a470a270327073407140a430713070a2a072a270734070a2a072a270
private theorem box27031_12_gram340_checked : box27031_12_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram336_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram340_run (by decide +kernel)

def box27031_12_gram336 : Tree 12 := .split 0 0x0 0 7 (185840251373117) box27031_12_gram337 box27031_12_gram340
private theorem box27031_12_gram336_checked : box27031_12_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram335_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram336_run box27031_12_gram336_left_eq box27031_12_gram336_right_eq box27031_12_gram337_checked box27031_12_gram340_checked

private theorem box27031_12_gram341_run : box27031_12_gram335_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram335_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram335_right

private def box27031_12_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_right 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram341_left : Option (Grid 12) := box27031_12_gram341_leftRows.map Grid.ofRows
private theorem box27031_12_gram341_left_eq : splitChild? row27031Orientation.signs box27031_12_gram335_right 0 0 0 7 (185840251373117) false = box27031_12_gram341_left := by decide +kernel

private def box27031_12_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram335_right 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram341_right : Option (Grid 12) := box27031_12_gram341_rightRows.map Grid.ofRows
private theorem box27031_12_gram341_right_eq : splitChild? row27031Orientation.signs box27031_12_gram335_right 0 0 0 7 (185840251373117) true = box27031_12_gram341_right := by decide +kernel

private def box27031_12_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram341_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_12_gram342_run0 : Option (Grid 12) := box27031_12_gram342_run0Rows.map Grid.ofRows
private theorem box27031_12_gram342_run0_eq : (box27031_12_gram341_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_12_gram342_run0 := by decide +kernel

private theorem box27031_12_gram342_run : box27031_12_gram341_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_12_gram342_run0 :=
  box27031_12_gram342_run0_eq

private def box27031_12_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram342_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27031_12_gram342_left : Option (Grid 12) := box27031_12_gram342_leftRows.map Grid.ofRows
private theorem box27031_12_gram342_left_eq : splitChild? row27031Orientation.signs box27031_12_gram342_run0 0 0 4 7 (-49338460039981) false = box27031_12_gram342_left := by decide +kernel

private def box27031_12_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram342_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27031_12_gram342_right : Option (Grid 12) := box27031_12_gram342_rightRows.map Grid.ofRows
private theorem box27031_12_gram342_right_eq : splitChild? row27031Orientation.signs box27031_12_gram342_run0 0 0 4 7 (-49338460039981) true = box27031_12_gram342_right := by decide +kernel

private def box27031_12_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram342_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_12_gram343_run0 : Option (Grid 12) := box27031_12_gram343_run0Rows.map Grid.ofRows
private theorem box27031_12_gram343_run0_eq : (box27031_12_gram342_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_12_gram343_run0 := by decide +kernel

private theorem box27031_12_gram343_run : box27031_12_gram342_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_12_gram343_run0 :=
  box27031_12_gram343_run0_eq

def box27031_12_gram343 : Tree 12 := .close 3 0x429792744270
private theorem box27031_12_gram343_checked : box27031_12_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram342_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram343_run (by decide +kernel)

private def box27031_12_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram342_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_12_gram344_run0 : Option (Grid 12) := box27031_12_gram344_run0Rows.map Grid.ofRows
private theorem box27031_12_gram344_run0_eq : (box27031_12_gram342_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_12_gram344_run0 := by decide +kernel

private theorem box27031_12_gram344_run : box27031_12_gram342_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_12_gram344_run0 :=
  box27031_12_gram344_run0_eq

def box27031_12_gram344 : Tree 12 := .close 2 0x74204297
private theorem box27031_12_gram344_checked : box27031_12_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram344_run (by decide +kernel)

def box27031_12_gram342 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-49338460039981) box27031_12_gram343 box27031_12_gram344
private theorem box27031_12_gram342_checked : box27031_12_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram341_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram342_run box27031_12_gram342_left_eq box27031_12_gram342_right_eq box27031_12_gram343_checked box27031_12_gram344_checked

private def box27031_12_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram341_right.bind (run row27031Orientation.signs 26 0x31949172927121a0a270a14071309274917470a2a07242a0a470a2707340a4307130a41070a2a072a270734070a2a072a2707320))).map Grid.toRows)
private def box27031_12_gram345_run0 : Option (Grid 12) := box27031_12_gram345_run0Rows.map Grid.ofRows
private theorem box27031_12_gram345_run0_eq : (box27031_12_gram341_right.bind (run row27031Orientation.signs 26 0x31949172927121a0a270a14071309274917470a2a07242a0a470a2707340a4307130a41070a2a072a270734070a2a072a2707320)) = box27031_12_gram345_run0 := by decide +kernel

private theorem box27031_12_gram345_run : box27031_12_gram341_right.bind (run row27031Orientation.signs 26 0x31949172927121a0a270a14071309274917470a2a07242a0a470a2707340a4307130a41070a2a072a270734070a2a072a2707320) = box27031_12_gram345_run0 :=
  box27031_12_gram345_run0_eq

def box27031_12_gram345 : Tree 12 := .close 26 0x31949172927121a0a270a14071309274917470a2a07242a0a470a2707340a4307130a41070a2a072a270734070a2a072a2707320
private theorem box27031_12_gram345_checked : box27031_12_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram341_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram345_run (by decide +kernel)

def box27031_12_gram341 : Tree 12 := .split 0 0x0 0 7 (185840251373117) box27031_12_gram342 box27031_12_gram345
private theorem box27031_12_gram341_checked : box27031_12_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram335_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram341_run box27031_12_gram341_left_eq box27031_12_gram341_right_eq box27031_12_gram342_checked box27031_12_gram345_checked

def box27031_12_gram335 : Tree 12 := .split 1 0x7320 4 7 (-72088758595504) box27031_12_gram336 box27031_12_gram341
private theorem box27031_12_gram335_checked : box27031_12_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram315_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram335_run box27031_12_gram335_left_eq box27031_12_gram335_right_eq box27031_12_gram336_checked box27031_12_gram341_checked

def box27031_12_gram315 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27031_12_gram316 box27031_12_gram335
private theorem box27031_12_gram315_checked : box27031_12_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram279_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram315_run box27031_12_gram315_left_eq box27031_12_gram315_right_eq box27031_12_gram316_checked box27031_12_gram335_checked

def box27031_12_gram279 : Tree 12 := .split 0 0x0 0 10 (-68557402938540) box27031_12_gram280 box27031_12_gram315
theorem box27031_12_gram279_checked : box27031_12_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram279_run box27031_12_gram279_left_eq box27031_12_gram279_right_eq box27031_12_gram280_checked box27031_12_gram315_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
