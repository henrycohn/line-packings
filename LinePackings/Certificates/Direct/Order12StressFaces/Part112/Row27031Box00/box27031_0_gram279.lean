module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box00.Bounds

/-! # Gram checks for row 27031 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_0_gram279_run : box27031_0_gram205_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram205_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram205_right

private def box27031_0_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram205_right 0 0 0 10 (-60506952112073) false).map Grid.toRows)
private def box27031_0_gram279_left : Option (Grid 12) := box27031_0_gram279_leftRows.map Grid.ofRows
private theorem box27031_0_gram279_left_eq : splitChild? row27031Orientation.signs box27031_0_gram205_right 0 0 0 10 (-60506952112073) false = box27031_0_gram279_left := by decide +kernel

private def box27031_0_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram205_right 0 0 0 10 (-60506952112073) true).map Grid.toRows)
private def box27031_0_gram279_right : Option (Grid 12) := box27031_0_gram279_rightRows.map Grid.ofRows
private theorem box27031_0_gram279_right_eq : splitChild? row27031Orientation.signs box27031_0_gram205_right 0 0 0 10 (-60506952112073) true = box27031_0_gram279_right := by decide +kernel

private def box27031_0_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram279_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_0_gram280_run0 : Option (Grid 12) := box27031_0_gram280_run0Rows.map Grid.ofRows
private theorem box27031_0_gram280_run0_eq : (box27031_0_gram279_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_0_gram280_run0 := by decide +kernel

private theorem box27031_0_gram280_run : box27031_0_gram279_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_0_gram280_run0 :=
  box27031_0_gram280_run0_eq

private def box27031_0_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram280_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram280_left : Option (Grid 12) := box27031_0_gram280_leftRows.map Grid.ofRows
private theorem box27031_0_gram280_left_eq : splitChild? row27031Orientation.signs box27031_0_gram280_run0 0 0 0 7 (156520458802562) false = box27031_0_gram280_left := by decide +kernel

private def box27031_0_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram280_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram280_right : Option (Grid 12) := box27031_0_gram280_rightRows.map Grid.ofRows
private theorem box27031_0_gram280_right_eq : splitChild? row27031Orientation.signs box27031_0_gram280_run0 0 0 0 7 (156520458802562) true = box27031_0_gram280_right := by decide +kernel

private def box27031_0_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram280_left.bind (run row27031Orientation.signs 1 0x7120))).map Grid.toRows)
private def box27031_0_gram281_run0 : Option (Grid 12) := box27031_0_gram281_run0Rows.map Grid.ofRows
private theorem box27031_0_gram281_run0_eq : (box27031_0_gram280_left.bind (run row27031Orientation.signs 1 0x7120)) = box27031_0_gram281_run0 := by decide +kernel

private theorem box27031_0_gram281_run : box27031_0_gram280_left.bind (run row27031Orientation.signs 1 0x7120) = box27031_0_gram281_run0 :=
  box27031_0_gram281_run0_eq

private def box27031_0_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram281_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram281_left : Option (Grid 12) := box27031_0_gram281_leftRows.map Grid.ofRows
private theorem box27031_0_gram281_left_eq : splitChild? row27031Orientation.signs box27031_0_gram281_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram281_left := by decide +kernel

private def box27031_0_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram281_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram281_right : Option (Grid 12) := box27031_0_gram281_rightRows.map Grid.ofRows
private theorem box27031_0_gram281_right_eq : splitChild? row27031Orientation.signs box27031_0_gram281_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram281_right := by decide +kernel

private theorem box27031_0_gram282_run : box27031_0_gram281_left.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram281_left :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram281_left

private def box27031_0_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram281_left 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram282_left : Option (Grid 12) := box27031_0_gram282_leftRows.map Grid.ofRows
private theorem box27031_0_gram282_left_eq : splitChild? row27031Orientation.signs box27031_0_gram281_left 0 0 0 10 (-84448679934302) false = box27031_0_gram282_left := by decide +kernel

private def box27031_0_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram281_left 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram282_right : Option (Grid 12) := box27031_0_gram282_rightRows.map Grid.ofRows
private theorem box27031_0_gram282_right_eq : splitChild? row27031Orientation.signs box27031_0_gram281_left 0 0 0 10 (-84448679934302) true = box27031_0_gram282_right := by decide +kernel

private def box27031_0_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram282_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410))).map Grid.toRows)
private def box27031_0_gram283_run0 : Option (Grid 12) := box27031_0_gram283_run0Rows.map Grid.ofRows
private theorem box27031_0_gram283_run0_eq : (box27031_0_gram282_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410)) = box27031_0_gram283_run0 := by decide +kernel

private theorem box27031_0_gram283_run : box27031_0_gram282_left.bind (run row27031Orientation.signs 5 0x4231423032a0a270a410) = box27031_0_gram283_run0 :=
  box27031_0_gram283_run0_eq

private def box27031_0_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram283_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram283_left : Option (Grid 12) := box27031_0_gram283_leftRows.map Grid.ofRows
private theorem box27031_0_gram283_left_eq : splitChild? row27031Orientation.signs box27031_0_gram283_run0 0 0 0 7 (132702028681120) false = box27031_0_gram283_left := by decide +kernel

private def box27031_0_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram283_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram283_right : Option (Grid 12) := box27031_0_gram283_rightRows.map Grid.ofRows
private theorem box27031_0_gram283_right_eq : splitChild? row27031Orientation.signs box27031_0_gram283_run0 0 0 0 7 (132702028681120) true = box27031_0_gram283_right := by decide +kernel

private def box27031_0_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram283_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_0_gram284_run0 : Option (Grid 12) := box27031_0_gram284_run0Rows.map Grid.ofRows
private theorem box27031_0_gram284_run0_eq : (box27031_0_gram283_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_0_gram284_run0 := by decide +kernel

private theorem box27031_0_gram284_run : box27031_0_gram283_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_0_gram284_run0 :=
  box27031_0_gram284_run0_eq

def box27031_0_gram284 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_0_gram284_checked : box27031_0_gram284.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram283_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram284_run (by decide +kernel)

private def box27031_0_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram283_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_0_gram285_run0 : Option (Grid 12) := box27031_0_gram285_run0Rows.map Grid.ofRows
private theorem box27031_0_gram285_run0_eq : (box27031_0_gram283_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_0_gram285_run0 := by decide +kernel

private theorem box27031_0_gram285_run : box27031_0_gram283_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_0_gram285_run0 :=
  box27031_0_gram285_run0_eq

def box27031_0_gram285 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_0_gram285_checked : box27031_0_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram283_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram285_run (by decide +kernel)

def box27031_0_gram283 : Tree 12 := .split 5 0x4231423032a0a270a410 0 7 (132702028681120) box27031_0_gram284 box27031_0_gram285
private theorem box27031_0_gram283_checked : box27031_0_gram283.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram282_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram283_run box27031_0_gram283_left_eq box27031_0_gram283_right_eq box27031_0_gram284_checked box27031_0_gram285_checked

private theorem box27031_0_gram286_run : box27031_0_gram282_right.bind (run row27031Orientation.signs 0 0x0) = box27031_0_gram282_right :=
  run_from_zero row27031Orientation.signs 0 box27031_0_gram282_right

private def box27031_0_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram282_right 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram286_left : Option (Grid 12) := box27031_0_gram286_leftRows.map Grid.ofRows
private theorem box27031_0_gram286_left_eq : splitChild? row27031Orientation.signs box27031_0_gram282_right 0 0 0 7 (132702028681120) false = box27031_0_gram286_left := by decide +kernel

private def box27031_0_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram282_right 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram286_right : Option (Grid 12) := box27031_0_gram286_rightRows.map Grid.ofRows
private theorem box27031_0_gram286_right_eq : splitChild? row27031Orientation.signs box27031_0_gram282_right 0 0 0 7 (132702028681120) true = box27031_0_gram286_right := by decide +kernel

private def box27031_0_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_0_gram287_run0 : Option (Grid 12) := box27031_0_gram287_run0Rows.map Grid.ofRows
private theorem box27031_0_gram287_run0_eq : (box27031_0_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_0_gram287_run0 := by decide +kernel

private theorem box27031_0_gram287_run : box27031_0_gram286_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_0_gram287_run0 :=
  box27031_0_gram287_run0_eq

def box27031_0_gram287 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_0_gram287_checked : box27031_0_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram286_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram287_run (by decide +kernel)

private def box27031_0_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_0_gram288_run0 : Option (Grid 12) := box27031_0_gram288_run0Rows.map Grid.ofRows
private theorem box27031_0_gram288_run0_eq : (box27031_0_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_0_gram288_run0 := by decide +kernel

private theorem box27031_0_gram288_run : box27031_0_gram286_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_0_gram288_run0 :=
  box27031_0_gram288_run0_eq

def box27031_0_gram288 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_0_gram288_checked : box27031_0_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram286_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram288_run (by decide +kernel)

def box27031_0_gram286 : Tree 12 := .split 0 0x0 0 7 (132702028681120) box27031_0_gram287 box27031_0_gram288
private theorem box27031_0_gram286_checked : box27031_0_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram282_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram286_run box27031_0_gram286_left_eq box27031_0_gram286_right_eq box27031_0_gram287_checked box27031_0_gram288_checked

def box27031_0_gram282 : Tree 12 := .split 0 0x0 0 10 (-84448679934302) box27031_0_gram283 box27031_0_gram286
private theorem box27031_0_gram282_checked : box27031_0_gram282.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram281_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram282_run box27031_0_gram282_left_eq box27031_0_gram282_right_eq box27031_0_gram283_checked box27031_0_gram286_checked

private def box27031_0_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram281_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140))).map Grid.toRows)
private def box27031_0_gram289_run0 : Option (Grid 12) := box27031_0_gram289_run0Rows.map Grid.ofRows
private theorem box27031_0_gram289_run0_eq : (box27031_0_gram281_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140)) = box27031_0_gram289_run0 := by decide +kernel

private theorem box27031_0_gram289_run : box27031_0_gram281_right.bind (run row27031Orientation.signs 9 0x74a0a470a410a074a4717140713073417140) = box27031_0_gram289_run0 :=
  box27031_0_gram289_run0_eq

def box27031_0_gram289 : Tree 12 := .close 9 0x74a0a470a410a074a4717140713073417140
private theorem box27031_0_gram289_checked : box27031_0_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram281_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram289_run (by decide +kernel)

def box27031_0_gram281 : Tree 12 := .split 1 0x7120 4 7 (-61246738316794) box27031_0_gram282 box27031_0_gram289
private theorem box27031_0_gram281_checked : box27031_0_gram281.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram280_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram281_run box27031_0_gram281_left_eq box27031_0_gram281_right_eq box27031_0_gram282_checked box27031_0_gram289_checked

private def box27031_0_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram280_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320))).map Grid.toRows)
private def box27031_0_gram290_run0 : Option (Grid 12) := box27031_0_gram290_run0Rows.map Grid.ofRows
private theorem box27031_0_gram290_run0_eq : (box27031_0_gram280_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320)) = box27031_0_gram290_run0 := by decide +kernel

private theorem box27031_0_gram290_run : box27031_0_gram280_right.bind (run row27031Orientation.signs 4 0x423032a0a2707320) = box27031_0_gram290_run0 :=
  box27031_0_gram290_run0_eq

private def box27031_0_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram290_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram290_left : Option (Grid 12) := box27031_0_gram290_leftRows.map Grid.ofRows
private theorem box27031_0_gram290_left_eq : splitChild? row27031Orientation.signs box27031_0_gram290_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram290_left := by decide +kernel

private def box27031_0_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram290_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram290_right : Option (Grid 12) := box27031_0_gram290_rightRows.map Grid.ofRows
private theorem box27031_0_gram290_right_eq : splitChild? row27031Orientation.signs box27031_0_gram290_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram290_right := by decide +kernel

private def box27031_0_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram290_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_0_gram291_run0 : Option (Grid 12) := box27031_0_gram291_run0Rows.map Grid.ofRows
private theorem box27031_0_gram291_run0_eq : (box27031_0_gram290_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_0_gram291_run0 := by decide +kernel

private theorem box27031_0_gram291_run : box27031_0_gram290_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_0_gram291_run0 :=
  box27031_0_gram291_run0_eq

private def box27031_0_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram291_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram291_left : Option (Grid 12) := box27031_0_gram291_leftRows.map Grid.ofRows
private theorem box27031_0_gram291_left_eq : splitChild? row27031Orientation.signs box27031_0_gram291_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram291_left := by decide +kernel

private def box27031_0_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram291_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram291_right : Option (Grid 12) := box27031_0_gram291_rightRows.map Grid.ofRows
private theorem box27031_0_gram291_right_eq : splitChild? row27031Orientation.signs box27031_0_gram291_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram291_right := by decide +kernel

private def box27031_0_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram291_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270))).map Grid.toRows)
private def box27031_0_gram292_run0 : Option (Grid 12) := box27031_0_gram292_run0Rows.map Grid.ofRows
private theorem box27031_0_gram292_run0_eq : (box27031_0_gram291_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270)) = box27031_0_gram292_run0 := by decide +kernel

private theorem box27031_0_gram292_run : box27031_0_gram291_left.bind (run row27031Orientation.signs 4 0x4231423032a0a270) = box27031_0_gram292_run0 :=
  box27031_0_gram292_run0_eq

private def box27031_0_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram292_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram292_left : Option (Grid 12) := box27031_0_gram292_leftRows.map Grid.ofRows
private theorem box27031_0_gram292_left_eq : splitChild? row27031Orientation.signs box27031_0_gram292_run0 0 0 0 7 (180338888924004) false = box27031_0_gram292_left := by decide +kernel

private def box27031_0_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram292_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram292_right : Option (Grid 12) := box27031_0_gram292_rightRows.map Grid.ofRows
private theorem box27031_0_gram292_right_eq : splitChild? row27031Orientation.signs box27031_0_gram292_run0 0 0 0 7 (180338888924004) true = box27031_0_gram292_right := by decide +kernel

private def box27031_0_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram292_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_0_gram293_run0 : Option (Grid 12) := box27031_0_gram293_run0Rows.map Grid.ofRows
private theorem box27031_0_gram293_run0_eq : (box27031_0_gram292_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_0_gram293_run0 := by decide +kernel

private theorem box27031_0_gram293_run : box27031_0_gram292_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_0_gram293_run0 :=
  box27031_0_gram293_run0_eq

def box27031_0_gram293 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_0_gram293_checked : box27031_0_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram292_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram293_run (by decide +kernel)

private def box27031_0_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram292_right.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a3707340714071307320))).map Grid.toRows)
private def box27031_0_gram294_run0 : Option (Grid 12) := box27031_0_gram294_run0Rows.map Grid.ofRows
private theorem box27031_0_gram294_run0_eq : (box27031_0_gram292_right.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a3707340714071307320)) = box27031_0_gram294_run0 := by decide +kernel

private theorem box27031_0_gram294_run : box27031_0_gram292_right.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a3707340714071307320) = box27031_0_gram294_run0 :=
  box27031_0_gram294_run0_eq

def box27031_0_gram294 : Tree 12 := .close 14 0x429792a1a97142a0a470a430a13021309174a3707340714071307320
private theorem box27031_0_gram294_checked : box27031_0_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram292_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram294_run (by decide +kernel)

def box27031_0_gram292 : Tree 12 := .split 4 0x4231423032a0a270 0 7 (180338888924004) box27031_0_gram293 box27031_0_gram294
private theorem box27031_0_gram292_checked : box27031_0_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram291_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram292_run box27031_0_gram292_left_eq box27031_0_gram292_right_eq box27031_0_gram293_checked box27031_0_gram294_checked

private def box27031_0_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram291_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_0_gram295_run0 : Option (Grid 12) := box27031_0_gram295_run0Rows.map Grid.ofRows
private theorem box27031_0_gram295_run0_eq : (box27031_0_gram291_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_0_gram295_run0 := by decide +kernel

private theorem box27031_0_gram295_run : box27031_0_gram291_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_0_gram295_run0 :=
  box27031_0_gram295_run0_eq

private def box27031_0_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram295_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram295_left : Option (Grid 12) := box27031_0_gram295_leftRows.map Grid.ofRows
private theorem box27031_0_gram295_left_eq : splitChild? row27031Orientation.signs box27031_0_gram295_run0 0 0 0 7 (180338888924004) false = box27031_0_gram295_left := by decide +kernel

private def box27031_0_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram295_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram295_right : Option (Grid 12) := box27031_0_gram295_rightRows.map Grid.ofRows
private theorem box27031_0_gram295_right_eq : splitChild? row27031Orientation.signs box27031_0_gram295_run0 0 0 0 7 (180338888924004) true = box27031_0_gram295_right := by decide +kernel

private def box27031_0_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram295_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a130713021309174a370a27073407130))).map Grid.toRows)
private def box27031_0_gram296_run0 : Option (Grid 12) := box27031_0_gram296_run0Rows.map Grid.ofRows
private theorem box27031_0_gram296_run0_eq : (box27031_0_gram295_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a130713021309174a370a27073407130)) = box27031_0_gram296_run0 := by decide +kernel

private theorem box27031_0_gram296_run : box27031_0_gram295_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a130713021309174a370a27073407130) = box27031_0_gram296_run0 :=
  box27031_0_gram296_run0_eq

def box27031_0_gram296 : Tree 12 := .close 14 0x429792a1a97142a0a470a430a130713021309174a370a27073407130
private theorem box27031_0_gram296_checked : box27031_0_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram295_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram296_run (by decide +kernel)

private def box27031_0_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram295_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9714270a1302130917442a0a370a27032707340714071307320))).map Grid.toRows)
private def box27031_0_gram297_run0 : Option (Grid 12) := box27031_0_gram297_run0Rows.map Grid.ofRows
private theorem box27031_0_gram297_run0_eq : (box27031_0_gram295_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9714270a1302130917442a0a370a27032707340714071307320)) = box27031_0_gram297_run0 := by decide +kernel

private theorem box27031_0_gram297_run : box27031_0_gram295_right.bind (run row27031Orientation.signs 16 0x7420429792a1a9714270a1302130917442a0a370a27032707340714071307320) = box27031_0_gram297_run0 :=
  box27031_0_gram297_run0_eq

def box27031_0_gram297 : Tree 12 := .close 16 0x7420429792a1a9714270a1302130917442a0a370a27032707340714071307320
private theorem box27031_0_gram297_checked : box27031_0_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram295_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram297_run (by decide +kernel)

def box27031_0_gram295 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (180338888924004) box27031_0_gram296 box27031_0_gram297
private theorem box27031_0_gram295_checked : box27031_0_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram291_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram295_run box27031_0_gram295_left_eq box27031_0_gram295_right_eq box27031_0_gram296_checked box27031_0_gram297_checked

def box27031_0_gram291 : Tree 12 := .split 2 0x42977340 0 10 (-84448679934302) box27031_0_gram292 box27031_0_gram295
private theorem box27031_0_gram291_checked : box27031_0_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram290_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram291_run box27031_0_gram291_left_eq box27031_0_gram291_right_eq box27031_0_gram292_checked box27031_0_gram295_checked

private def box27031_0_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram290_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram298_run0 : Option (Grid 12) := box27031_0_gram298_run0Rows.map Grid.ofRows
private theorem box27031_0_gram298_run0_eq : (box27031_0_gram290_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram298_run0 := by decide +kernel

private theorem box27031_0_gram298_run : box27031_0_gram290_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram298_run0 :=
  box27031_0_gram298_run0_eq

private def box27031_0_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram298_run0 0 0 0 10 (-84448679934302) false).map Grid.toRows)
private def box27031_0_gram298_left : Option (Grid 12) := box27031_0_gram298_leftRows.map Grid.ofRows
private theorem box27031_0_gram298_left_eq : splitChild? row27031Orientation.signs box27031_0_gram298_run0 0 0 0 10 (-84448679934302) false = box27031_0_gram298_left := by decide +kernel

private def box27031_0_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram298_run0 0 0 0 10 (-84448679934302) true).map Grid.toRows)
private def box27031_0_gram298_right : Option (Grid 12) := box27031_0_gram298_rightRows.map Grid.ofRows
private theorem box27031_0_gram298_right_eq : splitChild? row27031Orientation.signs box27031_0_gram298_run0 0 0 0 10 (-84448679934302) true = box27031_0_gram298_right := by decide +kernel

private def box27031_0_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram298_left.bind (run row27031Orientation.signs 14 0x42a7423174a032a0a470a340a43042302130a420a32032a0a270a410))).map Grid.toRows)
private def box27031_0_gram299_run0 : Option (Grid 12) := box27031_0_gram299_run0Rows.map Grid.ofRows
private theorem box27031_0_gram299_run0_eq : (box27031_0_gram298_left.bind (run row27031Orientation.signs 14 0x42a7423174a032a0a470a340a43042302130a420a32032a0a270a410)) = box27031_0_gram299_run0 := by decide +kernel

private theorem box27031_0_gram299_run : box27031_0_gram298_left.bind (run row27031Orientation.signs 14 0x42a7423174a032a0a470a340a43042302130a420a32032a0a270a410) = box27031_0_gram299_run0 :=
  box27031_0_gram299_run0_eq

def box27031_0_gram299 : Tree 12 := .close 14 0x42a7423174a032a0a470a340a43042302130a420a32032a0a270a410
private theorem box27031_0_gram299_checked : box27031_0_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram298_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram299_run (by decide +kernel)

private def box27031_0_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram298_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430))).map Grid.toRows)
private def box27031_0_gram300_run0 : Option (Grid 12) := box27031_0_gram300_run0Rows.map Grid.ofRows
private theorem box27031_0_gram300_run0_eq : (box27031_0_gram298_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430)) = box27031_0_gram300_run0 := by decide +kernel

private theorem box27031_0_gram300_run : box27031_0_gram298_right.bind (run row27031Orientation.signs 4 0x423032a0a270a430) = box27031_0_gram300_run0 :=
  box27031_0_gram300_run0_eq

private def box27031_0_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram300_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram300_left : Option (Grid 12) := box27031_0_gram300_leftRows.map Grid.ofRows
private theorem box27031_0_gram300_left_eq : splitChild? row27031Orientation.signs box27031_0_gram300_run0 0 0 0 7 (180338888924004) false = box27031_0_gram300_left := by decide +kernel

private def box27031_0_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram300_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram300_right : Option (Grid 12) := box27031_0_gram300_rightRows.map Grid.ofRows
private theorem box27031_0_gram300_right_eq : splitChild? row27031Orientation.signs box27031_0_gram300_run0 0 0 0 7 (180338888924004) true = box27031_0_gram300_right := by decide +kernel

private def box27031_0_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram300_left.bind (run row27031Orientation.signs 3 0x742042a0a270))).map Grid.toRows)
private def box27031_0_gram301_run0 : Option (Grid 12) := box27031_0_gram301_run0Rows.map Grid.ofRows
private theorem box27031_0_gram301_run0_eq : (box27031_0_gram300_left.bind (run row27031Orientation.signs 3 0x742042a0a270)) = box27031_0_gram301_run0 := by decide +kernel

private theorem box27031_0_gram301_run : box27031_0_gram300_left.bind (run row27031Orientation.signs 3 0x742042a0a270) = box27031_0_gram301_run0 :=
  box27031_0_gram301_run0_eq

def box27031_0_gram301 : Tree 12 := .close 3 0x742042a0a270
private theorem box27031_0_gram301_checked : box27031_0_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram300_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram301_run (by decide +kernel)

private def box27031_0_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram300_right.bind (run row27031Orientation.signs 6 0x70424270742070a242a0a270))).map Grid.toRows)
private def box27031_0_gram302_run0 : Option (Grid 12) := box27031_0_gram302_run0Rows.map Grid.ofRows
private theorem box27031_0_gram302_run0_eq : (box27031_0_gram300_right.bind (run row27031Orientation.signs 6 0x70424270742070a242a0a270)) = box27031_0_gram302_run0 := by decide +kernel

private theorem box27031_0_gram302_run : box27031_0_gram300_right.bind (run row27031Orientation.signs 6 0x70424270742070a242a0a270) = box27031_0_gram302_run0 :=
  box27031_0_gram302_run0_eq

def box27031_0_gram302 : Tree 12 := .close 6 0x70424270742070a242a0a270
private theorem box27031_0_gram302_checked : box27031_0_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram300_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram302_run (by decide +kernel)

def box27031_0_gram300 : Tree 12 := .split 4 0x423032a0a270a430 0 7 (180338888924004) box27031_0_gram301 box27031_0_gram302
private theorem box27031_0_gram300_checked : box27031_0_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram300_run box27031_0_gram300_left_eq box27031_0_gram300_right_eq box27031_0_gram301_checked box27031_0_gram302_checked

def box27031_0_gram298 : Tree 12 := .split 1 0x4297 0 10 (-84448679934302) box27031_0_gram299 box27031_0_gram300
private theorem box27031_0_gram298_checked : box27031_0_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram290_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram298_run box27031_0_gram298_left_eq box27031_0_gram298_right_eq box27031_0_gram299_checked box27031_0_gram300_checked

def box27031_0_gram290 : Tree 12 := .split 4 0x423032a0a2707320 4 7 (-61246738316794) box27031_0_gram291 box27031_0_gram298
private theorem box27031_0_gram290_checked : box27031_0_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram280_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram290_run box27031_0_gram290_left_eq box27031_0_gram290_right_eq box27031_0_gram291_checked box27031_0_gram298_checked

def box27031_0_gram280 : Tree 12 := .split 2 0xa130a410 0 7 (156520458802562) box27031_0_gram281 box27031_0_gram290
private theorem box27031_0_gram280_checked : box27031_0_gram280.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram279_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram280_run box27031_0_gram280_left_eq box27031_0_gram280_right_eq box27031_0_gram281_checked box27031_0_gram290_checked

private def box27031_0_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram279_right.bind (run row27031Orientation.signs 1 0xa410))).map Grid.toRows)
private def box27031_0_gram303_run0 : Option (Grid 12) := box27031_0_gram303_run0Rows.map Grid.ofRows
private theorem box27031_0_gram303_run0_eq : (box27031_0_gram279_right.bind (run row27031Orientation.signs 1 0xa410)) = box27031_0_gram303_run0 := by decide +kernel

private theorem box27031_0_gram303_run : box27031_0_gram279_right.bind (run row27031Orientation.signs 1 0xa410) = box27031_0_gram303_run0 :=
  box27031_0_gram303_run0_eq

private def box27031_0_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram303_run0 0 0 0 7 (156520458802562) false).map Grid.toRows)
private def box27031_0_gram303_left : Option (Grid 12) := box27031_0_gram303_leftRows.map Grid.ofRows
private theorem box27031_0_gram303_left_eq : splitChild? row27031Orientation.signs box27031_0_gram303_run0 0 0 0 7 (156520458802562) false = box27031_0_gram303_left := by decide +kernel

private def box27031_0_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram303_run0 0 0 0 7 (156520458802562) true).map Grid.toRows)
private def box27031_0_gram303_right : Option (Grid 12) := box27031_0_gram303_rightRows.map Grid.ofRows
private theorem box27031_0_gram303_right_eq : splitChild? row27031Orientation.signs box27031_0_gram303_run0 0 0 0 7 (156520458802562) true = box27031_0_gram303_right := by decide +kernel

private def box27031_0_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram303_left.bind (run row27031Orientation.signs 2 0xa2707120))).map Grid.toRows)
private def box27031_0_gram304_run0 : Option (Grid 12) := box27031_0_gram304_run0Rows.map Grid.ofRows
private theorem box27031_0_gram304_run0_eq : (box27031_0_gram303_left.bind (run row27031Orientation.signs 2 0xa2707120)) = box27031_0_gram304_run0 := by decide +kernel

private theorem box27031_0_gram304_run : box27031_0_gram303_left.bind (run row27031Orientation.signs 2 0xa2707120) = box27031_0_gram304_run0 :=
  box27031_0_gram304_run0_eq

private def box27031_0_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram304_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram304_left : Option (Grid 12) := box27031_0_gram304_leftRows.map Grid.ofRows
private theorem box27031_0_gram304_left_eq : splitChild? row27031Orientation.signs box27031_0_gram304_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram304_left := by decide +kernel

private def box27031_0_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram304_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram304_right : Option (Grid 12) := box27031_0_gram304_rightRows.map Grid.ofRows
private theorem box27031_0_gram304_right_eq : splitChild? row27031Orientation.signs box27031_0_gram304_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram304_right := by decide +kernel

private def box27031_0_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram304_left.bind (run row27031Orientation.signs 1 0xa497))).map Grid.toRows)
private def box27031_0_gram305_run0 : Option (Grid 12) := box27031_0_gram305_run0Rows.map Grid.ofRows
private theorem box27031_0_gram305_run0_eq : (box27031_0_gram304_left.bind (run row27031Orientation.signs 1 0xa497)) = box27031_0_gram305_run0 := by decide +kernel

private theorem box27031_0_gram305_run : box27031_0_gram304_left.bind (run row27031Orientation.signs 1 0xa497) = box27031_0_gram305_run0 :=
  box27031_0_gram305_run0_eq

private def box27031_0_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram305_run0 0 0 0 10 (-36565224289844) false).map Grid.toRows)
private def box27031_0_gram305_left : Option (Grid 12) := box27031_0_gram305_leftRows.map Grid.ofRows
private theorem box27031_0_gram305_left_eq : splitChild? row27031Orientation.signs box27031_0_gram305_run0 0 0 0 10 (-36565224289844) false = box27031_0_gram305_left := by decide +kernel

private def box27031_0_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram305_run0 0 0 0 10 (-36565224289844) true).map Grid.toRows)
private def box27031_0_gram305_right : Option (Grid 12) := box27031_0_gram305_rightRows.map Grid.ofRows
private theorem box27031_0_gram305_right_eq : splitChild? row27031Orientation.signs box27031_0_gram305_run0 0 0 0 10 (-36565224289844) true = box27031_0_gram305_right := by decide +kernel

private def box27031_0_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram305_left.bind (run row27031Orientation.signs 2 0xa430a130))).map Grid.toRows)
private def box27031_0_gram306_run0 : Option (Grid 12) := box27031_0_gram306_run0Rows.map Grid.ofRows
private theorem box27031_0_gram306_run0_eq : (box27031_0_gram305_left.bind (run row27031Orientation.signs 2 0xa430a130)) = box27031_0_gram306_run0 := by decide +kernel

private theorem box27031_0_gram306_run : box27031_0_gram305_left.bind (run row27031Orientation.signs 2 0xa430a130) = box27031_0_gram306_run0 :=
  box27031_0_gram306_run0_eq

private def box27031_0_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram306_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram306_left : Option (Grid 12) := box27031_0_gram306_leftRows.map Grid.ofRows
private theorem box27031_0_gram306_left_eq : splitChild? row27031Orientation.signs box27031_0_gram306_run0 0 0 0 7 (132702028681120) false = box27031_0_gram306_left := by decide +kernel

private def box27031_0_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram306_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram306_right : Option (Grid 12) := box27031_0_gram306_rightRows.map Grid.ofRows
private theorem box27031_0_gram306_right_eq : splitChild? row27031Orientation.signs box27031_0_gram306_run0 0 0 0 7 (132702028681120) true = box27031_0_gram306_right := by decide +kernel

private def box27031_0_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram306_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_0_gram307_run0 : Option (Grid 12) := box27031_0_gram307_run0Rows.map Grid.ofRows
private theorem box27031_0_gram307_run0_eq : (box27031_0_gram306_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_0_gram307_run0 := by decide +kernel

private theorem box27031_0_gram307_run : box27031_0_gram306_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_0_gram307_run0 :=
  box27031_0_gram307_run0_eq

def box27031_0_gram307 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_0_gram307_checked : box27031_0_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram306_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram307_run (by decide +kernel)

private def box27031_0_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram306_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_0_gram308_run0 : Option (Grid 12) := box27031_0_gram308_run0Rows.map Grid.ofRows
private theorem box27031_0_gram308_run0_eq : (box27031_0_gram306_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_0_gram308_run0 := by decide +kernel

private theorem box27031_0_gram308_run : box27031_0_gram306_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_0_gram308_run0 :=
  box27031_0_gram308_run0_eq

def box27031_0_gram308 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_0_gram308_checked : box27031_0_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram306_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram308_run (by decide +kernel)

def box27031_0_gram306 : Tree 12 := .split 2 0xa430a130 0 7 (132702028681120) box27031_0_gram307 box27031_0_gram308
private theorem box27031_0_gram306_checked : box27031_0_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram305_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram306_run box27031_0_gram306_left_eq box27031_0_gram306_right_eq box27031_0_gram307_checked box27031_0_gram308_checked

private def box27031_0_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram305_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_0_gram309_run0 : Option (Grid 12) := box27031_0_gram309_run0Rows.map Grid.ofRows
private theorem box27031_0_gram309_run0_eq : (box27031_0_gram305_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_0_gram309_run0 := by decide +kernel

private theorem box27031_0_gram309_run : box27031_0_gram305_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_0_gram309_run0 :=
  box27031_0_gram309_run0_eq

private def box27031_0_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram309_run0 0 0 0 7 (132702028681120) false).map Grid.toRows)
private def box27031_0_gram309_left : Option (Grid 12) := box27031_0_gram309_leftRows.map Grid.ofRows
private theorem box27031_0_gram309_left_eq : splitChild? row27031Orientation.signs box27031_0_gram309_run0 0 0 0 7 (132702028681120) false = box27031_0_gram309_left := by decide +kernel

private def box27031_0_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram309_run0 0 0 0 7 (132702028681120) true).map Grid.toRows)
private def box27031_0_gram309_right : Option (Grid 12) := box27031_0_gram309_rightRows.map Grid.ofRows
private theorem box27031_0_gram309_right_eq : splitChild? row27031Orientation.signs box27031_0_gram309_run0 0 0 0 7 (132702028681120) true = box27031_0_gram309_right := by decide +kernel

private def box27031_0_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram309_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_0_gram310_run0 : Option (Grid 12) := box27031_0_gram310_run0Rows.map Grid.ofRows
private theorem box27031_0_gram310_run0_eq : (box27031_0_gram309_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_0_gram310_run0 := by decide +kernel

private theorem box27031_0_gram310_run : box27031_0_gram309_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_0_gram310_run0 :=
  box27031_0_gram310_run0_eq

def box27031_0_gram310 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_0_gram310_checked : box27031_0_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram310_run (by decide +kernel)

private def box27031_0_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram309_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_0_gram311_run0 : Option (Grid 12) := box27031_0_gram311_run0Rows.map Grid.ofRows
private theorem box27031_0_gram311_run0_eq : (box27031_0_gram309_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_0_gram311_run0 := by decide +kernel

private theorem box27031_0_gram311_run : box27031_0_gram309_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_0_gram311_run0 :=
  box27031_0_gram311_run0_eq

def box27031_0_gram311 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_0_gram311_checked : box27031_0_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram309_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram311_run (by decide +kernel)

def box27031_0_gram309 : Tree 12 := .split 1 0xa430 0 7 (132702028681120) box27031_0_gram310 box27031_0_gram311
private theorem box27031_0_gram309_checked : box27031_0_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram305_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram309_run box27031_0_gram309_left_eq box27031_0_gram309_right_eq box27031_0_gram310_checked box27031_0_gram311_checked

def box27031_0_gram305 : Tree 12 := .split 1 0xa497 0 10 (-36565224289844) box27031_0_gram306 box27031_0_gram309
private theorem box27031_0_gram305_checked : box27031_0_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram304_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram305_run box27031_0_gram305_left_eq box27031_0_gram305_right_eq box27031_0_gram306_checked box27031_0_gram309_checked

private def box27031_0_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram304_right.bind (run row27031Orientation.signs 21 0xa480a4708043704284a042a0a4708043a471847187a0a13080a3a3707340734171407130429773417140))).map Grid.toRows)
private def box27031_0_gram312_run0 : Option (Grid 12) := box27031_0_gram312_run0Rows.map Grid.ofRows
private theorem box27031_0_gram312_run0_eq : (box27031_0_gram304_right.bind (run row27031Orientation.signs 21 0xa480a4708043704284a042a0a4708043a471847187a0a13080a3a3707340734171407130429773417140)) = box27031_0_gram312_run0 := by decide +kernel

private theorem box27031_0_gram312_run : box27031_0_gram304_right.bind (run row27031Orientation.signs 21 0xa480a4708043704284a042a0a4708043a471847187a0a13080a3a3707340734171407130429773417140) = box27031_0_gram312_run0 :=
  box27031_0_gram312_run0_eq

def box27031_0_gram312 : Tree 12 := .close 21 0xa480a4708043704284a042a0a4708043a471847187a0a13080a3a3707340734171407130429773417140
private theorem box27031_0_gram312_checked : box27031_0_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram304_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram312_run (by decide +kernel)

def box27031_0_gram304 : Tree 12 := .split 2 0xa2707120 4 7 (-61246738316794) box27031_0_gram305 box27031_0_gram312
private theorem box27031_0_gram304_checked : box27031_0_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram303_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram304_run box27031_0_gram304_left_eq box27031_0_gram304_right_eq box27031_0_gram305_checked box27031_0_gram312_checked

private def box27031_0_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram303_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_0_gram313_run0 : Option (Grid 12) := box27031_0_gram313_run0Rows.map Grid.ofRows
private theorem box27031_0_gram313_run0_eq : (box27031_0_gram303_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_0_gram313_run0 := by decide +kernel

private theorem box27031_0_gram313_run : box27031_0_gram303_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_0_gram313_run0 :=
  box27031_0_gram313_run0_eq

private def box27031_0_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram313_run0 0 0 4 7 (-61246738316794) false).map Grid.toRows)
private def box27031_0_gram313_left : Option (Grid 12) := box27031_0_gram313_leftRows.map Grid.ofRows
private theorem box27031_0_gram313_left_eq : splitChild? row27031Orientation.signs box27031_0_gram313_run0 0 0 4 7 (-61246738316794) false = box27031_0_gram313_left := by decide +kernel

private def box27031_0_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram313_run0 0 0 4 7 (-61246738316794) true).map Grid.toRows)
private def box27031_0_gram313_right : Option (Grid 12) := box27031_0_gram313_rightRows.map Grid.ofRows
private theorem box27031_0_gram313_right_eq : splitChild? row27031Orientation.signs box27031_0_gram313_run0 0 0 4 7 (-61246738316794) true = box27031_0_gram313_right := by decide +kernel

private def box27031_0_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram313_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram314_run0 : Option (Grid 12) := box27031_0_gram314_run0Rows.map Grid.ofRows
private theorem box27031_0_gram314_run0_eq : (box27031_0_gram313_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram314_run0 := by decide +kernel

private theorem box27031_0_gram314_run : box27031_0_gram313_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram314_run0 :=
  box27031_0_gram314_run0_eq

private def box27031_0_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram314_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram314_left : Option (Grid 12) := box27031_0_gram314_leftRows.map Grid.ofRows
private theorem box27031_0_gram314_left_eq : splitChild? row27031Orientation.signs box27031_0_gram314_run0 0 0 0 7 (180338888924004) false = box27031_0_gram314_left := by decide +kernel

private def box27031_0_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram314_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram314_right : Option (Grid 12) := box27031_0_gram314_rightRows.map Grid.ofRows
private theorem box27031_0_gram314_right_eq : splitChild? row27031Orientation.signs box27031_0_gram314_run0 0 0 0 7 (180338888924004) true = box27031_0_gram314_right := by decide +kernel

private def box27031_0_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram314_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340))).map Grid.toRows)
private def box27031_0_gram315_run0 : Option (Grid 12) := box27031_0_gram315_run0Rows.map Grid.ofRows
private theorem box27031_0_gram315_run0_eq : (box27031_0_gram314_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340)) = box27031_0_gram315_run0 := by decide +kernel

private theorem box27031_0_gram315_run : box27031_0_gram314_left.bind (run row27031Orientation.signs 7 0x7420429792744270423032707340) = box27031_0_gram315_run0 :=
  box27031_0_gram315_run0_eq

def box27031_0_gram315 : Tree 12 := .close 7 0x7420429792744270423032707340
private theorem box27031_0_gram315_checked : box27031_0_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram314_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram315_run (by decide +kernel)

private def box27031_0_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram314_right.bind (run row27031Orientation.signs 12 0x74204297927470a2a2704270423070a2a270327073407320))).map Grid.toRows)
private def box27031_0_gram316_run0 : Option (Grid 12) := box27031_0_gram316_run0Rows.map Grid.ofRows
private theorem box27031_0_gram316_run0_eq : (box27031_0_gram314_right.bind (run row27031Orientation.signs 12 0x74204297927470a2a2704270423070a2a270327073407320)) = box27031_0_gram316_run0 := by decide +kernel

private theorem box27031_0_gram316_run : box27031_0_gram314_right.bind (run row27031Orientation.signs 12 0x74204297927470a2a2704270423070a2a270327073407320) = box27031_0_gram316_run0 :=
  box27031_0_gram316_run0_eq

def box27031_0_gram316 : Tree 12 := .close 12 0x74204297927470a2a2704270423070a2a270327073407320
private theorem box27031_0_gram316_checked : box27031_0_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram314_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram316_run (by decide +kernel)

def box27031_0_gram314 : Tree 12 := .split 1 0x4297 0 7 (180338888924004) box27031_0_gram315 box27031_0_gram316
private theorem box27031_0_gram314_checked : box27031_0_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram313_left = true :=
  Tree.checkToFrom_split_eq box27031_0_gram314_run box27031_0_gram314_left_eq box27031_0_gram314_right_eq box27031_0_gram315_checked box27031_0_gram316_checked

private def box27031_0_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram313_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_0_gram317_run0 : Option (Grid 12) := box27031_0_gram317_run0Rows.map Grid.ofRows
private theorem box27031_0_gram317_run0_eq : (box27031_0_gram313_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_0_gram317_run0 := by decide +kernel

private theorem box27031_0_gram317_run : box27031_0_gram313_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_0_gram317_run0 :=
  box27031_0_gram317_run0_eq

private def box27031_0_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram317_run0 0 0 0 7 (180338888924004) false).map Grid.toRows)
private def box27031_0_gram317_left : Option (Grid 12) := box27031_0_gram317_leftRows.map Grid.ofRows
private theorem box27031_0_gram317_left_eq : splitChild? row27031Orientation.signs box27031_0_gram317_run0 0 0 0 7 (180338888924004) false = box27031_0_gram317_left := by decide +kernel

private def box27031_0_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_0_gram317_run0 0 0 0 7 (180338888924004) true).map Grid.toRows)
private def box27031_0_gram317_right : Option (Grid 12) := box27031_0_gram317_rightRows.map Grid.ofRows
private theorem box27031_0_gram317_right_eq : splitChild? row27031Orientation.signs box27031_0_gram317_run0 0 0 0 7 (180338888924004) true = box27031_0_gram317_right := by decide +kernel

private def box27031_0_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram317_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130))).map Grid.toRows)
private def box27031_0_gram318_run0 : Option (Grid 12) := box27031_0_gram318_run0Rows.map Grid.ofRows
private theorem box27031_0_gram318_run0_eq : (box27031_0_gram317_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130)) = box27031_0_gram318_run0 := by decide +kernel

private theorem box27031_0_gram318_run : box27031_0_gram317_left.bind (run row27031Orientation.signs 8 0x70424270423032707340734171407130) = box27031_0_gram318_run0 :=
  box27031_0_gram318_run0_eq

def box27031_0_gram318 : Tree 12 := .close 8 0x70424270423032707340734171407130
private theorem box27031_0_gram318_checked : box27031_0_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_0_gram318_run (by decide +kernel)

private def box27031_0_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_0_gram317_right.bind (run row27031Orientation.signs 7 0x70424270423070a2a27032707320))).map Grid.toRows)
private def box27031_0_gram319_run0 : Option (Grid 12) := box27031_0_gram319_run0Rows.map Grid.ofRows
private theorem box27031_0_gram319_run0_eq : (box27031_0_gram317_right.bind (run row27031Orientation.signs 7 0x70424270423070a2a27032707320)) = box27031_0_gram319_run0 := by decide +kernel

private theorem box27031_0_gram319_run : box27031_0_gram317_right.bind (run row27031Orientation.signs 7 0x70424270423070a2a27032707320) = box27031_0_gram319_run0 :=
  box27031_0_gram319_run0_eq

def box27031_0_gram319 : Tree 12 := .close 7 0x70424270423070a2a27032707320
private theorem box27031_0_gram319_checked : box27031_0_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_0_gram319_run (by decide +kernel)

def box27031_0_gram317 : Tree 12 := .split 1 0x4297 0 7 (180338888924004) box27031_0_gram318 box27031_0_gram319
private theorem box27031_0_gram317_checked : box27031_0_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram313_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram317_run box27031_0_gram317_left_eq box27031_0_gram317_right_eq box27031_0_gram318_checked box27031_0_gram319_checked

def box27031_0_gram313 : Tree 12 := .split 1 0x7320 4 7 (-61246738316794) box27031_0_gram314 box27031_0_gram317
private theorem box27031_0_gram313_checked : box27031_0_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram313_run box27031_0_gram313_left_eq box27031_0_gram313_right_eq box27031_0_gram314_checked box27031_0_gram317_checked

def box27031_0_gram303 : Tree 12 := .split 1 0xa410 0 7 (156520458802562) box27031_0_gram304 box27031_0_gram313
private theorem box27031_0_gram303_checked : box27031_0_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram279_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram303_run box27031_0_gram303_left_eq box27031_0_gram303_right_eq box27031_0_gram304_checked box27031_0_gram313_checked

def box27031_0_gram279 : Tree 12 := .split 0 0x0 0 10 (-60506952112073) box27031_0_gram280 box27031_0_gram303
theorem box27031_0_gram279_checked : box27031_0_gram279.checkToFrom row27031Orientation.signs (fun _ => false) box27031_0_gram205_right = true :=
  Tree.checkToFrom_split_eq box27031_0_gram279_run box27031_0_gram279_left_eq box27031_0_gram279_right_eq box27031_0_gram280_checked box27031_0_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
