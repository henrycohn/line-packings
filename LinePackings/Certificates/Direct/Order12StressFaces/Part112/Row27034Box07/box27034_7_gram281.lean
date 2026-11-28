module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box07.Bounds

/-! # Gram checks for row 27034 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_7_gram281_run : box27034_7_gram205_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram205_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram205_right

private def box27034_7_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram205_right 0 0 0 11 (65142783726486) false).map Grid.toRows)
private def box27034_7_gram281_left : Option (Grid 12) := box27034_7_gram281_leftRows.map Grid.ofRows
private theorem box27034_7_gram281_left_eq : splitChild? row27034Orientation.signs box27034_7_gram205_right 0 0 0 11 (65142783726486) false = box27034_7_gram281_left := by decide +kernel

private def box27034_7_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram205_right 0 0 0 11 (65142783726486) true).map Grid.toRows)
private def box27034_7_gram281_right : Option (Grid 12) := box27034_7_gram281_rightRows.map Grid.ofRows
private theorem box27034_7_gram281_right_eq : splitChild? row27034Orientation.signs box27034_7_gram205_right 0 0 0 11 (65142783726486) true = box27034_7_gram281_right := by decide +kernel

private theorem box27034_7_gram282_run : box27034_7_gram281_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram281_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram281_left

private def box27034_7_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram281_left 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram282_left : Option (Grid 12) := box27034_7_gram282_leftRows.map Grid.ofRows
private theorem box27034_7_gram282_left_eq : splitChild? row27034Orientation.signs box27034_7_gram281_left 0 0 0 6 (160344178163677) false = box27034_7_gram282_left := by decide +kernel

private def box27034_7_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram281_left 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram282_right : Option (Grid 12) := box27034_7_gram282_rightRows.map Grid.ofRows
private theorem box27034_7_gram282_right_eq : splitChild? row27034Orientation.signs box27034_7_gram281_left 0 0 0 6 (160344178163677) true = box27034_7_gram282_right := by decide +kernel

private theorem box27034_7_gram283_run : box27034_7_gram282_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram282_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram282_left

private def box27034_7_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram282_left 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram283_left : Option (Grid 12) := box27034_7_gram283_leftRows.map Grid.ofRows
private theorem box27034_7_gram283_left_eq : splitChild? row27034Orientation.signs box27034_7_gram282_left 0 0 4 6 (-67545793703079) false = box27034_7_gram283_left := by decide +kernel

private def box27034_7_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram282_left 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram283_right : Option (Grid 12) := box27034_7_gram283_rightRows.map Grid.ofRows
private theorem box27034_7_gram283_right_eq : splitChild? row27034Orientation.signs box27034_7_gram282_left 0 0 4 6 (-67545793703079) true = box27034_7_gram283_right := by decide +kernel

private theorem box27034_7_gram284_run : box27034_7_gram283_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram283_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram283_left

private def box27034_7_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram283_left 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram284_left : Option (Grid 12) := box27034_7_gram284_leftRows.map Grid.ofRows
private theorem box27034_7_gram284_left_eq : splitChild? row27034Orientation.signs box27034_7_gram283_left 0 0 0 11 (41542685948571) false = box27034_7_gram284_left := by decide +kernel

private def box27034_7_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram283_left 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram284_right : Option (Grid 12) := box27034_7_gram284_rightRows.map Grid.ofRows
private theorem box27034_7_gram284_right_eq : splitChild? row27034Orientation.signs box27034_7_gram283_left 0 0 0 11 (41542685948571) true = box27034_7_gram284_right := by decide +kernel

private def box27034_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram284_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_7_gram285_run0 : Option (Grid 12) := box27034_7_gram285_run0Rows.map Grid.ofRows
private theorem box27034_7_gram285_run0_eq : (box27034_7_gram284_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_7_gram285_run0 := by decide +kernel

private theorem box27034_7_gram285_run : box27034_7_gram284_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_7_gram285_run0 :=
  box27034_7_gram285_run0_eq

private def box27034_7_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram285_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram285_left : Option (Grid 12) := box27034_7_gram285_leftRows.map Grid.ofRows
private theorem box27034_7_gram285_left_eq : splitChild? row27034Orientation.signs box27034_7_gram285_run0 0 0 0 6 (137144582048527) false = box27034_7_gram285_left := by decide +kernel

private def box27034_7_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram285_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram285_right : Option (Grid 12) := box27034_7_gram285_rightRows.map Grid.ofRows
private theorem box27034_7_gram285_right_eq : splitChild? row27034Orientation.signs box27034_7_gram285_run0 0 0 0 6 (137144582048527) true = box27034_7_gram285_right := by decide +kernel

private def box27034_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram285_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_7_gram286_run0 : Option (Grid 12) := box27034_7_gram286_run0Rows.map Grid.ofRows
private theorem box27034_7_gram286_run0_eq : (box27034_7_gram285_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_7_gram286_run0 := by decide +kernel

private theorem box27034_7_gram286_run : box27034_7_gram285_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_7_gram286_run0 :=
  box27034_7_gram286_run0_eq

def box27034_7_gram286 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_7_gram286_checked : box27034_7_gram286.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram285_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram286_run (by decide +kernel)

private def box27034_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram285_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_7_gram287_run0 : Option (Grid 12) := box27034_7_gram287_run0Rows.map Grid.ofRows
private theorem box27034_7_gram287_run0_eq : (box27034_7_gram285_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_7_gram287_run0 := by decide +kernel

private theorem box27034_7_gram287_run : box27034_7_gram285_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_7_gram287_run0 :=
  box27034_7_gram287_run0_eq

def box27034_7_gram287 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_7_gram287_checked : box27034_7_gram287.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram285_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram287_run (by decide +kernel)

def box27034_7_gram285 : Tree 12 := .split 1 0xb410 0 6 (137144582048527) box27034_7_gram286 box27034_7_gram287
private theorem box27034_7_gram285_checked : box27034_7_gram285.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram284_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram285_run box27034_7_gram285_left_eq box27034_7_gram285_right_eq box27034_7_gram286_checked box27034_7_gram287_checked

private def box27034_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram284_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_7_gram288_run0 : Option (Grid 12) := box27034_7_gram288_run0Rows.map Grid.ofRows
private theorem box27034_7_gram288_run0_eq : (box27034_7_gram284_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_7_gram288_run0 := by decide +kernel

private theorem box27034_7_gram288_run : box27034_7_gram284_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_7_gram288_run0 :=
  box27034_7_gram288_run0_eq

private def box27034_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram288_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram288_left : Option (Grid 12) := box27034_7_gram288_leftRows.map Grid.ofRows
private theorem box27034_7_gram288_left_eq : splitChild? row27034Orientation.signs box27034_7_gram288_run0 0 0 0 6 (137144582048527) false = box27034_7_gram288_left := by decide +kernel

private def box27034_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram288_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram288_right : Option (Grid 12) := box27034_7_gram288_rightRows.map Grid.ofRows
private theorem box27034_7_gram288_right_eq : splitChild? row27034Orientation.signs box27034_7_gram288_run0 0 0 0 6 (137144582048527) true = box27034_7_gram288_right := by decide +kernel

private def box27034_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram288_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_7_gram289_run0 : Option (Grid 12) := box27034_7_gram289_run0Rows.map Grid.ofRows
private theorem box27034_7_gram289_run0_eq : (box27034_7_gram288_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_7_gram289_run0 := by decide +kernel

private theorem box27034_7_gram289_run : box27034_7_gram288_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_7_gram289_run0 :=
  box27034_7_gram289_run0_eq

def box27034_7_gram289 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_7_gram289_checked : box27034_7_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram288_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram289_run (by decide +kernel)

private def box27034_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram288_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120))).map Grid.toRows)
private def box27034_7_gram290_run0 : Option (Grid 12) := box27034_7_gram290_run0Rows.map Grid.ofRows
private theorem box27034_7_gram290_run0_eq : (box27034_7_gram288_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120)) = box27034_7_gram290_run0 := by decide +kernel

private theorem box27034_7_gram290_run : box27034_7_gram288_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120) = box27034_7_gram290_run0 :=
  box27034_7_gram290_run0_eq

def box27034_7_gram290 : Tree 12 := .close 10 0x4296926442b0b460b46363406310b26061406120
private theorem box27034_7_gram290_checked : box27034_7_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram288_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram290_run (by decide +kernel)

def box27034_7_gram288 : Tree 12 := .split 3 0xb430b410b310 0 6 (137144582048527) box27034_7_gram289 box27034_7_gram290
private theorem box27034_7_gram288_checked : box27034_7_gram288.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram284_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram288_run box27034_7_gram288_left_eq box27034_7_gram288_right_eq box27034_7_gram289_checked box27034_7_gram290_checked

def box27034_7_gram284 : Tree 12 := .split 0 0x0 0 11 (41542685948571) box27034_7_gram285 box27034_7_gram288
private theorem box27034_7_gram284_checked : box27034_7_gram284.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram283_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram284_run box27034_7_gram284_left_eq box27034_7_gram284_right_eq box27034_7_gram285_checked box27034_7_gram288_checked

private theorem box27034_7_gram291_run : box27034_7_gram283_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram283_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram283_right

private def box27034_7_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram283_right 0 0 0 11 (41542685948571) false).map Grid.toRows)
private def box27034_7_gram291_left : Option (Grid 12) := box27034_7_gram291_leftRows.map Grid.ofRows
private theorem box27034_7_gram291_left_eq : splitChild? row27034Orientation.signs box27034_7_gram283_right 0 0 0 11 (41542685948571) false = box27034_7_gram291_left := by decide +kernel

private def box27034_7_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram283_right 0 0 0 11 (41542685948571) true).map Grid.toRows)
private def box27034_7_gram291_right : Option (Grid 12) := box27034_7_gram291_rightRows.map Grid.ofRows
private theorem box27034_7_gram291_right_eq : splitChild? row27034Orientation.signs box27034_7_gram283_right 0 0 0 11 (41542685948571) true = box27034_7_gram291_right := by decide +kernel

private def box27034_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram291_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_7_gram292_run0 : Option (Grid 12) := box27034_7_gram292_run0Rows.map Grid.ofRows
private theorem box27034_7_gram292_run0_eq : (box27034_7_gram291_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_7_gram292_run0 := by decide +kernel

private theorem box27034_7_gram292_run : box27034_7_gram291_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_7_gram292_run0 :=
  box27034_7_gram292_run0_eq

private def box27034_7_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram292_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram292_left : Option (Grid 12) := box27034_7_gram292_leftRows.map Grid.ofRows
private theorem box27034_7_gram292_left_eq : splitChild? row27034Orientation.signs box27034_7_gram292_run0 0 0 0 6 (137144582048527) false = box27034_7_gram292_left := by decide +kernel

private def box27034_7_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram292_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram292_right : Option (Grid 12) := box27034_7_gram292_rightRows.map Grid.ofRows
private theorem box27034_7_gram292_right_eq : splitChild? row27034Orientation.signs box27034_7_gram292_run0 0 0 0 6 (137144582048527) true = box27034_7_gram292_right := by decide +kernel

private def box27034_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram292_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310))).map Grid.toRows)
private def box27034_7_gram293_run0 : Option (Grid 12) := box27034_7_gram293_run0Rows.map Grid.ofRows
private theorem box27034_7_gram293_run0_eq : (box27034_7_gram292_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310)) = box27034_7_gram293_run0 := by decide +kernel

private theorem box27034_7_gram293_run : box27034_7_gram292_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310) = box27034_7_gram293_run0 :=
  box27034_7_gram293_run0_eq

def box27034_7_gram293 : Tree 12 := .close 10 0xb05450b3504154b0b340546365b0b46063406310
private theorem box27034_7_gram293_checked : box27034_7_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram292_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram293_run (by decide +kernel)

private def box27034_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram292_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120))).map Grid.toRows)
private def box27034_7_gram294_run0 : Option (Grid 12) := box27034_7_gram294_run0Rows.map Grid.ofRows
private theorem box27034_7_gram294_run0_eq : (box27034_7_gram292_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120)) = box27034_7_gram294_run0 := by decide +kernel

private theorem box27034_7_gram294_run : box27034_7_gram292_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120) = box27034_7_gram294_run0 :=
  box27034_7_gram294_run0_eq

def box27034_7_gram294 : Tree 12 := .close 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120
private theorem box27034_7_gram294_checked : box27034_7_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram292_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram294_run (by decide +kernel)

def box27034_7_gram292 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (137144582048527) box27034_7_gram293 box27034_7_gram294
private theorem box27034_7_gram292_checked : box27034_7_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram291_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram292_run box27034_7_gram292_left_eq box27034_7_gram292_right_eq box27034_7_gram293_checked box27034_7_gram294_checked

private def box27034_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram291_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_7_gram295_run0 : Option (Grid 12) := box27034_7_gram295_run0Rows.map Grid.ofRows
private theorem box27034_7_gram295_run0_eq : (box27034_7_gram291_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_7_gram295_run0 := by decide +kernel

private theorem box27034_7_gram295_run : box27034_7_gram291_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_7_gram295_run0 :=
  box27034_7_gram295_run0_eq

private def box27034_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram295_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram295_left : Option (Grid 12) := box27034_7_gram295_leftRows.map Grid.ofRows
private theorem box27034_7_gram295_left_eq : splitChild? row27034Orientation.signs box27034_7_gram295_run0 0 0 0 6 (137144582048527) false = box27034_7_gram295_left := by decide +kernel

private def box27034_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram295_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram295_right : Option (Grid 12) := box27034_7_gram295_rightRows.map Grid.ofRows
private theorem box27034_7_gram295_right_eq : splitChild? row27034Orientation.signs box27034_7_gram295_run0 0 0 0 6 (137144582048527) true = box27034_7_gram295_right := by decide +kernel

private def box27034_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram295_left.bind (run row27034Orientation.signs 12 0xb0545463b04350b1b460b1606140b130b463614363406310))).map Grid.toRows)
private def box27034_7_gram296_run0 : Option (Grid 12) := box27034_7_gram296_run0Rows.map Grid.ofRows
private theorem box27034_7_gram296_run0_eq : (box27034_7_gram295_left.bind (run row27034Orientation.signs 12 0xb0545463b04350b1b460b1606140b130b463614363406310)) = box27034_7_gram296_run0 := by decide +kernel

private theorem box27034_7_gram296_run : box27034_7_gram295_left.bind (run row27034Orientation.signs 12 0xb0545463b04350b1b460b1606140b130b463614363406310) = box27034_7_gram296_run0 :=
  box27034_7_gram296_run0_eq

def box27034_7_gram296 : Tree 12 := .close 12 0xb0545463b04350b1b460b1606140b130b463614363406310
private theorem box27034_7_gram296_checked : box27034_7_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram295_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram296_run (by decide +kernel)

private def box27034_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram295_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_7_gram297_run0 : Option (Grid 12) := box27034_7_gram297_run0Rows.map Grid.ofRows
private theorem box27034_7_gram297_run0_eq : (box27034_7_gram295_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120)) = box27034_7_gram297_run0 := by decide +kernel

private theorem box27034_7_gram297_run : box27034_7_gram295_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120) = box27034_7_gram297_run0 :=
  box27034_7_gram297_run0_eq

def box27034_7_gram297 : Tree 12 := .close 11 0x64204296926464b042b0b460b46363406310b2606120
private theorem box27034_7_gram297_checked : box27034_7_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram295_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram297_run (by decide +kernel)

def box27034_7_gram295 : Tree 12 := .split 2 0xb430b310 0 6 (137144582048527) box27034_7_gram296 box27034_7_gram297
private theorem box27034_7_gram295_checked : box27034_7_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram291_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram295_run box27034_7_gram295_left_eq box27034_7_gram295_right_eq box27034_7_gram296_checked box27034_7_gram297_checked

def box27034_7_gram291 : Tree 12 := .split 0 0x0 0 11 (41542685948571) box27034_7_gram292 box27034_7_gram295
private theorem box27034_7_gram291_checked : box27034_7_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram283_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram291_run box27034_7_gram291_left_eq box27034_7_gram291_right_eq box27034_7_gram292_checked box27034_7_gram295_checked

def box27034_7_gram283 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box27034_7_gram284 box27034_7_gram291
private theorem box27034_7_gram283_checked : box27034_7_gram283.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram282_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram283_run box27034_7_gram283_left_eq box27034_7_gram283_right_eq box27034_7_gram284_checked box27034_7_gram291_checked

private def box27034_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram282_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_7_gram298_run0 : Option (Grid 12) := box27034_7_gram298_run0Rows.map Grid.ofRows
private theorem box27034_7_gram298_run0_eq : (box27034_7_gram282_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram298_run0 := by decide +kernel

private theorem box27034_7_gram298_run : box27034_7_gram282_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram298_run0 :=
  box27034_7_gram298_run0_eq

private def box27034_7_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram298_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram298_left : Option (Grid 12) := box27034_7_gram298_leftRows.map Grid.ofRows
private theorem box27034_7_gram298_left_eq : splitChild? row27034Orientation.signs box27034_7_gram298_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram298_left := by decide +kernel

private def box27034_7_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram298_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram298_right : Option (Grid 12) := box27034_7_gram298_rightRows.map Grid.ofRows
private theorem box27034_7_gram298_right_eq : splitChild? row27034Orientation.signs box27034_7_gram298_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram298_right := by decide +kernel

private def box27034_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram298_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_7_gram299_run0 : Option (Grid 12) := box27034_7_gram299_run0Rows.map Grid.ofRows
private theorem box27034_7_gram299_run0_eq : (box27034_7_gram298_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_7_gram299_run0 := by decide +kernel

private theorem box27034_7_gram299_run : box27034_7_gram298_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_7_gram299_run0 :=
  box27034_7_gram299_run0_eq

private def box27034_7_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram299_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram299_left : Option (Grid 12) := box27034_7_gram299_leftRows.map Grid.ofRows
private theorem box27034_7_gram299_left_eq : splitChild? row27034Orientation.signs box27034_7_gram299_run0 0 0 0 6 (183543774278826) false = box27034_7_gram299_left := by decide +kernel

private def box27034_7_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram299_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram299_right : Option (Grid 12) := box27034_7_gram299_rightRows.map Grid.ofRows
private theorem box27034_7_gram299_right_eq : splitChild? row27034Orientation.signs box27034_7_gram299_run0 0 0 0 6 (183543774278826) true = box27034_7_gram299_right := by decide +kernel

private def box27034_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram299_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_7_gram300_run0 : Option (Grid 12) := box27034_7_gram300_run0Rows.map Grid.ofRows
private theorem box27034_7_gram300_run0_eq : (box27034_7_gram299_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_7_gram300_run0 := by decide +kernel

private theorem box27034_7_gram300_run : box27034_7_gram299_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_7_gram300_run0 :=
  box27034_7_gram300_run0_eq

private def box27034_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram300_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27034_7_gram300_left : Option (Grid 12) := box27034_7_gram300_leftRows.map Grid.ofRows
private theorem box27034_7_gram300_left_eq : splitChild? row27034Orientation.signs box27034_7_gram300_run0 0 0 4 6 (-90745389818229) false = box27034_7_gram300_left := by decide +kernel

private def box27034_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram300_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27034_7_gram300_right : Option (Grid 12) := box27034_7_gram300_rightRows.map Grid.ofRows
private theorem box27034_7_gram300_right_eq : splitChild? row27034Orientation.signs box27034_7_gram300_run0 0 0 4 6 (-90745389818229) true = box27034_7_gram300_right := by decide +kernel

private def box27034_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_7_gram301_run0 : Option (Grid 12) := box27034_7_gram301_run0Rows.map Grid.ofRows
private theorem box27034_7_gram301_run0_eq : (box27034_7_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_7_gram301_run0 := by decide +kernel

private theorem box27034_7_gram301_run : box27034_7_gram300_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_7_gram301_run0 :=
  box27034_7_gram301_run0_eq

def box27034_7_gram301 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_7_gram301_checked : box27034_7_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram301_run (by decide +kernel)

private def box27034_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram300_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_7_gram302_run0 : Option (Grid 12) := box27034_7_gram302_run0Rows.map Grid.ofRows
private theorem box27034_7_gram302_run0_eq : (box27034_7_gram300_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_7_gram302_run0 := by decide +kernel

private theorem box27034_7_gram302_run : box27034_7_gram300_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_7_gram302_run0 :=
  box27034_7_gram302_run0_eq

def box27034_7_gram302 : Tree 12 := .close 3 0x429692644260
private theorem box27034_7_gram302_checked : box27034_7_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram302_run (by decide +kernel)

def box27034_7_gram300 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-90745389818229) box27034_7_gram301 box27034_7_gram302
private theorem box27034_7_gram300_checked : box27034_7_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram300_run box27034_7_gram300_left_eq box27034_7_gram300_right_eq box27034_7_gram301_checked box27034_7_gram302_checked

private def box27034_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram299_right.bind (run row27034Orientation.signs 21 0x429692b3b94242b0b460b260b410b3103210936460b2b062b26021606340631060b2b062b26061406120))).map Grid.toRows)
private def box27034_7_gram303_run0 : Option (Grid 12) := box27034_7_gram303_run0Rows.map Grid.ofRows
private theorem box27034_7_gram303_run0_eq : (box27034_7_gram299_right.bind (run row27034Orientation.signs 21 0x429692b3b94242b0b460b260b410b3103210936460b2b062b26021606340631060b2b062b26061406120)) = box27034_7_gram303_run0 := by decide +kernel

private theorem box27034_7_gram303_run : box27034_7_gram299_right.bind (run row27034Orientation.signs 21 0x429692b3b94242b0b460b260b410b3103210936460b2b062b26021606340631060b2b062b26061406120) = box27034_7_gram303_run0 :=
  box27034_7_gram303_run0_eq

def box27034_7_gram303 : Tree 12 := .close 21 0x429692b3b94242b0b460b260b410b3103210936460b2b062b26021606340631060b2b062b26061406120
private theorem box27034_7_gram303_checked : box27034_7_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram299_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram303_run (by decide +kernel)

def box27034_7_gram299 : Tree 12 := .split 1 0x4296 0 6 (183543774278826) box27034_7_gram300 box27034_7_gram303
private theorem box27034_7_gram299_checked : box27034_7_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram298_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram299_run box27034_7_gram299_left_eq box27034_7_gram299_right_eq box27034_7_gram300_checked box27034_7_gram303_checked

private def box27034_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram298_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_7_gram304_run0 : Option (Grid 12) := box27034_7_gram304_run0Rows.map Grid.ofRows
private theorem box27034_7_gram304_run0_eq : (box27034_7_gram298_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_7_gram304_run0 := by decide +kernel

private theorem box27034_7_gram304_run : box27034_7_gram298_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_7_gram304_run0 :=
  box27034_7_gram304_run0_eq

private def box27034_7_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram304_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram304_left : Option (Grid 12) := box27034_7_gram304_leftRows.map Grid.ofRows
private theorem box27034_7_gram304_left_eq : splitChild? row27034Orientation.signs box27034_7_gram304_run0 0 0 0 6 (183543774278826) false = box27034_7_gram304_left := by decide +kernel

private def box27034_7_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram304_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram304_right : Option (Grid 12) := box27034_7_gram304_rightRows.map Grid.ofRows
private theorem box27034_7_gram304_right_eq : splitChild? row27034Orientation.signs box27034_7_gram304_run0 0 0 0 6 (183543774278826) true = box27034_7_gram304_right := by decide +kernel

private def box27034_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram304_left.bind (run row27034Orientation.signs 23 0x64204296642042b0b450504154b0504154b0b460b410b160b0625061b2606140b43054636143b062b26063406310))).map Grid.toRows)
private def box27034_7_gram305_run0 : Option (Grid 12) := box27034_7_gram305_run0Rows.map Grid.ofRows
private theorem box27034_7_gram305_run0_eq : (box27034_7_gram304_left.bind (run row27034Orientation.signs 23 0x64204296642042b0b450504154b0504154b0b460b410b160b0625061b2606140b43054636143b062b26063406310)) = box27034_7_gram305_run0 := by decide +kernel

private theorem box27034_7_gram305_run : box27034_7_gram304_left.bind (run row27034Orientation.signs 23 0x64204296642042b0b450504154b0504154b0b460b410b160b0625061b2606140b43054636143b062b26063406310) = box27034_7_gram305_run0 :=
  box27034_7_gram305_run0_eq

def box27034_7_gram305 : Tree 12 := .close 23 0x64204296642042b0b450504154b0504154b0b460b410b160b0625061b2606140b43054636143b062b26063406310
private theorem box27034_7_gram305_checked : box27034_7_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram304_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram305_run (by decide +kernel)

private def box27034_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram304_right.bind (run row27034Orientation.signs 19 0xb6406420b062604242b0b460b260b430b41060b2b162b062b26060b2b062b260216061406120))).map Grid.toRows)
private def box27034_7_gram306_run0 : Option (Grid 12) := box27034_7_gram306_run0Rows.map Grid.ofRows
private theorem box27034_7_gram306_run0_eq : (box27034_7_gram304_right.bind (run row27034Orientation.signs 19 0xb6406420b062604242b0b460b260b430b41060b2b162b062b26060b2b062b260216061406120)) = box27034_7_gram306_run0 := by decide +kernel

private theorem box27034_7_gram306_run : box27034_7_gram304_right.bind (run row27034Orientation.signs 19 0xb6406420b062604242b0b460b260b430b41060b2b162b062b26060b2b062b260216061406120) = box27034_7_gram306_run0 :=
  box27034_7_gram306_run0_eq

def box27034_7_gram306 : Tree 12 := .close 19 0xb6406420b062604242b0b460b260b430b41060b2b162b062b26060b2b062b260216061406120
private theorem box27034_7_gram306_checked : box27034_7_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram304_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram306_run (by decide +kernel)

def box27034_7_gram304 : Tree 12 := .split 1 0x4296 0 6 (183543774278826) box27034_7_gram305 box27034_7_gram306
private theorem box27034_7_gram304_checked : box27034_7_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram298_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram304_run box27034_7_gram304_left_eq box27034_7_gram304_right_eq box27034_7_gram305_checked box27034_7_gram306_checked

def box27034_7_gram298 : Tree 12 := .split 1 0x6120 4 6 (-67545793703079) box27034_7_gram299 box27034_7_gram304
private theorem box27034_7_gram298_checked : box27034_7_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram282_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram298_run box27034_7_gram298_left_eq box27034_7_gram298_right_eq box27034_7_gram299_checked box27034_7_gram304_checked

def box27034_7_gram282 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box27034_7_gram283 box27034_7_gram298
private theorem box27034_7_gram282_checked : box27034_7_gram282.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram281_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram282_run box27034_7_gram282_left_eq box27034_7_gram282_right_eq box27034_7_gram283_checked box27034_7_gram298_checked

private theorem box27034_7_gram307_run : box27034_7_gram281_right.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram281_right :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram281_right

private def box27034_7_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram281_right 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box27034_7_gram307_left : Option (Grid 12) := box27034_7_gram307_leftRows.map Grid.ofRows
private theorem box27034_7_gram307_left_eq : splitChild? row27034Orientation.signs box27034_7_gram281_right 0 0 0 6 (160344178163677) false = box27034_7_gram307_left := by decide +kernel

private def box27034_7_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram281_right 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box27034_7_gram307_right : Option (Grid 12) := box27034_7_gram307_rightRows.map Grid.ofRows
private theorem box27034_7_gram307_right_eq : splitChild? row27034Orientation.signs box27034_7_gram281_right 0 0 0 6 (160344178163677) true = box27034_7_gram307_right := by decide +kernel

private theorem box27034_7_gram308_run : box27034_7_gram307_left.bind (run row27034Orientation.signs 0 0x0) = box27034_7_gram307_left :=
  run_from_zero row27034Orientation.signs 0 box27034_7_gram307_left

private def box27034_7_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram307_left 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram308_left : Option (Grid 12) := box27034_7_gram308_leftRows.map Grid.ofRows
private theorem box27034_7_gram308_left_eq : splitChild? row27034Orientation.signs box27034_7_gram307_left 0 0 4 6 (-67545793703079) false = box27034_7_gram308_left := by decide +kernel

private def box27034_7_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram307_left 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram308_right : Option (Grid 12) := box27034_7_gram308_rightRows.map Grid.ofRows
private theorem box27034_7_gram308_right_eq : splitChild? row27034Orientation.signs box27034_7_gram307_left 0 0 4 6 (-67545793703079) true = box27034_7_gram308_right := by decide +kernel

private def box27034_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram308_left.bind (run row27034Orientation.signs 2 0x42966140))).map Grid.toRows)
private def box27034_7_gram309_run0 : Option (Grid 12) := box27034_7_gram309_run0Rows.map Grid.ofRows
private theorem box27034_7_gram309_run0_eq : (box27034_7_gram308_left.bind (run row27034Orientation.signs 2 0x42966140)) = box27034_7_gram309_run0 := by decide +kernel

private theorem box27034_7_gram309_run : box27034_7_gram308_left.bind (run row27034Orientation.signs 2 0x42966140) = box27034_7_gram309_run0 :=
  box27034_7_gram309_run0_eq

private def box27034_7_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram309_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram309_left : Option (Grid 12) := box27034_7_gram309_leftRows.map Grid.ofRows
private theorem box27034_7_gram309_left_eq : splitChild? row27034Orientation.signs box27034_7_gram309_run0 0 0 0 11 (88742881504401) false = box27034_7_gram309_left := by decide +kernel

private def box27034_7_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram309_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram309_right : Option (Grid 12) := box27034_7_gram309_rightRows.map Grid.ofRows
private theorem box27034_7_gram309_right_eq : splitChild? row27034Orientation.signs box27034_7_gram309_run0 0 0 0 11 (88742881504401) true = box27034_7_gram309_right := by decide +kernel

private def box27034_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram309_left.bind (run row27034Orientation.signs 8 0x42b0421021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_7_gram310_run0 : Option (Grid 12) := box27034_7_gram310_run0Rows.map Grid.ofRows
private theorem box27034_7_gram310_run0_eq : (box27034_7_gram309_left.bind (run row27034Orientation.signs 8 0x42b0421021b0b260b430b130b410b310)) = box27034_7_gram310_run0 := by decide +kernel

private theorem box27034_7_gram310_run : box27034_7_gram309_left.bind (run row27034Orientation.signs 8 0x42b0421021b0b260b430b130b410b310) = box27034_7_gram310_run0 :=
  box27034_7_gram310_run0_eq

private def box27034_7_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram310_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram310_left : Option (Grid 12) := box27034_7_gram310_leftRows.map Grid.ofRows
private theorem box27034_7_gram310_left_eq : splitChild? row27034Orientation.signs box27034_7_gram310_run0 0 0 0 6 (137144582048527) false = box27034_7_gram310_left := by decide +kernel

private def box27034_7_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram310_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram310_right : Option (Grid 12) := box27034_7_gram310_rightRows.map Grid.ofRows
private theorem box27034_7_gram310_right_eq : splitChild? row27034Orientation.signs box27034_7_gram310_run0 0 0 0 6 (137144582048527) true = box27034_7_gram310_right := by decide +kernel

private def box27034_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram310_left.bind (run row27034Orientation.signs 13 0xb294b964926442b0b460642042969264b463b260426063406310))).map Grid.toRows)
private def box27034_7_gram311_run0 : Option (Grid 12) := box27034_7_gram311_run0Rows.map Grid.ofRows
private theorem box27034_7_gram311_run0_eq : (box27034_7_gram310_left.bind (run row27034Orientation.signs 13 0xb294b964926442b0b460642042969264b463b260426063406310)) = box27034_7_gram311_run0 := by decide +kernel

private theorem box27034_7_gram311_run : box27034_7_gram310_left.bind (run row27034Orientation.signs 13 0xb294b964926442b0b460642042969264b463b260426063406310) = box27034_7_gram311_run0 :=
  box27034_7_gram311_run0_eq

def box27034_7_gram311 : Tree 12 := .close 13 0xb294b964926442b0b460642042969264b463b260426063406310
private theorem box27034_7_gram311_checked : box27034_7_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram310_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram311_run (by decide +kernel)

private def box27034_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram310_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260))).map Grid.toRows)
private def box27034_7_gram312_run0 : Option (Grid 12) := box27034_7_gram312_run0Rows.map Grid.ofRows
private theorem box27034_7_gram312_run0_eq : (box27034_7_gram310_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260)) = box27034_7_gram312_run0 := by decide +kernel

private theorem box27034_7_gram312_run : box27034_7_gram310_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260) = box27034_7_gram312_run0 :=
  box27034_7_gram312_run0_eq

def box27034_7_gram312 : Tree 12 := .close 8 0x60424260642042969264429692644260
private theorem box27034_7_gram312_checked : box27034_7_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram310_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram312_run (by decide +kernel)

def box27034_7_gram310 : Tree 12 := .split 8 0x42b0421021b0b260b430b130b410b310 0 6 (137144582048527) box27034_7_gram311 box27034_7_gram312
private theorem box27034_7_gram310_checked : box27034_7_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram309_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram310_run box27034_7_gram310_left_eq box27034_7_gram310_right_eq box27034_7_gram311_checked box27034_7_gram312_checked

private def box27034_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram309_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b310))).map Grid.toRows)
private def box27034_7_gram313_run0 : Option (Grid 12) := box27034_7_gram313_run0Rows.map Grid.ofRows
private theorem box27034_7_gram313_run0_eq : (box27034_7_gram309_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b310)) = box27034_7_gram313_run0 := by decide +kernel

private theorem box27034_7_gram313_run : box27034_7_gram309_right.bind (run row27034Orientation.signs 6 0x4231421021b0b260b430b310) = box27034_7_gram313_run0 :=
  box27034_7_gram313_run0_eq

private def box27034_7_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram313_run0 0 0 0 6 (137144582048527) false).map Grid.toRows)
private def box27034_7_gram313_left : Option (Grid 12) := box27034_7_gram313_leftRows.map Grid.ofRows
private theorem box27034_7_gram313_left_eq : splitChild? row27034Orientation.signs box27034_7_gram313_run0 0 0 0 6 (137144582048527) false = box27034_7_gram313_left := by decide +kernel

private def box27034_7_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram313_run0 0 0 0 6 (137144582048527) true).map Grid.toRows)
private def box27034_7_gram313_right : Option (Grid 12) := box27034_7_gram313_rightRows.map Grid.ofRows
private theorem box27034_7_gram313_right_eq : splitChild? row27034Orientation.signs box27034_7_gram313_run0 0 0 0 6 (137144582048527) true = box27034_7_gram313_right := by decide +kernel

private def box27034_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram313_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_7_gram314_run0 : Option (Grid 12) := box27034_7_gram314_run0Rows.map Grid.ofRows
private theorem box27034_7_gram314_run0_eq : (box27034_7_gram313_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_7_gram314_run0 := by decide +kernel

private theorem box27034_7_gram314_run : box27034_7_gram313_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_7_gram314_run0 :=
  box27034_7_gram314_run0_eq

def box27034_7_gram314 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_7_gram314_checked : box27034_7_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram314_run (by decide +kernel)

private def box27034_7_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram313_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260))).map Grid.toRows)
private def box27034_7_gram315_run0 : Option (Grid 12) := box27034_7_gram315_run0Rows.map Grid.ofRows
private theorem box27034_7_gram315_run0_eq : (box27034_7_gram313_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260)) = box27034_7_gram315_run0 := by decide +kernel

private theorem box27034_7_gram315_run : box27034_7_gram313_right.bind (run row27034Orientation.signs 8 0x60424260642042969264429692644260) = box27034_7_gram315_run0 :=
  box27034_7_gram315_run0_eq

def box27034_7_gram315 : Tree 12 := .close 8 0x60424260642042969264429692644260
private theorem box27034_7_gram315_checked : box27034_7_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram315_run (by decide +kernel)

def box27034_7_gram313 : Tree 12 := .split 6 0x4231421021b0b260b430b310 0 6 (137144582048527) box27034_7_gram314 box27034_7_gram315
private theorem box27034_7_gram313_checked : box27034_7_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram309_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram313_run box27034_7_gram313_left_eq box27034_7_gram313_right_eq box27034_7_gram314_checked box27034_7_gram315_checked

def box27034_7_gram309 : Tree 12 := .split 2 0x42966140 0 11 (88742881504401) box27034_7_gram310 box27034_7_gram313
private theorem box27034_7_gram309_checked : box27034_7_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram308_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram309_run box27034_7_gram309_left_eq box27034_7_gram309_right_eq box27034_7_gram310_checked box27034_7_gram313_checked

private def box27034_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram308_right.bind (run row27034Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27034_7_gram316_run0 : Option (Grid 12) := box27034_7_gram316_run0Rows.map Grid.ofRows
private theorem box27034_7_gram316_run0_eq : (box27034_7_gram308_right.bind (run row27034Orientation.signs 1 0x6340)) = box27034_7_gram316_run0 := by decide +kernel

private theorem box27034_7_gram316_run : box27034_7_gram308_right.bind (run row27034Orientation.signs 1 0x6340) = box27034_7_gram316_run0 :=
  box27034_7_gram316_run0_eq

private def box27034_7_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram316_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram316_left : Option (Grid 12) := box27034_7_gram316_leftRows.map Grid.ofRows
private theorem box27034_7_gram316_left_eq : splitChild? row27034Orientation.signs box27034_7_gram316_run0 0 0 0 11 (88742881504401) false = box27034_7_gram316_left := by decide +kernel

private def box27034_7_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram316_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram316_right : Option (Grid 12) := box27034_7_gram316_rightRows.map Grid.ofRows
private theorem box27034_7_gram316_right_eq : splitChild? row27034Orientation.signs box27034_7_gram316_run0 0 0 0 11 (88742881504401) true = box27034_7_gram316_right := by decide +kernel

private def box27034_7_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram316_left.bind (run row27034Orientation.signs 15 0xb064b463634063106143631061436320321061b021b0b260b430b130b310))).map Grid.toRows)
private def box27034_7_gram317_run0 : Option (Grid 12) := box27034_7_gram317_run0Rows.map Grid.ofRows
private theorem box27034_7_gram317_run0_eq : (box27034_7_gram316_left.bind (run row27034Orientation.signs 15 0xb064b463634063106143631061436320321061b021b0b260b430b130b310)) = box27034_7_gram317_run0 := by decide +kernel

private theorem box27034_7_gram317_run : box27034_7_gram316_left.bind (run row27034Orientation.signs 15 0xb064b463634063106143631061436320321061b021b0b260b430b130b310) = box27034_7_gram317_run0 :=
  box27034_7_gram317_run0_eq

def box27034_7_gram317 : Tree 12 := .close 15 0xb064b463634063106143631061436320321061b021b0b260b430b130b310
private theorem box27034_7_gram317_checked : box27034_7_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram316_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram317_run (by decide +kernel)

private def box27034_7_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram316_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430))).map Grid.toRows)
private def box27034_7_gram318_run0 : Option (Grid 12) := box27034_7_gram318_run0Rows.map Grid.ofRows
private theorem box27034_7_gram318_run0_eq : (box27034_7_gram316_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430)) = box27034_7_gram318_run0 := by decide +kernel

private theorem box27034_7_gram318_run : box27034_7_gram316_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430) = box27034_7_gram318_run0 :=
  box27034_7_gram318_run0_eq

def box27034_7_gram318 : Tree 12 := .close 7 0x6420421042b621b0b460b260b430
private theorem box27034_7_gram318_checked : box27034_7_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram316_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram318_run (by decide +kernel)

def box27034_7_gram316 : Tree 12 := .split 1 0x6340 0 11 (88742881504401) box27034_7_gram317 box27034_7_gram318
private theorem box27034_7_gram316_checked : box27034_7_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram308_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram316_run box27034_7_gram316_left_eq box27034_7_gram316_right_eq box27034_7_gram317_checked box27034_7_gram318_checked

def box27034_7_gram308 : Tree 12 := .split 0 0x0 4 6 (-67545793703079) box27034_7_gram309 box27034_7_gram316
private theorem box27034_7_gram308_checked : box27034_7_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram307_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram308_run box27034_7_gram308_left_eq box27034_7_gram308_right_eq box27034_7_gram309_checked box27034_7_gram316_checked

private def box27034_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram307_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_7_gram319_run0 : Option (Grid 12) := box27034_7_gram319_run0Rows.map Grid.ofRows
private theorem box27034_7_gram319_run0_eq : (box27034_7_gram307_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_7_gram319_run0 := by decide +kernel

private theorem box27034_7_gram319_run : box27034_7_gram307_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_7_gram319_run0 :=
  box27034_7_gram319_run0_eq

private def box27034_7_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram319_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box27034_7_gram319_left : Option (Grid 12) := box27034_7_gram319_leftRows.map Grid.ofRows
private theorem box27034_7_gram319_left_eq : splitChild? row27034Orientation.signs box27034_7_gram319_run0 0 0 4 6 (-67545793703079) false = box27034_7_gram319_left := by decide +kernel

private def box27034_7_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram319_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box27034_7_gram319_right : Option (Grid 12) := box27034_7_gram319_rightRows.map Grid.ofRows
private theorem box27034_7_gram319_right_eq : splitChild? row27034Orientation.signs box27034_7_gram319_run0 0 0 4 6 (-67545793703079) true = box27034_7_gram319_right := by decide +kernel

private def box27034_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram319_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_7_gram320_run0 : Option (Grid 12) := box27034_7_gram320_run0Rows.map Grid.ofRows
private theorem box27034_7_gram320_run0_eq : (box27034_7_gram319_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_7_gram320_run0 := by decide +kernel

private theorem box27034_7_gram320_run : box27034_7_gram319_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_7_gram320_run0 :=
  box27034_7_gram320_run0_eq

private def box27034_7_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram320_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram320_left : Option (Grid 12) := box27034_7_gram320_leftRows.map Grid.ofRows
private theorem box27034_7_gram320_left_eq : splitChild? row27034Orientation.signs box27034_7_gram320_run0 0 0 0 11 (88742881504401) false = box27034_7_gram320_left := by decide +kernel

private def box27034_7_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram320_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram320_right : Option (Grid 12) := box27034_7_gram320_rightRows.map Grid.ofRows
private theorem box27034_7_gram320_right_eq : splitChild? row27034Orientation.signs box27034_7_gram320_run0 0 0 0 11 (88742881504401) true = box27034_7_gram320_right := by decide +kernel

private def box27034_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram320_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410))).map Grid.toRows)
private def box27034_7_gram321_run0 : Option (Grid 12) := box27034_7_gram321_run0Rows.map Grid.ofRows
private theorem box27034_7_gram321_run0_eq : (box27034_7_gram320_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410)) = box27034_7_gram321_run0 := by decide +kernel

private theorem box27034_7_gram321_run : box27034_7_gram320_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410) = box27034_7_gram321_run0 :=
  box27034_7_gram321_run0_eq

private def box27034_7_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram321_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram321_left : Option (Grid 12) := box27034_7_gram321_leftRows.map Grid.ofRows
private theorem box27034_7_gram321_left_eq : splitChild? row27034Orientation.signs box27034_7_gram321_run0 0 0 0 6 (183543774278826) false = box27034_7_gram321_left := by decide +kernel

private def box27034_7_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram321_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram321_right : Option (Grid 12) := box27034_7_gram321_rightRows.map Grid.ofRows
private theorem box27034_7_gram321_right_eq : splitChild? row27034Orientation.signs box27034_7_gram321_run0 0 0 0 6 (183543774278826) true = box27034_7_gram321_right := by decide +kernel

private def box27034_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram321_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310))).map Grid.toRows)
private def box27034_7_gram322_run0 : Option (Grid 12) := box27034_7_gram322_run0Rows.map Grid.ofRows
private theorem box27034_7_gram322_run0_eq : (box27034_7_gram321_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310)) = box27034_7_gram322_run0 := by decide +kernel

private theorem box27034_7_gram322_run : box27034_7_gram321_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310) = box27034_7_gram322_run0 :=
  box27034_7_gram322_run0_eq

def box27034_7_gram322 : Tree 12 := .close 14 0x429692b3b96342b0b410b31032109364b260b1602160634061406310
private theorem box27034_7_gram322_checked : box27034_7_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram321_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram322_run (by decide +kernel)

private def box27034_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram321_right.bind (run row27034Orientation.signs 8 0x60b2b260631060b242b0b26061406120))).map Grid.toRows)
private def box27034_7_gram323_run0 : Option (Grid 12) := box27034_7_gram323_run0Rows.map Grid.ofRows
private theorem box27034_7_gram323_run0_eq : (box27034_7_gram321_right.bind (run row27034Orientation.signs 8 0x60b2b260631060b242b0b26061406120)) = box27034_7_gram323_run0 := by decide +kernel

private theorem box27034_7_gram323_run : box27034_7_gram321_right.bind (run row27034Orientation.signs 8 0x60b2b260631060b242b0b26061406120) = box27034_7_gram323_run0 :=
  box27034_7_gram323_run0_eq

private def box27034_7_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram323_run0 0 0 4 6 (-90745389818229) false).map Grid.toRows)
private def box27034_7_gram323_left : Option (Grid 12) := box27034_7_gram323_leftRows.map Grid.ofRows
private theorem box27034_7_gram323_left_eq : splitChild? row27034Orientation.signs box27034_7_gram323_run0 0 0 4 6 (-90745389818229) false = box27034_7_gram323_left := by decide +kernel

private def box27034_7_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram323_run0 0 0 4 6 (-90745389818229) true).map Grid.toRows)
private def box27034_7_gram323_right : Option (Grid 12) := box27034_7_gram323_rightRows.map Grid.ofRows
private theorem box27034_7_gram323_right_eq : splitChild? row27034Orientation.signs box27034_7_gram323_run0 0 0 4 6 (-90745389818229) true = box27034_7_gram323_right := by decide +kernel

private def box27034_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram323_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_7_gram324_run0 : Option (Grid 12) := box27034_7_gram324_run0Rows.map Grid.ofRows
private theorem box27034_7_gram324_run0_eq : (box27034_7_gram323_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140)) = box27034_7_gram324_run0 := by decide +kernel

private theorem box27034_7_gram324_run : box27034_7_gram323_left.bind (run row27034Orientation.signs 9 0x429692313210936491644260216063406140) = box27034_7_gram324_run0 :=
  box27034_7_gram324_run0_eq

def box27034_7_gram324 : Tree 12 := .close 9 0x429692313210936491644260216063406140
private theorem box27034_7_gram324_checked : box27034_7_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram324_run (by decide +kernel)

private def box27034_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram323_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_7_gram325_run0 : Option (Grid 12) := box27034_7_gram325_run0Rows.map Grid.ofRows
private theorem box27034_7_gram325_run0_eq : (box27034_7_gram323_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_7_gram325_run0 := by decide +kernel

private theorem box27034_7_gram325_run : box27034_7_gram323_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_7_gram325_run0 :=
  box27034_7_gram325_run0_eq

def box27034_7_gram325 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_7_gram325_checked : box27034_7_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram325_run (by decide +kernel)

def box27034_7_gram323 : Tree 12 := .split 8 0x60b2b260631060b242b0b26061406120 4 6 (-90745389818229) box27034_7_gram324 box27034_7_gram325
private theorem box27034_7_gram323_checked : box27034_7_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram321_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram323_run box27034_7_gram323_left_eq box27034_7_gram323_right_eq box27034_7_gram324_checked box27034_7_gram325_checked

def box27034_7_gram321 : Tree 12 := .split 5 0x421021b0b260b430b410 0 6 (183543774278826) box27034_7_gram322 box27034_7_gram323
private theorem box27034_7_gram321_checked : box27034_7_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram320_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram321_run box27034_7_gram321_left_eq box27034_7_gram321_right_eq box27034_7_gram322_checked box27034_7_gram323_checked

private def box27034_7_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram320_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130))).map Grid.toRows)
private def box27034_7_gram326_run0 : Option (Grid 12) := box27034_7_gram326_run0Rows.map Grid.ofRows
private theorem box27034_7_gram326_run0_eq : (box27034_7_gram320_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130)) = box27034_7_gram326_run0 := by decide +kernel

private theorem box27034_7_gram326_run : box27034_7_gram320_right.bind (run row27034Orientation.signs 5 0x421021b0b260b430b130) = box27034_7_gram326_run0 :=
  box27034_7_gram326_run0_eq

private def box27034_7_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram326_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram326_left : Option (Grid 12) := box27034_7_gram326_leftRows.map Grid.ofRows
private theorem box27034_7_gram326_left_eq : splitChild? row27034Orientation.signs box27034_7_gram326_run0 0 0 0 6 (183543774278826) false = box27034_7_gram326_left := by decide +kernel

private def box27034_7_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram326_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram326_right : Option (Grid 12) := box27034_7_gram326_rightRows.map Grid.ofRows
private theorem box27034_7_gram326_right_eq : splitChild? row27034Orientation.signs box27034_7_gram326_run0 0 0 0 6 (183543774278826) true = box27034_7_gram326_right := by decide +kernel

private def box27034_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram326_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b460b410b3109364b160634061406310))).map Grid.toRows)
private def box27034_7_gram327_run0 : Option (Grid 12) := box27034_7_gram327_run0Rows.map Grid.ofRows
private theorem box27034_7_gram327_run0_eq : (box27034_7_gram326_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b460b410b3109364b160634061406310)) = box27034_7_gram327_run0 := by decide +kernel

private theorem box27034_7_gram327_run : box27034_7_gram326_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b460b410b3109364b160634061406310) = box27034_7_gram327_run0 :=
  box27034_7_gram327_run0_eq

def box27034_7_gram327 : Tree 12 := .close 12 0x429692b3b96342b0b460b410b3109364b160634061406310
private theorem box27034_7_gram327_checked : box27034_7_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram326_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram327_run (by decide +kernel)

private def box27034_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram326_right.bind (run row27034Orientation.signs 32 0x429692b3b9634231634021406420631032104296936492b342316140214064203210429692b3423121403210b964423121b0b140b420429692b3b410b3103210936421b0b1206310b260634061406120))).map Grid.toRows)
private def box27034_7_gram328_run0 : Option (Grid 12) := box27034_7_gram328_run0Rows.map Grid.ofRows
private theorem box27034_7_gram328_run0_eq : (box27034_7_gram326_right.bind (run row27034Orientation.signs 32 0x429692b3b9634231634021406420631032104296936492b342316140214064203210429692b3423121403210b964423121b0b140b420429692b3b410b3103210936421b0b1206310b260634061406120)) = box27034_7_gram328_run0 := by decide +kernel

private def box27034_7_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram328_run0.bind (run row27034Orientation.signs 8 0x429692b3b96342316340214064206310))).map Grid.toRows)
private def box27034_7_gram328_run32 : Option (Grid 12) := box27034_7_gram328_run32Rows.map Grid.ofRows
private theorem box27034_7_gram328_run32_eq : (box27034_7_gram328_run0.bind (run row27034Orientation.signs 8 0x429692b3b96342316340214064206310)) = box27034_7_gram328_run32 := by decide +kernel

private theorem box27034_7_gram328_run : box27034_7_gram326_right.bind (run row27034Orientation.signs 40 0x429692b3b9634231634021406420631032104296936492b342316140214064203210429692b3423121403210b964423121b0b140b420429692b3b410b3103210936421b0b1206310b260634061406120) = box27034_7_gram328_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x429692b3b9634231634021406420631032104296936492b342316140214064203210429692b3423121403210b964423121b0b140b420429692b3b410b3103210936421b0b1206310b260634061406120 box27034_7_gram328_run0_eq (box27034_7_gram328_run32_eq)

def box27034_7_gram328 : Tree 12 := .close 40 0x429692b3b9634231634021406420631032104296936492b342316140214064203210429692b3423121403210b964423121b0b140b420429692b3b410b3103210936421b0b1206310b260634061406120
private theorem box27034_7_gram328_checked : box27034_7_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram326_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram328_run (by decide +kernel)

def box27034_7_gram326 : Tree 12 := .split 5 0x421021b0b260b430b130 0 6 (183543774278826) box27034_7_gram327 box27034_7_gram328
private theorem box27034_7_gram326_checked : box27034_7_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram320_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram326_run box27034_7_gram326_left_eq box27034_7_gram326_right_eq box27034_7_gram327_checked box27034_7_gram328_checked

def box27034_7_gram320 : Tree 12 := .split 1 0x6140 0 11 (88742881504401) box27034_7_gram321 box27034_7_gram326
private theorem box27034_7_gram320_checked : box27034_7_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram320_run box27034_7_gram320_left_eq box27034_7_gram320_right_eq box27034_7_gram321_checked box27034_7_gram326_checked

private def box27034_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram319_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_7_gram329_run0 : Option (Grid 12) := box27034_7_gram329_run0Rows.map Grid.ofRows
private theorem box27034_7_gram329_run0_eq : (box27034_7_gram319_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_7_gram329_run0 := by decide +kernel

private theorem box27034_7_gram329_run : box27034_7_gram319_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_7_gram329_run0 :=
  box27034_7_gram329_run0_eq

private def box27034_7_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram329_run0 0 0 0 11 (88742881504401) false).map Grid.toRows)
private def box27034_7_gram329_left : Option (Grid 12) := box27034_7_gram329_leftRows.map Grid.ofRows
private theorem box27034_7_gram329_left_eq : splitChild? row27034Orientation.signs box27034_7_gram329_run0 0 0 0 11 (88742881504401) false = box27034_7_gram329_left := by decide +kernel

private def box27034_7_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram329_run0 0 0 0 11 (88742881504401) true).map Grid.toRows)
private def box27034_7_gram329_right : Option (Grid 12) := box27034_7_gram329_rightRows.map Grid.ofRows
private theorem box27034_7_gram329_right_eq : splitChild? row27034Orientation.signs box27034_7_gram329_run0 0 0 0 11 (88742881504401) true = box27034_7_gram329_right := by decide +kernel

private def box27034_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_7_gram330_run0 : Option (Grid 12) := box27034_7_gram330_run0Rows.map Grid.ofRows
private theorem box27034_7_gram330_run0_eq : (box27034_7_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_7_gram330_run0 := by decide +kernel

private theorem box27034_7_gram330_run : box27034_7_gram329_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_7_gram330_run0 :=
  box27034_7_gram330_run0_eq

private def box27034_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram330_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram330_left : Option (Grid 12) := box27034_7_gram330_leftRows.map Grid.ofRows
private theorem box27034_7_gram330_left_eq : splitChild? row27034Orientation.signs box27034_7_gram330_run0 0 0 0 6 (183543774278826) false = box27034_7_gram330_left := by decide +kernel

private def box27034_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram330_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram330_right : Option (Grid 12) := box27034_7_gram330_rightRows.map Grid.ofRows
private theorem box27034_7_gram330_right_eq : splitChild? row27034Orientation.signs box27034_7_gram330_run0 0 0 0 6 (183543774278826) true = box27034_7_gram330_right := by decide +kernel

private def box27034_7_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram330_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_7_gram331_run0 : Option (Grid 12) := box27034_7_gram331_run0Rows.map Grid.ofRows
private theorem box27034_7_gram331_run0_eq : (box27034_7_gram330_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_7_gram331_run0 := by decide +kernel

private theorem box27034_7_gram331_run : box27034_7_gram330_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_7_gram331_run0 :=
  box27034_7_gram331_run0_eq

def box27034_7_gram331 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_7_gram331_checked : box27034_7_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram330_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram331_run (by decide +kernel)

private def box27034_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram330_right.bind (run row27034Orientation.signs 18 0x906242b0b460b450926460b2504154b042b0504154b0b460b260b41050b1b16061406120))).map Grid.toRows)
private def box27034_7_gram332_run0 : Option (Grid 12) := box27034_7_gram332_run0Rows.map Grid.ofRows
private theorem box27034_7_gram332_run0_eq : (box27034_7_gram330_right.bind (run row27034Orientation.signs 18 0x906242b0b460b450926460b2504154b042b0504154b0b460b260b41050b1b16061406120)) = box27034_7_gram332_run0 := by decide +kernel

private theorem box27034_7_gram332_run : box27034_7_gram330_right.bind (run row27034Orientation.signs 18 0x906242b0b460b450926460b2504154b042b0504154b0b460b260b41050b1b16061406120) = box27034_7_gram332_run0 :=
  box27034_7_gram332_run0_eq

private def box27034_7_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram332_run0 0 0 4 6 (-44346197587930) false).map Grid.toRows)
private def box27034_7_gram332_left : Option (Grid 12) := box27034_7_gram332_leftRows.map Grid.ofRows
private theorem box27034_7_gram332_left_eq : splitChild? row27034Orientation.signs box27034_7_gram332_run0 0 0 4 6 (-44346197587930) false = box27034_7_gram332_left := by decide +kernel

private def box27034_7_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram332_run0 0 0 4 6 (-44346197587930) true).map Grid.toRows)
private def box27034_7_gram332_right : Option (Grid 12) := box27034_7_gram332_rightRows.map Grid.ofRows
private theorem box27034_7_gram332_right_eq : splitChild? row27034Orientation.signs box27034_7_gram332_run0 0 0 4 6 (-44346197587930) true = box27034_7_gram332_right := by decide +kernel

private def box27034_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram332_left.bind (run row27034Orientation.signs 4 0xb094b96490646420))).map Grid.toRows)
private def box27034_7_gram333_run0 : Option (Grid 12) := box27034_7_gram333_run0Rows.map Grid.ofRows
private theorem box27034_7_gram333_run0_eq : (box27034_7_gram332_left.bind (run row27034Orientation.signs 4 0xb094b96490646420)) = box27034_7_gram333_run0 := by decide +kernel

private theorem box27034_7_gram333_run : box27034_7_gram332_left.bind (run row27034Orientation.signs 4 0xb094b96490646420) = box27034_7_gram333_run0 :=
  box27034_7_gram333_run0_eq

def box27034_7_gram333 : Tree 12 := .close 4 0xb094b96490646420
private theorem box27034_7_gram333_checked : box27034_7_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram332_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram333_run (by decide +kernel)

private def box27034_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram332_right.bind (run row27034Orientation.signs 3 0xb06460426420))).map Grid.toRows)
private def box27034_7_gram334_run0 : Option (Grid 12) := box27034_7_gram334_run0Rows.map Grid.ofRows
private theorem box27034_7_gram334_run0_eq : (box27034_7_gram332_right.bind (run row27034Orientation.signs 3 0xb06460426420)) = box27034_7_gram334_run0 := by decide +kernel

private theorem box27034_7_gram334_run : box27034_7_gram332_right.bind (run row27034Orientation.signs 3 0xb06460426420) = box27034_7_gram334_run0 :=
  box27034_7_gram334_run0_eq

def box27034_7_gram334 : Tree 12 := .close 3 0xb06460426420
private theorem box27034_7_gram334_checked : box27034_7_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram332_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram334_run (by decide +kernel)

def box27034_7_gram332 : Tree 12 := .split 18 0x906242b0b460b450926460b2504154b042b0504154b0b460b260b41050b1b16061406120 4 6 (-44346197587930) box27034_7_gram333 box27034_7_gram334
private theorem box27034_7_gram332_checked : box27034_7_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram330_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram332_run box27034_7_gram332_left_eq box27034_7_gram332_right_eq box27034_7_gram333_checked box27034_7_gram334_checked

def box27034_7_gram330 : Tree 12 := .split 2 0xb430b310 0 6 (183543774278826) box27034_7_gram331 box27034_7_gram332
private theorem box27034_7_gram330_checked : box27034_7_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram329_left = true :=
  Tree.checkToFrom_split_eq box27034_7_gram330_run box27034_7_gram330_left_eq box27034_7_gram330_right_eq box27034_7_gram331_checked box27034_7_gram332_checked

private def box27034_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram329_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430))).map Grid.toRows)
private def box27034_7_gram335_run0 : Option (Grid 12) := box27034_7_gram335_run0Rows.map Grid.ofRows
private theorem box27034_7_gram335_run0_eq : (box27034_7_gram329_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430)) = box27034_7_gram335_run0 := by decide +kernel

private theorem box27034_7_gram335_run : box27034_7_gram329_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430) = box27034_7_gram335_run0 :=
  box27034_7_gram335_run0_eq

private def box27034_7_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram335_run0 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box27034_7_gram335_left : Option (Grid 12) := box27034_7_gram335_leftRows.map Grid.ofRows
private theorem box27034_7_gram335_left_eq : splitChild? row27034Orientation.signs box27034_7_gram335_run0 0 0 0 6 (183543774278826) false = box27034_7_gram335_left := by decide +kernel

private def box27034_7_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_7_gram335_run0 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box27034_7_gram335_right : Option (Grid 12) := box27034_7_gram335_rightRows.map Grid.ofRows
private theorem box27034_7_gram335_right_eq : splitChild? row27034Orientation.signs box27034_7_gram335_run0 0 0 0 6 (183543774278826) true = box27034_7_gram335_right := by decide +kernel

private def box27034_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram335_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_7_gram336_run0 : Option (Grid 12) := box27034_7_gram336_run0Rows.map Grid.ofRows
private theorem box27034_7_gram336_run0_eq : (box27034_7_gram335_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_7_gram336_run0 := by decide +kernel

private theorem box27034_7_gram336_run : box27034_7_gram335_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_7_gram336_run0 :=
  box27034_7_gram336_run0_eq

def box27034_7_gram336 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_7_gram336_checked : box27034_7_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram335_left = true :=
  Tree.checkToFrom_close_eq box27034_7_gram336_run (by decide +kernel)

private def box27034_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_7_gram335_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_7_gram337_run0 : Option (Grid 12) := box27034_7_gram337_run0Rows.map Grid.ofRows
private theorem box27034_7_gram337_run0_eq : (box27034_7_gram335_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_7_gram337_run0 := by decide +kernel

private theorem box27034_7_gram337_run : box27034_7_gram335_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_7_gram337_run0 :=
  box27034_7_gram337_run0_eq

def box27034_7_gram337 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_7_gram337_checked : box27034_7_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram335_right = true :=
  Tree.checkToFrom_close_eq box27034_7_gram337_run (by decide +kernel)

def box27034_7_gram335 : Tree 12 := .split 4 0x421021b0b260b430 0 6 (183543774278826) box27034_7_gram336 box27034_7_gram337
private theorem box27034_7_gram335_checked : box27034_7_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram329_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram335_run box27034_7_gram335_left_eq box27034_7_gram335_right_eq box27034_7_gram336_checked box27034_7_gram337_checked

def box27034_7_gram329 : Tree 12 := .split 1 0x4296 0 11 (88742881504401) box27034_7_gram330 box27034_7_gram335
private theorem box27034_7_gram329_checked : box27034_7_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram329_run box27034_7_gram329_left_eq box27034_7_gram329_right_eq box27034_7_gram330_checked box27034_7_gram335_checked

def box27034_7_gram319 : Tree 12 := .split 1 0x6120 4 6 (-67545793703079) box27034_7_gram320 box27034_7_gram329
private theorem box27034_7_gram319_checked : box27034_7_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram307_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram319_run box27034_7_gram319_left_eq box27034_7_gram319_right_eq box27034_7_gram320_checked box27034_7_gram329_checked

def box27034_7_gram307 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box27034_7_gram308 box27034_7_gram319
private theorem box27034_7_gram307_checked : box27034_7_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram281_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram307_run box27034_7_gram307_left_eq box27034_7_gram307_right_eq box27034_7_gram308_checked box27034_7_gram319_checked

def box27034_7_gram281 : Tree 12 := .split 0 0x0 0 11 (65142783726486) box27034_7_gram282 box27034_7_gram307
theorem box27034_7_gram281_checked : box27034_7_gram281.checkToFrom row27034Orientation.signs (fun _ => false) box27034_7_gram205_right = true :=
  Tree.checkToFrom_split_eq box27034_7_gram281_run box27034_7_gram281_left_eq box27034_7_gram281_right_eq box27034_7_gram282_checked box27034_7_gram307_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
