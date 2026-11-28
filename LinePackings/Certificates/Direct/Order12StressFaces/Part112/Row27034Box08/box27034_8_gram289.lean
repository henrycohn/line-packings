module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_8_gram289_run : box27034_8_gram209_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram209_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram209_right

private def box27034_8_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram209_right 0 0 0 11 (65818790487638) false).map Grid.toRows)
private def box27034_8_gram289_left : Option (Grid 12) := box27034_8_gram289_leftRows.map Grid.ofRows
private theorem box27034_8_gram289_left_eq : splitChild? row27034Orientation.signs box27034_8_gram209_right 0 0 0 11 (65818790487638) false = box27034_8_gram289_left := by decide +kernel

private def box27034_8_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram209_right 0 0 0 11 (65818790487638) true).map Grid.toRows)
private def box27034_8_gram289_right : Option (Grid 12) := box27034_8_gram289_rightRows.map Grid.ofRows
private theorem box27034_8_gram289_right_eq : splitChild? row27034Orientation.signs box27034_8_gram209_right 0 0 0 11 (65818790487638) true = box27034_8_gram289_right := by decide +kernel

private theorem box27034_8_gram290_run : box27034_8_gram289_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram289_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram289_left

private def box27034_8_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram289_left 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram290_left : Option (Grid 12) := box27034_8_gram290_leftRows.map Grid.ofRows
private theorem box27034_8_gram290_left_eq : splitChild? row27034Orientation.signs box27034_8_gram289_left 0 0 0 6 (160892363325204) false = box27034_8_gram290_left := by decide +kernel

private def box27034_8_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram289_left 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram290_right : Option (Grid 12) := box27034_8_gram290_rightRows.map Grid.ofRows
private theorem box27034_8_gram290_right_eq : splitChild? row27034Orientation.signs box27034_8_gram289_left 0 0 0 6 (160892363325204) true = box27034_8_gram290_right := by decide +kernel

private theorem box27034_8_gram291_run : box27034_8_gram290_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram290_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram290_left

private def box27034_8_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram290_left 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram291_left : Option (Grid 12) := box27034_8_gram291_leftRows.map Grid.ofRows
private theorem box27034_8_gram291_left_eq : splitChild? row27034Orientation.signs box27034_8_gram290_left 0 0 4 6 (-68451477373796) false = box27034_8_gram291_left := by decide +kernel

private def box27034_8_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram290_left 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram291_right : Option (Grid 12) := box27034_8_gram291_rightRows.map Grid.ofRows
private theorem box27034_8_gram291_right_eq : splitChild? row27034Orientation.signs box27034_8_gram290_left 0 0 4 6 (-68451477373796) true = box27034_8_gram291_right := by decide +kernel

private theorem box27034_8_gram292_run : box27034_8_gram291_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram291_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram291_left

private def box27034_8_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram291_left 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram292_left : Option (Grid 12) := box27034_8_gram292_leftRows.map Grid.ofRows
private theorem box27034_8_gram292_left_eq : splitChild? row27034Orientation.signs box27034_8_gram291_left 0 0 0 11 (42269787852093) false = box27034_8_gram292_left := by decide +kernel

private def box27034_8_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram291_left 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram292_right : Option (Grid 12) := box27034_8_gram292_rightRows.map Grid.ofRows
private theorem box27034_8_gram292_right_eq : splitChild? row27034Orientation.signs box27034_8_gram291_left 0 0 0 11 (42269787852093) true = box27034_8_gram292_right := by decide +kernel

private def box27034_8_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram292_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram293_run0 : Option (Grid 12) := box27034_8_gram293_run0Rows.map Grid.ofRows
private theorem box27034_8_gram293_run0_eq : (box27034_8_gram292_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram293_run0 := by decide +kernel

private theorem box27034_8_gram293_run : box27034_8_gram292_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram293_run0 :=
  box27034_8_gram293_run0_eq

private def box27034_8_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram293_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram293_left : Option (Grid 12) := box27034_8_gram293_leftRows.map Grid.ofRows
private theorem box27034_8_gram293_left_eq : splitChild? row27034Orientation.signs box27034_8_gram293_run0 0 0 0 6 (137782141837352) false = box27034_8_gram293_left := by decide +kernel

private def box27034_8_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram293_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram293_right : Option (Grid 12) := box27034_8_gram293_rightRows.map Grid.ofRows
private theorem box27034_8_gram293_right_eq : splitChild? row27034Orientation.signs box27034_8_gram293_run0 0 0 0 6 (137782141837352) true = box27034_8_gram293_right := by decide +kernel

private def box27034_8_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram293_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_8_gram294_run0 : Option (Grid 12) := box27034_8_gram294_run0Rows.map Grid.ofRows
private theorem box27034_8_gram294_run0_eq : (box27034_8_gram293_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_8_gram294_run0 := by decide +kernel

private theorem box27034_8_gram294_run : box27034_8_gram293_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_8_gram294_run0 :=
  box27034_8_gram294_run0_eq

def box27034_8_gram294 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_8_gram294_checked : box27034_8_gram294.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram293_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram294_run (by decide +kernel)

private def box27034_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram293_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_8_gram295_run0 : Option (Grid 12) := box27034_8_gram295_run0Rows.map Grid.ofRows
private theorem box27034_8_gram295_run0_eq : (box27034_8_gram293_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_8_gram295_run0 := by decide +kernel

private theorem box27034_8_gram295_run : box27034_8_gram293_right.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_8_gram295_run0 :=
  box27034_8_gram295_run0_eq

def box27034_8_gram295 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_8_gram295_checked : box27034_8_gram295.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram293_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram295_run (by decide +kernel)

def box27034_8_gram293 : Tree 12 := .split 1 0xb410 0 6 (137782141837352) box27034_8_gram294 box27034_8_gram295
private theorem box27034_8_gram293_checked : box27034_8_gram293.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram292_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram293_run box27034_8_gram293_left_eq box27034_8_gram293_right_eq box27034_8_gram294_checked box27034_8_gram295_checked

private def box27034_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram292_right.bind (run row27034Orientation.signs 3 0xb430b410b310))).map Grid.toRows)
private def box27034_8_gram296_run0 : Option (Grid 12) := box27034_8_gram296_run0Rows.map Grid.ofRows
private theorem box27034_8_gram296_run0_eq : (box27034_8_gram292_right.bind (run row27034Orientation.signs 3 0xb430b410b310)) = box27034_8_gram296_run0 := by decide +kernel

private theorem box27034_8_gram296_run : box27034_8_gram292_right.bind (run row27034Orientation.signs 3 0xb430b410b310) = box27034_8_gram296_run0 :=
  box27034_8_gram296_run0_eq

private def box27034_8_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram296_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram296_left : Option (Grid 12) := box27034_8_gram296_leftRows.map Grid.ofRows
private theorem box27034_8_gram296_left_eq : splitChild? row27034Orientation.signs box27034_8_gram296_run0 0 0 0 6 (137782141837352) false = box27034_8_gram296_left := by decide +kernel

private def box27034_8_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram296_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram296_right : Option (Grid 12) := box27034_8_gram296_rightRows.map Grid.ofRows
private theorem box27034_8_gram296_right_eq : splitChild? row27034Orientation.signs box27034_8_gram296_run0 0 0 0 6 (137782141837352) true = box27034_8_gram296_right := by decide +kernel

private def box27034_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram296_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260))).map Grid.toRows)
private def box27034_8_gram297_run0 : Option (Grid 12) := box27034_8_gram297_run0Rows.map Grid.ofRows
private theorem box27034_8_gram297_run0_eq : (box27034_8_gram296_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260)) = box27034_8_gram297_run0 := by decide +kernel

private theorem box27034_8_gram297_run : box27034_8_gram296_left.bind (run row27034Orientation.signs 6 0x64204296926442b0b460b260) = box27034_8_gram297_run0 :=
  box27034_8_gram297_run0_eq

def box27034_8_gram297 : Tree 12 := .close 6 0x64204296926442b0b460b260
private theorem box27034_8_gram297_checked : box27034_8_gram297.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram296_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram297_run (by decide +kernel)

private def box27034_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram296_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120))).map Grid.toRows)
private def box27034_8_gram298_run0 : Option (Grid 12) := box27034_8_gram298_run0Rows.map Grid.ofRows
private theorem box27034_8_gram298_run0_eq : (box27034_8_gram296_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120)) = box27034_8_gram298_run0 := by decide +kernel

private theorem box27034_8_gram298_run : box27034_8_gram296_right.bind (run row27034Orientation.signs 10 0x4296926442b0b460b46363406310b26061406120) = box27034_8_gram298_run0 :=
  box27034_8_gram298_run0_eq

def box27034_8_gram298 : Tree 12 := .close 10 0x4296926442b0b460b46363406310b26061406120
private theorem box27034_8_gram298_checked : box27034_8_gram298.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram296_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram298_run (by decide +kernel)

def box27034_8_gram296 : Tree 12 := .split 3 0xb430b410b310 0 6 (137782141837352) box27034_8_gram297 box27034_8_gram298
private theorem box27034_8_gram296_checked : box27034_8_gram296.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram292_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram296_run box27034_8_gram296_left_eq box27034_8_gram296_right_eq box27034_8_gram297_checked box27034_8_gram298_checked

def box27034_8_gram292 : Tree 12 := .split 0 0x0 0 11 (42269787852093) box27034_8_gram293 box27034_8_gram296
private theorem box27034_8_gram292_checked : box27034_8_gram292.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram291_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram292_run box27034_8_gram292_left_eq box27034_8_gram292_right_eq box27034_8_gram293_checked box27034_8_gram296_checked

private theorem box27034_8_gram299_run : box27034_8_gram291_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram291_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram291_right

private def box27034_8_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram291_right 0 0 0 11 (42269787852093) false).map Grid.toRows)
private def box27034_8_gram299_left : Option (Grid 12) := box27034_8_gram299_leftRows.map Grid.ofRows
private theorem box27034_8_gram299_left_eq : splitChild? row27034Orientation.signs box27034_8_gram291_right 0 0 0 11 (42269787852093) false = box27034_8_gram299_left := by decide +kernel

private def box27034_8_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram291_right 0 0 0 11 (42269787852093) true).map Grid.toRows)
private def box27034_8_gram299_right : Option (Grid 12) := box27034_8_gram299_rightRows.map Grid.ofRows
private theorem box27034_8_gram299_right_eq : splitChild? row27034Orientation.signs box27034_8_gram291_right 0 0 0 11 (42269787852093) true = box27034_8_gram299_right := by decide +kernel

private def box27034_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram299_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310))).map Grid.toRows)
private def box27034_8_gram300_run0 : Option (Grid 12) := box27034_8_gram300_run0Rows.map Grid.ofRows
private theorem box27034_8_gram300_run0_eq : (box27034_8_gram299_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310)) = box27034_8_gram300_run0 := by decide +kernel

private theorem box27034_8_gram300_run : box27034_8_gram299_left.bind (run row27034Orientation.signs 5 0x50b1b430b130b410b310) = box27034_8_gram300_run0 :=
  box27034_8_gram300_run0_eq

private def box27034_8_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram300_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram300_left : Option (Grid 12) := box27034_8_gram300_leftRows.map Grid.ofRows
private theorem box27034_8_gram300_left_eq : splitChild? row27034Orientation.signs box27034_8_gram300_run0 0 0 0 6 (137782141837352) false = box27034_8_gram300_left := by decide +kernel

private def box27034_8_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram300_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram300_right : Option (Grid 12) := box27034_8_gram300_rightRows.map Grid.ofRows
private theorem box27034_8_gram300_right_eq : splitChild? row27034Orientation.signs box27034_8_gram300_run0 0 0 0 6 (137782141837352) true = box27034_8_gram300_right := by decide +kernel

private def box27034_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram300_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310))).map Grid.toRows)
private def box27034_8_gram301_run0 : Option (Grid 12) := box27034_8_gram301_run0Rows.map Grid.ofRows
private theorem box27034_8_gram301_run0_eq : (box27034_8_gram300_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310)) = box27034_8_gram301_run0 := by decide +kernel

private theorem box27034_8_gram301_run : box27034_8_gram300_left.bind (run row27034Orientation.signs 10 0xb05450b3504154b0b340546365b0b46063406310) = box27034_8_gram301_run0 :=
  box27034_8_gram301_run0_eq

def box27034_8_gram301 : Tree 12 := .close 10 0xb05450b3504154b0b340546365b0b46063406310
private theorem box27034_8_gram301_checked : box27034_8_gram301.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram300_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram301_run (by decide +kernel)

private def box27034_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram300_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120))).map Grid.toRows)
private def box27034_8_gram302_run0 : Option (Grid 12) := box27034_8_gram302_run0Rows.map Grid.ofRows
private theorem box27034_8_gram302_run0_eq : (box27034_8_gram300_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120)) = box27034_8_gram302_run0 := by decide +kernel

private theorem box27034_8_gram302_run : box27034_8_gram300_right.bind (run row27034Orientation.signs 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120) = box27034_8_gram302_run0 :=
  box27034_8_gram302_run0_eq

def box27034_8_gram302 : Tree 12 := .close 21 0x934193409140914390439362906232b0b34090b6b964926442b0b460b463634063109364b26063406120
private theorem box27034_8_gram302_checked : box27034_8_gram302.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram300_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram302_run (by decide +kernel)

def box27034_8_gram300 : Tree 12 := .split 5 0x50b1b430b130b410b310 0 6 (137782141837352) box27034_8_gram301 box27034_8_gram302
private theorem box27034_8_gram300_checked : box27034_8_gram300.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram299_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram300_run box27034_8_gram300_left_eq box27034_8_gram300_right_eq box27034_8_gram301_checked box27034_8_gram302_checked

private def box27034_8_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram299_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_8_gram303_run0 : Option (Grid 12) := box27034_8_gram303_run0Rows.map Grid.ofRows
private theorem box27034_8_gram303_run0_eq : (box27034_8_gram299_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_8_gram303_run0 := by decide +kernel

private theorem box27034_8_gram303_run : box27034_8_gram299_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_8_gram303_run0 :=
  box27034_8_gram303_run0_eq

private def box27034_8_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram303_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram303_left : Option (Grid 12) := box27034_8_gram303_leftRows.map Grid.ofRows
private theorem box27034_8_gram303_left_eq : splitChild? row27034Orientation.signs box27034_8_gram303_run0 0 0 0 6 (137782141837352) false = box27034_8_gram303_left := by decide +kernel

private def box27034_8_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram303_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram303_right : Option (Grid 12) := box27034_8_gram303_rightRows.map Grid.ofRows
private theorem box27034_8_gram303_right_eq : splitChild? row27034Orientation.signs box27034_8_gram303_run0 0 0 0 6 (137782141837352) true = box27034_8_gram303_right := by decide +kernel

private def box27034_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram303_left.bind (run row27034Orientation.signs 13 0xb0545463b04365b150b1b460b1606140b130b463614363406310))).map Grid.toRows)
private def box27034_8_gram304_run0 : Option (Grid 12) := box27034_8_gram304_run0Rows.map Grid.ofRows
private theorem box27034_8_gram304_run0_eq : (box27034_8_gram303_left.bind (run row27034Orientation.signs 13 0xb0545463b04365b150b1b460b1606140b130b463614363406310)) = box27034_8_gram304_run0 := by decide +kernel

private theorem box27034_8_gram304_run : box27034_8_gram303_left.bind (run row27034Orientation.signs 13 0xb0545463b04365b150b1b460b1606140b130b463614363406310) = box27034_8_gram304_run0 :=
  box27034_8_gram304_run0_eq

def box27034_8_gram304 : Tree 12 := .close 13 0xb0545463b04365b150b1b460b1606140b130b463614363406310
private theorem box27034_8_gram304_checked : box27034_8_gram304.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram303_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram304_run (by decide +kernel)

private def box27034_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram303_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_8_gram305_run0 : Option (Grid 12) := box27034_8_gram305_run0Rows.map Grid.ofRows
private theorem box27034_8_gram305_run0_eq : (box27034_8_gram303_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120)) = box27034_8_gram305_run0 := by decide +kernel

private theorem box27034_8_gram305_run : box27034_8_gram303_right.bind (run row27034Orientation.signs 11 0x64204296926464b042b0b460b46363406310b2606120) = box27034_8_gram305_run0 :=
  box27034_8_gram305_run0_eq

def box27034_8_gram305 : Tree 12 := .close 11 0x64204296926464b042b0b460b46363406310b2606120
private theorem box27034_8_gram305_checked : box27034_8_gram305.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram303_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram305_run (by decide +kernel)

def box27034_8_gram303 : Tree 12 := .split 2 0xb430b310 0 6 (137782141837352) box27034_8_gram304 box27034_8_gram305
private theorem box27034_8_gram303_checked : box27034_8_gram303.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram299_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram303_run box27034_8_gram303_left_eq box27034_8_gram303_right_eq box27034_8_gram304_checked box27034_8_gram305_checked

def box27034_8_gram299 : Tree 12 := .split 0 0x0 0 11 (42269787852093) box27034_8_gram300 box27034_8_gram303
private theorem box27034_8_gram299_checked : box27034_8_gram299.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram291_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram299_run box27034_8_gram299_left_eq box27034_8_gram299_right_eq box27034_8_gram300_checked box27034_8_gram303_checked

def box27034_8_gram291 : Tree 12 := .split 0 0x0 4 6 (-68451477373796) box27034_8_gram292 box27034_8_gram299
private theorem box27034_8_gram291_checked : box27034_8_gram291.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram290_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram291_run box27034_8_gram291_left_eq box27034_8_gram291_right_eq box27034_8_gram292_checked box27034_8_gram299_checked

private def box27034_8_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram290_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_8_gram306_run0 : Option (Grid 12) := box27034_8_gram306_run0Rows.map Grid.ofRows
private theorem box27034_8_gram306_run0_eq : (box27034_8_gram290_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram306_run0 := by decide +kernel

private theorem box27034_8_gram306_run : box27034_8_gram290_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram306_run0 :=
  box27034_8_gram306_run0_eq

private def box27034_8_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram306_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram306_left : Option (Grid 12) := box27034_8_gram306_leftRows.map Grid.ofRows
private theorem box27034_8_gram306_left_eq : splitChild? row27034Orientation.signs box27034_8_gram306_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram306_left := by decide +kernel

private def box27034_8_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram306_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram306_right : Option (Grid 12) := box27034_8_gram306_rightRows.map Grid.ofRows
private theorem box27034_8_gram306_right_eq : splitChild? row27034Orientation.signs box27034_8_gram306_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram306_right := by decide +kernel

private def box27034_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram306_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_8_gram307_run0 : Option (Grid 12) := box27034_8_gram307_run0Rows.map Grid.ofRows
private theorem box27034_8_gram307_run0_eq : (box27034_8_gram306_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_8_gram307_run0 := by decide +kernel

private theorem box27034_8_gram307_run : box27034_8_gram306_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_8_gram307_run0 :=
  box27034_8_gram307_run0_eq

private def box27034_8_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram307_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram307_left : Option (Grid 12) := box27034_8_gram307_leftRows.map Grid.ofRows
private theorem box27034_8_gram307_left_eq : splitChild? row27034Orientation.signs box27034_8_gram307_run0 0 0 0 6 (184002584813056) false = box27034_8_gram307_left := by decide +kernel

private def box27034_8_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram307_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram307_right : Option (Grid 12) := box27034_8_gram307_rightRows.map Grid.ofRows
private theorem box27034_8_gram307_right_eq : splitChild? row27034Orientation.signs box27034_8_gram307_run0 0 0 0 6 (184002584813056) true = box27034_8_gram307_right := by decide +kernel

private def box27034_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140))).map Grid.toRows)
private def box27034_8_gram308_run0 : Option (Grid 12) := box27034_8_gram308_run0Rows.map Grid.ofRows
private theorem box27034_8_gram308_run0_eq : (box27034_8_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140)) = box27034_8_gram308_run0 := by decide +kernel

private theorem box27034_8_gram308_run : box27034_8_gram307_left.bind (run row27034Orientation.signs 5 0x42b0b260421021606140) = box27034_8_gram308_run0 :=
  box27034_8_gram308_run0_eq

private def box27034_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram308_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box27034_8_gram308_left : Option (Grid 12) := box27034_8_gram308_leftRows.map Grid.ofRows
private theorem box27034_8_gram308_left_eq : splitChild? row27034Orientation.signs box27034_8_gram308_run0 0 0 4 6 (-91561698861648) false = box27034_8_gram308_left := by decide +kernel

private def box27034_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram308_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box27034_8_gram308_right : Option (Grid 12) := box27034_8_gram308_rightRows.map Grid.ofRows
private theorem box27034_8_gram308_right_eq : splitChild? row27034Orientation.signs box27034_8_gram308_run0 0 0 4 6 (-91561698861648) true = box27034_8_gram308_right := by decide +kernel

private def box27034_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram308_left.bind (run row27034Orientation.signs 4 0x6240429692644260))).map Grid.toRows)
private def box27034_8_gram309_run0 : Option (Grid 12) := box27034_8_gram309_run0Rows.map Grid.ofRows
private theorem box27034_8_gram309_run0_eq : (box27034_8_gram308_left.bind (run row27034Orientation.signs 4 0x6240429692644260)) = box27034_8_gram309_run0 := by decide +kernel

private theorem box27034_8_gram309_run : box27034_8_gram308_left.bind (run row27034Orientation.signs 4 0x6240429692644260) = box27034_8_gram309_run0 :=
  box27034_8_gram309_run0_eq

def box27034_8_gram309 : Tree 12 := .close 4 0x6240429692644260
private theorem box27034_8_gram309_checked : box27034_8_gram309.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram308_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram309_run (by decide +kernel)

private def box27034_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_8_gram310_run0 : Option (Grid 12) := box27034_8_gram310_run0Rows.map Grid.ofRows
private theorem box27034_8_gram310_run0_eq : (box27034_8_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_8_gram310_run0 := by decide +kernel

private theorem box27034_8_gram310_run : box27034_8_gram308_right.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_8_gram310_run0 :=
  box27034_8_gram310_run0_eq

def box27034_8_gram310 : Tree 12 := .close 3 0x429692644260
private theorem box27034_8_gram310_checked : box27034_8_gram310.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram308_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram310_run (by decide +kernel)

def box27034_8_gram308 : Tree 12 := .split 5 0x42b0b260421021606140 4 6 (-91561698861648) box27034_8_gram309 box27034_8_gram310
private theorem box27034_8_gram308_checked : box27034_8_gram308.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram307_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram308_run box27034_8_gram308_left_eq box27034_8_gram308_right_eq box27034_8_gram309_checked box27034_8_gram310_checked

private def box27034_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram307_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b260b31063103210936460b2b062b26021606340b410631060b2b062b26061406120))).map Grid.toRows)
private def box27034_8_gram311_run0 : Option (Grid 12) := box27034_8_gram311_run0Rows.map Grid.ofRows
private theorem box27034_8_gram311_run0_eq : (box27034_8_gram307_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b260b31063103210936460b2b062b26021606340b410631060b2b062b26061406120)) = box27034_8_gram311_run0 := by decide +kernel

private theorem box27034_8_gram311_run : box27034_8_gram307_right.bind (run row27034Orientation.signs 23 0x429692b3b963b94242b0b460b260b31063103210936460b2b062b26021606340b410631060b2b062b26061406120) = box27034_8_gram311_run0 :=
  box27034_8_gram311_run0_eq

def box27034_8_gram311 : Tree 12 := .close 23 0x429692b3b963b94242b0b460b260b31063103210936460b2b062b26021606340b410631060b2b062b26061406120
private theorem box27034_8_gram311_checked : box27034_8_gram311.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram307_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram311_run (by decide +kernel)

def box27034_8_gram307 : Tree 12 := .split 1 0x4296 0 6 (184002584813056) box27034_8_gram308 box27034_8_gram311
private theorem box27034_8_gram307_checked : box27034_8_gram307.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram306_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram307_run box27034_8_gram307_left_eq box27034_8_gram307_right_eq box27034_8_gram308_checked box27034_8_gram311_checked

private theorem box27034_8_gram312_run : box27034_8_gram306_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram306_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram306_right

private def box27034_8_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram306_right 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram312_left : Option (Grid 12) := box27034_8_gram312_leftRows.map Grid.ofRows
private theorem box27034_8_gram312_left_eq : splitChild? row27034Orientation.signs box27034_8_gram306_right 0 0 0 6 (184002584813056) false = box27034_8_gram312_left := by decide +kernel

private def box27034_8_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram306_right 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram312_right : Option (Grid 12) := box27034_8_gram312_rightRows.map Grid.ofRows
private theorem box27034_8_gram312_right_eq : splitChild? row27034Orientation.signs box27034_8_gram306_right 0 0 0 6 (184002584813056) true = box27034_8_gram312_right := by decide +kernel

private def box27034_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram312_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140))).map Grid.toRows)
private def box27034_8_gram313_run0 : Option (Grid 12) := box27034_8_gram313_run0Rows.map Grid.ofRows
private theorem box27034_8_gram313_run0_eq : (box27034_8_gram312_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140)) = box27034_8_gram313_run0 := by decide +kernel

private theorem box27034_8_gram313_run : box27034_8_gram312_left.bind (run row27034Orientation.signs 9 0x42b0b260b430b4104210b062b26021606140) = box27034_8_gram313_run0 :=
  box27034_8_gram313_run0_eq

private def box27034_8_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram313_run0 0 0 4 6 (-45341255885944) false).map Grid.toRows)
private def box27034_8_gram313_left : Option (Grid 12) := box27034_8_gram313_leftRows.map Grid.ofRows
private theorem box27034_8_gram313_left_eq : splitChild? row27034Orientation.signs box27034_8_gram313_run0 0 0 4 6 (-45341255885944) false = box27034_8_gram313_left := by decide +kernel

private def box27034_8_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram313_run0 0 0 4 6 (-45341255885944) true).map Grid.toRows)
private def box27034_8_gram313_right : Option (Grid 12) := box27034_8_gram313_rightRows.map Grid.ofRows
private theorem box27034_8_gram313_right_eq : splitChild? row27034Orientation.signs box27034_8_gram313_run0 0 0 4 6 (-45341255885944) true = box27034_8_gram313_right := by decide +kernel

private def box27034_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram313_left.bind (run row27034Orientation.signs 3 0x429692644260))).map Grid.toRows)
private def box27034_8_gram314_run0 : Option (Grid 12) := box27034_8_gram314_run0Rows.map Grid.ofRows
private theorem box27034_8_gram314_run0_eq : (box27034_8_gram313_left.bind (run row27034Orientation.signs 3 0x429692644260)) = box27034_8_gram314_run0 := by decide +kernel

private theorem box27034_8_gram314_run : box27034_8_gram313_left.bind (run row27034Orientation.signs 3 0x429692644260) = box27034_8_gram314_run0 :=
  box27034_8_gram314_run0_eq

def box27034_8_gram314 : Tree 12 := .close 3 0x429692644260
private theorem box27034_8_gram314_checked : box27034_8_gram314.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram313_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram314_run (by decide +kernel)

private def box27034_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram313_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_8_gram315_run0 : Option (Grid 12) := box27034_8_gram315_run0Rows.map Grid.ofRows
private theorem box27034_8_gram315_run0_eq : (box27034_8_gram313_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_8_gram315_run0 := by decide +kernel

private theorem box27034_8_gram315_run : box27034_8_gram313_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_8_gram315_run0 :=
  box27034_8_gram315_run0_eq

def box27034_8_gram315 : Tree 12 := .close 2 0x64204296
private theorem box27034_8_gram315_checked : box27034_8_gram315.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram313_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram315_run (by decide +kernel)

def box27034_8_gram313 : Tree 12 := .split 9 0x42b0b260b430b4104210b062b26021606140 4 6 (-45341255885944) box27034_8_gram314 box27034_8_gram315
private theorem box27034_8_gram313_checked : box27034_8_gram313.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram312_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram313_run box27034_8_gram313_left_eq box27034_8_gram313_right_eq box27034_8_gram314_checked box27034_8_gram315_checked

private def box27034_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram312_right.bind (run row27034Orientation.signs 29 0x9364936264b032b0b260b450b3406310926460b2b062504154b042b0b460b2606140b430b41060b2b06250b1b260b160614060b2b062b2606120))).map Grid.toRows)
private def box27034_8_gram316_run0 : Option (Grid 12) := box27034_8_gram316_run0Rows.map Grid.ofRows
private theorem box27034_8_gram316_run0_eq : (box27034_8_gram312_right.bind (run row27034Orientation.signs 29 0x9364936264b032b0b260b450b3406310926460b2b062504154b042b0b460b2606140b430b41060b2b06250b1b260b160614060b2b062b2606120)) = box27034_8_gram316_run0 := by decide +kernel

private theorem box27034_8_gram316_run : box27034_8_gram312_right.bind (run row27034Orientation.signs 29 0x9364936264b032b0b260b450b3406310926460b2b062504154b042b0b460b2606140b430b41060b2b06250b1b260b160614060b2b062b2606120) = box27034_8_gram316_run0 :=
  box27034_8_gram316_run0_eq

def box27034_8_gram316 : Tree 12 := .close 29 0x9364936264b032b0b260b450b3406310926460b2b062504154b042b0b460b2606140b430b41060b2b06250b1b260b160614060b2b062b2606120
private theorem box27034_8_gram316_checked : box27034_8_gram316.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram312_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram316_run (by decide +kernel)

def box27034_8_gram312 : Tree 12 := .split 0 0x0 0 6 (184002584813056) box27034_8_gram313 box27034_8_gram316
private theorem box27034_8_gram312_checked : box27034_8_gram312.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram306_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram312_run box27034_8_gram312_left_eq box27034_8_gram312_right_eq box27034_8_gram313_checked box27034_8_gram316_checked

def box27034_8_gram306 : Tree 12 := .split 1 0x6120 4 6 (-68451477373796) box27034_8_gram307 box27034_8_gram312
private theorem box27034_8_gram306_checked : box27034_8_gram306.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram290_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram306_run box27034_8_gram306_left_eq box27034_8_gram306_right_eq box27034_8_gram307_checked box27034_8_gram312_checked

def box27034_8_gram290 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27034_8_gram291 box27034_8_gram306
private theorem box27034_8_gram290_checked : box27034_8_gram290.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram289_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram290_run box27034_8_gram290_left_eq box27034_8_gram290_right_eq box27034_8_gram291_checked box27034_8_gram306_checked

private theorem box27034_8_gram317_run : box27034_8_gram289_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram289_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram289_right

private def box27034_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram289_right 0 0 0 6 (160892363325204) false).map Grid.toRows)
private def box27034_8_gram317_left : Option (Grid 12) := box27034_8_gram317_leftRows.map Grid.ofRows
private theorem box27034_8_gram317_left_eq : splitChild? row27034Orientation.signs box27034_8_gram289_right 0 0 0 6 (160892363325204) false = box27034_8_gram317_left := by decide +kernel

private def box27034_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram289_right 0 0 0 6 (160892363325204) true).map Grid.toRows)
private def box27034_8_gram317_right : Option (Grid 12) := box27034_8_gram317_rightRows.map Grid.ofRows
private theorem box27034_8_gram317_right_eq : splitChild? row27034Orientation.signs box27034_8_gram289_right 0 0 0 6 (160892363325204) true = box27034_8_gram317_right := by decide +kernel

private theorem box27034_8_gram318_run : box27034_8_gram317_left.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram317_left :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram317_left

private def box27034_8_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram317_left 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram318_left : Option (Grid 12) := box27034_8_gram318_leftRows.map Grid.ofRows
private theorem box27034_8_gram318_left_eq : splitChild? row27034Orientation.signs box27034_8_gram317_left 0 0 4 6 (-68451477373796) false = box27034_8_gram318_left := by decide +kernel

private def box27034_8_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram317_left 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram318_right : Option (Grid 12) := box27034_8_gram318_rightRows.map Grid.ofRows
private theorem box27034_8_gram318_right_eq : splitChild? row27034Orientation.signs box27034_8_gram317_left 0 0 4 6 (-68451477373796) true = box27034_8_gram318_right := by decide +kernel

private def box27034_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram318_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_8_gram319_run0 : Option (Grid 12) := box27034_8_gram319_run0Rows.map Grid.ofRows
private theorem box27034_8_gram319_run0_eq : (box27034_8_gram318_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_8_gram319_run0 := by decide +kernel

private theorem box27034_8_gram319_run : box27034_8_gram318_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_8_gram319_run0 :=
  box27034_8_gram319_run0_eq

private def box27034_8_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram319_run0 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram319_left : Option (Grid 12) := box27034_8_gram319_leftRows.map Grid.ofRows
private theorem box27034_8_gram319_left_eq : splitChild? row27034Orientation.signs box27034_8_gram319_run0 0 0 0 11 (89367793123183) false = box27034_8_gram319_left := by decide +kernel

private def box27034_8_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram319_run0 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram319_right : Option (Grid 12) := box27034_8_gram319_rightRows.map Grid.ofRows
private theorem box27034_8_gram319_right_eq : splitChild? row27034Orientation.signs box27034_8_gram319_run0 0 0 0 11 (89367793123183) true = box27034_8_gram319_right := by decide +kernel

private def box27034_8_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram319_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_8_gram320_run0 : Option (Grid 12) := box27034_8_gram320_run0Rows.map Grid.ofRows
private theorem box27034_8_gram320_run0_eq : (box27034_8_gram319_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_8_gram320_run0 := by decide +kernel

private theorem box27034_8_gram320_run : box27034_8_gram319_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_8_gram320_run0 :=
  box27034_8_gram320_run0_eq

private def box27034_8_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram320_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram320_left : Option (Grid 12) := box27034_8_gram320_leftRows.map Grid.ofRows
private theorem box27034_8_gram320_left_eq : splitChild? row27034Orientation.signs box27034_8_gram320_run0 0 0 0 6 (137782141837352) false = box27034_8_gram320_left := by decide +kernel

private def box27034_8_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram320_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram320_right : Option (Grid 12) := box27034_8_gram320_rightRows.map Grid.ofRows
private theorem box27034_8_gram320_right_eq : splitChild? row27034Orientation.signs box27034_8_gram320_run0 0 0 0 6 (137782141837352) true = box27034_8_gram320_right := by decide +kernel

private def box27034_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram320_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310))).map Grid.toRows)
private def box27034_8_gram321_run0 : Option (Grid 12) := box27034_8_gram321_run0Rows.map Grid.ofRows
private theorem box27034_8_gram321_run0_eq : (box27034_8_gram320_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310)) = box27034_8_gram321_run0 := by decide +kernel

private theorem box27034_8_gram321_run : box27034_8_gram320_left.bind (run row27034Orientation.signs 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310) = box27034_8_gram321_run0 :=
  box27034_8_gram321_run0_eq

def box27034_8_gram321 : Tree 12 := .close 16 0x429692b3b963b34142b0b460b160614032109364b463614321b0b26063406310
private theorem box27034_8_gram321_checked : box27034_8_gram321.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram320_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram321_run (by decide +kernel)

private def box27034_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram320_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_8_gram322_run0 : Option (Grid 12) := box27034_8_gram322_run0Rows.map Grid.ofRows
private theorem box27034_8_gram322_run0_eq : (box27034_8_gram320_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120)) = box27034_8_gram322_run0 := by decide +kernel

private theorem box27034_8_gram322_run : box27034_8_gram320_right.bind (run row27034Orientation.signs 9 0x4296926442b0b460b46363406310b2606120) = box27034_8_gram322_run0 :=
  box27034_8_gram322_run0_eq

def box27034_8_gram322 : Tree 12 := .close 9 0x4296926442b0b460b46363406310b2606120
private theorem box27034_8_gram322_checked : box27034_8_gram322.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram320_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram322_run (by decide +kernel)

def box27034_8_gram320 : Tree 12 := .split 2 0xb430b310 0 6 (137782141837352) box27034_8_gram321 box27034_8_gram322
private theorem box27034_8_gram320_checked : box27034_8_gram320.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram319_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram320_run box27034_8_gram320_left_eq box27034_8_gram320_right_eq box27034_8_gram321_checked box27034_8_gram322_checked

private def box27034_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram319_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_8_gram323_run0 : Option (Grid 12) := box27034_8_gram323_run0Rows.map Grid.ofRows
private theorem box27034_8_gram323_run0_eq : (box27034_8_gram319_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_8_gram323_run0 := by decide +kernel

private theorem box27034_8_gram323_run : box27034_8_gram319_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_8_gram323_run0 :=
  box27034_8_gram323_run0_eq

private def box27034_8_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram323_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram323_left : Option (Grid 12) := box27034_8_gram323_leftRows.map Grid.ofRows
private theorem box27034_8_gram323_left_eq : splitChild? row27034Orientation.signs box27034_8_gram323_run0 0 0 0 6 (137782141837352) false = box27034_8_gram323_left := by decide +kernel

private def box27034_8_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram323_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram323_right : Option (Grid 12) := box27034_8_gram323_rightRows.map Grid.ofRows
private theorem box27034_8_gram323_right_eq : splitChild? row27034Orientation.signs box27034_8_gram323_run0 0 0 0 6 (137782141837352) true = box27034_8_gram323_right := by decide +kernel

private def box27034_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram323_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_8_gram324_run0 : Option (Grid 12) := box27034_8_gram324_run0Rows.map Grid.ofRows
private theorem box27034_8_gram324_run0_eq : (box27034_8_gram323_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_8_gram324_run0 := by decide +kernel

private theorem box27034_8_gram324_run : box27034_8_gram323_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_8_gram324_run0 :=
  box27034_8_gram324_run0_eq

def box27034_8_gram324 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_8_gram324_checked : box27034_8_gram324.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram323_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram324_run (by decide +kernel)

private def box27034_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram323_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120))).map Grid.toRows)
private def box27034_8_gram325_run0 : Option (Grid 12) := box27034_8_gram325_run0Rows.map Grid.ofRows
private theorem box27034_8_gram325_run0_eq : (box27034_8_gram323_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120)) = box27034_8_gram325_run0 := by decide +kernel

private theorem box27034_8_gram325_run : box27034_8_gram323_right.bind (run row27034Orientation.signs 11 0xb294b964926464b042b0b460b46363406310b2606120) = box27034_8_gram325_run0 :=
  box27034_8_gram325_run0_eq

def box27034_8_gram325 : Tree 12 := .close 11 0xb294b964926464b042b0b460b46363406310b2606120
private theorem box27034_8_gram325_checked : box27034_8_gram325.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram323_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram325_run (by decide +kernel)

def box27034_8_gram323 : Tree 12 := .split 2 0xb430b310 0 6 (137782141837352) box27034_8_gram324 box27034_8_gram325
private theorem box27034_8_gram323_checked : box27034_8_gram323.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram319_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram323_run box27034_8_gram323_left_eq box27034_8_gram323_right_eq box27034_8_gram324_checked box27034_8_gram325_checked

def box27034_8_gram319 : Tree 12 := .split 1 0x6140 0 11 (89367793123183) box27034_8_gram320 box27034_8_gram323
private theorem box27034_8_gram319_checked : box27034_8_gram319.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram318_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram319_run box27034_8_gram319_left_eq box27034_8_gram319_right_eq box27034_8_gram320_checked box27034_8_gram323_checked

private theorem box27034_8_gram326_run : box27034_8_gram318_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram318_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram318_right

private def box27034_8_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram318_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram326_left : Option (Grid 12) := box27034_8_gram326_leftRows.map Grid.ofRows
private theorem box27034_8_gram326_left_eq : splitChild? row27034Orientation.signs box27034_8_gram318_right 0 0 0 11 (89367793123183) false = box27034_8_gram326_left := by decide +kernel

private def box27034_8_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram318_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram326_right : Option (Grid 12) := box27034_8_gram326_rightRows.map Grid.ofRows
private theorem box27034_8_gram326_right_eq : splitChild? row27034Orientation.signs box27034_8_gram318_right 0 0 0 11 (89367793123183) true = box27034_8_gram326_right := by decide +kernel

private def box27034_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram326_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310))).map Grid.toRows)
private def box27034_8_gram327_run0 : Option (Grid 12) := box27034_8_gram327_run0Rows.map Grid.ofRows
private theorem box27034_8_gram327_run0_eq : (box27034_8_gram326_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310)) = box27034_8_gram327_run0 := by decide +kernel

private theorem box27034_8_gram327_run : box27034_8_gram326_left.bind (run row27034Orientation.signs 8 0x6320321021b0b260b430b130b410b310) = box27034_8_gram327_run0 :=
  box27034_8_gram327_run0_eq

private def box27034_8_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram327_run0 0 0 0 6 (137782141837352) false).map Grid.toRows)
private def box27034_8_gram327_left : Option (Grid 12) := box27034_8_gram327_leftRows.map Grid.ofRows
private theorem box27034_8_gram327_left_eq : splitChild? row27034Orientation.signs box27034_8_gram327_run0 0 0 0 6 (137782141837352) false = box27034_8_gram327_left := by decide +kernel

private def box27034_8_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram327_run0 0 0 0 6 (137782141837352) true).map Grid.toRows)
private def box27034_8_gram327_right : Option (Grid 12) := box27034_8_gram327_rightRows.map Grid.ofRows
private theorem box27034_8_gram327_right_eq : splitChild? row27034Orientation.signs box27034_8_gram327_run0 0 0 0 6 (137782141837352) true = box27034_8_gram327_right := by decide +kernel

private def box27034_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram327_left.bind (run row27034Orientation.signs 2 0x64b0b460))).map Grid.toRows)
private def box27034_8_gram328_run0 : Option (Grid 12) := box27034_8_gram328_run0Rows.map Grid.ofRows
private theorem box27034_8_gram328_run0_eq : (box27034_8_gram327_left.bind (run row27034Orientation.signs 2 0x64b0b460)) = box27034_8_gram328_run0 := by decide +kernel

private theorem box27034_8_gram328_run : box27034_8_gram327_left.bind (run row27034Orientation.signs 2 0x64b0b460) = box27034_8_gram328_run0 :=
  box27034_8_gram328_run0_eq

def box27034_8_gram328 : Tree 12 := .close 2 0x64b0b460
private theorem box27034_8_gram328_checked : box27034_8_gram328.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram327_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram328_run (by decide +kernel)

private def box27034_8_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram327_right.bind (run row27034Orientation.signs 3 0xb064b4636340))).map Grid.toRows)
private def box27034_8_gram329_run0 : Option (Grid 12) := box27034_8_gram329_run0Rows.map Grid.ofRows
private theorem box27034_8_gram329_run0_eq : (box27034_8_gram327_right.bind (run row27034Orientation.signs 3 0xb064b4636340)) = box27034_8_gram329_run0 := by decide +kernel

private theorem box27034_8_gram329_run : box27034_8_gram327_right.bind (run row27034Orientation.signs 3 0xb064b4636340) = box27034_8_gram329_run0 :=
  box27034_8_gram329_run0_eq

def box27034_8_gram329 : Tree 12 := .close 3 0xb064b4636340
private theorem box27034_8_gram329_checked : box27034_8_gram329.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram327_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram329_run (by decide +kernel)

def box27034_8_gram327 : Tree 12 := .split 8 0x6320321021b0b260b430b130b410b310 0 6 (137782141837352) box27034_8_gram328 box27034_8_gram329
private theorem box27034_8_gram327_checked : box27034_8_gram327.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram326_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram327_run box27034_8_gram327_left_eq box27034_8_gram327_right_eq box27034_8_gram328_checked box27034_8_gram329_checked

private def box27034_8_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram326_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430))).map Grid.toRows)
private def box27034_8_gram330_run0 : Option (Grid 12) := box27034_8_gram330_run0Rows.map Grid.ofRows
private theorem box27034_8_gram330_run0_eq : (box27034_8_gram326_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430)) = box27034_8_gram330_run0 := by decide +kernel

private theorem box27034_8_gram330_run : box27034_8_gram326_right.bind (run row27034Orientation.signs 7 0x6420421042b621b0b460b260b430) = box27034_8_gram330_run0 :=
  box27034_8_gram330_run0_eq

def box27034_8_gram330 : Tree 12 := .close 7 0x6420421042b621b0b460b260b430
private theorem box27034_8_gram330_checked : box27034_8_gram330.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram326_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram330_run (by decide +kernel)

def box27034_8_gram326 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram327 box27034_8_gram330
private theorem box27034_8_gram326_checked : box27034_8_gram326.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram318_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram326_run box27034_8_gram326_left_eq box27034_8_gram326_right_eq box27034_8_gram327_checked box27034_8_gram330_checked

def box27034_8_gram318 : Tree 12 := .split 0 0x0 4 6 (-68451477373796) box27034_8_gram319 box27034_8_gram326
private theorem box27034_8_gram318_checked : box27034_8_gram318.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram317_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram318_run box27034_8_gram318_left_eq box27034_8_gram318_right_eq box27034_8_gram319_checked box27034_8_gram326_checked

private def box27034_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram317_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_8_gram331_run0 : Option (Grid 12) := box27034_8_gram331_run0Rows.map Grid.ofRows
private theorem box27034_8_gram331_run0_eq : (box27034_8_gram317_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_8_gram331_run0 := by decide +kernel

private theorem box27034_8_gram331_run : box27034_8_gram317_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_8_gram331_run0 :=
  box27034_8_gram331_run0_eq

private def box27034_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram331_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box27034_8_gram331_left : Option (Grid 12) := box27034_8_gram331_leftRows.map Grid.ofRows
private theorem box27034_8_gram331_left_eq : splitChild? row27034Orientation.signs box27034_8_gram331_run0 0 0 4 6 (-68451477373796) false = box27034_8_gram331_left := by decide +kernel

private def box27034_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram331_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box27034_8_gram331_right : Option (Grid 12) := box27034_8_gram331_rightRows.map Grid.ofRows
private theorem box27034_8_gram331_right_eq : splitChild? row27034Orientation.signs box27034_8_gram331_run0 0 0 4 6 (-68451477373796) true = box27034_8_gram331_right := by decide +kernel

private def box27034_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram331_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_8_gram332_run0 : Option (Grid 12) := box27034_8_gram332_run0Rows.map Grid.ofRows
private theorem box27034_8_gram332_run0_eq : (box27034_8_gram331_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_8_gram332_run0 := by decide +kernel

private theorem box27034_8_gram332_run : box27034_8_gram331_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_8_gram332_run0 :=
  box27034_8_gram332_run0_eq

private def box27034_8_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram332_run0 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram332_left : Option (Grid 12) := box27034_8_gram332_leftRows.map Grid.ofRows
private theorem box27034_8_gram332_left_eq : splitChild? row27034Orientation.signs box27034_8_gram332_run0 0 0 0 11 (89367793123183) false = box27034_8_gram332_left := by decide +kernel

private def box27034_8_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram332_run0 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram332_right : Option (Grid 12) := box27034_8_gram332_rightRows.map Grid.ofRows
private theorem box27034_8_gram332_right_eq : splitChild? row27034Orientation.signs box27034_8_gram332_run0 0 0 0 11 (89367793123183) true = box27034_8_gram332_right := by decide +kernel

private def box27034_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram332_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410))).map Grid.toRows)
private def box27034_8_gram333_run0 : Option (Grid 12) := box27034_8_gram333_run0Rows.map Grid.ofRows
private theorem box27034_8_gram333_run0_eq : (box27034_8_gram332_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410)) = box27034_8_gram333_run0 := by decide +kernel

private theorem box27034_8_gram333_run : box27034_8_gram332_left.bind (run row27034Orientation.signs 5 0x421021b0b260b430b410) = box27034_8_gram333_run0 :=
  box27034_8_gram333_run0_eq

private def box27034_8_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram333_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram333_left : Option (Grid 12) := box27034_8_gram333_leftRows.map Grid.ofRows
private theorem box27034_8_gram333_left_eq : splitChild? row27034Orientation.signs box27034_8_gram333_run0 0 0 0 6 (184002584813056) false = box27034_8_gram333_left := by decide +kernel

private def box27034_8_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram333_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram333_right : Option (Grid 12) := box27034_8_gram333_rightRows.map Grid.ofRows
private theorem box27034_8_gram333_right_eq : splitChild? row27034Orientation.signs box27034_8_gram333_run0 0 0 0 6 (184002584813056) true = box27034_8_gram333_right := by decide +kernel

private def box27034_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram333_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b260b160634061406310))).map Grid.toRows)
private def box27034_8_gram334_run0 : Option (Grid 12) := box27034_8_gram334_run0Rows.map Grid.ofRows
private theorem box27034_8_gram334_run0_eq : (box27034_8_gram333_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b260b160634061406310)) = box27034_8_gram334_run0 := by decide +kernel

private theorem box27034_8_gram334_run : box27034_8_gram333_left.bind (run row27034Orientation.signs 14 0x429692b3b96342b0b460b410b31032109364b260b160634061406310) = box27034_8_gram334_run0 :=
  box27034_8_gram334_run0_eq

def box27034_8_gram334 : Tree 12 := .close 14 0x429692b3b96342b0b460b410b31032109364b260b160634061406310
private theorem box27034_8_gram334_checked : box27034_8_gram334.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram333_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram334_run (by decide +kernel)

private def box27034_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram333_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120))).map Grid.toRows)
private def box27034_8_gram335_run0 : Option (Grid 12) := box27034_8_gram335_run0Rows.map Grid.ofRows
private theorem box27034_8_gram335_run0_eq : (box27034_8_gram333_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120)) = box27034_8_gram335_run0 := by decide +kernel

private theorem box27034_8_gram335_run : box27034_8_gram333_right.bind (run row27034Orientation.signs 6 0x631060b242b0b26061406120) = box27034_8_gram335_run0 :=
  box27034_8_gram335_run0_eq

private def box27034_8_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram335_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box27034_8_gram335_left : Option (Grid 12) := box27034_8_gram335_leftRows.map Grid.ofRows
private theorem box27034_8_gram335_left_eq : splitChild? row27034Orientation.signs box27034_8_gram335_run0 0 0 4 6 (-91561698861648) false = box27034_8_gram335_left := by decide +kernel

private def box27034_8_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram335_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box27034_8_gram335_right : Option (Grid 12) := box27034_8_gram335_rightRows.map Grid.ofRows
private theorem box27034_8_gram335_right_eq : splitChild? row27034Orientation.signs box27034_8_gram335_run0 0 0 4 6 (-91561698861648) true = box27034_8_gram335_right := by decide +kernel

private def box27034_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram335_left.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140))).map Grid.toRows)
private def box27034_8_gram336_run0 : Option (Grid 12) := box27034_8_gram336_run0Rows.map Grid.ofRows
private theorem box27034_8_gram336_run0_eq : (box27034_8_gram335_left.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140)) = box27034_8_gram336_run0 := by decide +kernel

private theorem box27034_8_gram336_run : box27034_8_gram335_left.bind (run row27034Orientation.signs 10 0x6420429692313210936491644260216063406140) = box27034_8_gram336_run0 :=
  box27034_8_gram336_run0_eq

def box27034_8_gram336 : Tree 12 := .close 10 0x6420429692313210936491644260216063406140
private theorem box27034_8_gram336_checked : box27034_8_gram336.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram335_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram336_run (by decide +kernel)

private def box27034_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram335_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_8_gram337_run0 : Option (Grid 12) := box27034_8_gram337_run0Rows.map Grid.ofRows
private theorem box27034_8_gram337_run0_eq : (box27034_8_gram335_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_8_gram337_run0 := by decide +kernel

private theorem box27034_8_gram337_run : box27034_8_gram335_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_8_gram337_run0 :=
  box27034_8_gram337_run0_eq

def box27034_8_gram337 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_8_gram337_checked : box27034_8_gram337.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram335_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram337_run (by decide +kernel)

def box27034_8_gram335 : Tree 12 := .split 6 0x631060b242b0b26061406120 4 6 (-91561698861648) box27034_8_gram336 box27034_8_gram337
private theorem box27034_8_gram335_checked : box27034_8_gram335.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram333_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram335_run box27034_8_gram335_left_eq box27034_8_gram335_right_eq box27034_8_gram336_checked box27034_8_gram337_checked

def box27034_8_gram333 : Tree 12 := .split 5 0x421021b0b260b430b410 0 6 (184002584813056) box27034_8_gram334 box27034_8_gram335
private theorem box27034_8_gram333_checked : box27034_8_gram333.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram332_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram333_run box27034_8_gram333_left_eq box27034_8_gram333_right_eq box27034_8_gram334_checked box27034_8_gram335_checked

private def box27034_8_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram332_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130))).map Grid.toRows)
private def box27034_8_gram338_run0 : Option (Grid 12) := box27034_8_gram338_run0Rows.map Grid.ofRows
private theorem box27034_8_gram338_run0_eq : (box27034_8_gram332_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130)) = box27034_8_gram338_run0 := by decide +kernel

private theorem box27034_8_gram338_run : box27034_8_gram332_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b130) = box27034_8_gram338_run0 :=
  box27034_8_gram338_run0_eq

private def box27034_8_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram338_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram338_left : Option (Grid 12) := box27034_8_gram338_leftRows.map Grid.ofRows
private theorem box27034_8_gram338_left_eq : splitChild? row27034Orientation.signs box27034_8_gram338_run0 0 0 0 6 (184002584813056) false = box27034_8_gram338_left := by decide +kernel

private def box27034_8_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram338_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram338_right : Option (Grid 12) := box27034_8_gram338_rightRows.map Grid.ofRows
private theorem box27034_8_gram338_right_eq : splitChild? row27034Orientation.signs box27034_8_gram338_run0 0 0 0 6 (184002584813056) true = box27034_8_gram338_right := by decide +kernel

private def box27034_8_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram338_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310))).map Grid.toRows)
private def box27034_8_gram339_run0 : Option (Grid 12) := box27034_8_gram339_run0Rows.map Grid.ofRows
private theorem box27034_8_gram339_run0_eq : (box27034_8_gram338_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310)) = box27034_8_gram339_run0 := by decide +kernel

private theorem box27034_8_gram339_run : box27034_8_gram338_left.bind (run row27034Orientation.signs 13 0x429692b3b96342b0b460b410b31032109364b160634061406310) = box27034_8_gram339_run0 :=
  box27034_8_gram339_run0_eq

def box27034_8_gram339 : Tree 12 := .close 13 0x429692b3b96342b0b460b410b31032109364b160634061406310
private theorem box27034_8_gram339_checked : box27034_8_gram339.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram338_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram339_run (by decide +kernel)

private def box27034_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram338_right.bind (run row27034Orientation.signs 8 0xb310321021b0b1206310b26061406120))).map Grid.toRows)
private def box27034_8_gram340_run0 : Option (Grid 12) := box27034_8_gram340_run0Rows.map Grid.ofRows
private theorem box27034_8_gram340_run0_eq : (box27034_8_gram338_right.bind (run row27034Orientation.signs 8 0xb310321021b0b1206310b26061406120)) = box27034_8_gram340_run0 := by decide +kernel

private theorem box27034_8_gram340_run : box27034_8_gram338_right.bind (run row27034Orientation.signs 8 0xb310321021b0b1206310b26061406120) = box27034_8_gram340_run0 :=
  box27034_8_gram340_run0_eq

private def box27034_8_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram340_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box27034_8_gram340_left : Option (Grid 12) := box27034_8_gram340_leftRows.map Grid.ofRows
private theorem box27034_8_gram340_left_eq : splitChild? row27034Orientation.signs box27034_8_gram340_run0 0 0 4 6 (-91561698861648) false = box27034_8_gram340_left := by decide +kernel

private def box27034_8_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram340_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box27034_8_gram340_right : Option (Grid 12) := box27034_8_gram340_rightRows.map Grid.ofRows
private theorem box27034_8_gram340_right_eq : splitChild? row27034Orientation.signs box27034_8_gram340_run0 0 0 4 6 (-91561698861648) true = box27034_8_gram340_right := by decide +kernel

private def box27034_8_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram340_left.bind (run row27034Orientation.signs 9 0x429692b3b963634063109364426063406140))).map Grid.toRows)
private def box27034_8_gram341_run0 : Option (Grid 12) := box27034_8_gram341_run0Rows.map Grid.ofRows
private theorem box27034_8_gram341_run0_eq : (box27034_8_gram340_left.bind (run row27034Orientation.signs 9 0x429692b3b963634063109364426063406140)) = box27034_8_gram341_run0 := by decide +kernel

private theorem box27034_8_gram341_run : box27034_8_gram340_left.bind (run row27034Orientation.signs 9 0x429692b3b963634063109364426063406140) = box27034_8_gram341_run0 :=
  box27034_8_gram341_run0_eq

def box27034_8_gram341 : Tree 12 := .close 9 0x429692b3b963634063109364426063406140
private theorem box27034_8_gram341_checked : box27034_8_gram341.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram340_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram341_run (by decide +kernel)

private def box27034_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_8_gram342_run0 : Option (Grid 12) := box27034_8_gram342_run0Rows.map Grid.ofRows
private theorem box27034_8_gram342_run0_eq : (box27034_8_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_8_gram342_run0 := by decide +kernel

private theorem box27034_8_gram342_run : box27034_8_gram340_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_8_gram342_run0 :=
  box27034_8_gram342_run0_eq

def box27034_8_gram342 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_8_gram342_checked : box27034_8_gram342.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram340_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram342_run (by decide +kernel)

def box27034_8_gram340 : Tree 12 := .split 8 0xb310321021b0b1206310b26061406120 4 6 (-91561698861648) box27034_8_gram341 box27034_8_gram342
private theorem box27034_8_gram340_checked : box27034_8_gram340.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram338_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram340_run box27034_8_gram340_left_eq box27034_8_gram340_right_eq box27034_8_gram341_checked box27034_8_gram342_checked

def box27034_8_gram338 : Tree 12 := .split 5 0x4231421021b0b260b130 0 6 (184002584813056) box27034_8_gram339 box27034_8_gram340
private theorem box27034_8_gram338_checked : box27034_8_gram338.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram332_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram338_run box27034_8_gram338_left_eq box27034_8_gram338_right_eq box27034_8_gram339_checked box27034_8_gram340_checked

def box27034_8_gram332 : Tree 12 := .split 1 0x6140 0 11 (89367793123183) box27034_8_gram333 box27034_8_gram338
private theorem box27034_8_gram332_checked : box27034_8_gram332.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram331_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram332_run box27034_8_gram332_left_eq box27034_8_gram332_right_eq box27034_8_gram333_checked box27034_8_gram338_checked

private theorem box27034_8_gram343_run : box27034_8_gram331_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram331_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram331_right

private def box27034_8_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram331_right 0 0 0 11 (89367793123183) false).map Grid.toRows)
private def box27034_8_gram343_left : Option (Grid 12) := box27034_8_gram343_leftRows.map Grid.ofRows
private theorem box27034_8_gram343_left_eq : splitChild? row27034Orientation.signs box27034_8_gram331_right 0 0 0 11 (89367793123183) false = box27034_8_gram343_left := by decide +kernel

private def box27034_8_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram331_right 0 0 0 11 (89367793123183) true).map Grid.toRows)
private def box27034_8_gram343_right : Option (Grid 12) := box27034_8_gram343_rightRows.map Grid.ofRows
private theorem box27034_8_gram343_right_eq : splitChild? row27034Orientation.signs box27034_8_gram331_right 0 0 0 11 (89367793123183) true = box27034_8_gram343_right := by decide +kernel

private def box27034_8_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram343_left.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_8_gram344_run0 : Option (Grid 12) := box27034_8_gram344_run0Rows.map Grid.ofRows
private theorem box27034_8_gram344_run0_eq : (box27034_8_gram343_left.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_8_gram344_run0 := by decide +kernel

private theorem box27034_8_gram344_run : box27034_8_gram343_left.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_8_gram344_run0 :=
  box27034_8_gram344_run0_eq

private def box27034_8_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram344_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram344_left : Option (Grid 12) := box27034_8_gram344_leftRows.map Grid.ofRows
private theorem box27034_8_gram344_left_eq : splitChild? row27034Orientation.signs box27034_8_gram344_run0 0 0 0 6 (184002584813056) false = box27034_8_gram344_left := by decide +kernel

private def box27034_8_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram344_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram344_right : Option (Grid 12) := box27034_8_gram344_rightRows.map Grid.ofRows
private theorem box27034_8_gram344_right_eq : splitChild? row27034Orientation.signs box27034_8_gram344_run0 0 0 0 6 (184002584813056) true = box27034_8_gram344_right := by decide +kernel

private def box27034_8_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram344_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310))).map Grid.toRows)
private def box27034_8_gram345_run0 : Option (Grid 12) := box27034_8_gram345_run0Rows.map Grid.ofRows
private theorem box27034_8_gram345_run0_eq : (box27034_8_gram344_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310)) = box27034_8_gram345_run0 := by decide +kernel

private theorem box27034_8_gram345_run : box27034_8_gram344_left.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b463b26063406310) = box27034_8_gram345_run0 :=
  box27034_8_gram345_run0_eq

def box27034_8_gram345 : Tree 12 := .close 9 0x4296926464b042b0b460b463b26063406310
private theorem box27034_8_gram345_checked : box27034_8_gram345.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram344_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram345_run (by decide +kernel)

private def box27034_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram344_right.bind (run row27034Orientation.signs 6 0x42b0b410b260b16061406120))).map Grid.toRows)
private def box27034_8_gram346_run0 : Option (Grid 12) := box27034_8_gram346_run0Rows.map Grid.ofRows
private theorem box27034_8_gram346_run0_eq : (box27034_8_gram344_right.bind (run row27034Orientation.signs 6 0x42b0b410b260b16061406120)) = box27034_8_gram346_run0 := by decide +kernel

private theorem box27034_8_gram346_run : box27034_8_gram344_right.bind (run row27034Orientation.signs 6 0x42b0b410b260b16061406120) = box27034_8_gram346_run0 :=
  box27034_8_gram346_run0_eq

private def box27034_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram346_run0 0 0 4 6 (-45341255885944) false).map Grid.toRows)
private def box27034_8_gram346_left : Option (Grid 12) := box27034_8_gram346_leftRows.map Grid.ofRows
private theorem box27034_8_gram346_left_eq : splitChild? row27034Orientation.signs box27034_8_gram346_run0 0 0 4 6 (-45341255885944) false = box27034_8_gram346_left := by decide +kernel

private def box27034_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram346_run0 0 0 4 6 (-45341255885944) true).map Grid.toRows)
private def box27034_8_gram346_right : Option (Grid 12) := box27034_8_gram346_rightRows.map Grid.ofRows
private theorem box27034_8_gram346_right_eq : splitChild? row27034Orientation.signs box27034_8_gram346_run0 0 0 4 6 (-45341255885944) true = box27034_8_gram346_right := by decide +kernel

private def box27034_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram346_left.bind (run row27034Orientation.signs 2 0x42969264))).map Grid.toRows)
private def box27034_8_gram347_run0 : Option (Grid 12) := box27034_8_gram347_run0Rows.map Grid.ofRows
private theorem box27034_8_gram347_run0_eq : (box27034_8_gram346_left.bind (run row27034Orientation.signs 2 0x42969264)) = box27034_8_gram347_run0 := by decide +kernel

private theorem box27034_8_gram347_run : box27034_8_gram346_left.bind (run row27034Orientation.signs 2 0x42969264) = box27034_8_gram347_run0 :=
  box27034_8_gram347_run0_eq

def box27034_8_gram347 : Tree 12 := .close 2 0x42969264
private theorem box27034_8_gram347_checked : box27034_8_gram347.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram346_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram347_run (by decide +kernel)

private def box27034_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram346_right.bind (run row27034Orientation.signs 2 0x64204296))).map Grid.toRows)
private def box27034_8_gram348_run0 : Option (Grid 12) := box27034_8_gram348_run0Rows.map Grid.ofRows
private theorem box27034_8_gram348_run0_eq : (box27034_8_gram346_right.bind (run row27034Orientation.signs 2 0x64204296)) = box27034_8_gram348_run0 := by decide +kernel

private theorem box27034_8_gram348_run : box27034_8_gram346_right.bind (run row27034Orientation.signs 2 0x64204296) = box27034_8_gram348_run0 :=
  box27034_8_gram348_run0_eq

def box27034_8_gram348 : Tree 12 := .close 2 0x64204296
private theorem box27034_8_gram348_checked : box27034_8_gram348.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram346_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram348_run (by decide +kernel)

def box27034_8_gram346 : Tree 12 := .split 6 0x42b0b410b260b16061406120 4 6 (-45341255885944) box27034_8_gram347 box27034_8_gram348
private theorem box27034_8_gram346_checked : box27034_8_gram346.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram344_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram346_run box27034_8_gram346_left_eq box27034_8_gram346_right_eq box27034_8_gram347_checked box27034_8_gram348_checked

def box27034_8_gram344 : Tree 12 := .split 2 0xb430b310 0 6 (184002584813056) box27034_8_gram345 box27034_8_gram346
private theorem box27034_8_gram344_checked : box27034_8_gram344.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram343_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram344_run box27034_8_gram344_left_eq box27034_8_gram344_right_eq box27034_8_gram345_checked box27034_8_gram346_checked

private def box27034_8_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram343_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430))).map Grid.toRows)
private def box27034_8_gram349_run0 : Option (Grid 12) := box27034_8_gram349_run0Rows.map Grid.ofRows
private theorem box27034_8_gram349_run0_eq : (box27034_8_gram343_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430)) = box27034_8_gram349_run0 := by decide +kernel

private theorem box27034_8_gram349_run : box27034_8_gram343_right.bind (run row27034Orientation.signs 4 0x421021b0b260b430) = box27034_8_gram349_run0 :=
  box27034_8_gram349_run0_eq

private def box27034_8_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram349_run0 0 0 0 6 (184002584813056) false).map Grid.toRows)
private def box27034_8_gram349_left : Option (Grid 12) := box27034_8_gram349_leftRows.map Grid.ofRows
private theorem box27034_8_gram349_left_eq : splitChild? row27034Orientation.signs box27034_8_gram349_run0 0 0 0 6 (184002584813056) false = box27034_8_gram349_left := by decide +kernel

private def box27034_8_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram349_run0 0 0 0 6 (184002584813056) true).map Grid.toRows)
private def box27034_8_gram349_right : Option (Grid 12) := box27034_8_gram349_rightRows.map Grid.ofRows
private theorem box27034_8_gram349_right_eq : splitChild? row27034Orientation.signs box27034_8_gram349_run0 0 0 0 6 (184002584813056) true = box27034_8_gram349_right := by decide +kernel

private def box27034_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram349_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260))).map Grid.toRows)
private def box27034_8_gram350_run0 : Option (Grid 12) := box27034_8_gram350_run0Rows.map Grid.ofRows
private theorem box27034_8_gram350_run0_eq : (box27034_8_gram349_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260)) = box27034_8_gram350_run0 := by decide +kernel

private theorem box27034_8_gram350_run : box27034_8_gram349_left.bind (run row27034Orientation.signs 5 0x604242b0b460b2604260) = box27034_8_gram350_run0 :=
  box27034_8_gram350_run0_eq

def box27034_8_gram350 : Tree 12 := .close 5 0x604242b0b460b2604260
private theorem box27034_8_gram350_checked : box27034_8_gram350.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram349_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram350_run (by decide +kernel)

private def box27034_8_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram349_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120))).map Grid.toRows)
private def box27034_8_gram351_run0 : Option (Grid 12) := box27034_8_gram351_run0Rows.map Grid.ofRows
private theorem box27034_8_gram351_run0_eq : (box27034_8_gram349_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120)) = box27034_8_gram351_run0 := by decide +kernel

private theorem box27034_8_gram351_run : box27034_8_gram349_right.bind (run row27034Orientation.signs 9 0x4296926464b042b0b460b410b16061406120) = box27034_8_gram351_run0 :=
  box27034_8_gram351_run0_eq

def box27034_8_gram351 : Tree 12 := .close 9 0x4296926464b042b0b460b410b16061406120
private theorem box27034_8_gram351_checked : box27034_8_gram351.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram349_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram351_run (by decide +kernel)

def box27034_8_gram349 : Tree 12 := .split 4 0x421021b0b260b430 0 6 (184002584813056) box27034_8_gram350 box27034_8_gram351
private theorem box27034_8_gram349_checked : box27034_8_gram349.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram343_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram349_run box27034_8_gram349_left_eq box27034_8_gram349_right_eq box27034_8_gram350_checked box27034_8_gram351_checked

def box27034_8_gram343 : Tree 12 := .split 0 0x0 0 11 (89367793123183) box27034_8_gram344 box27034_8_gram349
private theorem box27034_8_gram343_checked : box27034_8_gram343.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram331_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram343_run box27034_8_gram343_left_eq box27034_8_gram343_right_eq box27034_8_gram344_checked box27034_8_gram349_checked

def box27034_8_gram331 : Tree 12 := .split 1 0x6120 4 6 (-68451477373796) box27034_8_gram332 box27034_8_gram343
private theorem box27034_8_gram331_checked : box27034_8_gram331.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram317_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram331_run box27034_8_gram331_left_eq box27034_8_gram331_right_eq box27034_8_gram332_checked box27034_8_gram343_checked

def box27034_8_gram317 : Tree 12 := .split 0 0x0 0 6 (160892363325204) box27034_8_gram318 box27034_8_gram331
private theorem box27034_8_gram317_checked : box27034_8_gram317.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram289_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram317_run box27034_8_gram317_left_eq box27034_8_gram317_right_eq box27034_8_gram318_checked box27034_8_gram331_checked

def box27034_8_gram289 : Tree 12 := .split 0 0x0 0 11 (65818790487638) box27034_8_gram290 box27034_8_gram317
theorem box27034_8_gram289_checked : box27034_8_gram289.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram209_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram289_run box27034_8_gram289_left_eq box27034_8_gram289_right_eq box27034_8_gram290_checked box27034_8_gram317_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
