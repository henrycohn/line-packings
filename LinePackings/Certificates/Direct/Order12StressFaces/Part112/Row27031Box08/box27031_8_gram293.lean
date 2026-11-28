module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_8_gram293_run : box27031_8_gram213_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram213_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram213_right

private def box27031_8_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram213_right 0 0 0 10 (-65818790487640) false).map Grid.toRows)
private def box27031_8_gram293_left : Option (Grid 12) := box27031_8_gram293_leftRows.map Grid.ofRows
private theorem box27031_8_gram293_left_eq : splitChild? row27031Orientation.signs box27031_8_gram213_right 0 0 0 10 (-65818790487640) false = box27031_8_gram293_left := by decide +kernel

private def box27031_8_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram213_right 0 0 0 10 (-65818790487640) true).map Grid.toRows)
private def box27031_8_gram293_right : Option (Grid 12) := box27031_8_gram293_rightRows.map Grid.ofRows
private theorem box27031_8_gram293_right_eq : splitChild? row27031Orientation.signs box27031_8_gram213_right 0 0 0 10 (-65818790487640) true = box27031_8_gram293_right := by decide +kernel

private theorem box27031_8_gram294_run : box27031_8_gram293_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram293_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram293_left

private def box27031_8_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram293_left 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram294_left : Option (Grid 12) := box27031_8_gram294_leftRows.map Grid.ofRows
private theorem box27031_8_gram294_left_eq : splitChild? row27031Orientation.signs box27031_8_gram293_left 0 0 0 7 (160892363325204) false = box27031_8_gram294_left := by decide +kernel

private def box27031_8_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram293_left 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram294_right : Option (Grid 12) := box27031_8_gram294_rightRows.map Grid.ofRows
private theorem box27031_8_gram294_right_eq : splitChild? row27031Orientation.signs box27031_8_gram293_left 0 0 0 7 (160892363325204) true = box27031_8_gram294_right := by decide +kernel

private theorem box27031_8_gram295_run : box27031_8_gram294_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram294_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram294_left

private def box27031_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram294_left 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram295_left : Option (Grid 12) := box27031_8_gram295_leftRows.map Grid.ofRows
private theorem box27031_8_gram295_left_eq : splitChild? row27031Orientation.signs box27031_8_gram294_left 0 0 4 7 (-68451477373796) false = box27031_8_gram295_left := by decide +kernel

private def box27031_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram294_left 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram295_right : Option (Grid 12) := box27031_8_gram295_rightRows.map Grid.ofRows
private theorem box27031_8_gram295_right_eq : splitChild? row27031Orientation.signs box27031_8_gram294_left 0 0 4 7 (-68451477373796) true = box27031_8_gram295_right := by decide +kernel

private def box27031_8_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram295_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_8_gram296_run0 : Option (Grid 12) := box27031_8_gram296_run0Rows.map Grid.ofRows
private theorem box27031_8_gram296_run0_eq : (box27031_8_gram295_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_8_gram296_run0 := by decide +kernel

private theorem box27031_8_gram296_run : box27031_8_gram295_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_8_gram296_run0 :=
  box27031_8_gram296_run0_eq

private def box27031_8_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram296_run0 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram296_left : Option (Grid 12) := box27031_8_gram296_leftRows.map Grid.ofRows
private theorem box27031_8_gram296_left_eq : splitChild? row27031Orientation.signs box27031_8_gram296_run0 0 0 0 10 (-89367793123185) false = box27031_8_gram296_left := by decide +kernel

private def box27031_8_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram296_run0 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram296_right : Option (Grid 12) := box27031_8_gram296_rightRows.map Grid.ofRows
private theorem box27031_8_gram296_right_eq : splitChild? row27031Orientation.signs box27031_8_gram296_run0 0 0 0 10 (-89367793123185) true = box27031_8_gram296_right := by decide +kernel

private def box27031_8_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram296_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram297_run0 : Option (Grid 12) := box27031_8_gram297_run0Rows.map Grid.ofRows
private theorem box27031_8_gram297_run0_eq : (box27031_8_gram296_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram297_run0 := by decide +kernel

private theorem box27031_8_gram297_run : box27031_8_gram296_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram297_run0 :=
  box27031_8_gram297_run0_eq

private def box27031_8_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram297_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram297_left : Option (Grid 12) := box27031_8_gram297_leftRows.map Grid.ofRows
private theorem box27031_8_gram297_left_eq : splitChild? row27031Orientation.signs box27031_8_gram297_run0 0 0 0 7 (137782141837352) false = box27031_8_gram297_left := by decide +kernel

private def box27031_8_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram297_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram297_right : Option (Grid 12) := box27031_8_gram297_rightRows.map Grid.ofRows
private theorem box27031_8_gram297_right_eq : splitChild? row27031Orientation.signs box27031_8_gram297_run0 0 0 0 7 (137782141837352) true = box27031_8_gram297_right := by decide +kernel

private def box27031_8_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram297_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_8_gram298_run0 : Option (Grid 12) := box27031_8_gram298_run0Rows.map Grid.ofRows
private theorem box27031_8_gram298_run0_eq : (box27031_8_gram297_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_8_gram298_run0 := by decide +kernel

private theorem box27031_8_gram298_run : box27031_8_gram297_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_8_gram298_run0 :=
  box27031_8_gram298_run0_eq

def box27031_8_gram298 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_8_gram298_checked : box27031_8_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram297_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram298_run (by decide +kernel)

private def box27031_8_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram297_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_8_gram299_run0 : Option (Grid 12) := box27031_8_gram299_run0Rows.map Grid.ofRows
private theorem box27031_8_gram299_run0_eq : (box27031_8_gram297_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320)) = box27031_8_gram299_run0 := by decide +kernel

private theorem box27031_8_gram299_run : box27031_8_gram297_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320) = box27031_8_gram299_run0 :=
  box27031_8_gram299_run0_eq

def box27031_8_gram299 : Tree 12 := .close 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320
private theorem box27031_8_gram299_checked : box27031_8_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram297_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram299_run (by decide +kernel)

def box27031_8_gram297 : Tree 12 := .split 2 0xa130a410 0 7 (137782141837352) box27031_8_gram298 box27031_8_gram299
private theorem box27031_8_gram297_checked : box27031_8_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram296_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram297_run box27031_8_gram297_left_eq box27031_8_gram297_right_eq box27031_8_gram298_checked box27031_8_gram299_checked

private def box27031_8_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram296_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram300_run0 : Option (Grid 12) := box27031_8_gram300_run0Rows.map Grid.ofRows
private theorem box27031_8_gram300_run0_eq : (box27031_8_gram296_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram300_run0 := by decide +kernel

private theorem box27031_8_gram300_run : box27031_8_gram296_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram300_run0 :=
  box27031_8_gram300_run0_eq

private def box27031_8_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram300_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram300_left : Option (Grid 12) := box27031_8_gram300_leftRows.map Grid.ofRows
private theorem box27031_8_gram300_left_eq : splitChild? row27031Orientation.signs box27031_8_gram300_run0 0 0 0 7 (137782141837352) false = box27031_8_gram300_left := by decide +kernel

private def box27031_8_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram300_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram300_right : Option (Grid 12) := box27031_8_gram300_rightRows.map Grid.ofRows
private theorem box27031_8_gram300_right_eq : splitChild? row27031Orientation.signs box27031_8_gram300_run0 0 0 0 7 (137782141837352) true = box27031_8_gram300_right := by decide +kernel

private def box27031_8_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram300_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_8_gram301_run0 : Option (Grid 12) := box27031_8_gram301_run0Rows.map Grid.ofRows
private theorem box27031_8_gram301_run0_eq : (box27031_8_gram300_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_8_gram301_run0 := by decide +kernel

private theorem box27031_8_gram301_run : box27031_8_gram300_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_8_gram301_run0 :=
  box27031_8_gram301_run0_eq

def box27031_8_gram301 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_8_gram301_checked : box27031_8_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram300_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram301_run (by decide +kernel)

private def box27031_8_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram300_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_8_gram302_run0 : Option (Grid 12) := box27031_8_gram302_run0Rows.map Grid.ofRows
private theorem box27031_8_gram302_run0_eq : (box27031_8_gram300_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_8_gram302_run0 := by decide +kernel

private theorem box27031_8_gram302_run : box27031_8_gram300_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_8_gram302_run0 :=
  box27031_8_gram302_run0_eq

def box27031_8_gram302 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_8_gram302_checked : box27031_8_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram300_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram302_run (by decide +kernel)

def box27031_8_gram300 : Tree 12 := .split 2 0xa130a410 0 7 (137782141837352) box27031_8_gram301 box27031_8_gram302
private theorem box27031_8_gram300_checked : box27031_8_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram296_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram300_run box27031_8_gram300_left_eq box27031_8_gram300_right_eq box27031_8_gram301_checked box27031_8_gram302_checked

def box27031_8_gram296 : Tree 12 := .split 1 0x7340 0 10 (-89367793123185) box27031_8_gram297 box27031_8_gram300
private theorem box27031_8_gram296_checked : box27031_8_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram295_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram296_run box27031_8_gram296_left_eq box27031_8_gram296_right_eq box27031_8_gram297_checked box27031_8_gram300_checked

private theorem box27031_8_gram303_run : box27031_8_gram295_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram295_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram295_right

private def box27031_8_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram295_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram303_left : Option (Grid 12) := box27031_8_gram303_leftRows.map Grid.ofRows
private theorem box27031_8_gram303_left_eq : splitChild? row27031Orientation.signs box27031_8_gram295_right 0 0 0 10 (-89367793123185) false = box27031_8_gram303_left := by decide +kernel

private def box27031_8_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram295_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram303_right : Option (Grid 12) := box27031_8_gram303_rightRows.map Grid.ofRows
private theorem box27031_8_gram303_right_eq : splitChild? row27031Orientation.signs box27031_8_gram295_right 0 0 0 10 (-89367793123185) true = box27031_8_gram303_right := by decide +kernel

private def box27031_8_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram303_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_8_gram304_run0 : Option (Grid 12) := box27031_8_gram304_run0Rows.map Grid.ofRows
private theorem box27031_8_gram304_run0_eq : (box27031_8_gram303_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_8_gram304_run0 := by decide +kernel

private theorem box27031_8_gram304_run : box27031_8_gram303_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_8_gram304_run0 :=
  box27031_8_gram304_run0_eq

def box27031_8_gram304 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_8_gram304_checked : box27031_8_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram303_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram304_run (by decide +kernel)

private def box27031_8_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram303_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_8_gram305_run0 : Option (Grid 12) := box27031_8_gram305_run0Rows.map Grid.ofRows
private theorem box27031_8_gram305_run0_eq : (box27031_8_gram303_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_8_gram305_run0 := by decide +kernel

private theorem box27031_8_gram305_run : box27031_8_gram303_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_8_gram305_run0 :=
  box27031_8_gram305_run0_eq

private def box27031_8_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram305_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram305_left : Option (Grid 12) := box27031_8_gram305_leftRows.map Grid.ofRows
private theorem box27031_8_gram305_left_eq : splitChild? row27031Orientation.signs box27031_8_gram305_run0 0 0 0 7 (137782141837352) false = box27031_8_gram305_left := by decide +kernel

private def box27031_8_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram305_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram305_right : Option (Grid 12) := box27031_8_gram305_rightRows.map Grid.ofRows
private theorem box27031_8_gram305_right_eq : splitChild? row27031Orientation.signs box27031_8_gram305_run0 0 0 0 7 (137782141837352) true = box27031_8_gram305_right := by decide +kernel

private def box27031_8_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram305_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram306_run0 : Option (Grid 12) := box27031_8_gram306_run0Rows.map Grid.ofRows
private theorem box27031_8_gram306_run0_eq : (box27031_8_gram305_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram306_run0 := by decide +kernel

private theorem box27031_8_gram306_run : box27031_8_gram305_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram306_run0 :=
  box27031_8_gram306_run0_eq

def box27031_8_gram306 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram306_checked : box27031_8_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram305_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram306_run (by decide +kernel)

private def box27031_8_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram305_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320))).map Grid.toRows)
private def box27031_8_gram307_run0 : Option (Grid 12) := box27031_8_gram307_run0Rows.map Grid.ofRows
private theorem box27031_8_gram307_run0_eq : (box27031_8_gram305_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320)) = box27031_8_gram307_run0 := by decide +kernel

private theorem box27031_8_gram307_run : box27031_8_gram305_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320) = box27031_8_gram307_run0 :=
  box27031_8_gram307_run0_eq

def box27031_8_gram307 : Tree 12 := .close 5 0xa074a471714071307320
private theorem box27031_8_gram307_checked : box27031_8_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram305_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram307_run (by decide +kernel)

def box27031_8_gram305 : Tree 12 := .split 3 0xa430a130a410 0 7 (137782141837352) box27031_8_gram306 box27031_8_gram307
private theorem box27031_8_gram305_checked : box27031_8_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram305_run box27031_8_gram305_left_eq box27031_8_gram305_right_eq box27031_8_gram306_checked box27031_8_gram307_checked

def box27031_8_gram303 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram304 box27031_8_gram305
private theorem box27031_8_gram303_checked : box27031_8_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram295_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram303_run box27031_8_gram303_left_eq box27031_8_gram303_right_eq box27031_8_gram304_checked box27031_8_gram305_checked

def box27031_8_gram295 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box27031_8_gram296 box27031_8_gram303
private theorem box27031_8_gram295_checked : box27031_8_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram294_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram295_run box27031_8_gram295_left_eq box27031_8_gram295_right_eq box27031_8_gram296_checked box27031_8_gram303_checked

private def box27031_8_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram294_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram308_run0 : Option (Grid 12) := box27031_8_gram308_run0Rows.map Grid.ofRows
private theorem box27031_8_gram308_run0_eq : (box27031_8_gram294_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram308_run0 := by decide +kernel

private theorem box27031_8_gram308_run : box27031_8_gram294_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram308_run0 :=
  box27031_8_gram308_run0_eq

private def box27031_8_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram308_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram308_left : Option (Grid 12) := box27031_8_gram308_leftRows.map Grid.ofRows
private theorem box27031_8_gram308_left_eq : splitChild? row27031Orientation.signs box27031_8_gram308_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram308_left := by decide +kernel

private def box27031_8_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram308_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram308_right : Option (Grid 12) := box27031_8_gram308_rightRows.map Grid.ofRows
private theorem box27031_8_gram308_right_eq : splitChild? row27031Orientation.signs box27031_8_gram308_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram308_right := by decide +kernel

private def box27031_8_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram308_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_8_gram309_run0 : Option (Grid 12) := box27031_8_gram309_run0Rows.map Grid.ofRows
private theorem box27031_8_gram309_run0_eq : (box27031_8_gram308_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_8_gram309_run0 := by decide +kernel

private theorem box27031_8_gram309_run : box27031_8_gram308_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_8_gram309_run0 :=
  box27031_8_gram309_run0_eq

private def box27031_8_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram309_run0 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram309_left : Option (Grid 12) := box27031_8_gram309_leftRows.map Grid.ofRows
private theorem box27031_8_gram309_left_eq : splitChild? row27031Orientation.signs box27031_8_gram309_run0 0 0 0 10 (-89367793123185) false = box27031_8_gram309_left := by decide +kernel

private def box27031_8_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram309_run0 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram309_right : Option (Grid 12) := box27031_8_gram309_rightRows.map Grid.ofRows
private theorem box27031_8_gram309_right_eq : splitChild? row27031Orientation.signs box27031_8_gram309_run0 0 0 0 10 (-89367793123185) true = box27031_8_gram309_right := by decide +kernel

private def box27031_8_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram309_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310))).map Grid.toRows)
private def box27031_8_gram310_run0 : Option (Grid 12) := box27031_8_gram310_run0Rows.map Grid.ofRows
private theorem box27031_8_gram310_run0_eq : (box27031_8_gram309_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310)) = box27031_8_gram310_run0 := by decide +kernel

private theorem box27031_8_gram310_run : box27031_8_gram309_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310) = box27031_8_gram310_run0 :=
  box27031_8_gram310_run0_eq

private def box27031_8_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram310_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram310_left : Option (Grid 12) := box27031_8_gram310_leftRows.map Grid.ofRows
private theorem box27031_8_gram310_left_eq : splitChild? row27031Orientation.signs box27031_8_gram310_run0 0 0 0 7 (184002584813056) false = box27031_8_gram310_left := by decide +kernel

private def box27031_8_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram310_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram310_right : Option (Grid 12) := box27031_8_gram310_rightRows.map Grid.ofRows
private theorem box27031_8_gram310_right_eq : splitChild? row27031Orientation.signs box27031_8_gram310_run0 0 0 0 7 (184002584813056) true = box27031_8_gram310_right := by decide +kernel

private def box27031_8_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram310_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130))).map Grid.toRows)
private def box27031_8_gram311_run0 : Option (Grid 12) := box27031_8_gram311_run0Rows.map Grid.ofRows
private theorem box27031_8_gram311_run0_eq : (box27031_8_gram310_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130)) = box27031_8_gram311_run0 := by decide +kernel

private theorem box27031_8_gram311_run : box27031_8_gram310_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130) = box27031_8_gram311_run0 :=
  box27031_8_gram311_run0_eq

def box27031_8_gram311 : Tree 12 := .close 12 0x429792a1a97142a0a470a430a1309174a370734071407130
private theorem box27031_8_gram311_checked : box27031_8_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram310_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram311_run (by decide +kernel)

private def box27031_8_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram310_right.bind (run row27031Orientation.signs 8 0x213032a0a1307130a320a27073407320))).map Grid.toRows)
private def box27031_8_gram312_run0 : Option (Grid 12) := box27031_8_gram312_run0Rows.map Grid.ofRows
private theorem box27031_8_gram312_run0_eq : (box27031_8_gram310_right.bind (run row27031Orientation.signs 8 0x213032a0a1307130a320a27073407320)) = box27031_8_gram312_run0 := by decide +kernel

private theorem box27031_8_gram312_run : box27031_8_gram310_right.bind (run row27031Orientation.signs 8 0x213032a0a1307130a320a27073407320) = box27031_8_gram312_run0 :=
  box27031_8_gram312_run0_eq

private def box27031_8_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram312_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box27031_8_gram312_left : Option (Grid 12) := box27031_8_gram312_leftRows.map Grid.ofRows
private theorem box27031_8_gram312_left_eq : splitChild? row27031Orientation.signs box27031_8_gram312_run0 0 0 4 7 (-91561698861648) false = box27031_8_gram312_left := by decide +kernel

private def box27031_8_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram312_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box27031_8_gram312_right : Option (Grid 12) := box27031_8_gram312_rightRows.map Grid.ofRows
private theorem box27031_8_gram312_right_eq : splitChild? row27031Orientation.signs box27031_8_gram312_run0 0 0 4 7 (-91561698861648) true = box27031_8_gram312_right := by decide +kernel

private def box27031_8_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram312_left.bind (run row27031Orientation.signs 9 0x429792a1a971714071309174427073407140))).map Grid.toRows)
private def box27031_8_gram313_run0 : Option (Grid 12) := box27031_8_gram313_run0Rows.map Grid.ofRows
private theorem box27031_8_gram313_run0_eq : (box27031_8_gram312_left.bind (run row27031Orientation.signs 9 0x429792a1a971714071309174427073407140)) = box27031_8_gram313_run0 := by decide +kernel

private theorem box27031_8_gram313_run : box27031_8_gram312_left.bind (run row27031Orientation.signs 9 0x429792a1a971714071309174427073407140) = box27031_8_gram313_run0 :=
  box27031_8_gram313_run0_eq

def box27031_8_gram313 : Tree 12 := .close 9 0x429792a1a971714071309174427073407140
private theorem box27031_8_gram313_checked : box27031_8_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram313_run (by decide +kernel)

private def box27031_8_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram312_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_8_gram314_run0 : Option (Grid 12) := box27031_8_gram314_run0Rows.map Grid.ofRows
private theorem box27031_8_gram314_run0_eq : (box27031_8_gram312_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_8_gram314_run0 := by decide +kernel

private theorem box27031_8_gram314_run : box27031_8_gram312_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_8_gram314_run0 :=
  box27031_8_gram314_run0_eq

def box27031_8_gram314 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_8_gram314_checked : box27031_8_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram312_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram314_run (by decide +kernel)

def box27031_8_gram312 : Tree 12 := .split 8 0x213032a0a1307130a320a27073407320 4 7 (-91561698861648) box27031_8_gram313 box27031_8_gram314
private theorem box27031_8_gram312_checked : box27031_8_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram310_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram312_run box27031_8_gram312_left_eq box27031_8_gram312_right_eq box27031_8_gram313_checked box27031_8_gram314_checked

def box27031_8_gram310 : Tree 12 := .split 6 0x42314230213032a0a270a310 0 7 (184002584813056) box27031_8_gram311 box27031_8_gram312
private theorem box27031_8_gram310_checked : box27031_8_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram309_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram310_run box27031_8_gram310_left_eq box27031_8_gram310_right_eq box27031_8_gram311_checked box27031_8_gram312_checked

private def box27031_8_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram309_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410))).map Grid.toRows)
private def box27031_8_gram315_run0 : Option (Grid 12) := box27031_8_gram315_run0Rows.map Grid.ofRows
private theorem box27031_8_gram315_run0_eq : (box27031_8_gram309_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410)) = box27031_8_gram315_run0 := by decide +kernel

private theorem box27031_8_gram315_run : box27031_8_gram309_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410) = box27031_8_gram315_run0 :=
  box27031_8_gram315_run0_eq

private def box27031_8_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram315_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram315_left : Option (Grid 12) := box27031_8_gram315_leftRows.map Grid.ofRows
private theorem box27031_8_gram315_left_eq : splitChild? row27031Orientation.signs box27031_8_gram315_run0 0 0 0 7 (184002584813056) false = box27031_8_gram315_left := by decide +kernel

private def box27031_8_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram315_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram315_right : Option (Grid 12) := box27031_8_gram315_rightRows.map Grid.ofRows
private theorem box27031_8_gram315_right_eq : splitChild? row27031Orientation.signs box27031_8_gram315_run0 0 0 0 7 (184002584813056) true = box27031_8_gram315_right := by decide +kernel

private def box27031_8_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a370a270734071407130))).map Grid.toRows)
private def box27031_8_gram316_run0 : Option (Grid 12) := box27031_8_gram316_run0Rows.map Grid.ofRows
private theorem box27031_8_gram316_run0_eq : (box27031_8_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a370a270734071407130)) = box27031_8_gram316_run0 := by decide +kernel

private theorem box27031_8_gram316_run : box27031_8_gram315_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a470a430a13021309174a370a270734071407130) = box27031_8_gram316_run0 :=
  box27031_8_gram316_run0_eq

def box27031_8_gram316 : Tree 12 := .close 14 0x429792a1a97142a0a470a430a13021309174a370a270734071407130
private theorem box27031_8_gram316_checked : box27031_8_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram315_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram316_run (by decide +kernel)

private def box27031_8_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320))).map Grid.toRows)
private def box27031_8_gram317_run0 : Option (Grid 12) := box27031_8_gram317_run0Rows.map Grid.ofRows
private theorem box27031_8_gram317_run0_eq : (box27031_8_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320)) = box27031_8_gram317_run0 := by decide +kernel

private theorem box27031_8_gram317_run : box27031_8_gram315_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320) = box27031_8_gram317_run0 :=
  box27031_8_gram317_run0_eq

private def box27031_8_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram317_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box27031_8_gram317_left : Option (Grid 12) := box27031_8_gram317_leftRows.map Grid.ofRows
private theorem box27031_8_gram317_left_eq : splitChild? row27031Orientation.signs box27031_8_gram317_run0 0 0 4 7 (-91561698861648) false = box27031_8_gram317_left := by decide +kernel

private def box27031_8_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram317_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box27031_8_gram317_right : Option (Grid 12) := box27031_8_gram317_rightRows.map Grid.ofRows
private theorem box27031_8_gram317_right_eq : splitChild? row27031Orientation.signs box27031_8_gram317_run0 0 0 4 7 (-91561698861648) true = box27031_8_gram317_right := by decide +kernel

private def box27031_8_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram317_left.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_8_gram318_run0 : Option (Grid 12) := box27031_8_gram318_run0Rows.map Grid.ofRows
private theorem box27031_8_gram318_run0_eq : (box27031_8_gram317_left.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140)) = box27031_8_gram318_run0 := by decide +kernel

private theorem box27031_8_gram318_run : box27031_8_gram317_left.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140) = box27031_8_gram318_run0 :=
  box27031_8_gram318_run0_eq

def box27031_8_gram318 : Tree 12 := .close 10 0x7420429792312130937491744270327073407140
private theorem box27031_8_gram318_checked : box27031_8_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram318_run (by decide +kernel)

private def box27031_8_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram317_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_8_gram319_run0 : Option (Grid 12) := box27031_8_gram319_run0Rows.map Grid.ofRows
private theorem box27031_8_gram319_run0_eq : (box27031_8_gram317_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_8_gram319_run0 := by decide +kernel

private theorem box27031_8_gram319_run : box27031_8_gram317_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_8_gram319_run0 :=
  box27031_8_gram319_run0_eq

def box27031_8_gram319 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_8_gram319_checked : box27031_8_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram319_run (by decide +kernel)

def box27031_8_gram317 : Tree 12 := .split 6 0x713070a242a0a27073407320 4 7 (-91561698861648) box27031_8_gram318 box27031_8_gram319
private theorem box27031_8_gram317_checked : box27031_8_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram315_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram317_run box27031_8_gram317_left_eq box27031_8_gram317_right_eq box27031_8_gram318_checked box27031_8_gram319_checked

def box27031_8_gram315 : Tree 12 := .split 5 0x423032a0a270a430a410 0 7 (184002584813056) box27031_8_gram316 box27031_8_gram317
private theorem box27031_8_gram315_checked : box27031_8_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram309_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram315_run box27031_8_gram315_left_eq box27031_8_gram315_right_eq box27031_8_gram316_checked box27031_8_gram317_checked

def box27031_8_gram309 : Tree 12 := .split 1 0x7340 0 10 (-89367793123185) box27031_8_gram310 box27031_8_gram315
private theorem box27031_8_gram309_checked : box27031_8_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram308_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram309_run box27031_8_gram309_left_eq box27031_8_gram309_right_eq box27031_8_gram310_checked box27031_8_gram315_checked

private theorem box27031_8_gram320_run : box27031_8_gram308_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram308_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram308_right

private def box27031_8_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram308_right 0 0 0 10 (-89367793123185) false).map Grid.toRows)
private def box27031_8_gram320_left : Option (Grid 12) := box27031_8_gram320_leftRows.map Grid.ofRows
private theorem box27031_8_gram320_left_eq : splitChild? row27031Orientation.signs box27031_8_gram308_right 0 0 0 10 (-89367793123185) false = box27031_8_gram320_left := by decide +kernel

private def box27031_8_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram308_right 0 0 0 10 (-89367793123185) true).map Grid.toRows)
private def box27031_8_gram320_right : Option (Grid 12) := box27031_8_gram320_rightRows.map Grid.ofRows
private theorem box27031_8_gram320_right_eq : splitChild? row27031Orientation.signs box27031_8_gram308_right 0 0 0 10 (-89367793123185) true = box27031_8_gram320_right := by decide +kernel

private def box27031_8_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram320_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram321_run0 : Option (Grid 12) := box27031_8_gram321_run0Rows.map Grid.ofRows
private theorem box27031_8_gram321_run0_eq : (box27031_8_gram320_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram321_run0 := by decide +kernel

private theorem box27031_8_gram321_run : box27031_8_gram320_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram321_run0 :=
  box27031_8_gram321_run0_eq

private def box27031_8_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram321_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram321_left : Option (Grid 12) := box27031_8_gram321_leftRows.map Grid.ofRows
private theorem box27031_8_gram321_left_eq : splitChild? row27031Orientation.signs box27031_8_gram321_run0 0 0 0 7 (184002584813056) false = box27031_8_gram321_left := by decide +kernel

private def box27031_8_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram321_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram321_right : Option (Grid 12) := box27031_8_gram321_rightRows.map Grid.ofRows
private theorem box27031_8_gram321_right_eq : splitChild? row27031Orientation.signs box27031_8_gram321_run0 0 0 0 7 (184002584813056) true = box27031_8_gram321_right := by decide +kernel

private def box27031_8_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_8_gram322_run0 : Option (Grid 12) := box27031_8_gram322_run0Rows.map Grid.ofRows
private theorem box27031_8_gram322_run0_eq : (box27031_8_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_8_gram322_run0 := by decide +kernel

private theorem box27031_8_gram322_run : box27031_8_gram321_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_8_gram322_run0 :=
  box27031_8_gram322_run0_eq

def box27031_8_gram322 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_8_gram322_checked : box27031_8_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram321_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram322_run (by decide +kernel)

private def box27031_8_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram321_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_8_gram323_run0 : Option (Grid 12) := box27031_8_gram323_run0Rows.map Grid.ofRows
private theorem box27031_8_gram323_run0_eq : (box27031_8_gram321_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320)) = box27031_8_gram323_run0 := by decide +kernel

private theorem box27031_8_gram323_run : box27031_8_gram321_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320) = box27031_8_gram323_run0 :=
  box27031_8_gram323_run0_eq

def box27031_8_gram323 : Tree 12 := .close 10 0x4297927474a042a0a470a430a370a27073407320
private theorem box27031_8_gram323_checked : box27031_8_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram321_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram323_run (by decide +kernel)

def box27031_8_gram321 : Tree 12 := .split 2 0xa130a410 0 7 (184002584813056) box27031_8_gram322 box27031_8_gram323
private theorem box27031_8_gram321_checked : box27031_8_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram320_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram321_run box27031_8_gram321_left_eq box27031_8_gram321_right_eq box27031_8_gram322_checked box27031_8_gram323_checked

private def box27031_8_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram324_run0 : Option (Grid 12) := box27031_8_gram324_run0Rows.map Grid.ofRows
private theorem box27031_8_gram324_run0_eq : (box27031_8_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram324_run0 := by decide +kernel

private theorem box27031_8_gram324_run : box27031_8_gram320_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram324_run0 :=
  box27031_8_gram324_run0_eq

private def box27031_8_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram324_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram324_left : Option (Grid 12) := box27031_8_gram324_leftRows.map Grid.ofRows
private theorem box27031_8_gram324_left_eq : splitChild? row27031Orientation.signs box27031_8_gram324_run0 0 0 0 7 (184002584813056) false = box27031_8_gram324_left := by decide +kernel

private def box27031_8_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram324_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram324_right : Option (Grid 12) := box27031_8_gram324_rightRows.map Grid.ofRows
private theorem box27031_8_gram324_right_eq : splitChild? row27031Orientation.signs box27031_8_gram324_run0 0 0 0 7 (184002584813056) true = box27031_8_gram324_right := by decide +kernel

private def box27031_8_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_8_gram325_run0 : Option (Grid 12) := box27031_8_gram325_run0Rows.map Grid.ofRows
private theorem box27031_8_gram325_run0_eq : (box27031_8_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_8_gram325_run0 := by decide +kernel

private theorem box27031_8_gram325_run : box27031_8_gram324_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_8_gram325_run0 :=
  box27031_8_gram325_run0_eq

def box27031_8_gram325 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_8_gram325_checked : box27031_8_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram325_run (by decide +kernel)

private def box27031_8_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram324_right.bind (run row27031Orientation.signs 6 0x42a0a430a370a27073407320))).map Grid.toRows)
private def box27031_8_gram326_run0 : Option (Grid 12) := box27031_8_gram326_run0Rows.map Grid.ofRows
private theorem box27031_8_gram326_run0_eq : (box27031_8_gram324_right.bind (run row27031Orientation.signs 6 0x42a0a430a370a27073407320)) = box27031_8_gram326_run0 := by decide +kernel

private theorem box27031_8_gram326_run : box27031_8_gram324_right.bind (run row27031Orientation.signs 6 0x42a0a430a370a27073407320) = box27031_8_gram326_run0 :=
  box27031_8_gram326_run0_eq

private def box27031_8_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram326_run0 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box27031_8_gram326_left : Option (Grid 12) := box27031_8_gram326_leftRows.map Grid.ofRows
private theorem box27031_8_gram326_left_eq : splitChild? row27031Orientation.signs box27031_8_gram326_run0 0 0 4 7 (-45341255885944) false = box27031_8_gram326_left := by decide +kernel

private def box27031_8_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram326_run0 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box27031_8_gram326_right : Option (Grid 12) := box27031_8_gram326_rightRows.map Grid.ofRows
private theorem box27031_8_gram326_right_eq : splitChild? row27031Orientation.signs box27031_8_gram326_run0 0 0 4 7 (-45341255885944) true = box27031_8_gram326_right := by decide +kernel

private def box27031_8_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram326_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_8_gram327_run0 : Option (Grid 12) := box27031_8_gram327_run0Rows.map Grid.ofRows
private theorem box27031_8_gram327_run0_eq : (box27031_8_gram326_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_8_gram327_run0 := by decide +kernel

private theorem box27031_8_gram327_run : box27031_8_gram326_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_8_gram327_run0 :=
  box27031_8_gram327_run0_eq

def box27031_8_gram327 : Tree 12 := .close 2 0x42979274
private theorem box27031_8_gram327_checked : box27031_8_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram326_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram327_run (by decide +kernel)

private def box27031_8_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram326_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_8_gram328_run0 : Option (Grid 12) := box27031_8_gram328_run0Rows.map Grid.ofRows
private theorem box27031_8_gram328_run0_eq : (box27031_8_gram326_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_8_gram328_run0 := by decide +kernel

private theorem box27031_8_gram328_run : box27031_8_gram326_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_8_gram328_run0 :=
  box27031_8_gram328_run0_eq

def box27031_8_gram328 : Tree 12 := .close 2 0x74204297
private theorem box27031_8_gram328_checked : box27031_8_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram326_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram328_run (by decide +kernel)

def box27031_8_gram326 : Tree 12 := .split 6 0x42a0a430a370a27073407320 4 7 (-45341255885944) box27031_8_gram327 box27031_8_gram328
private theorem box27031_8_gram326_checked : box27031_8_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram324_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram326_run box27031_8_gram326_left_eq box27031_8_gram326_right_eq box27031_8_gram327_checked box27031_8_gram328_checked

def box27031_8_gram324 : Tree 12 := .split 2 0xa130a410 0 7 (184002584813056) box27031_8_gram325 box27031_8_gram326
private theorem box27031_8_gram324_checked : box27031_8_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram324_run box27031_8_gram324_left_eq box27031_8_gram324_right_eq box27031_8_gram325_checked box27031_8_gram326_checked

def box27031_8_gram320 : Tree 12 := .split 0 0x0 0 10 (-89367793123185) box27031_8_gram321 box27031_8_gram324
private theorem box27031_8_gram320_checked : box27031_8_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram308_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram320_run box27031_8_gram320_left_eq box27031_8_gram320_right_eq box27031_8_gram321_checked box27031_8_gram324_checked

def box27031_8_gram308 : Tree 12 := .split 1 0x7320 4 7 (-68451477373796) box27031_8_gram309 box27031_8_gram320
private theorem box27031_8_gram308_checked : box27031_8_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram294_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram308_run box27031_8_gram308_left_eq box27031_8_gram308_right_eq box27031_8_gram309_checked box27031_8_gram320_checked

def box27031_8_gram294 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box27031_8_gram295 box27031_8_gram308
private theorem box27031_8_gram294_checked : box27031_8_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram293_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram294_run box27031_8_gram294_left_eq box27031_8_gram294_right_eq box27031_8_gram295_checked box27031_8_gram308_checked

private theorem box27031_8_gram329_run : box27031_8_gram293_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram293_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram293_right

private def box27031_8_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram293_right 0 0 0 7 (160892363325204) false).map Grid.toRows)
private def box27031_8_gram329_left : Option (Grid 12) := box27031_8_gram329_leftRows.map Grid.ofRows
private theorem box27031_8_gram329_left_eq : splitChild? row27031Orientation.signs box27031_8_gram293_right 0 0 0 7 (160892363325204) false = box27031_8_gram329_left := by decide +kernel

private def box27031_8_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram293_right 0 0 0 7 (160892363325204) true).map Grid.toRows)
private def box27031_8_gram329_right : Option (Grid 12) := box27031_8_gram329_rightRows.map Grid.ofRows
private theorem box27031_8_gram329_right_eq : splitChild? row27031Orientation.signs box27031_8_gram293_right 0 0 0 7 (160892363325204) true = box27031_8_gram329_right := by decide +kernel

private theorem box27031_8_gram330_run : box27031_8_gram329_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram329_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram329_left

private def box27031_8_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram329_left 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram330_left : Option (Grid 12) := box27031_8_gram330_leftRows.map Grid.ofRows
private theorem box27031_8_gram330_left_eq : splitChild? row27031Orientation.signs box27031_8_gram329_left 0 0 4 7 (-68451477373796) false = box27031_8_gram330_left := by decide +kernel

private def box27031_8_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram329_left 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram330_right : Option (Grid 12) := box27031_8_gram330_rightRows.map Grid.ofRows
private theorem box27031_8_gram330_right_eq : splitChild? row27031Orientation.signs box27031_8_gram329_left 0 0 4 7 (-68451477373796) true = box27031_8_gram330_right := by decide +kernel

private def box27031_8_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram330_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_8_gram331_run0 : Option (Grid 12) := box27031_8_gram331_run0Rows.map Grid.ofRows
private theorem box27031_8_gram331_run0_eq : (box27031_8_gram330_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_8_gram331_run0 := by decide +kernel

private theorem box27031_8_gram331_run : box27031_8_gram330_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_8_gram331_run0 :=
  box27031_8_gram331_run0_eq

private def box27031_8_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram331_run0 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram331_left : Option (Grid 12) := box27031_8_gram331_leftRows.map Grid.ofRows
private theorem box27031_8_gram331_left_eq : splitChild? row27031Orientation.signs box27031_8_gram331_run0 0 0 0 10 (-42269787852095) false = box27031_8_gram331_left := by decide +kernel

private def box27031_8_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram331_run0 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram331_right : Option (Grid 12) := box27031_8_gram331_rightRows.map Grid.ofRows
private theorem box27031_8_gram331_right_eq : splitChild? row27031Orientation.signs box27031_8_gram331_run0 0 0 0 10 (-42269787852095) true = box27031_8_gram331_right := by decide +kernel

private def box27031_8_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram331_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_8_gram332_run0 : Option (Grid 12) := box27031_8_gram332_run0Rows.map Grid.ofRows
private theorem box27031_8_gram332_run0_eq : (box27031_8_gram331_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_8_gram332_run0 := by decide +kernel

private theorem box27031_8_gram332_run : box27031_8_gram331_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_8_gram332_run0 :=
  box27031_8_gram332_run0_eq

private def box27031_8_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram332_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram332_left : Option (Grid 12) := box27031_8_gram332_leftRows.map Grid.ofRows
private theorem box27031_8_gram332_left_eq : splitChild? row27031Orientation.signs box27031_8_gram332_run0 0 0 0 7 (137782141837352) false = box27031_8_gram332_left := by decide +kernel

private def box27031_8_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram332_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram332_right : Option (Grid 12) := box27031_8_gram332_rightRows.map Grid.ofRows
private theorem box27031_8_gram332_right_eq : splitChild? row27031Orientation.signs box27031_8_gram332_run0 0 0 0 7 (137782141837352) true = box27031_8_gram332_right := by decide +kernel

private def box27031_8_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram332_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_8_gram333_run0 : Option (Grid 12) := box27031_8_gram333_run0Rows.map Grid.ofRows
private theorem box27031_8_gram333_run0_eq : (box27031_8_gram332_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_8_gram333_run0 := by decide +kernel

private theorem box27031_8_gram333_run : box27031_8_gram332_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_8_gram333_run0 :=
  box27031_8_gram333_run0_eq

def box27031_8_gram333 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_8_gram333_checked : box27031_8_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram332_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram333_run (by decide +kernel)

private def box27031_8_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram332_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_8_gram334_run0 : Option (Grid 12) := box27031_8_gram334_run0Rows.map Grid.ofRows
private theorem box27031_8_gram334_run0_eq : (box27031_8_gram332_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_8_gram334_run0 := by decide +kernel

private theorem box27031_8_gram334_run : box27031_8_gram332_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_8_gram334_run0 :=
  box27031_8_gram334_run0_eq

def box27031_8_gram334 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_8_gram334_checked : box27031_8_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram332_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram334_run (by decide +kernel)

def box27031_8_gram332 : Tree 12 := .split 3 0xa430a130a410 0 7 (137782141837352) box27031_8_gram333 box27031_8_gram334
private theorem box27031_8_gram332_checked : box27031_8_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram331_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram332_run box27031_8_gram332_left_eq box27031_8_gram332_right_eq box27031_8_gram333_checked box27031_8_gram334_checked

private def box27031_8_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram331_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_8_gram335_run0 : Option (Grid 12) := box27031_8_gram335_run0Rows.map Grid.ofRows
private theorem box27031_8_gram335_run0_eq : (box27031_8_gram331_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_8_gram335_run0 := by decide +kernel

private theorem box27031_8_gram335_run : box27031_8_gram331_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_8_gram335_run0 :=
  box27031_8_gram335_run0_eq

private def box27031_8_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram335_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram335_left : Option (Grid 12) := box27031_8_gram335_leftRows.map Grid.ofRows
private theorem box27031_8_gram335_left_eq : splitChild? row27031Orientation.signs box27031_8_gram335_run0 0 0 0 7 (137782141837352) false = box27031_8_gram335_left := by decide +kernel

private def box27031_8_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram335_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram335_right : Option (Grid 12) := box27031_8_gram335_rightRows.map Grid.ofRows
private theorem box27031_8_gram335_right_eq : splitChild? row27031Orientation.signs box27031_8_gram335_run0 0 0 0 7 (137782141837352) true = box27031_8_gram335_right := by decide +kernel

private def box27031_8_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram335_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_8_gram336_run0 : Option (Grid 12) := box27031_8_gram336_run0Rows.map Grid.ofRows
private theorem box27031_8_gram336_run0_eq : (box27031_8_gram335_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_8_gram336_run0 := by decide +kernel

private theorem box27031_8_gram336_run : box27031_8_gram335_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_8_gram336_run0 :=
  box27031_8_gram336_run0_eq

def box27031_8_gram336 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_8_gram336_checked : box27031_8_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram335_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram336_run (by decide +kernel)

private def box27031_8_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram335_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_8_gram337_run0 : Option (Grid 12) := box27031_8_gram337_run0Rows.map Grid.ofRows
private theorem box27031_8_gram337_run0_eq : (box27031_8_gram335_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_8_gram337_run0 := by decide +kernel

private theorem box27031_8_gram337_run : box27031_8_gram335_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_8_gram337_run0 :=
  box27031_8_gram337_run0_eq

def box27031_8_gram337 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_8_gram337_checked : box27031_8_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram335_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram337_run (by decide +kernel)

def box27031_8_gram335 : Tree 12 := .split 1 0xa430 0 7 (137782141837352) box27031_8_gram336 box27031_8_gram337
private theorem box27031_8_gram335_checked : box27031_8_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram331_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram335_run box27031_8_gram335_left_eq box27031_8_gram335_right_eq box27031_8_gram336_checked box27031_8_gram337_checked

def box27031_8_gram331 : Tree 12 := .split 1 0x7340 0 10 (-42269787852095) box27031_8_gram332 box27031_8_gram335
private theorem box27031_8_gram331_checked : box27031_8_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram330_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram331_run box27031_8_gram331_left_eq box27031_8_gram331_right_eq box27031_8_gram332_checked box27031_8_gram335_checked

private theorem box27031_8_gram338_run : box27031_8_gram330_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram330_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram330_right

private def box27031_8_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram330_right 0 0 0 10 (-42269787852095) false).map Grid.toRows)
private def box27031_8_gram338_left : Option (Grid 12) := box27031_8_gram338_leftRows.map Grid.ofRows
private theorem box27031_8_gram338_left_eq : splitChild? row27031Orientation.signs box27031_8_gram330_right 0 0 0 10 (-42269787852095) false = box27031_8_gram338_left := by decide +kernel

private def box27031_8_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram330_right 0 0 0 10 (-42269787852095) true).map Grid.toRows)
private def box27031_8_gram338_right : Option (Grid 12) := box27031_8_gram338_rightRows.map Grid.ofRows
private theorem box27031_8_gram338_right_eq : splitChild? row27031Orientation.signs box27031_8_gram330_right 0 0 0 10 (-42269787852095) true = box27031_8_gram338_right := by decide +kernel

private def box27031_8_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram338_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram339_run0 : Option (Grid 12) := box27031_8_gram339_run0Rows.map Grid.ofRows
private theorem box27031_8_gram339_run0_eq : (box27031_8_gram338_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram339_run0 := by decide +kernel

private theorem box27031_8_gram339_run : box27031_8_gram338_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram339_run0 :=
  box27031_8_gram339_run0_eq

private def box27031_8_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram339_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram339_left : Option (Grid 12) := box27031_8_gram339_leftRows.map Grid.ofRows
private theorem box27031_8_gram339_left_eq : splitChild? row27031Orientation.signs box27031_8_gram339_run0 0 0 0 7 (137782141837352) false = box27031_8_gram339_left := by decide +kernel

private def box27031_8_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram339_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram339_right : Option (Grid 12) := box27031_8_gram339_rightRows.map Grid.ofRows
private theorem box27031_8_gram339_right_eq : splitChild? row27031Orientation.signs box27031_8_gram339_run0 0 0 0 7 (137782141837352) true = box27031_8_gram339_right := by decide +kernel

private def box27031_8_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram339_left.bind (run row27031Orientation.signs 14 0xa074a48384a0a470a3707340a310a0748073a4717341734071407130))).map Grid.toRows)
private def box27031_8_gram340_run0 : Option (Grid 12) := box27031_8_gram340_run0Rows.map Grid.ofRows
private theorem box27031_8_gram340_run0_eq : (box27031_8_gram339_left.bind (run row27031Orientation.signs 14 0xa074a48384a0a470a3707340a310a0748073a4717341734071407130)) = box27031_8_gram340_run0 := by decide +kernel

private theorem box27031_8_gram340_run : box27031_8_gram339_left.bind (run row27031Orientation.signs 14 0xa074a48384a0a470a3707340a310a0748073a4717341734071407130) = box27031_8_gram340_run0 :=
  box27031_8_gram340_run0_eq

def box27031_8_gram340 : Tree 12 := .close 14 0xa074a48384a0a470a3707340a310a0748073a4717341734071407130
private theorem box27031_8_gram340_checked : box27031_8_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram339_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram340_run (by decide +kernel)

private def box27031_8_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram339_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_8_gram341_run0 : Option (Grid 12) := box27031_8_gram341_run0Rows.map Grid.ofRows
private theorem box27031_8_gram341_run0_eq : (box27031_8_gram339_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320)) = box27031_8_gram341_run0 := by decide +kernel

private theorem box27031_8_gram341_run : box27031_8_gram339_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320) = box27031_8_gram341_run0 :=
  box27031_8_gram341_run0_eq

def box27031_8_gram341 : Tree 12 := .close 11 0x74204297927474a042a0a470a471a270714071307320
private theorem box27031_8_gram341_checked : box27031_8_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram339_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram341_run (by decide +kernel)

def box27031_8_gram339 : Tree 12 := .split 2 0xa130a410 0 7 (137782141837352) box27031_8_gram340 box27031_8_gram341
private theorem box27031_8_gram339_checked : box27031_8_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram338_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram339_run box27031_8_gram339_left_eq box27031_8_gram339_right_eq box27031_8_gram340_checked box27031_8_gram341_checked

private def box27031_8_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram338_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310))).map Grid.toRows)
private def box27031_8_gram342_run0 : Option (Grid 12) := box27031_8_gram342_run0Rows.map Grid.ofRows
private theorem box27031_8_gram342_run0_eq : (box27031_8_gram338_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310)) = box27031_8_gram342_run0 := by decide +kernel

private theorem box27031_8_gram342_run : box27031_8_gram338_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310) = box27031_8_gram342_run0 :=
  box27031_8_gram342_run0_eq

private def box27031_8_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram342_run0 0 0 0 7 (137782141837352) false).map Grid.toRows)
private def box27031_8_gram342_left : Option (Grid 12) := box27031_8_gram342_leftRows.map Grid.ofRows
private theorem box27031_8_gram342_left_eq : splitChild? row27031Orientation.signs box27031_8_gram342_run0 0 0 0 7 (137782141837352) false = box27031_8_gram342_left := by decide +kernel

private def box27031_8_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram342_run0 0 0 0 7 (137782141837352) true).map Grid.toRows)
private def box27031_8_gram342_right : Option (Grid 12) := box27031_8_gram342_rightRows.map Grid.ofRows
private theorem box27031_8_gram342_right_eq : splitChild? row27031Orientation.signs box27031_8_gram342_run0 0 0 0 7 (137782141837352) true = box27031_8_gram342_right := by decide +kernel

private def box27031_8_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram342_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130))).map Grid.toRows)
private def box27031_8_gram343_run0 : Option (Grid 12) := box27031_8_gram343_run0Rows.map Grid.ofRows
private theorem box27031_8_gram343_run0_eq : (box27031_8_gram342_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130)) = box27031_8_gram343_run0 := by decide +kernel

private theorem box27031_8_gram343_run : box27031_8_gram342_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130) = box27031_8_gram343_run0 :=
  box27031_8_gram343_run0_eq

def box27031_8_gram343 : Tree 12 := .close 10 0x807487a18740a1408043847187a0a47071407130
private theorem box27031_8_gram343_checked : box27031_8_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram342_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram343_run (by decide +kernel)

private def box27031_8_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram342_right.bind (run row27031Orientation.signs 32 0x1094917490749172907292a1904174a0a480a180914380439172934184a091a021a0a14090a7a974927480a3907242a0a470a370734092749174a471734142a0a270714071307320))).map Grid.toRows)
private def box27031_8_gram344_run0 : Option (Grid 12) := box27031_8_gram344_run0Rows.map Grid.ofRows
private theorem box27031_8_gram344_run0_eq : (box27031_8_gram342_right.bind (run row27031Orientation.signs 32 0x1094917490749172907292a1904174a0a480a180914380439172934184a091a021a0a14090a7a974927480a3907242a0a470a370734092749174a471734142a0a270714071307320)) = box27031_8_gram344_run0 := by decide +kernel

private def box27031_8_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram344_run0.bind (run row27031Orientation.signs 4 0x1094917490749172))).map Grid.toRows)
private def box27031_8_gram344_run32 : Option (Grid 12) := box27031_8_gram344_run32Rows.map Grid.ofRows
private theorem box27031_8_gram344_run32_eq : (box27031_8_gram344_run0.bind (run row27031Orientation.signs 4 0x1094917490749172)) = box27031_8_gram344_run32 := by decide +kernel

private theorem box27031_8_gram344_run : box27031_8_gram342_right.bind (run row27031Orientation.signs 36 0x1094917490749172907292a1904174a0a480a180914380439172934184a091a021a0a14090a7a974927480a3907242a0a470a370734092749174a471734142a0a270714071307320) = box27031_8_gram344_run32 :=
  run_from_eq row27031Orientation.signs 32 4 0x1094917490749172907292a1904174a0a480a180914380439172934184a091a021a0a14090a7a974927480a3907242a0a470a370734092749174a471734142a0a270714071307320 box27031_8_gram344_run0_eq (box27031_8_gram344_run32_eq)

def box27031_8_gram344 : Tree 12 := .close 36 0x1094917490749172907292a1904174a0a480a180914380439172934184a091a021a0a14090a7a974927480a3907242a0a470a370734092749174a471734142a0a270714071307320
private theorem box27031_8_gram344_checked : box27031_8_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram344_run (by decide +kernel)

def box27031_8_gram342 : Tree 12 := .split 5 0x80a3a430a130a410a310 0 7 (137782141837352) box27031_8_gram343 box27031_8_gram344
private theorem box27031_8_gram342_checked : box27031_8_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram338_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram342_run box27031_8_gram342_left_eq box27031_8_gram342_right_eq box27031_8_gram343_checked box27031_8_gram344_checked

def box27031_8_gram338 : Tree 12 := .split 0 0x0 0 10 (-42269787852095) box27031_8_gram339 box27031_8_gram342
private theorem box27031_8_gram338_checked : box27031_8_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram330_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram338_run box27031_8_gram338_left_eq box27031_8_gram338_right_eq box27031_8_gram339_checked box27031_8_gram342_checked

def box27031_8_gram330 : Tree 12 := .split 0 0x0 4 7 (-68451477373796) box27031_8_gram331 box27031_8_gram338
private theorem box27031_8_gram330_checked : box27031_8_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram329_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram330_run box27031_8_gram330_left_eq box27031_8_gram330_right_eq box27031_8_gram331_checked box27031_8_gram338_checked

private def box27031_8_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram329_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram345_run0 : Option (Grid 12) := box27031_8_gram345_run0Rows.map Grid.ofRows
private theorem box27031_8_gram345_run0_eq : (box27031_8_gram329_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram345_run0 := by decide +kernel

private theorem box27031_8_gram345_run : box27031_8_gram329_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram345_run0 :=
  box27031_8_gram345_run0_eq

private def box27031_8_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram345_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram345_left : Option (Grid 12) := box27031_8_gram345_leftRows.map Grid.ofRows
private theorem box27031_8_gram345_left_eq : splitChild? row27031Orientation.signs box27031_8_gram345_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram345_left := by decide +kernel

private def box27031_8_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram345_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram345_right : Option (Grid 12) := box27031_8_gram345_rightRows.map Grid.ofRows
private theorem box27031_8_gram345_right_eq : splitChild? row27031Orientation.signs box27031_8_gram345_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram345_right := by decide +kernel

private def box27031_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram345_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_8_gram346_run0 : Option (Grid 12) := box27031_8_gram346_run0Rows.map Grid.ofRows
private theorem box27031_8_gram346_run0_eq : (box27031_8_gram345_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_8_gram346_run0 := by decide +kernel

private theorem box27031_8_gram346_run : box27031_8_gram345_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_8_gram346_run0 :=
  box27031_8_gram346_run0_eq

private def box27031_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram346_run0 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram346_left : Option (Grid 12) := box27031_8_gram346_leftRows.map Grid.ofRows
private theorem box27031_8_gram346_left_eq : splitChild? row27031Orientation.signs box27031_8_gram346_run0 0 0 0 7 (184002584813056) false = box27031_8_gram346_left := by decide +kernel

private def box27031_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram346_run0 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram346_right : Option (Grid 12) := box27031_8_gram346_rightRows.map Grid.ofRows
private theorem box27031_8_gram346_right_eq : splitChild? row27031Orientation.signs box27031_8_gram346_run0 0 0 0 7 (184002584813056) true = box27031_8_gram346_right := by decide +kernel

private def box27031_8_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram346_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_8_gram347_run0 : Option (Grid 12) := box27031_8_gram347_run0Rows.map Grid.ofRows
private theorem box27031_8_gram347_run0_eq : (box27031_8_gram346_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_8_gram347_run0 := by decide +kernel

private theorem box27031_8_gram347_run : box27031_8_gram346_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_8_gram347_run0 :=
  box27031_8_gram347_run0_eq

private def box27031_8_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram347_run0 0 0 4 7 (-91561698861648) false).map Grid.toRows)
private def box27031_8_gram347_left : Option (Grid 12) := box27031_8_gram347_leftRows.map Grid.ofRows
private theorem box27031_8_gram347_left_eq : splitChild? row27031Orientation.signs box27031_8_gram347_run0 0 0 4 7 (-91561698861648) false = box27031_8_gram347_left := by decide +kernel

private def box27031_8_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram347_run0 0 0 4 7 (-91561698861648) true).map Grid.toRows)
private def box27031_8_gram347_right : Option (Grid 12) := box27031_8_gram347_rightRows.map Grid.ofRows
private theorem box27031_8_gram347_right_eq : splitChild? row27031Orientation.signs box27031_8_gram347_run0 0 0 4 7 (-91561698861648) true = box27031_8_gram347_right := by decide +kernel

private def box27031_8_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram347_left.bind (run row27031Orientation.signs 4 0x7240429792744270))).map Grid.toRows)
private def box27031_8_gram348_run0 : Option (Grid 12) := box27031_8_gram348_run0Rows.map Grid.ofRows
private theorem box27031_8_gram348_run0_eq : (box27031_8_gram347_left.bind (run row27031Orientation.signs 4 0x7240429792744270)) = box27031_8_gram348_run0 := by decide +kernel

private theorem box27031_8_gram348_run : box27031_8_gram347_left.bind (run row27031Orientation.signs 4 0x7240429792744270) = box27031_8_gram348_run0 :=
  box27031_8_gram348_run0_eq

def box27031_8_gram348 : Tree 12 := .close 4 0x7240429792744270
private theorem box27031_8_gram348_checked : box27031_8_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram347_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram348_run (by decide +kernel)

private def box27031_8_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram347_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_8_gram349_run0 : Option (Grid 12) := box27031_8_gram349_run0Rows.map Grid.ofRows
private theorem box27031_8_gram349_run0_eq : (box27031_8_gram347_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_8_gram349_run0 := by decide +kernel

private theorem box27031_8_gram349_run : box27031_8_gram347_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_8_gram349_run0 :=
  box27031_8_gram349_run0_eq

def box27031_8_gram349 : Tree 12 := .close 3 0x429792744270
private theorem box27031_8_gram349_checked : box27031_8_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram347_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram349_run (by decide +kernel)

def box27031_8_gram347 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-91561698861648) box27031_8_gram348 box27031_8_gram349
private theorem box27031_8_gram347_checked : box27031_8_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram346_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram347_run box27031_8_gram347_left_eq box27031_8_gram347_right_eq box27031_8_gram348_checked box27031_8_gram349_checked

private def box27031_8_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram346_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270))).map Grid.toRows)
private def box27031_8_gram350_run0 : Option (Grid 12) := box27031_8_gram350_run0Rows.map Grid.ofRows
private theorem box27031_8_gram350_run0_eq : (box27031_8_gram346_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270)) = box27031_8_gram350_run0 := by decide +kernel

private theorem box27031_8_gram350_run : box27031_8_gram346_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270) = box27031_8_gram350_run0 :=
  box27031_8_gram350_run0_eq

def box27031_8_gram350 : Tree 12 := .close 11 0x4297927442a0a470a270a43070a2a072a270a072a270
private theorem box27031_8_gram350_checked : box27031_8_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram346_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram350_run (by decide +kernel)

def box27031_8_gram346 : Tree 12 := .split 1 0x4297 0 7 (184002584813056) box27031_8_gram347 box27031_8_gram350
private theorem box27031_8_gram346_checked : box27031_8_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram345_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram346_run box27031_8_gram346_left_eq box27031_8_gram346_right_eq box27031_8_gram347_checked box27031_8_gram350_checked

private theorem box27031_8_gram351_run : box27031_8_gram345_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram345_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram345_right

private def box27031_8_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram345_right 0 0 0 7 (184002584813056) false).map Grid.toRows)
private def box27031_8_gram351_left : Option (Grid 12) := box27031_8_gram351_leftRows.map Grid.ofRows
private theorem box27031_8_gram351_left_eq : splitChild? row27031Orientation.signs box27031_8_gram345_right 0 0 0 7 (184002584813056) false = box27031_8_gram351_left := by decide +kernel

private def box27031_8_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram345_right 0 0 0 7 (184002584813056) true).map Grid.toRows)
private def box27031_8_gram351_right : Option (Grid 12) := box27031_8_gram351_rightRows.map Grid.ofRows
private theorem box27031_8_gram351_right_eq : splitChild? row27031Orientation.signs box27031_8_gram345_right 0 0 0 7 (184002584813056) true = box27031_8_gram351_right := by decide +kernel

private def box27031_8_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram351_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_8_gram352_run0 : Option (Grid 12) := box27031_8_gram352_run0Rows.map Grid.ofRows
private theorem box27031_8_gram352_run0_eq : (box27031_8_gram351_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_8_gram352_run0 := by decide +kernel

private theorem box27031_8_gram352_run : box27031_8_gram351_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_8_gram352_run0 :=
  box27031_8_gram352_run0_eq

private def box27031_8_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram352_run0 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box27031_8_gram352_left : Option (Grid 12) := box27031_8_gram352_leftRows.map Grid.ofRows
private theorem box27031_8_gram352_left_eq : splitChild? row27031Orientation.signs box27031_8_gram352_run0 0 0 4 7 (-45341255885944) false = box27031_8_gram352_left := by decide +kernel

private def box27031_8_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram352_run0 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box27031_8_gram352_right : Option (Grid 12) := box27031_8_gram352_rightRows.map Grid.ofRows
private theorem box27031_8_gram352_right_eq : splitChild? row27031Orientation.signs box27031_8_gram352_run0 0 0 4 7 (-45341255885944) true = box27031_8_gram352_right := by decide +kernel

private def box27031_8_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram352_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_8_gram353_run0 : Option (Grid 12) := box27031_8_gram353_run0Rows.map Grid.ofRows
private theorem box27031_8_gram353_run0_eq : (box27031_8_gram352_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_8_gram353_run0 := by decide +kernel

private theorem box27031_8_gram353_run : box27031_8_gram352_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_8_gram353_run0 :=
  box27031_8_gram353_run0_eq

def box27031_8_gram353 : Tree 12 := .close 3 0x429792744270
private theorem box27031_8_gram353_checked : box27031_8_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram352_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram353_run (by decide +kernel)

private def box27031_8_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram352_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_8_gram354_run0 : Option (Grid 12) := box27031_8_gram354_run0Rows.map Grid.ofRows
private theorem box27031_8_gram354_run0_eq : (box27031_8_gram352_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_8_gram354_run0 := by decide +kernel

private theorem box27031_8_gram354_run : box27031_8_gram352_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_8_gram354_run0 :=
  box27031_8_gram354_run0_eq

def box27031_8_gram354 : Tree 12 := .close 2 0x74204297
private theorem box27031_8_gram354_checked : box27031_8_gram354.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram352_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram354_run (by decide +kernel)

def box27031_8_gram352 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-45341255885944) box27031_8_gram353 box27031_8_gram354
private theorem box27031_8_gram352_checked : box27031_8_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram351_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram352_run box27031_8_gram352_left_eq box27031_8_gram352_right_eq box27031_8_gram353_checked box27031_8_gram354_checked

private def box27031_8_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram351_right.bind (run row27031Orientation.signs 31 0x91749172927174a021a0a480a270a140713092749174804370a2a07284a042a0a470a27073407140a430a410807370a2a072a27070a2a072a27073407320))).map Grid.toRows)
private def box27031_8_gram355_run0 : Option (Grid 12) := box27031_8_gram355_run0Rows.map Grid.ofRows
private theorem box27031_8_gram355_run0_eq : (box27031_8_gram351_right.bind (run row27031Orientation.signs 31 0x91749172927174a021a0a480a270a140713092749174804370a2a07284a042a0a470a27073407140a430a410807370a2a072a27070a2a072a27073407320)) = box27031_8_gram355_run0 := by decide +kernel

private theorem box27031_8_gram355_run : box27031_8_gram351_right.bind (run row27031Orientation.signs 31 0x91749172927174a021a0a480a270a140713092749174804370a2a07284a042a0a470a27073407140a430a410807370a2a072a27070a2a072a27073407320) = box27031_8_gram355_run0 :=
  box27031_8_gram355_run0_eq

def box27031_8_gram355 : Tree 12 := .close 31 0x91749172927174a021a0a480a270a140713092749174804370a2a07284a042a0a470a27073407140a430a410807370a2a072a27070a2a072a27073407320
private theorem box27031_8_gram355_checked : box27031_8_gram355.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram351_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram355_run (by decide +kernel)

def box27031_8_gram351 : Tree 12 := .split 0 0x0 0 7 (184002584813056) box27031_8_gram352 box27031_8_gram355
private theorem box27031_8_gram351_checked : box27031_8_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram345_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram351_run box27031_8_gram351_left_eq box27031_8_gram351_right_eq box27031_8_gram352_checked box27031_8_gram355_checked

def box27031_8_gram345 : Tree 12 := .split 1 0x7320 4 7 (-68451477373796) box27031_8_gram346 box27031_8_gram351
private theorem box27031_8_gram345_checked : box27031_8_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram329_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram345_run box27031_8_gram345_left_eq box27031_8_gram345_right_eq box27031_8_gram346_checked box27031_8_gram351_checked

def box27031_8_gram329 : Tree 12 := .split 0 0x0 0 7 (160892363325204) box27031_8_gram330 box27031_8_gram345
private theorem box27031_8_gram329_checked : box27031_8_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram293_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram329_run box27031_8_gram329_left_eq box27031_8_gram329_right_eq box27031_8_gram330_checked box27031_8_gram345_checked

def box27031_8_gram293 : Tree 12 := .split 0 0x0 0 10 (-65818790487640) box27031_8_gram294 box27031_8_gram329
theorem box27031_8_gram293_checked : box27031_8_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram213_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram293_run box27031_8_gram293_left_eq box27031_8_gram293_right_eq box27031_8_gram294_checked box27031_8_gram329_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
