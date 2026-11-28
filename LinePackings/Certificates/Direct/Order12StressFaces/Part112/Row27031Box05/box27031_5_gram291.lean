module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box05.Bounds

/-! # Gram checks for row 27031 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_5_gram291_run : box27031_5_gram217_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram217_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram217_right

private def box27031_5_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram217_right 0 0 0 10 (-63801106971718) false).map Grid.toRows)
private def box27031_5_gram291_left : Option (Grid 12) := box27031_5_gram291_leftRows.map Grid.ofRows
private theorem box27031_5_gram291_left_eq : splitChild? row27031Orientation.signs box27031_5_gram217_right 0 0 0 10 (-63801106971718) false = box27031_5_gram291_left := by decide +kernel

private def box27031_5_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram217_right 0 0 0 10 (-63801106971718) true).map Grid.toRows)
private def box27031_5_gram291_right : Option (Grid 12) := box27031_5_gram291_rightRows.map Grid.ofRows
private theorem box27031_5_gram291_right_eq : splitChild? row27031Orientation.signs box27031_5_gram217_right 0 0 0 10 (-63801106971718) true = box27031_5_gram291_right := by decide +kernel

private theorem box27031_5_gram292_run : box27031_5_gram291_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram291_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram291_left

private def box27031_5_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram291_left 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram292_left : Option (Grid 12) := box27031_5_gram292_leftRows.map Grid.ofRows
private theorem box27031_5_gram292_left_eq : splitChild? row27031Orientation.signs box27031_5_gram291_left 0 0 0 7 (159249262494504) false = box27031_5_gram292_left := by decide +kernel

private def box27031_5_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram291_left 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram292_right : Option (Grid 12) := box27031_5_gram292_rightRows.map Grid.ofRows
private theorem box27031_5_gram292_right_eq : splitChild? row27031Orientation.signs box27031_5_gram291_left 0 0 0 7 (159249262494504) true = box27031_5_gram292_right := by decide +kernel

private theorem box27031_5_gram293_run : box27031_5_gram292_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram292_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram292_left

private def box27031_5_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram292_left 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram293_left : Option (Grid 12) := box27031_5_gram293_leftRows.map Grid.ofRows
private theorem box27031_5_gram293_left_eq : splitChild? row27031Orientation.signs box27031_5_gram292_left 0 0 4 7 (-65738790323292) false = box27031_5_gram293_left := by decide +kernel

private def box27031_5_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram292_left 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram293_right : Option (Grid 12) := box27031_5_gram293_rightRows.map Grid.ofRows
private theorem box27031_5_gram293_right_eq : splitChild? row27031Orientation.signs box27031_5_gram292_left 0 0 4 7 (-65738790323292) true = box27031_5_gram293_right := by decide +kernel

private def box27031_5_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram293_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram294_run0 : Option (Grid 12) := box27031_5_gram294_run0Rows.map Grid.ofRows
private theorem box27031_5_gram294_run0_eq : (box27031_5_gram293_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram294_run0 := by decide +kernel

private theorem box27031_5_gram294_run : box27031_5_gram293_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram294_run0 :=
  box27031_5_gram294_run0_eq

private def box27031_5_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram294_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram294_left : Option (Grid 12) := box27031_5_gram294_leftRows.map Grid.ofRows
private theorem box27031_5_gram294_left_eq : splitChild? row27031Orientation.signs box27031_5_gram294_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram294_left := by decide +kernel

private def box27031_5_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram294_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram294_right : Option (Grid 12) := box27031_5_gram294_rightRows.map Grid.ofRows
private theorem box27031_5_gram294_right_eq : splitChild? row27031Orientation.signs box27031_5_gram294_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram294_right := by decide +kernel

private def box27031_5_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram294_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410))).map Grid.toRows)
private def box27031_5_gram295_run0 : Option (Grid 12) := box27031_5_gram295_run0Rows.map Grid.ofRows
private theorem box27031_5_gram295_run0_eq : (box27031_5_gram294_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410)) = box27031_5_gram295_run0 := by decide +kernel

private theorem box27031_5_gram295_run : box27031_5_gram294_left.bind (run row27031Orientation.signs 8 0x42314230213073a032a0a270a130a410) = box27031_5_gram295_run0 :=
  box27031_5_gram295_run0_eq

private def box27031_5_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram295_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram295_left : Option (Grid 12) := box27031_5_gram295_leftRows.map Grid.ofRows
private theorem box27031_5_gram295_left_eq : splitChild? row27031Orientation.signs box27031_5_gram295_run0 0 0 0 7 (135871644451701) false = box27031_5_gram295_left := by decide +kernel

private def box27031_5_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram295_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram295_right : Option (Grid 12) := box27031_5_gram295_rightRows.map Grid.ofRows
private theorem box27031_5_gram295_right_eq : splitChild? row27031Orientation.signs box27031_5_gram295_run0 0 0 0 7 (135871644451701) true = box27031_5_gram295_right := by decide +kernel

private def box27031_5_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram295_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_5_gram296_run0 : Option (Grid 12) := box27031_5_gram296_run0Rows.map Grid.ofRows
private theorem box27031_5_gram296_run0_eq : (box27031_5_gram295_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_5_gram296_run0 := by decide +kernel

private theorem box27031_5_gram296_run : box27031_5_gram295_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_5_gram296_run0 :=
  box27031_5_gram296_run0_eq

def box27031_5_gram296 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_5_gram296_checked : box27031_5_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram295_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram296_run (by decide +kernel)

private def box27031_5_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram295_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram297_run0 : Option (Grid 12) := box27031_5_gram297_run0Rows.map Grid.ofRows
private theorem box27031_5_gram297_run0_eq : (box27031_5_gram295_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram297_run0 := by decide +kernel

private theorem box27031_5_gram297_run : box27031_5_gram295_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram297_run0 :=
  box27031_5_gram297_run0_eq

def box27031_5_gram297 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram297_checked : box27031_5_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram295_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram297_run (by decide +kernel)

def box27031_5_gram295 : Tree 12 := .split 8 0x42314230213073a032a0a270a130a410 0 7 (135871644451701) box27031_5_gram296 box27031_5_gram297
private theorem box27031_5_gram295_checked : box27031_5_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram294_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram295_run box27031_5_gram295_left_eq box27031_5_gram295_right_eq box27031_5_gram296_checked box27031_5_gram297_checked

private def box27031_5_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram294_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310))).map Grid.toRows)
private def box27031_5_gram298_run0 : Option (Grid 12) := box27031_5_gram298_run0Rows.map Grid.ofRows
private theorem box27031_5_gram298_run0_eq : (box27031_5_gram294_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310)) = box27031_5_gram298_run0 := by decide +kernel

private theorem box27031_5_gram298_run : box27031_5_gram294_right.bind (run row27031Orientation.signs 6 0x42a0423032a0a270a430a310) = box27031_5_gram298_run0 :=
  box27031_5_gram298_run0_eq

private def box27031_5_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram298_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram298_left : Option (Grid 12) := box27031_5_gram298_leftRows.map Grid.ofRows
private theorem box27031_5_gram298_left_eq : splitChild? row27031Orientation.signs box27031_5_gram298_run0 0 0 0 7 (135871644451701) false = box27031_5_gram298_left := by decide +kernel

private def box27031_5_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram298_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram298_right : Option (Grid 12) := box27031_5_gram298_rightRows.map Grid.ofRows
private theorem box27031_5_gram298_right_eq : splitChild? row27031Orientation.signs box27031_5_gram298_run0 0 0 0 7 (135871644451701) true = box27031_5_gram298_right := by decide +kernel

private def box27031_5_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram298_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram299_run0 : Option (Grid 12) := box27031_5_gram299_run0Rows.map Grid.ofRows
private theorem box27031_5_gram299_run0_eq : (box27031_5_gram298_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram299_run0 := by decide +kernel

private theorem box27031_5_gram299_run : box27031_5_gram298_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram299_run0 :=
  box27031_5_gram299_run0_eq

def box27031_5_gram299 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram299_checked : box27031_5_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram298_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram299_run (by decide +kernel)

private def box27031_5_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram298_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram300_run0 : Option (Grid 12) := box27031_5_gram300_run0Rows.map Grid.ofRows
private theorem box27031_5_gram300_run0_eq : (box27031_5_gram298_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram300_run0 := by decide +kernel

private theorem box27031_5_gram300_run : box27031_5_gram298_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram300_run0 :=
  box27031_5_gram300_run0_eq

def box27031_5_gram300 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram300_checked : box27031_5_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram298_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram300_run (by decide +kernel)

def box27031_5_gram298 : Tree 12 := .split 6 0x42a0423032a0a270a430a310 0 7 (135871644451701) box27031_5_gram299 box27031_5_gram300
private theorem box27031_5_gram298_checked : box27031_5_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram294_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram298_run box27031_5_gram298_left_eq box27031_5_gram298_right_eq box27031_5_gram299_checked box27031_5_gram300_checked

def box27031_5_gram294 : Tree 12 := .split 1 0x4297 0 10 (-87501672239784) box27031_5_gram295 box27031_5_gram298
private theorem box27031_5_gram294_checked : box27031_5_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram293_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram294_run box27031_5_gram294_left_eq box27031_5_gram294_right_eq box27031_5_gram295_checked box27031_5_gram298_checked

private def box27031_5_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram293_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_5_gram301_run0 : Option (Grid 12) := box27031_5_gram301_run0Rows.map Grid.ofRows
private theorem box27031_5_gram301_run0_eq : (box27031_5_gram293_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_5_gram301_run0 := by decide +kernel

private theorem box27031_5_gram301_run : box27031_5_gram293_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_5_gram301_run0 :=
  box27031_5_gram301_run0_eq

private def box27031_5_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram301_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram301_left : Option (Grid 12) := box27031_5_gram301_leftRows.map Grid.ofRows
private theorem box27031_5_gram301_left_eq : splitChild? row27031Orientation.signs box27031_5_gram301_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram301_left := by decide +kernel

private def box27031_5_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram301_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram301_right : Option (Grid 12) := box27031_5_gram301_rightRows.map Grid.ofRows
private theorem box27031_5_gram301_right_eq : splitChild? row27031Orientation.signs box27031_5_gram301_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram301_right := by decide +kernel

private def box27031_5_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram301_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310))).map Grid.toRows)
private def box27031_5_gram302_run0 : Option (Grid 12) := box27031_5_gram302_run0Rows.map Grid.ofRows
private theorem box27031_5_gram302_run0_eq : (box27031_5_gram301_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310)) = box27031_5_gram302_run0 := by decide +kernel

private theorem box27031_5_gram302_run : box27031_5_gram301_left.bind (run row27031Orientation.signs 9 0x43212140423042a732a0a470a270a410a310) = box27031_5_gram302_run0 :=
  box27031_5_gram302_run0_eq

def box27031_5_gram302 : Tree 12 := .close 9 0x43212140423042a732a0a470a270a410a310
private theorem box27031_5_gram302_checked : box27031_5_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram301_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram302_run (by decide +kernel)

private def box27031_5_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram301_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_5_gram303_run0 : Option (Grid 12) := box27031_5_gram303_run0Rows.map Grid.ofRows
private theorem box27031_5_gram303_run0_eq : (box27031_5_gram301_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310)) = box27031_5_gram303_run0 := by decide +kernel

private theorem box27031_5_gram303_run : box27031_5_gram301_right.bind (run row27031Orientation.signs 13 0xa074a4717140713073417120213073a032a0a270a130a410a310) = box27031_5_gram303_run0 :=
  box27031_5_gram303_run0_eq

def box27031_5_gram303 : Tree 12 := .close 13 0xa074a4717140713073417120213073a032a0a270a130a410a310
private theorem box27031_5_gram303_checked : box27031_5_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram301_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram303_run (by decide +kernel)

def box27031_5_gram301 : Tree 12 := .split 1 0x7140 0 10 (-87501672239784) box27031_5_gram302 box27031_5_gram303
private theorem box27031_5_gram301_checked : box27031_5_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram293_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram301_run box27031_5_gram301_left_eq box27031_5_gram301_right_eq box27031_5_gram302_checked box27031_5_gram303_checked

def box27031_5_gram293 : Tree 12 := .split 0 0x0 4 7 (-65738790323292) box27031_5_gram294 box27031_5_gram301
private theorem box27031_5_gram293_checked : box27031_5_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram292_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram293_run box27031_5_gram293_left_eq box27031_5_gram293_right_eq box27031_5_gram294_checked box27031_5_gram301_checked

private def box27031_5_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram292_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram304_run0 : Option (Grid 12) := box27031_5_gram304_run0Rows.map Grid.ofRows
private theorem box27031_5_gram304_run0_eq : (box27031_5_gram292_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram304_run0 := by decide +kernel

private theorem box27031_5_gram304_run : box27031_5_gram292_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram304_run0 :=
  box27031_5_gram304_run0_eq

private def box27031_5_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram304_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram304_left : Option (Grid 12) := box27031_5_gram304_leftRows.map Grid.ofRows
private theorem box27031_5_gram304_left_eq : splitChild? row27031Orientation.signs box27031_5_gram304_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram304_left := by decide +kernel

private def box27031_5_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram304_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram304_right : Option (Grid 12) := box27031_5_gram304_rightRows.map Grid.ofRows
private theorem box27031_5_gram304_right_eq : splitChild? row27031Orientation.signs box27031_5_gram304_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram304_right := by decide +kernel

private def box27031_5_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram304_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_5_gram305_run0 : Option (Grid 12) := box27031_5_gram305_run0Rows.map Grid.ofRows
private theorem box27031_5_gram305_run0_eq : (box27031_5_gram304_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_5_gram305_run0 := by decide +kernel

private theorem box27031_5_gram305_run : box27031_5_gram304_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_5_gram305_run0 :=
  box27031_5_gram305_run0_eq

private def box27031_5_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram305_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram305_left : Option (Grid 12) := box27031_5_gram305_leftRows.map Grid.ofRows
private theorem box27031_5_gram305_left_eq : splitChild? row27031Orientation.signs box27031_5_gram305_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram305_left := by decide +kernel

private def box27031_5_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram305_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram305_right : Option (Grid 12) := box27031_5_gram305_rightRows.map Grid.ofRows
private theorem box27031_5_gram305_right_eq : splitChild? row27031Orientation.signs box27031_5_gram305_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram305_right := by decide +kernel

private def box27031_5_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram305_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310))).map Grid.toRows)
private def box27031_5_gram306_run0 : Option (Grid 12) := box27031_5_gram306_run0Rows.map Grid.ofRows
private theorem box27031_5_gram306_run0_eq : (box27031_5_gram305_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310)) = box27031_5_gram306_run0 := by decide +kernel

private theorem box27031_5_gram306_run : box27031_5_gram305_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310) = box27031_5_gram306_run0 :=
  box27031_5_gram306_run0_eq

private def box27031_5_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram306_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram306_left : Option (Grid 12) := box27031_5_gram306_leftRows.map Grid.ofRows
private theorem box27031_5_gram306_left_eq : splitChild? row27031Orientation.signs box27031_5_gram306_run0 0 0 0 7 (182626880537307) false = box27031_5_gram306_left := by decide +kernel

private def box27031_5_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram306_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram306_right : Option (Grid 12) := box27031_5_gram306_rightRows.map Grid.ofRows
private theorem box27031_5_gram306_right_eq : splitChild? row27031Orientation.signs box27031_5_gram306_run0 0 0 0 7 (182626880537307) true = box27031_5_gram306_right := by decide +kernel

private def box27031_5_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram306_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130))).map Grid.toRows)
private def box27031_5_gram307_run0 : Option (Grid 12) := box27031_5_gram307_run0Rows.map Grid.ofRows
private theorem box27031_5_gram307_run0_eq : (box27031_5_gram306_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130)) = box27031_5_gram307_run0 := by decide +kernel

private theorem box27031_5_gram307_run : box27031_5_gram306_left.bind (run row27031Orientation.signs 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130) = box27031_5_gram307_run0 :=
  box27031_5_gram307_run0_eq

def box27031_5_gram307 : Tree 12 := .close 15 0xa0949074907292a1a971a470a430a13021309174a370a270734071407130
private theorem box27031_5_gram307_checked : box27031_5_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram306_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram307_run (by decide +kernel)

private def box27031_5_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram306_right.bind (run row27031Orientation.signs 17 0x7240429792a1a9717140a13071302130917432a0a370a27042707340714071307320))).map Grid.toRows)
private def box27031_5_gram308_run0 : Option (Grid 12) := box27031_5_gram308_run0Rows.map Grid.ofRows
private theorem box27031_5_gram308_run0_eq : (box27031_5_gram306_right.bind (run row27031Orientation.signs 17 0x7240429792a1a9717140a13071302130917432a0a370a27042707340714071307320)) = box27031_5_gram308_run0 := by decide +kernel

private theorem box27031_5_gram308_run : box27031_5_gram306_right.bind (run row27031Orientation.signs 17 0x7240429792a1a9717140a13071302130917432a0a370a27042707340714071307320) = box27031_5_gram308_run0 :=
  box27031_5_gram308_run0_eq

def box27031_5_gram308 : Tree 12 := .close 17 0x7240429792a1a9717140a13071302130917432a0a370a27042707340714071307320
private theorem box27031_5_gram308_checked : box27031_5_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram306_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram308_run (by decide +kernel)

def box27031_5_gram306 : Tree 12 := .split 6 0x4231423032a0a270a410a310 0 7 (182626880537307) box27031_5_gram307 box27031_5_gram308
private theorem box27031_5_gram306_checked : box27031_5_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram305_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram306_run box27031_5_gram306_left_eq box27031_5_gram306_right_eq box27031_5_gram307_checked box27031_5_gram308_checked

private def box27031_5_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410))).map Grid.toRows)
private def box27031_5_gram309_run0 : Option (Grid 12) := box27031_5_gram309_run0Rows.map Grid.ofRows
private theorem box27031_5_gram309_run0_eq : (box27031_5_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410)) = box27031_5_gram309_run0 := by decide +kernel

private theorem box27031_5_gram309_run : box27031_5_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410) = box27031_5_gram309_run0 :=
  box27031_5_gram309_run0_eq

private def box27031_5_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram309_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram309_left : Option (Grid 12) := box27031_5_gram309_leftRows.map Grid.ofRows
private theorem box27031_5_gram309_left_eq : splitChild? row27031Orientation.signs box27031_5_gram309_run0 0 0 0 7 (182626880537307) false = box27031_5_gram309_left := by decide +kernel

private def box27031_5_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram309_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram309_right : Option (Grid 12) := box27031_5_gram309_rightRows.map Grid.ofRows
private theorem box27031_5_gram309_right_eq : splitChild? row27031Orientation.signs box27031_5_gram309_run0 0 0 0 7 (182626880537307) true = box27031_5_gram309_right := by decide +kernel

private def box27031_5_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram309_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a430a13021309174a370a270734071407130))).map Grid.toRows)
private def box27031_5_gram310_run0 : Option (Grid 12) := box27031_5_gram310_run0Rows.map Grid.ofRows
private theorem box27031_5_gram310_run0_eq : (box27031_5_gram309_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a430a13021309174a370a270734071407130)) = box27031_5_gram310_run0 := by decide +kernel

private theorem box27031_5_gram310_run : box27031_5_gram309_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a430a13021309174a370a270734071407130) = box27031_5_gram310_run0 :=
  box27031_5_gram310_run0_eq

def box27031_5_gram310 : Tree 12 := .close 13 0x429792a1a97142a0a430a13021309174a370a270734071407130
private theorem box27031_5_gram310_checked : box27031_5_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram310_run (by decide +kernel)

private def box27031_5_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram309_right.bind (run row27031Orientation.signs 14 0xa1302130917470a2a370a27032707140713070a242a0a27073407320))).map Grid.toRows)
private def box27031_5_gram311_run0 : Option (Grid 12) := box27031_5_gram311_run0Rows.map Grid.ofRows
private theorem box27031_5_gram311_run0_eq : (box27031_5_gram309_right.bind (run row27031Orientation.signs 14 0xa1302130917470a2a370a27032707140713070a242a0a27073407320)) = box27031_5_gram311_run0 := by decide +kernel

private theorem box27031_5_gram311_run : box27031_5_gram309_right.bind (run row27031Orientation.signs 14 0xa1302130917470a2a370a27032707140713070a242a0a27073407320) = box27031_5_gram311_run0 :=
  box27031_5_gram311_run0_eq

private def box27031_5_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram311_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box27031_5_gram311_left : Option (Grid 12) := box27031_5_gram311_leftRows.map Grid.ofRows
private theorem box27031_5_gram311_left_eq : splitChild? row27031Orientation.signs box27031_5_gram311_run0 0 0 4 7 (-89116408366095) false = box27031_5_gram311_left := by decide +kernel

private def box27031_5_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram311_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box27031_5_gram311_right : Option (Grid 12) := box27031_5_gram311_rightRows.map Grid.ofRows
private theorem box27031_5_gram311_right_eq : splitChild? row27031Orientation.signs box27031_5_gram311_run0 0 0 4 7 (-89116408366095) true = box27031_5_gram311_right := by decide +kernel

private def box27031_5_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram311_left.bind (run row27031Orientation.signs 5 0x7240429792a1a9717140))).map Grid.toRows)
private def box27031_5_gram312_run0 : Option (Grid 12) := box27031_5_gram312_run0Rows.map Grid.ofRows
private theorem box27031_5_gram312_run0_eq : (box27031_5_gram311_left.bind (run row27031Orientation.signs 5 0x7240429792a1a9717140)) = box27031_5_gram312_run0 := by decide +kernel

private theorem box27031_5_gram312_run : box27031_5_gram311_left.bind (run row27031Orientation.signs 5 0x7240429792a1a9717140) = box27031_5_gram312_run0 :=
  box27031_5_gram312_run0_eq

def box27031_5_gram312 : Tree 12 := .close 5 0x7240429792a1a9717140
private theorem box27031_5_gram312_checked : box27031_5_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram311_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram312_run (by decide +kernel)

private def box27031_5_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram311_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_5_gram313_run0 : Option (Grid 12) := box27031_5_gram313_run0Rows.map Grid.ofRows
private theorem box27031_5_gram313_run0_eq : (box27031_5_gram311_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_5_gram313_run0 := by decide +kernel

private theorem box27031_5_gram313_run : box27031_5_gram311_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_5_gram313_run0 :=
  box27031_5_gram313_run0_eq

def box27031_5_gram313 : Tree 12 := .close 3 0x429792744270
private theorem box27031_5_gram313_checked : box27031_5_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram311_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram313_run (by decide +kernel)

def box27031_5_gram311 : Tree 12 := .split 14 0xa1302130917470a2a370a27032707140713070a242a0a27073407320 4 7 (-89116408366095) box27031_5_gram312 box27031_5_gram313
private theorem box27031_5_gram311_checked : box27031_5_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram309_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram311_run box27031_5_gram311_left_eq box27031_5_gram311_right_eq box27031_5_gram312_checked box27031_5_gram313_checked

def box27031_5_gram309 : Tree 12 := .split 5 0x423032a0a270a430a410 0 7 (182626880537307) box27031_5_gram310 box27031_5_gram311
private theorem box27031_5_gram309_checked : box27031_5_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram305_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram309_run box27031_5_gram309_left_eq box27031_5_gram309_right_eq box27031_5_gram310_checked box27031_5_gram311_checked

def box27031_5_gram305 : Tree 12 := .split 1 0x7340 0 10 (-87501672239784) box27031_5_gram306 box27031_5_gram309
private theorem box27031_5_gram305_checked : box27031_5_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram304_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram305_run box27031_5_gram305_left_eq box27031_5_gram305_right_eq box27031_5_gram306_checked box27031_5_gram309_checked

private def box27031_5_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram304_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram314_run0 : Option (Grid 12) := box27031_5_gram314_run0Rows.map Grid.ofRows
private theorem box27031_5_gram314_run0_eq : (box27031_5_gram304_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram314_run0 := by decide +kernel

private theorem box27031_5_gram314_run : box27031_5_gram304_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram314_run0 :=
  box27031_5_gram314_run0_eq

private def box27031_5_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram314_run0 0 0 0 10 (-87501672239784) false).map Grid.toRows)
private def box27031_5_gram314_left : Option (Grid 12) := box27031_5_gram314_leftRows.map Grid.ofRows
private theorem box27031_5_gram314_left_eq : splitChild? row27031Orientation.signs box27031_5_gram314_run0 0 0 0 10 (-87501672239784) false = box27031_5_gram314_left := by decide +kernel

private def box27031_5_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram314_run0 0 0 0 10 (-87501672239784) true).map Grid.toRows)
private def box27031_5_gram314_right : Option (Grid 12) := box27031_5_gram314_rightRows.map Grid.ofRows
private theorem box27031_5_gram314_right_eq : splitChild? row27031Orientation.signs box27031_5_gram314_run0 0 0 0 10 (-87501672239784) true = box27031_5_gram314_right := by decide +kernel

private def box27031_5_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram314_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410))).map Grid.toRows)
private def box27031_5_gram315_run0 : Option (Grid 12) := box27031_5_gram315_run0Rows.map Grid.ofRows
private theorem box27031_5_gram315_run0_eq : (box27031_5_gram314_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410)) = box27031_5_gram315_run0 := by decide +kernel

private theorem box27031_5_gram315_run : box27031_5_gram314_left.bind (run row27031Orientation.signs 7 0x427042314230a13032a0a270a410) = box27031_5_gram315_run0 :=
  box27031_5_gram315_run0_eq

private def box27031_5_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram315_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram315_left : Option (Grid 12) := box27031_5_gram315_leftRows.map Grid.ofRows
private theorem box27031_5_gram315_left_eq : splitChild? row27031Orientation.signs box27031_5_gram315_run0 0 0 0 7 (182626880537307) false = box27031_5_gram315_left := by decide +kernel

private def box27031_5_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram315_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram315_right : Option (Grid 12) := box27031_5_gram315_rightRows.map Grid.ofRows
private theorem box27031_5_gram315_right_eq : splitChild? row27031Orientation.signs box27031_5_gram315_run0 0 0 0 7 (182626880537307) true = box27031_5_gram315_right := by decide +kernel

private def box27031_5_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_5_gram316_run0 : Option (Grid 12) := box27031_5_gram316_run0Rows.map Grid.ofRows
private theorem box27031_5_gram316_run0_eq : (box27031_5_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_5_gram316_run0 := by decide +kernel

private theorem box27031_5_gram316_run : box27031_5_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_5_gram316_run0 :=
  box27031_5_gram316_run0_eq

def box27031_5_gram316 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_5_gram316_checked : box27031_5_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram315_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram316_run (by decide +kernel)

private def box27031_5_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram315_right.bind (run row27031Orientation.signs 4 0x4297927442707420))).map Grid.toRows)
private def box27031_5_gram317_run0 : Option (Grid 12) := box27031_5_gram317_run0Rows.map Grid.ofRows
private theorem box27031_5_gram317_run0_eq : (box27031_5_gram315_right.bind (run row27031Orientation.signs 4 0x4297927442707420)) = box27031_5_gram317_run0 := by decide +kernel

private theorem box27031_5_gram317_run : box27031_5_gram315_right.bind (run row27031Orientation.signs 4 0x4297927442707420) = box27031_5_gram317_run0 :=
  box27031_5_gram317_run0_eq

def box27031_5_gram317 : Tree 12 := .close 4 0x4297927442707420
private theorem box27031_5_gram317_checked : box27031_5_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram315_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram317_run (by decide +kernel)

def box27031_5_gram315 : Tree 12 := .split 7 0x427042314230a13032a0a270a410 0 7 (182626880537307) box27031_5_gram316 box27031_5_gram317
private theorem box27031_5_gram315_checked : box27031_5_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram314_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram315_run box27031_5_gram315_left_eq box27031_5_gram315_right_eq box27031_5_gram316_checked box27031_5_gram317_checked

private def box27031_5_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram314_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410))).map Grid.toRows)
private def box27031_5_gram318_run0 : Option (Grid 12) := box27031_5_gram318_run0Rows.map Grid.ofRows
private theorem box27031_5_gram318_run0_eq : (box27031_5_gram314_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410)) = box27031_5_gram318_run0 := by decide +kernel

private theorem box27031_5_gram318_run : box27031_5_gram314_right.bind (run row27031Orientation.signs 6 0x423032a0a270a430a130a410) = box27031_5_gram318_run0 :=
  box27031_5_gram318_run0_eq

private def box27031_5_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram318_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram318_left : Option (Grid 12) := box27031_5_gram318_leftRows.map Grid.ofRows
private theorem box27031_5_gram318_left_eq : splitChild? row27031Orientation.signs box27031_5_gram318_run0 0 0 0 7 (182626880537307) false = box27031_5_gram318_left := by decide +kernel

private def box27031_5_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram318_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram318_right : Option (Grid 12) := box27031_5_gram318_rightRows.map Grid.ofRows
private theorem box27031_5_gram318_right_eq : splitChild? row27031Orientation.signs box27031_5_gram318_run0 0 0 0 7 (182626880537307) true = box27031_5_gram318_right := by decide +kernel

private def box27031_5_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram318_left.bind (run row27031Orientation.signs 8 0x4297927474a042a0a470a47171407130))).map Grid.toRows)
private def box27031_5_gram319_run0 : Option (Grid 12) := box27031_5_gram319_run0Rows.map Grid.ofRows
private theorem box27031_5_gram319_run0_eq : (box27031_5_gram318_left.bind (run row27031Orientation.signs 8 0x4297927474a042a0a470a47171407130)) = box27031_5_gram319_run0 := by decide +kernel

private theorem box27031_5_gram319_run : box27031_5_gram318_left.bind (run row27031Orientation.signs 8 0x4297927474a042a0a470a47171407130) = box27031_5_gram319_run0 :=
  box27031_5_gram319_run0_eq

def box27031_5_gram319 : Tree 12 := .close 8 0x4297927474a042a0a470a47171407130
private theorem box27031_5_gram319_checked : box27031_5_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram318_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram319_run (by decide +kernel)

private def box27031_5_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram318_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a430742042a0a370a27073407320))).map Grid.toRows)
private def box27031_5_gram320_run0 : Option (Grid 12) := box27031_5_gram320_run0Rows.map Grid.ofRows
private theorem box27031_5_gram320_run0_eq : (box27031_5_gram318_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a430742042a0a370a27073407320)) = box27031_5_gram320_run0 := by decide +kernel

private theorem box27031_5_gram320_run : box27031_5_gram318_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a430742042a0a370a27073407320) = box27031_5_gram320_run0 :=
  box27031_5_gram320_run0_eq

def box27031_5_gram320 : Tree 12 := .close 11 0x4297927442a0a470a430742042a0a370a27073407320
private theorem box27031_5_gram320_checked : box27031_5_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram318_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram320_run (by decide +kernel)

def box27031_5_gram318 : Tree 12 := .split 6 0x423032a0a270a430a130a410 0 7 (182626880537307) box27031_5_gram319 box27031_5_gram320
private theorem box27031_5_gram318_checked : box27031_5_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram314_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram318_run box27031_5_gram318_left_eq box27031_5_gram318_right_eq box27031_5_gram319_checked box27031_5_gram320_checked

def box27031_5_gram314 : Tree 12 := .split 1 0x4297 0 10 (-87501672239784) box27031_5_gram315 box27031_5_gram318
private theorem box27031_5_gram314_checked : box27031_5_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram304_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram314_run box27031_5_gram314_left_eq box27031_5_gram314_right_eq box27031_5_gram315_checked box27031_5_gram318_checked

def box27031_5_gram304 : Tree 12 := .split 1 0x7320 4 7 (-65738790323292) box27031_5_gram305 box27031_5_gram314
private theorem box27031_5_gram304_checked : box27031_5_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram292_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram304_run box27031_5_gram304_left_eq box27031_5_gram304_right_eq box27031_5_gram305_checked box27031_5_gram314_checked

def box27031_5_gram292 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27031_5_gram293 box27031_5_gram304
private theorem box27031_5_gram292_checked : box27031_5_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram291_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram292_run box27031_5_gram292_left_eq box27031_5_gram292_right_eq box27031_5_gram293_checked box27031_5_gram304_checked

private theorem box27031_5_gram321_run : box27031_5_gram291_right.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram291_right :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram291_right

private def box27031_5_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram291_right 0 0 0 7 (159249262494504) false).map Grid.toRows)
private def box27031_5_gram321_left : Option (Grid 12) := box27031_5_gram321_leftRows.map Grid.ofRows
private theorem box27031_5_gram321_left_eq : splitChild? row27031Orientation.signs box27031_5_gram291_right 0 0 0 7 (159249262494504) false = box27031_5_gram321_left := by decide +kernel

private def box27031_5_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram291_right 0 0 0 7 (159249262494504) true).map Grid.toRows)
private def box27031_5_gram321_right : Option (Grid 12) := box27031_5_gram321_rightRows.map Grid.ofRows
private theorem box27031_5_gram321_right_eq : splitChild? row27031Orientation.signs box27031_5_gram291_right 0 0 0 7 (159249262494504) true = box27031_5_gram321_right := by decide +kernel

private def box27031_5_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram321_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_5_gram322_run0 : Option (Grid 12) := box27031_5_gram322_run0Rows.map Grid.ofRows
private theorem box27031_5_gram322_run0_eq : (box27031_5_gram321_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_5_gram322_run0 := by decide +kernel

private theorem box27031_5_gram322_run : box27031_5_gram321_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_5_gram322_run0 :=
  box27031_5_gram322_run0_eq

private def box27031_5_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram322_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram322_left : Option (Grid 12) := box27031_5_gram322_leftRows.map Grid.ofRows
private theorem box27031_5_gram322_left_eq : splitChild? row27031Orientation.signs box27031_5_gram322_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram322_left := by decide +kernel

private def box27031_5_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram322_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram322_right : Option (Grid 12) := box27031_5_gram322_rightRows.map Grid.ofRows
private theorem box27031_5_gram322_right_eq : splitChild? row27031Orientation.signs box27031_5_gram322_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram322_right := by decide +kernel

private theorem box27031_5_gram323_run : box27031_5_gram322_left.bind (run row27031Orientation.signs 0 0x0) = box27031_5_gram322_left :=
  run_from_zero row27031Orientation.signs 0 box27031_5_gram322_left

private def box27031_5_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram322_left 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram323_left : Option (Grid 12) := box27031_5_gram323_leftRows.map Grid.ofRows
private theorem box27031_5_gram323_left_eq : splitChild? row27031Orientation.signs box27031_5_gram322_left 0 0 0 10 (-40100541703653) false = box27031_5_gram323_left := by decide +kernel

private def box27031_5_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram322_left 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram323_right : Option (Grid 12) := box27031_5_gram323_rightRows.map Grid.ofRows
private theorem box27031_5_gram323_right_eq : splitChild? row27031Orientation.signs box27031_5_gram322_left 0 0 0 10 (-40100541703653) true = box27031_5_gram323_right := by decide +kernel

private def box27031_5_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram323_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_5_gram324_run0 : Option (Grid 12) := box27031_5_gram324_run0Rows.map Grid.ofRows
private theorem box27031_5_gram324_run0_eq : (box27031_5_gram323_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_5_gram324_run0 := by decide +kernel

private theorem box27031_5_gram324_run : box27031_5_gram323_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_5_gram324_run0 :=
  box27031_5_gram324_run0_eq

private def box27031_5_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram324_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram324_left : Option (Grid 12) := box27031_5_gram324_leftRows.map Grid.ofRows
private theorem box27031_5_gram324_left_eq : splitChild? row27031Orientation.signs box27031_5_gram324_run0 0 0 0 7 (135871644451701) false = box27031_5_gram324_left := by decide +kernel

private def box27031_5_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram324_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram324_right : Option (Grid 12) := box27031_5_gram324_rightRows.map Grid.ofRows
private theorem box27031_5_gram324_right_eq : splitChild? row27031Orientation.signs box27031_5_gram324_run0 0 0 0 7 (135871644451701) true = box27031_5_gram324_right := by decide +kernel

private def box27031_5_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram324_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_5_gram325_run0 : Option (Grid 12) := box27031_5_gram325_run0Rows.map Grid.ofRows
private theorem box27031_5_gram325_run0_eq : (box27031_5_gram324_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_5_gram325_run0 := by decide +kernel

private theorem box27031_5_gram325_run : box27031_5_gram324_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_5_gram325_run0 :=
  box27031_5_gram325_run0_eq

def box27031_5_gram325 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_5_gram325_checked : box27031_5_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram325_run (by decide +kernel)

private def box27031_5_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram324_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_5_gram326_run0 : Option (Grid 12) := box27031_5_gram326_run0Rows.map Grid.ofRows
private theorem box27031_5_gram326_run0_eq : (box27031_5_gram324_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_5_gram326_run0 := by decide +kernel

private theorem box27031_5_gram326_run : box27031_5_gram324_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_5_gram326_run0 :=
  box27031_5_gram326_run0_eq

def box27031_5_gram326 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_5_gram326_checked : box27031_5_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram326_run (by decide +kernel)

def box27031_5_gram324 : Tree 12 := .split 3 0xa430a130a410 0 7 (135871644451701) box27031_5_gram325 box27031_5_gram326
private theorem box27031_5_gram324_checked : box27031_5_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram323_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram324_run box27031_5_gram324_left_eq box27031_5_gram324_right_eq box27031_5_gram325_checked box27031_5_gram326_checked

private def box27031_5_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram323_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_5_gram327_run0 : Option (Grid 12) := box27031_5_gram327_run0Rows.map Grid.ofRows
private theorem box27031_5_gram327_run0_eq : (box27031_5_gram323_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_5_gram327_run0 := by decide +kernel

private theorem box27031_5_gram327_run : box27031_5_gram323_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_5_gram327_run0 :=
  box27031_5_gram327_run0_eq

private def box27031_5_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram327_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram327_left : Option (Grid 12) := box27031_5_gram327_leftRows.map Grid.ofRows
private theorem box27031_5_gram327_left_eq : splitChild? row27031Orientation.signs box27031_5_gram327_run0 0 0 0 7 (135871644451701) false = box27031_5_gram327_left := by decide +kernel

private def box27031_5_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram327_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram327_right : Option (Grid 12) := box27031_5_gram327_rightRows.map Grid.ofRows
private theorem box27031_5_gram327_right_eq : splitChild? row27031Orientation.signs box27031_5_gram327_run0 0 0 0 7 (135871644451701) true = box27031_5_gram327_right := by decide +kernel

private def box27031_5_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram327_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_5_gram328_run0 : Option (Grid 12) := box27031_5_gram328_run0Rows.map Grid.ofRows
private theorem box27031_5_gram328_run0_eq : (box27031_5_gram327_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_5_gram328_run0 := by decide +kernel

private theorem box27031_5_gram328_run : box27031_5_gram327_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_5_gram328_run0 :=
  box27031_5_gram328_run0_eq

def box27031_5_gram328 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_5_gram328_checked : box27031_5_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram327_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram328_run (by decide +kernel)

private def box27031_5_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram327_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_5_gram329_run0 : Option (Grid 12) := box27031_5_gram329_run0Rows.map Grid.ofRows
private theorem box27031_5_gram329_run0_eq : (box27031_5_gram327_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_5_gram329_run0 := by decide +kernel

private theorem box27031_5_gram329_run : box27031_5_gram327_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_5_gram329_run0 :=
  box27031_5_gram329_run0_eq

def box27031_5_gram329 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_5_gram329_checked : box27031_5_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram327_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram329_run (by decide +kernel)

def box27031_5_gram327 : Tree 12 := .split 1 0xa430 0 7 (135871644451701) box27031_5_gram328 box27031_5_gram329
private theorem box27031_5_gram327_checked : box27031_5_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram323_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram327_run box27031_5_gram327_left_eq box27031_5_gram327_right_eq box27031_5_gram328_checked box27031_5_gram329_checked

def box27031_5_gram323 : Tree 12 := .split 0 0x0 0 10 (-40100541703653) box27031_5_gram324 box27031_5_gram327
private theorem box27031_5_gram323_checked : box27031_5_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram322_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram323_run box27031_5_gram323_left_eq box27031_5_gram323_right_eq box27031_5_gram324_checked box27031_5_gram327_checked

private def box27031_5_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram322_right.bind (run row27031Orientation.signs 2 0x42977140))).map Grid.toRows)
private def box27031_5_gram330_run0 : Option (Grid 12) := box27031_5_gram330_run0Rows.map Grid.ofRows
private theorem box27031_5_gram330_run0_eq : (box27031_5_gram322_right.bind (run row27031Orientation.signs 2 0x42977140)) = box27031_5_gram330_run0 := by decide +kernel

private theorem box27031_5_gram330_run : box27031_5_gram322_right.bind (run row27031Orientation.signs 2 0x42977140) = box27031_5_gram330_run0 :=
  box27031_5_gram330_run0_eq

private def box27031_5_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram330_run0 0 0 0 10 (-40100541703653) false).map Grid.toRows)
private def box27031_5_gram330_left : Option (Grid 12) := box27031_5_gram330_leftRows.map Grid.ofRows
private theorem box27031_5_gram330_left_eq : splitChild? row27031Orientation.signs box27031_5_gram330_run0 0 0 0 10 (-40100541703653) false = box27031_5_gram330_left := by decide +kernel

private def box27031_5_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram330_run0 0 0 0 10 (-40100541703653) true).map Grid.toRows)
private def box27031_5_gram330_right : Option (Grid 12) := box27031_5_gram330_rightRows.map Grid.ofRows
private theorem box27031_5_gram330_right_eq : splitChild? row27031Orientation.signs box27031_5_gram330_run0 0 0 0 10 (-40100541703653) true = box27031_5_gram330_right := by decide +kernel

private def box27031_5_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram330_left.bind (run row27031Orientation.signs 30 0xa27121a0a240a140714074204297927474a042a0a470a471714071307341713073417130734171307341713073417120213032a0a270a130a410a310))).map Grid.toRows)
private def box27031_5_gram331_run0 : Option (Grid 12) := box27031_5_gram331_run0Rows.map Grid.ofRows
private theorem box27031_5_gram331_run0_eq : (box27031_5_gram330_left.bind (run row27031Orientation.signs 30 0xa27121a0a240a140714074204297927474a042a0a470a471714071307341713073417130734171307341713073417120213032a0a270a130a410a310)) = box27031_5_gram331_run0 := by decide +kernel

private theorem box27031_5_gram331_run : box27031_5_gram330_left.bind (run row27031Orientation.signs 30 0xa27121a0a240a140714074204297927474a042a0a470a471714071307341713073417130734171307341713073417120213032a0a270a130a410a310) = box27031_5_gram331_run0 :=
  box27031_5_gram331_run0_eq

def box27031_5_gram331 : Tree 12 := .close 30 0xa27121a0a240a140714074204297927474a042a0a470a471714071307341713073417130734171307341713073417120213032a0a270a130a410a310
private theorem box27031_5_gram331_checked : box27031_5_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram331_run (by decide +kernel)

private def box27031_5_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram330_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310))).map Grid.toRows)
private def box27031_5_gram332_run0 : Option (Grid 12) := box27031_5_gram332_run0Rows.map Grid.ofRows
private theorem box27031_5_gram332_run0_eq : (box27031_5_gram330_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310)) = box27031_5_gram332_run0 := by decide +kernel

private theorem box27031_5_gram332_run : box27031_5_gram330_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310) = box27031_5_gram332_run0 :=
  box27031_5_gram332_run0_eq

private def box27031_5_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram332_run0 0 0 0 7 (135871644451701) false).map Grid.toRows)
private def box27031_5_gram332_left : Option (Grid 12) := box27031_5_gram332_leftRows.map Grid.ofRows
private theorem box27031_5_gram332_left_eq : splitChild? row27031Orientation.signs box27031_5_gram332_run0 0 0 0 7 (135871644451701) false = box27031_5_gram332_left := by decide +kernel

private def box27031_5_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram332_run0 0 0 0 7 (135871644451701) true).map Grid.toRows)
private def box27031_5_gram332_right : Option (Grid 12) := box27031_5_gram332_rightRows.map Grid.ofRows
private theorem box27031_5_gram332_right_eq : splitChild? row27031Orientation.signs box27031_5_gram332_run0 0 0 0 7 (135871644451701) true = box27031_5_gram332_right := by decide +kernel

private def box27031_5_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram332_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130))).map Grid.toRows)
private def box27031_5_gram333_run0 : Option (Grid 12) := box27031_5_gram333_run0Rows.map Grid.ofRows
private theorem box27031_5_gram333_run0_eq : (box27031_5_gram332_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130)) = box27031_5_gram333_run0 := by decide +kernel

private theorem box27031_5_gram333_run : box27031_5_gram332_left.bind (run row27031Orientation.signs 7 0x40a88043847187a0a47071407130) = box27031_5_gram333_run0 :=
  box27031_5_gram333_run0_eq

def box27031_5_gram333 : Tree 12 := .close 7 0x40a88043847187a0a47071407130
private theorem box27031_5_gram333_checked : box27031_5_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram332_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram333_run (by decide +kernel)

private def box27031_5_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram332_right.bind (run row27031Orientation.signs 16 0xa084804384a0a47074204297807373407420a471734142a0a270714071307320))).map Grid.toRows)
private def box27031_5_gram334_run0 : Option (Grid 12) := box27031_5_gram334_run0Rows.map Grid.ofRows
private theorem box27031_5_gram334_run0_eq : (box27031_5_gram332_right.bind (run row27031Orientation.signs 16 0xa084804384a0a47074204297807373407420a471734142a0a270714071307320)) = box27031_5_gram334_run0 := by decide +kernel

private theorem box27031_5_gram334_run : box27031_5_gram332_right.bind (run row27031Orientation.signs 16 0xa084804384a0a47074204297807373407420a471734142a0a270714071307320) = box27031_5_gram334_run0 :=
  box27031_5_gram334_run0_eq

def box27031_5_gram334 : Tree 12 := .close 16 0xa084804384a0a47074204297807373407420a471734142a0a270714071307320
private theorem box27031_5_gram334_checked : box27031_5_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram332_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram334_run (by decide +kernel)

def box27031_5_gram332 : Tree 12 := .split 5 0x80a3a430a130a410a310 0 7 (135871644451701) box27031_5_gram333 box27031_5_gram334
private theorem box27031_5_gram332_checked : box27031_5_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram330_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram332_run box27031_5_gram332_left_eq box27031_5_gram332_right_eq box27031_5_gram333_checked box27031_5_gram334_checked

def box27031_5_gram330 : Tree 12 := .split 2 0x42977140 0 10 (-40100541703653) box27031_5_gram331 box27031_5_gram332
private theorem box27031_5_gram330_checked : box27031_5_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram322_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram330_run box27031_5_gram330_left_eq box27031_5_gram330_right_eq box27031_5_gram331_checked box27031_5_gram332_checked

def box27031_5_gram322 : Tree 12 := .split 1 0x7340 4 7 (-65738790323292) box27031_5_gram323 box27031_5_gram330
private theorem box27031_5_gram322_checked : box27031_5_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram321_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram322_run box27031_5_gram322_left_eq box27031_5_gram322_right_eq box27031_5_gram323_checked box27031_5_gram330_checked

private def box27031_5_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram321_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_5_gram335_run0 : Option (Grid 12) := box27031_5_gram335_run0Rows.map Grid.ofRows
private theorem box27031_5_gram335_run0_eq : (box27031_5_gram321_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_5_gram335_run0 := by decide +kernel

private theorem box27031_5_gram335_run : box27031_5_gram321_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_5_gram335_run0 :=
  box27031_5_gram335_run0_eq

private def box27031_5_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram335_run0 0 0 4 7 (-65738790323292) false).map Grid.toRows)
private def box27031_5_gram335_left : Option (Grid 12) := box27031_5_gram335_leftRows.map Grid.ofRows
private theorem box27031_5_gram335_left_eq : splitChild? row27031Orientation.signs box27031_5_gram335_run0 0 0 4 7 (-65738790323292) false = box27031_5_gram335_left := by decide +kernel

private def box27031_5_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram335_run0 0 0 4 7 (-65738790323292) true).map Grid.toRows)
private def box27031_5_gram335_right : Option (Grid 12) := box27031_5_gram335_rightRows.map Grid.ofRows
private theorem box27031_5_gram335_right_eq : splitChild? row27031Orientation.signs box27031_5_gram335_run0 0 0 4 7 (-65738790323292) true = box27031_5_gram335_right := by decide +kernel

private def box27031_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram335_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram336_run0 : Option (Grid 12) := box27031_5_gram336_run0Rows.map Grid.ofRows
private theorem box27031_5_gram336_run0_eq : (box27031_5_gram335_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram336_run0 := by decide +kernel

private theorem box27031_5_gram336_run : box27031_5_gram335_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram336_run0 :=
  box27031_5_gram336_run0_eq

private def box27031_5_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram336_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram336_left : Option (Grid 12) := box27031_5_gram336_leftRows.map Grid.ofRows
private theorem box27031_5_gram336_left_eq : splitChild? row27031Orientation.signs box27031_5_gram336_run0 0 0 0 7 (182626880537307) false = box27031_5_gram336_left := by decide +kernel

private def box27031_5_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram336_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram336_right : Option (Grid 12) := box27031_5_gram336_rightRows.map Grid.ofRows
private theorem box27031_5_gram336_right_eq : splitChild? row27031Orientation.signs box27031_5_gram336_run0 0 0 0 7 (182626880537307) true = box27031_5_gram336_right := by decide +kernel

private def box27031_5_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram336_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_5_gram337_run0 : Option (Grid 12) := box27031_5_gram337_run0Rows.map Grid.ofRows
private theorem box27031_5_gram337_run0_eq : (box27031_5_gram336_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_5_gram337_run0 := by decide +kernel

private theorem box27031_5_gram337_run : box27031_5_gram336_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_5_gram337_run0 :=
  box27031_5_gram337_run0_eq

private def box27031_5_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram337_run0 0 0 4 7 (-89116408366095) false).map Grid.toRows)
private def box27031_5_gram337_left : Option (Grid 12) := box27031_5_gram337_leftRows.map Grid.ofRows
private theorem box27031_5_gram337_left_eq : splitChild? row27031Orientation.signs box27031_5_gram337_run0 0 0 4 7 (-89116408366095) false = box27031_5_gram337_left := by decide +kernel

private def box27031_5_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram337_run0 0 0 4 7 (-89116408366095) true).map Grid.toRows)
private def box27031_5_gram337_right : Option (Grid 12) := box27031_5_gram337_rightRows.map Grid.ofRows
private theorem box27031_5_gram337_right_eq : splitChild? row27031Orientation.signs box27031_5_gram337_run0 0 0 4 7 (-89116408366095) true = box27031_5_gram337_right := by decide +kernel

private def box27031_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram337_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_5_gram338_run0 : Option (Grid 12) := box27031_5_gram338_run0Rows.map Grid.ofRows
private theorem box27031_5_gram338_run0_eq : (box27031_5_gram337_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_5_gram338_run0 := by decide +kernel

private theorem box27031_5_gram338_run : box27031_5_gram337_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_5_gram338_run0 :=
  box27031_5_gram338_run0_eq

def box27031_5_gram338 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_5_gram338_checked : box27031_5_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram337_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram338_run (by decide +kernel)

private def box27031_5_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram337_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_5_gram339_run0 : Option (Grid 12) := box27031_5_gram339_run0Rows.map Grid.ofRows
private theorem box27031_5_gram339_run0_eq : (box27031_5_gram337_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_5_gram339_run0 := by decide +kernel

private theorem box27031_5_gram339_run : box27031_5_gram337_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_5_gram339_run0 :=
  box27031_5_gram339_run0_eq

def box27031_5_gram339 : Tree 12 := .close 3 0x429792744270
private theorem box27031_5_gram339_checked : box27031_5_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram337_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram339_run (by decide +kernel)

def box27031_5_gram337 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-89116408366095) box27031_5_gram338 box27031_5_gram339
private theorem box27031_5_gram337_checked : box27031_5_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram336_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram337_run box27031_5_gram337_left_eq box27031_5_gram337_right_eq box27031_5_gram338_checked box27031_5_gram339_checked

private def box27031_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram336_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a372a072a27032707340713070a2a27073407320))).map Grid.toRows)
private def box27031_5_gram340_run0 : Option (Grid 12) := box27031_5_gram340_run0Rows.map Grid.ofRows
private theorem box27031_5_gram340_run0_eq : (box27031_5_gram336_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a372a072a27032707340713070a2a27073407320)) = box27031_5_gram340_run0 := by decide +kernel

private theorem box27031_5_gram340_run : box27031_5_gram336_right.bind (run row27031Orientation.signs 22 0x4297923142a0a470a27032707340a43021309374917470a2a372a072a27032707340713070a2a27073407320) = box27031_5_gram340_run0 :=
  box27031_5_gram340_run0_eq

def box27031_5_gram340 : Tree 12 := .close 22 0x4297923142a0a470a27032707340a43021309374917470a2a372a072a27032707340713070a2a27073407320
private theorem box27031_5_gram340_checked : box27031_5_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram336_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram340_run (by decide +kernel)

def box27031_5_gram336 : Tree 12 := .split 1 0x4297 0 7 (182626880537307) box27031_5_gram337 box27031_5_gram340
private theorem box27031_5_gram336_checked : box27031_5_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram335_left = true :=
  Tree.checkToFrom_split_eq box27031_5_gram336_run box27031_5_gram336_left_eq box27031_5_gram336_right_eq box27031_5_gram337_checked box27031_5_gram340_checked

private def box27031_5_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram335_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_5_gram341_run0 : Option (Grid 12) := box27031_5_gram341_run0Rows.map Grid.ofRows
private theorem box27031_5_gram341_run0_eq : (box27031_5_gram335_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_5_gram341_run0 := by decide +kernel

private theorem box27031_5_gram341_run : box27031_5_gram335_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_5_gram341_run0 :=
  box27031_5_gram341_run0_eq

private def box27031_5_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram341_run0 0 0 0 7 (182626880537307) false).map Grid.toRows)
private def box27031_5_gram341_left : Option (Grid 12) := box27031_5_gram341_leftRows.map Grid.ofRows
private theorem box27031_5_gram341_left_eq : splitChild? row27031Orientation.signs box27031_5_gram341_run0 0 0 0 7 (182626880537307) false = box27031_5_gram341_left := by decide +kernel

private def box27031_5_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_5_gram341_run0 0 0 0 7 (182626880537307) true).map Grid.toRows)
private def box27031_5_gram341_right : Option (Grid 12) := box27031_5_gram341_rightRows.map Grid.ofRows
private theorem box27031_5_gram341_right_eq : splitChild? row27031Orientation.signs box27031_5_gram341_run0 0 0 0 7 (182626880537307) true = box27031_5_gram341_right := by decide +kernel

private def box27031_5_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram341_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130))).map Grid.toRows)
private def box27031_5_gram342_run0 : Option (Grid 12) := box27031_5_gram342_run0Rows.map Grid.ofRows
private theorem box27031_5_gram342_run0_eq : (box27031_5_gram341_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130)) = box27031_5_gram342_run0 := by decide +kernel

private theorem box27031_5_gram342_run : box27031_5_gram341_left.bind (run row27031Orientation.signs 10 0x7420429774204270423032707341734071407130) = box27031_5_gram342_run0 :=
  box27031_5_gram342_run0_eq

def box27031_5_gram342 : Tree 12 := .close 10 0x7420429774204270423032707341734071407130
private theorem box27031_5_gram342_checked : box27031_5_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram341_left = true :=
  Tree.checkToFrom_close_eq box27031_5_gram342_run (by decide +kernel)

private def box27031_5_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_5_gram341_right.bind (run row27031Orientation.signs 10 0x742070a2a2704270423070a2a270327073407320))).map Grid.toRows)
private def box27031_5_gram343_run0 : Option (Grid 12) := box27031_5_gram343_run0Rows.map Grid.ofRows
private theorem box27031_5_gram343_run0_eq : (box27031_5_gram341_right.bind (run row27031Orientation.signs 10 0x742070a2a2704270423070a2a270327073407320)) = box27031_5_gram343_run0 := by decide +kernel

private theorem box27031_5_gram343_run : box27031_5_gram341_right.bind (run row27031Orientation.signs 10 0x742070a2a2704270423070a2a270327073407320) = box27031_5_gram343_run0 :=
  box27031_5_gram343_run0_eq

def box27031_5_gram343 : Tree 12 := .close 10 0x742070a2a2704270423070a2a270327073407320
private theorem box27031_5_gram343_checked : box27031_5_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram341_right = true :=
  Tree.checkToFrom_close_eq box27031_5_gram343_run (by decide +kernel)

def box27031_5_gram341 : Tree 12 := .split 1 0x4297 0 7 (182626880537307) box27031_5_gram342 box27031_5_gram343
private theorem box27031_5_gram341_checked : box27031_5_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram335_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram341_run box27031_5_gram341_left_eq box27031_5_gram341_right_eq box27031_5_gram342_checked box27031_5_gram343_checked

def box27031_5_gram335 : Tree 12 := .split 1 0x7320 4 7 (-65738790323292) box27031_5_gram336 box27031_5_gram341
private theorem box27031_5_gram335_checked : box27031_5_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram321_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram335_run box27031_5_gram335_left_eq box27031_5_gram335_right_eq box27031_5_gram336_checked box27031_5_gram341_checked

def box27031_5_gram321 : Tree 12 := .split 0 0x0 0 7 (159249262494504) box27031_5_gram322 box27031_5_gram335
private theorem box27031_5_gram321_checked : box27031_5_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram291_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram321_run box27031_5_gram321_left_eq box27031_5_gram321_right_eq box27031_5_gram322_checked box27031_5_gram335_checked

def box27031_5_gram291 : Tree 12 := .split 0 0x0 0 10 (-63801106971718) box27031_5_gram292 box27031_5_gram321
theorem box27031_5_gram291_checked : box27031_5_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_5_gram217_right = true :=
  Tree.checkToFrom_split_eq box27031_5_gram291_run box27031_5_gram291_left_eq box27031_5_gram291_right_eq box27031_5_gram292_checked box27031_5_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
