module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box10.Bounds

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_10_gram289_run : box27031_10_gram209_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram209_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram209_right

private def box27031_10_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram209_right 0 0 0 10 (-67181168561776) false).map Grid.toRows)
private def box27031_10_gram289_left : Option (Grid 12) := box27031_10_gram289_leftRows.map Grid.ofRows
private theorem box27031_10_gram289_left_eq : splitChild? row27031Orientation.signs box27031_10_gram209_right 0 0 0 10 (-67181168561776) false = box27031_10_gram289_left := by decide +kernel

private def box27031_10_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram209_right 0 0 0 10 (-67181168561776) true).map Grid.toRows)
private def box27031_10_gram289_right : Option (Grid 12) := box27031_10_gram289_rightRows.map Grid.ofRows
private theorem box27031_10_gram289_right_eq : splitChild? row27031Orientation.signs box27031_10_gram209_right 0 0 0 10 (-67181168561776) true = box27031_10_gram289_right := by decide +kernel

private theorem box27031_10_gram290_run : box27031_10_gram289_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram289_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram289_left

private def box27031_10_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram289_left 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram290_left : Option (Grid 12) := box27031_10_gram290_leftRows.map Grid.ofRows
private theorem box27031_10_gram290_left_eq : splitChild? row27031Orientation.signs box27031_10_gram289_left 0 0 0 7 (161990188302143) false = box27031_10_gram290_left := by decide +kernel

private def box27031_10_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram289_left 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram290_right : Option (Grid 12) := box27031_10_gram290_rightRows.map Grid.ofRows
private theorem box27031_10_gram290_right_eq : splitChild? row27031Orientation.signs box27031_10_gram289_left 0 0 0 7 (161990188302143) true = box27031_10_gram290_right := by decide +kernel

private theorem box27031_10_gram291_run : box27031_10_gram290_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram290_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram290_left

private def box27031_10_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram290_left 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram291_left : Option (Grid 12) := box27031_10_gram291_leftRows.map Grid.ofRows
private theorem box27031_10_gram291_left_eq : splitChild? row27031Orientation.signs box27031_10_gram290_left 0 0 4 7 (-70267208676881) false = box27031_10_gram291_left := by decide +kernel

private def box27031_10_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram290_left 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram291_right : Option (Grid 12) := box27031_10_gram291_rightRows.map Grid.ofRows
private theorem box27031_10_gram291_right_eq : splitChild? row27031Orientation.signs box27031_10_gram290_left 0 0 4 7 (-70267208676881) true = box27031_10_gram291_right := by decide +kernel

private def box27031_10_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram291_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_10_gram292_run0 : Option (Grid 12) := box27031_10_gram292_run0Rows.map Grid.ofRows
private theorem box27031_10_gram292_run0_eq : (box27031_10_gram291_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_10_gram292_run0 := by decide +kernel

private theorem box27031_10_gram292_run : box27031_10_gram291_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_10_gram292_run0 :=
  box27031_10_gram292_run0_eq

private def box27031_10_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram292_run0 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram292_left : Option (Grid 12) := box27031_10_gram292_leftRows.map Grid.ofRows
private theorem box27031_10_gram292_left_eq : splitChild? row27031Orientation.signs box27031_10_gram292_run0 0 0 0 10 (-90626253487276) false = box27031_10_gram292_left := by decide +kernel

private def box27031_10_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram292_run0 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram292_right : Option (Grid 12) := box27031_10_gram292_rightRows.map Grid.ofRows
private theorem box27031_10_gram292_right_eq : splitChild? row27031Orientation.signs box27031_10_gram292_run0 0 0 0 10 (-90626253487276) true = box27031_10_gram292_right := by decide +kernel

private def box27031_10_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram292_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram293_run0 : Option (Grid 12) := box27031_10_gram293_run0Rows.map Grid.ofRows
private theorem box27031_10_gram293_run0_eq : (box27031_10_gram292_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram293_run0 := by decide +kernel

private theorem box27031_10_gram293_run : box27031_10_gram292_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram293_run0 :=
  box27031_10_gram293_run0_eq

private def box27031_10_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram293_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram293_left : Option (Grid 12) := box27031_10_gram293_leftRows.map Grid.ofRows
private theorem box27031_10_gram293_left_eq : splitChild? row27031Orientation.signs box27031_10_gram293_run0 0 0 0 7 (139059443395827) false = box27031_10_gram293_left := by decide +kernel

private def box27031_10_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram293_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram293_right : Option (Grid 12) := box27031_10_gram293_rightRows.map Grid.ofRows
private theorem box27031_10_gram293_right_eq : splitChild? row27031Orientation.signs box27031_10_gram293_run0 0 0 0 7 (139059443395827) true = box27031_10_gram293_right := by decide +kernel

private def box27031_10_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram293_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_10_gram294_run0 : Option (Grid 12) := box27031_10_gram294_run0Rows.map Grid.ofRows
private theorem box27031_10_gram294_run0_eq : (box27031_10_gram293_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_10_gram294_run0 := by decide +kernel

private theorem box27031_10_gram294_run : box27031_10_gram293_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_10_gram294_run0 :=
  box27031_10_gram294_run0_eq

def box27031_10_gram294 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_10_gram294_checked : box27031_10_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram293_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram294_run (by decide +kernel)

private def box27031_10_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram293_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a13021309174a47132a0a370a270714071307320))).map Grid.toRows)
private def box27031_10_gram295_run0 : Option (Grid 12) := box27031_10_gram295_run0Rows.map Grid.ofRows
private theorem box27031_10_gram295_run0_eq : (box27031_10_gram293_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a13021309174a47132a0a370a270714071307320)) = box27031_10_gram295_run0 := by decide +kernel

private theorem box27031_10_gram295_run : box27031_10_gram293_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a13021309174a47132a0a370a270714071307320) = box27031_10_gram295_run0 :=
  box27031_10_gram295_run0_eq

def box27031_10_gram295 : Tree 12 := .close 19 0xa094a9749074907292a1a971a04174a0a470a13021309174a47132a0a370a270714071307320
private theorem box27031_10_gram295_checked : box27031_10_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram293_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram295_run (by decide +kernel)

def box27031_10_gram293 : Tree 12 := .split 2 0xa130a410 0 7 (139059443395827) box27031_10_gram294 box27031_10_gram295
private theorem box27031_10_gram293_checked : box27031_10_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram292_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram293_run box27031_10_gram293_left_eq box27031_10_gram293_right_eq box27031_10_gram294_checked box27031_10_gram295_checked

private def box27031_10_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram292_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram296_run0 : Option (Grid 12) := box27031_10_gram296_run0Rows.map Grid.ofRows
private theorem box27031_10_gram296_run0_eq : (box27031_10_gram292_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram296_run0 := by decide +kernel

private theorem box27031_10_gram296_run : box27031_10_gram292_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram296_run0 :=
  box27031_10_gram296_run0_eq

private def box27031_10_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram296_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram296_left : Option (Grid 12) := box27031_10_gram296_leftRows.map Grid.ofRows
private theorem box27031_10_gram296_left_eq : splitChild? row27031Orientation.signs box27031_10_gram296_run0 0 0 0 7 (139059443395827) false = box27031_10_gram296_left := by decide +kernel

private def box27031_10_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram296_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram296_right : Option (Grid 12) := box27031_10_gram296_rightRows.map Grid.ofRows
private theorem box27031_10_gram296_right_eq : splitChild? row27031Orientation.signs box27031_10_gram296_run0 0 0 0 7 (139059443395827) true = box27031_10_gram296_right := by decide +kernel

private def box27031_10_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram296_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_10_gram297_run0 : Option (Grid 12) := box27031_10_gram297_run0Rows.map Grid.ofRows
private theorem box27031_10_gram297_run0_eq : (box27031_10_gram296_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_10_gram297_run0 := by decide +kernel

private theorem box27031_10_gram297_run : box27031_10_gram296_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_10_gram297_run0 :=
  box27031_10_gram297_run0_eq

def box27031_10_gram297 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_10_gram297_checked : box27031_10_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram296_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram297_run (by decide +kernel)

private def box27031_10_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram296_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_10_gram298_run0 : Option (Grid 12) := box27031_10_gram298_run0Rows.map Grid.ofRows
private theorem box27031_10_gram298_run0_eq : (box27031_10_gram296_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_10_gram298_run0 := by decide +kernel

private theorem box27031_10_gram298_run : box27031_10_gram296_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_10_gram298_run0 :=
  box27031_10_gram298_run0_eq

def box27031_10_gram298 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_10_gram298_checked : box27031_10_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram296_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram298_run (by decide +kernel)

def box27031_10_gram296 : Tree 12 := .split 2 0xa130a410 0 7 (139059443395827) box27031_10_gram297 box27031_10_gram298
private theorem box27031_10_gram296_checked : box27031_10_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram292_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram296_run box27031_10_gram296_left_eq box27031_10_gram296_right_eq box27031_10_gram297_checked box27031_10_gram298_checked

def box27031_10_gram292 : Tree 12 := .split 1 0x7340 0 10 (-90626253487276) box27031_10_gram293 box27031_10_gram296
private theorem box27031_10_gram292_checked : box27031_10_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram291_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram292_run box27031_10_gram292_left_eq box27031_10_gram292_right_eq box27031_10_gram293_checked box27031_10_gram296_checked

private theorem box27031_10_gram299_run : box27031_10_gram291_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram291_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram291_right

private def box27031_10_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram291_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram299_left : Option (Grid 12) := box27031_10_gram299_leftRows.map Grid.ofRows
private theorem box27031_10_gram299_left_eq : splitChild? row27031Orientation.signs box27031_10_gram291_right 0 0 0 10 (-90626253487276) false = box27031_10_gram299_left := by decide +kernel

private def box27031_10_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram291_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram299_right : Option (Grid 12) := box27031_10_gram299_rightRows.map Grid.ofRows
private theorem box27031_10_gram299_right_eq : splitChild? row27031Orientation.signs box27031_10_gram291_right 0 0 0 10 (-90626253487276) true = box27031_10_gram299_right := by decide +kernel

private def box27031_10_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram299_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_10_gram300_run0 : Option (Grid 12) := box27031_10_gram300_run0Rows.map Grid.ofRows
private theorem box27031_10_gram300_run0_eq : (box27031_10_gram299_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_10_gram300_run0 := by decide +kernel

private theorem box27031_10_gram300_run : box27031_10_gram299_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_10_gram300_run0 :=
  box27031_10_gram300_run0_eq

def box27031_10_gram300 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_10_gram300_checked : box27031_10_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram299_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram300_run (by decide +kernel)

private def box27031_10_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram299_right.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_10_gram301_run0 : Option (Grid 12) := box27031_10_gram301_run0Rows.map Grid.ofRows
private theorem box27031_10_gram301_run0_eq : (box27031_10_gram299_right.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_10_gram301_run0 := by decide +kernel

private theorem box27031_10_gram301_run : box27031_10_gram299_right.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_10_gram301_run0 :=
  box27031_10_gram301_run0_eq

private def box27031_10_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram301_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram301_left : Option (Grid 12) := box27031_10_gram301_leftRows.map Grid.ofRows
private theorem box27031_10_gram301_left_eq : splitChild? row27031Orientation.signs box27031_10_gram301_run0 0 0 0 7 (139059443395827) false = box27031_10_gram301_left := by decide +kernel

private def box27031_10_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram301_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram301_right : Option (Grid 12) := box27031_10_gram301_rightRows.map Grid.ofRows
private theorem box27031_10_gram301_right_eq : splitChild? row27031Orientation.signs box27031_10_gram301_run0 0 0 0 7 (139059443395827) true = box27031_10_gram301_right := by decide +kernel

private def box27031_10_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram301_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_10_gram302_run0 : Option (Grid 12) := box27031_10_gram302_run0Rows.map Grid.ofRows
private theorem box27031_10_gram302_run0_eq : (box27031_10_gram301_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_10_gram302_run0 := by decide +kernel

private theorem box27031_10_gram302_run : box27031_10_gram301_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_10_gram302_run0 :=
  box27031_10_gram302_run0_eq

def box27031_10_gram302 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_10_gram302_checked : box27031_10_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram301_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram302_run (by decide +kernel)

private def box27031_10_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram301_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320))).map Grid.toRows)
private def box27031_10_gram303_run0 : Option (Grid 12) := box27031_10_gram303_run0Rows.map Grid.ofRows
private theorem box27031_10_gram303_run0_eq : (box27031_10_gram301_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320)) = box27031_10_gram303_run0 := by decide +kernel

private theorem box27031_10_gram303_run : box27031_10_gram301_right.bind (run row27031Orientation.signs 5 0xa074a471714071307320) = box27031_10_gram303_run0 :=
  box27031_10_gram303_run0_eq

def box27031_10_gram303 : Tree 12 := .close 5 0xa074a471714071307320
private theorem box27031_10_gram303_checked : box27031_10_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram301_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram303_run (by decide +kernel)

def box27031_10_gram301 : Tree 12 := .split 3 0xa430a130a410 0 7 (139059443395827) box27031_10_gram302 box27031_10_gram303
private theorem box27031_10_gram301_checked : box27031_10_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram299_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram301_run box27031_10_gram301_left_eq box27031_10_gram301_right_eq box27031_10_gram302_checked box27031_10_gram303_checked

def box27031_10_gram299 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram300 box27031_10_gram301
private theorem box27031_10_gram299_checked : box27031_10_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram291_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram299_run box27031_10_gram299_left_eq box27031_10_gram299_right_eq box27031_10_gram300_checked box27031_10_gram301_checked

def box27031_10_gram291 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box27031_10_gram292 box27031_10_gram299
private theorem box27031_10_gram291_checked : box27031_10_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram290_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram291_run box27031_10_gram291_left_eq box27031_10_gram291_right_eq box27031_10_gram292_checked box27031_10_gram299_checked

private def box27031_10_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram290_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_10_gram304_run0 : Option (Grid 12) := box27031_10_gram304_run0Rows.map Grid.ofRows
private theorem box27031_10_gram304_run0_eq : (box27031_10_gram290_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram304_run0 := by decide +kernel

private theorem box27031_10_gram304_run : box27031_10_gram290_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram304_run0 :=
  box27031_10_gram304_run0_eq

private def box27031_10_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram304_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram304_left : Option (Grid 12) := box27031_10_gram304_leftRows.map Grid.ofRows
private theorem box27031_10_gram304_left_eq : splitChild? row27031Orientation.signs box27031_10_gram304_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram304_left := by decide +kernel

private def box27031_10_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram304_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram304_right : Option (Grid 12) := box27031_10_gram304_rightRows.map Grid.ofRows
private theorem box27031_10_gram304_right_eq : splitChild? row27031Orientation.signs box27031_10_gram304_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram304_right := by decide +kernel

private def box27031_10_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram304_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_10_gram305_run0 : Option (Grid 12) := box27031_10_gram305_run0Rows.map Grid.ofRows
private theorem box27031_10_gram305_run0_eq : (box27031_10_gram304_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_10_gram305_run0 := by decide +kernel

private theorem box27031_10_gram305_run : box27031_10_gram304_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_10_gram305_run0 :=
  box27031_10_gram305_run0_eq

private def box27031_10_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram305_run0 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram305_left : Option (Grid 12) := box27031_10_gram305_leftRows.map Grid.ofRows
private theorem box27031_10_gram305_left_eq : splitChild? row27031Orientation.signs box27031_10_gram305_run0 0 0 0 10 (-90626253487276) false = box27031_10_gram305_left := by decide +kernel

private def box27031_10_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram305_run0 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram305_right : Option (Grid 12) := box27031_10_gram305_rightRows.map Grid.ofRows
private theorem box27031_10_gram305_right_eq : splitChild? row27031Orientation.signs box27031_10_gram305_run0 0 0 0 10 (-90626253487276) true = box27031_10_gram305_right := by decide +kernel

private def box27031_10_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram305_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310))).map Grid.toRows)
private def box27031_10_gram306_run0 : Option (Grid 12) := box27031_10_gram306_run0Rows.map Grid.ofRows
private theorem box27031_10_gram306_run0_eq : (box27031_10_gram305_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310)) = box27031_10_gram306_run0 := by decide +kernel

private theorem box27031_10_gram306_run : box27031_10_gram305_left.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310) = box27031_10_gram306_run0 :=
  box27031_10_gram306_run0_eq

private def box27031_10_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram306_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram306_left : Option (Grid 12) := box27031_10_gram306_leftRows.map Grid.ofRows
private theorem box27031_10_gram306_left_eq : splitChild? row27031Orientation.signs box27031_10_gram306_run0 0 0 0 7 (184920933208458) false = box27031_10_gram306_left := by decide +kernel

private def box27031_10_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram306_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram306_right : Option (Grid 12) := box27031_10_gram306_rightRows.map Grid.ofRows
private theorem box27031_10_gram306_right_eq : splitChild? row27031Orientation.signs box27031_10_gram306_run0 0 0 0 7 (184920933208458) true = box27031_10_gram306_right := by decide +kernel

private def box27031_10_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram306_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a470a430a1309174a471a370734071407130))).map Grid.toRows)
private def box27031_10_gram307_run0 : Option (Grid 12) := box27031_10_gram307_run0Rows.map Grid.ofRows
private theorem box27031_10_gram307_run0_eq : (box27031_10_gram306_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a470a430a1309174a471a370734071407130)) = box27031_10_gram307_run0 := by decide +kernel

private theorem box27031_10_gram307_run : box27031_10_gram306_left.bind (run row27031Orientation.signs 13 0x429792a1a97142a0a470a430a1309174a471a370734071407130) = box27031_10_gram307_run0 :=
  box27031_10_gram307_run0_eq

def box27031_10_gram307 : Tree 12 := .close 13 0x429792a1a97142a0a470a430a1309174a471a370734071407130
private theorem box27031_10_gram307_checked : box27031_10_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram306_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram307_run (by decide +kernel)

private def box27031_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram306_right.bind (run row27031Orientation.signs 7 0x213032a07130a370a27073407320))).map Grid.toRows)
private def box27031_10_gram308_run0 : Option (Grid 12) := box27031_10_gram308_run0Rows.map Grid.ofRows
private theorem box27031_10_gram308_run0_eq : (box27031_10_gram306_right.bind (run row27031Orientation.signs 7 0x213032a07130a370a27073407320)) = box27031_10_gram308_run0 := by decide +kernel

private theorem box27031_10_gram308_run : box27031_10_gram306_right.bind (run row27031Orientation.signs 7 0x213032a07130a370a27073407320) = box27031_10_gram308_run0 :=
  box27031_10_gram308_run0_eq

private def box27031_10_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram308_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram308_left : Option (Grid 12) := box27031_10_gram308_leftRows.map Grid.ofRows
private theorem box27031_10_gram308_left_eq : splitChild? row27031Orientation.signs box27031_10_gram308_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram308_left := by decide +kernel

private def box27031_10_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram308_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram308_right : Option (Grid 12) := box27031_10_gram308_rightRows.map Grid.ofRows
private theorem box27031_10_gram308_right_eq : splitChild? row27031Orientation.signs box27031_10_gram308_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram308_right := by decide +kernel

private def box27031_10_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram308_left.bind (run row27031Orientation.signs 7 0x7240429792319374917442707140))).map Grid.toRows)
private def box27031_10_gram309_run0 : Option (Grid 12) := box27031_10_gram309_run0Rows.map Grid.ofRows
private theorem box27031_10_gram309_run0_eq : (box27031_10_gram308_left.bind (run row27031Orientation.signs 7 0x7240429792319374917442707140)) = box27031_10_gram309_run0 := by decide +kernel

private theorem box27031_10_gram309_run : box27031_10_gram308_left.bind (run row27031Orientation.signs 7 0x7240429792319374917442707140) = box27031_10_gram309_run0 :=
  box27031_10_gram309_run0_eq

def box27031_10_gram309 : Tree 12 := .close 7 0x7240429792319374917442707140
private theorem box27031_10_gram309_checked : box27031_10_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram308_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram309_run (by decide +kernel)

private def box27031_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram308_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_10_gram310_run0 : Option (Grid 12) := box27031_10_gram310_run0Rows.map Grid.ofRows
private theorem box27031_10_gram310_run0_eq : (box27031_10_gram308_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_10_gram310_run0 := by decide +kernel

private theorem box27031_10_gram310_run : box27031_10_gram308_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_10_gram310_run0 :=
  box27031_10_gram310_run0_eq

def box27031_10_gram310 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_10_gram310_checked : box27031_10_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram308_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram310_run (by decide +kernel)

def box27031_10_gram308 : Tree 12 := .split 7 0x213032a07130a370a27073407320 4 7 (-93197953583197) box27031_10_gram309 box27031_10_gram310
private theorem box27031_10_gram308_checked : box27031_10_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram306_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram308_run box27031_10_gram308_left_eq box27031_10_gram308_right_eq box27031_10_gram309_checked box27031_10_gram310_checked

def box27031_10_gram306 : Tree 12 := .split 6 0x42314230213032a0a270a310 0 7 (184920933208458) box27031_10_gram307 box27031_10_gram308
private theorem box27031_10_gram306_checked : box27031_10_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram305_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram306_run box27031_10_gram306_left_eq box27031_10_gram306_right_eq box27031_10_gram307_checked box27031_10_gram308_checked

private def box27031_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310))).map Grid.toRows)
private def box27031_10_gram311_run0 : Option (Grid 12) := box27031_10_gram311_run0Rows.map Grid.ofRows
private theorem box27031_10_gram311_run0_eq : (box27031_10_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310)) = box27031_10_gram311_run0 := by decide +kernel

private theorem box27031_10_gram311_run : box27031_10_gram305_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310) = box27031_10_gram311_run0 :=
  box27031_10_gram311_run0_eq

private def box27031_10_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram311_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram311_left : Option (Grid 12) := box27031_10_gram311_leftRows.map Grid.ofRows
private theorem box27031_10_gram311_left_eq : splitChild? row27031Orientation.signs box27031_10_gram311_run0 0 0 0 7 (184920933208458) false = box27031_10_gram311_left := by decide +kernel

private def box27031_10_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram311_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram311_right : Option (Grid 12) := box27031_10_gram311_rightRows.map Grid.ofRows
private theorem box27031_10_gram311_right_eq : splitChild? row27031Orientation.signs box27031_10_gram311_run0 0 0 0 7 (184920933208458) true = box27031_10_gram311_right := by decide +kernel

private def box27031_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram311_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a13021309174a370a2703270734071407130))).map Grid.toRows)
private def box27031_10_gram312_run0 : Option (Grid 12) := box27031_10_gram312_run0Rows.map Grid.ofRows
private theorem box27031_10_gram312_run0_eq : (box27031_10_gram311_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a13021309174a370a2703270734071407130)) = box27031_10_gram312_run0 := by decide +kernel

private theorem box27031_10_gram312_run : box27031_10_gram311_left.bind (run row27031Orientation.signs 15 0x429792a1a97142a0a470a430a13021309174a370a2703270734071407130) = box27031_10_gram312_run0 :=
  box27031_10_gram312_run0_eq

def box27031_10_gram312 : Tree 12 := .close 15 0x429792a1a97142a0a470a430a13021309174a370a2703270734071407130
private theorem box27031_10_gram312_checked : box27031_10_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram311_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram312_run (by decide +kernel)

private def box27031_10_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram311_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320))).map Grid.toRows)
private def box27031_10_gram313_run0 : Option (Grid 12) := box27031_10_gram313_run0Rows.map Grid.ofRows
private theorem box27031_10_gram313_run0_eq : (box27031_10_gram311_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320)) = box27031_10_gram313_run0 := by decide +kernel

private theorem box27031_10_gram313_run : box27031_10_gram311_right.bind (run row27031Orientation.signs 6 0x713070a242a0a27073407320) = box27031_10_gram313_run0 :=
  box27031_10_gram313_run0_eq

private def box27031_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram313_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram313_left : Option (Grid 12) := box27031_10_gram313_leftRows.map Grid.ofRows
private theorem box27031_10_gram313_left_eq : splitChild? row27031Orientation.signs box27031_10_gram313_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram313_left := by decide +kernel

private def box27031_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram313_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram313_right : Option (Grid 12) := box27031_10_gram313_rightRows.map Grid.ofRows
private theorem box27031_10_gram313_right_eq : splitChild? row27031Orientation.signs box27031_10_gram313_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram313_right := by decide +kernel

private def box27031_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram313_left.bind (run row27031Orientation.signs 12 0x72404297923132a0a340213093749174a470327073407140))).map Grid.toRows)
private def box27031_10_gram314_run0 : Option (Grid 12) := box27031_10_gram314_run0Rows.map Grid.ofRows
private theorem box27031_10_gram314_run0_eq : (box27031_10_gram313_left.bind (run row27031Orientation.signs 12 0x72404297923132a0a340213093749174a470327073407140)) = box27031_10_gram314_run0 := by decide +kernel

private theorem box27031_10_gram314_run : box27031_10_gram313_left.bind (run row27031Orientation.signs 12 0x72404297923132a0a340213093749174a470327073407140) = box27031_10_gram314_run0 :=
  box27031_10_gram314_run0_eq

def box27031_10_gram314 : Tree 12 := .close 12 0x72404297923132a0a340213093749174a470327073407140
private theorem box27031_10_gram314_checked : box27031_10_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram313_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram314_run (by decide +kernel)

private def box27031_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram313_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_10_gram315_run0 : Option (Grid 12) := box27031_10_gram315_run0Rows.map Grid.ofRows
private theorem box27031_10_gram315_run0_eq : (box27031_10_gram313_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_10_gram315_run0 := by decide +kernel

private theorem box27031_10_gram315_run : box27031_10_gram313_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_10_gram315_run0 :=
  box27031_10_gram315_run0_eq

def box27031_10_gram315 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_10_gram315_checked : box27031_10_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram313_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram315_run (by decide +kernel)

def box27031_10_gram313 : Tree 12 := .split 6 0x713070a242a0a27073407320 4 7 (-93197953583197) box27031_10_gram314 box27031_10_gram315
private theorem box27031_10_gram313_checked : box27031_10_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram311_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram313_run box27031_10_gram313_left_eq box27031_10_gram313_right_eq box27031_10_gram314_checked box27031_10_gram315_checked

def box27031_10_gram311 : Tree 12 := .split 5 0x423032a0a270a430a310 0 7 (184920933208458) box27031_10_gram312 box27031_10_gram313
private theorem box27031_10_gram311_checked : box27031_10_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram305_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram311_run box27031_10_gram311_left_eq box27031_10_gram311_right_eq box27031_10_gram312_checked box27031_10_gram313_checked

def box27031_10_gram305 : Tree 12 := .split 2 0x42977340 0 10 (-90626253487276) box27031_10_gram306 box27031_10_gram311
private theorem box27031_10_gram305_checked : box27031_10_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram304_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram305_run box27031_10_gram305_left_eq box27031_10_gram305_right_eq box27031_10_gram306_checked box27031_10_gram311_checked

private theorem box27031_10_gram316_run : box27031_10_gram304_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram304_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram304_right

private def box27031_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram304_right 0 0 0 10 (-90626253487276) false).map Grid.toRows)
private def box27031_10_gram316_left : Option (Grid 12) := box27031_10_gram316_leftRows.map Grid.ofRows
private theorem box27031_10_gram316_left_eq : splitChild? row27031Orientation.signs box27031_10_gram304_right 0 0 0 10 (-90626253487276) false = box27031_10_gram316_left := by decide +kernel

private def box27031_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram304_right 0 0 0 10 (-90626253487276) true).map Grid.toRows)
private def box27031_10_gram316_right : Option (Grid 12) := box27031_10_gram316_rightRows.map Grid.ofRows
private theorem box27031_10_gram316_right_eq : splitChild? row27031Orientation.signs box27031_10_gram304_right 0 0 0 10 (-90626253487276) true = box27031_10_gram316_right := by decide +kernel

private def box27031_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram316_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram317_run0 : Option (Grid 12) := box27031_10_gram317_run0Rows.map Grid.ofRows
private theorem box27031_10_gram317_run0_eq : (box27031_10_gram316_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram317_run0 := by decide +kernel

private theorem box27031_10_gram317_run : box27031_10_gram316_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram317_run0 :=
  box27031_10_gram317_run0_eq

private def box27031_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram317_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram317_left : Option (Grid 12) := box27031_10_gram317_leftRows.map Grid.ofRows
private theorem box27031_10_gram317_left_eq : splitChild? row27031Orientation.signs box27031_10_gram317_run0 0 0 0 7 (184920933208458) false = box27031_10_gram317_left := by decide +kernel

private def box27031_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram317_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram317_right : Option (Grid 12) := box27031_10_gram317_rightRows.map Grid.ofRows
private theorem box27031_10_gram317_right_eq : splitChild? row27031Orientation.signs box27031_10_gram317_run0 0 0 0 7 (184920933208458) true = box27031_10_gram317_right := by decide +kernel

private def box27031_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram317_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_10_gram318_run0 : Option (Grid 12) := box27031_10_gram318_run0Rows.map Grid.ofRows
private theorem box27031_10_gram318_run0_eq : (box27031_10_gram317_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_10_gram318_run0 := by decide +kernel

private theorem box27031_10_gram318_run : box27031_10_gram317_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_10_gram318_run0 :=
  box27031_10_gram318_run0_eq

def box27031_10_gram318 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_10_gram318_checked : box27031_10_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram317_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram318_run (by decide +kernel)

private def box27031_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram317_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_10_gram319_run0 : Option (Grid 12) := box27031_10_gram319_run0Rows.map Grid.ofRows
private theorem box27031_10_gram319_run0_eq : (box27031_10_gram317_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320)) = box27031_10_gram319_run0 := by decide +kernel

private theorem box27031_10_gram319_run : box27031_10_gram317_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320) = box27031_10_gram319_run0 :=
  box27031_10_gram319_run0_eq

def box27031_10_gram319 : Tree 12 := .close 10 0x4297927474a042a0a470a430a370a27073407320
private theorem box27031_10_gram319_checked : box27031_10_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram317_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram319_run (by decide +kernel)

def box27031_10_gram317 : Tree 12 := .split 2 0xa130a410 0 7 (184920933208458) box27031_10_gram318 box27031_10_gram319
private theorem box27031_10_gram317_checked : box27031_10_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram316_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram317_run box27031_10_gram317_left_eq box27031_10_gram317_right_eq box27031_10_gram318_checked box27031_10_gram319_checked

private def box27031_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram316_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_10_gram320_run0 : Option (Grid 12) := box27031_10_gram320_run0Rows.map Grid.ofRows
private theorem box27031_10_gram320_run0_eq : (box27031_10_gram316_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_10_gram320_run0 := by decide +kernel

private theorem box27031_10_gram320_run : box27031_10_gram316_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_10_gram320_run0 :=
  box27031_10_gram320_run0_eq

private def box27031_10_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram320_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram320_left : Option (Grid 12) := box27031_10_gram320_leftRows.map Grid.ofRows
private theorem box27031_10_gram320_left_eq : splitChild? row27031Orientation.signs box27031_10_gram320_run0 0 0 0 7 (184920933208458) false = box27031_10_gram320_left := by decide +kernel

private def box27031_10_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram320_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram320_right : Option (Grid 12) := box27031_10_gram320_rightRows.map Grid.ofRows
private theorem box27031_10_gram320_right_eq : splitChild? row27031Orientation.signs box27031_10_gram320_run0 0 0 0 7 (184920933208458) true = box27031_10_gram320_right := by decide +kernel

private def box27031_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram320_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_10_gram321_run0 : Option (Grid 12) := box27031_10_gram321_run0Rows.map Grid.ofRows
private theorem box27031_10_gram321_run0_eq : (box27031_10_gram320_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_10_gram321_run0 := by decide +kernel

private theorem box27031_10_gram321_run : box27031_10_gram320_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_10_gram321_run0 :=
  box27031_10_gram321_run0_eq

def box27031_10_gram321 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_10_gram321_checked : box27031_10_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram320_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram321_run (by decide +kernel)

private def box27031_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram320_right.bind (run row27031Orientation.signs 6 0x42a0a270a430a37073407320))).map Grid.toRows)
private def box27031_10_gram322_run0 : Option (Grid 12) := box27031_10_gram322_run0Rows.map Grid.ofRows
private theorem box27031_10_gram322_run0_eq : (box27031_10_gram320_right.bind (run row27031Orientation.signs 6 0x42a0a270a430a37073407320)) = box27031_10_gram322_run0 := by decide +kernel

private theorem box27031_10_gram322_run : box27031_10_gram320_right.bind (run row27031Orientation.signs 6 0x42a0a270a430a37073407320) = box27031_10_gram322_run0 :=
  box27031_10_gram322_run0_eq

private def box27031_10_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram322_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27031_10_gram322_left : Option (Grid 12) := box27031_10_gram322_leftRows.map Grid.ofRows
private theorem box27031_10_gram322_left_eq : splitChild? row27031Orientation.signs box27031_10_gram322_run0 0 0 4 7 (-47336463770566) false = box27031_10_gram322_left := by decide +kernel

private def box27031_10_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram322_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27031_10_gram322_right : Option (Grid 12) := box27031_10_gram322_rightRows.map Grid.ofRows
private theorem box27031_10_gram322_right_eq : splitChild? row27031Orientation.signs box27031_10_gram322_run0 0 0 4 7 (-47336463770566) true = box27031_10_gram322_right := by decide +kernel

private def box27031_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram322_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_10_gram323_run0 : Option (Grid 12) := box27031_10_gram323_run0Rows.map Grid.ofRows
private theorem box27031_10_gram323_run0_eq : (box27031_10_gram322_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_10_gram323_run0 := by decide +kernel

private theorem box27031_10_gram323_run : box27031_10_gram322_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_10_gram323_run0 :=
  box27031_10_gram323_run0_eq

def box27031_10_gram323 : Tree 12 := .close 2 0x42979274
private theorem box27031_10_gram323_checked : box27031_10_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram322_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram323_run (by decide +kernel)

private def box27031_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram322_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_10_gram324_run0 : Option (Grid 12) := box27031_10_gram324_run0Rows.map Grid.ofRows
private theorem box27031_10_gram324_run0_eq : (box27031_10_gram322_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_10_gram324_run0 := by decide +kernel

private theorem box27031_10_gram324_run : box27031_10_gram322_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_10_gram324_run0 :=
  box27031_10_gram324_run0_eq

def box27031_10_gram324 : Tree 12 := .close 2 0x74204297
private theorem box27031_10_gram324_checked : box27031_10_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram322_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram324_run (by decide +kernel)

def box27031_10_gram322 : Tree 12 := .split 6 0x42a0a270a430a37073407320 4 7 (-47336463770566) box27031_10_gram323 box27031_10_gram324
private theorem box27031_10_gram322_checked : box27031_10_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram320_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram322_run box27031_10_gram322_left_eq box27031_10_gram322_right_eq box27031_10_gram323_checked box27031_10_gram324_checked

def box27031_10_gram320 : Tree 12 := .split 2 0xa130a410 0 7 (184920933208458) box27031_10_gram321 box27031_10_gram322
private theorem box27031_10_gram320_checked : box27031_10_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram316_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram320_run box27031_10_gram320_left_eq box27031_10_gram320_right_eq box27031_10_gram321_checked box27031_10_gram322_checked

def box27031_10_gram316 : Tree 12 := .split 0 0x0 0 10 (-90626253487276) box27031_10_gram317 box27031_10_gram320
private theorem box27031_10_gram316_checked : box27031_10_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram304_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram316_run box27031_10_gram316_left_eq box27031_10_gram316_right_eq box27031_10_gram317_checked box27031_10_gram320_checked

def box27031_10_gram304 : Tree 12 := .split 1 0x7320 4 7 (-70267208676881) box27031_10_gram305 box27031_10_gram316
private theorem box27031_10_gram304_checked : box27031_10_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram290_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram304_run box27031_10_gram304_left_eq box27031_10_gram304_right_eq box27031_10_gram305_checked box27031_10_gram316_checked

def box27031_10_gram290 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27031_10_gram291 box27031_10_gram304
private theorem box27031_10_gram290_checked : box27031_10_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram289_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram290_run box27031_10_gram290_left_eq box27031_10_gram290_right_eq box27031_10_gram291_checked box27031_10_gram304_checked

private theorem box27031_10_gram325_run : box27031_10_gram289_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram289_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram289_right

private def box27031_10_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram289_right 0 0 0 7 (161990188302143) false).map Grid.toRows)
private def box27031_10_gram325_left : Option (Grid 12) := box27031_10_gram325_leftRows.map Grid.ofRows
private theorem box27031_10_gram325_left_eq : splitChild? row27031Orientation.signs box27031_10_gram289_right 0 0 0 7 (161990188302143) false = box27031_10_gram325_left := by decide +kernel

private def box27031_10_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram289_right 0 0 0 7 (161990188302143) true).map Grid.toRows)
private def box27031_10_gram325_right : Option (Grid 12) := box27031_10_gram325_rightRows.map Grid.ofRows
private theorem box27031_10_gram325_right_eq : splitChild? row27031Orientation.signs box27031_10_gram289_right 0 0 0 7 (161990188302143) true = box27031_10_gram325_right := by decide +kernel

private theorem box27031_10_gram326_run : box27031_10_gram325_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram325_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram325_left

private def box27031_10_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram325_left 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram326_left : Option (Grid 12) := box27031_10_gram326_leftRows.map Grid.ofRows
private theorem box27031_10_gram326_left_eq : splitChild? row27031Orientation.signs box27031_10_gram325_left 0 0 4 7 (-70267208676881) false = box27031_10_gram326_left := by decide +kernel

private def box27031_10_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram325_left 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram326_right : Option (Grid 12) := box27031_10_gram326_rightRows.map Grid.ofRows
private theorem box27031_10_gram326_right_eq : splitChild? row27031Orientation.signs box27031_10_gram325_left 0 0 4 7 (-70267208676881) true = box27031_10_gram326_right := by decide +kernel

private def box27031_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram326_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_10_gram327_run0 : Option (Grid 12) := box27031_10_gram327_run0Rows.map Grid.ofRows
private theorem box27031_10_gram327_run0_eq : (box27031_10_gram326_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_10_gram327_run0 := by decide +kernel

private theorem box27031_10_gram327_run : box27031_10_gram326_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_10_gram327_run0 :=
  box27031_10_gram327_run0_eq

private def box27031_10_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram327_run0 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram327_left : Option (Grid 12) := box27031_10_gram327_leftRows.map Grid.ofRows
private theorem box27031_10_gram327_left_eq : splitChild? row27031Orientation.signs box27031_10_gram327_run0 0 0 0 10 (-43736083636276) false = box27031_10_gram327_left := by decide +kernel

private def box27031_10_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram327_run0 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram327_right : Option (Grid 12) := box27031_10_gram327_rightRows.map Grid.ofRows
private theorem box27031_10_gram327_right_eq : splitChild? row27031Orientation.signs box27031_10_gram327_run0 0 0 0 10 (-43736083636276) true = box27031_10_gram327_right := by decide +kernel

private def box27031_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram327_left.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_10_gram328_run0 : Option (Grid 12) := box27031_10_gram328_run0Rows.map Grid.ofRows
private theorem box27031_10_gram328_run0_eq : (box27031_10_gram327_left.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_10_gram328_run0 := by decide +kernel

private theorem box27031_10_gram328_run : box27031_10_gram327_left.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_10_gram328_run0 :=
  box27031_10_gram328_run0_eq

private def box27031_10_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram328_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram328_left : Option (Grid 12) := box27031_10_gram328_leftRows.map Grid.ofRows
private theorem box27031_10_gram328_left_eq : splitChild? row27031Orientation.signs box27031_10_gram328_run0 0 0 0 7 (139059443395827) false = box27031_10_gram328_left := by decide +kernel

private def box27031_10_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram328_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram328_right : Option (Grid 12) := box27031_10_gram328_rightRows.map Grid.ofRows
private theorem box27031_10_gram328_right_eq : splitChild? row27031Orientation.signs box27031_10_gram328_run0 0 0 0 7 (139059443395827) true = box27031_10_gram328_right := by decide +kernel

private def box27031_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram328_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_10_gram329_run0 : Option (Grid 12) := box27031_10_gram329_run0Rows.map Grid.ofRows
private theorem box27031_10_gram329_run0_eq : (box27031_10_gram328_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_10_gram329_run0 := by decide +kernel

private theorem box27031_10_gram329_run : box27031_10_gram328_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_10_gram329_run0 :=
  box27031_10_gram329_run0_eq

def box27031_10_gram329 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_10_gram329_checked : box27031_10_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram328_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram329_run (by decide +kernel)

private def box27031_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram328_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_10_gram330_run0 : Option (Grid 12) := box27031_10_gram330_run0Rows.map Grid.ofRows
private theorem box27031_10_gram330_run0_eq : (box27031_10_gram328_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_10_gram330_run0 := by decide +kernel

private theorem box27031_10_gram330_run : box27031_10_gram328_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_10_gram330_run0 :=
  box27031_10_gram330_run0_eq

def box27031_10_gram330 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_10_gram330_checked : box27031_10_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram328_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram330_run (by decide +kernel)

def box27031_10_gram328 : Tree 12 := .split 2 0xa430a410 0 7 (139059443395827) box27031_10_gram329 box27031_10_gram330
private theorem box27031_10_gram328_checked : box27031_10_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram327_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram328_run box27031_10_gram328_left_eq box27031_10_gram328_right_eq box27031_10_gram329_checked box27031_10_gram330_checked

private def box27031_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram327_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_10_gram331_run0 : Option (Grid 12) := box27031_10_gram331_run0Rows.map Grid.ofRows
private theorem box27031_10_gram331_run0_eq : (box27031_10_gram327_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_10_gram331_run0 := by decide +kernel

private theorem box27031_10_gram331_run : box27031_10_gram327_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_10_gram331_run0 :=
  box27031_10_gram331_run0_eq

private def box27031_10_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram331_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram331_left : Option (Grid 12) := box27031_10_gram331_leftRows.map Grid.ofRows
private theorem box27031_10_gram331_left_eq : splitChild? row27031Orientation.signs box27031_10_gram331_run0 0 0 0 7 (139059443395827) false = box27031_10_gram331_left := by decide +kernel

private def box27031_10_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram331_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram331_right : Option (Grid 12) := box27031_10_gram331_rightRows.map Grid.ofRows
private theorem box27031_10_gram331_right_eq : splitChild? row27031Orientation.signs box27031_10_gram331_run0 0 0 0 7 (139059443395827) true = box27031_10_gram331_right := by decide +kernel

private def box27031_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram331_left.bind (run row27031Orientation.signs 16 0x927492a1a97121a0a1407140a420742042979274917442a0a470a27071407130))).map Grid.toRows)
private def box27031_10_gram332_run0 : Option (Grid 12) := box27031_10_gram332_run0Rows.map Grid.ofRows
private theorem box27031_10_gram332_run0_eq : (box27031_10_gram331_left.bind (run row27031Orientation.signs 16 0x927492a1a97121a0a1407140a420742042979274917442a0a470a27071407130)) = box27031_10_gram332_run0 := by decide +kernel

private theorem box27031_10_gram332_run : box27031_10_gram331_left.bind (run row27031Orientation.signs 16 0x927492a1a97121a0a1407140a420742042979274917442a0a470a27071407130) = box27031_10_gram332_run0 :=
  box27031_10_gram332_run0_eq

def box27031_10_gram332 : Tree 12 := .close 16 0x927492a1a97121a0a1407140a420742042979274917442a0a470a27071407130
private theorem box27031_10_gram332_checked : box27031_10_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram331_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram332_run (by decide +kernel)

private def box27031_10_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram331_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_10_gram333_run0 : Option (Grid 12) := box27031_10_gram333_run0Rows.map Grid.ofRows
private theorem box27031_10_gram333_run0_eq : (box27031_10_gram331_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_10_gram333_run0 := by decide +kernel

private theorem box27031_10_gram333_run : box27031_10_gram331_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_10_gram333_run0 :=
  box27031_10_gram333_run0_eq

def box27031_10_gram333 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_10_gram333_checked : box27031_10_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram331_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram333_run (by decide +kernel)

def box27031_10_gram331 : Tree 12 := .split 1 0xa430 0 7 (139059443395827) box27031_10_gram332 box27031_10_gram333
private theorem box27031_10_gram331_checked : box27031_10_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram327_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram331_run box27031_10_gram331_left_eq box27031_10_gram331_right_eq box27031_10_gram332_checked box27031_10_gram333_checked

def box27031_10_gram327 : Tree 12 := .split 1 0x7340 0 10 (-43736083636276) box27031_10_gram328 box27031_10_gram331
private theorem box27031_10_gram327_checked : box27031_10_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram326_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram327_run box27031_10_gram327_left_eq box27031_10_gram327_right_eq box27031_10_gram328_checked box27031_10_gram331_checked

private theorem box27031_10_gram334_run : box27031_10_gram326_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram326_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram326_right

private def box27031_10_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram326_right 0 0 0 10 (-43736083636276) false).map Grid.toRows)
private def box27031_10_gram334_left : Option (Grid 12) := box27031_10_gram334_leftRows.map Grid.ofRows
private theorem box27031_10_gram334_left_eq : splitChild? row27031Orientation.signs box27031_10_gram326_right 0 0 0 10 (-43736083636276) false = box27031_10_gram334_left := by decide +kernel

private def box27031_10_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram326_right 0 0 0 10 (-43736083636276) true).map Grid.toRows)
private def box27031_10_gram334_right : Option (Grid 12) := box27031_10_gram334_rightRows.map Grid.ofRows
private theorem box27031_10_gram334_right_eq : splitChild? row27031Orientation.signs box27031_10_gram326_right 0 0 0 10 (-43736083636276) true = box27031_10_gram334_right := by decide +kernel

private def box27031_10_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram334_left.bind (run row27031Orientation.signs 3 0xa130a410a310))).map Grid.toRows)
private def box27031_10_gram335_run0 : Option (Grid 12) := box27031_10_gram335_run0Rows.map Grid.ofRows
private theorem box27031_10_gram335_run0_eq : (box27031_10_gram334_left.bind (run row27031Orientation.signs 3 0xa130a410a310)) = box27031_10_gram335_run0 := by decide +kernel

private theorem box27031_10_gram335_run : box27031_10_gram334_left.bind (run row27031Orientation.signs 3 0xa130a410a310) = box27031_10_gram335_run0 :=
  box27031_10_gram335_run0_eq

private def box27031_10_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram335_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram335_left : Option (Grid 12) := box27031_10_gram335_leftRows.map Grid.ofRows
private theorem box27031_10_gram335_left_eq : splitChild? row27031Orientation.signs box27031_10_gram335_run0 0 0 0 7 (139059443395827) false = box27031_10_gram335_left := by decide +kernel

private def box27031_10_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram335_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram335_right : Option (Grid 12) := box27031_10_gram335_rightRows.map Grid.ofRows
private theorem box27031_10_gram335_right_eq : splitChild? row27031Orientation.signs box27031_10_gram335_run0 0 0 0 7 (139059443395827) true = box27031_10_gram335_right := by decide +kernel

private def box27031_10_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram335_left.bind (run row27031Orientation.signs 13 0xa084a07484a3804184a0a470a3708073a471734173a071407130))).map Grid.toRows)
private def box27031_10_gram336_run0 : Option (Grid 12) := box27031_10_gram336_run0Rows.map Grid.ofRows
private theorem box27031_10_gram336_run0_eq : (box27031_10_gram335_left.bind (run row27031Orientation.signs 13 0xa084a07484a3804184a0a470a3708073a471734173a071407130)) = box27031_10_gram336_run0 := by decide +kernel

private theorem box27031_10_gram336_run : box27031_10_gram335_left.bind (run row27031Orientation.signs 13 0xa084a07484a3804184a0a470a3708073a471734173a071407130) = box27031_10_gram336_run0 :=
  box27031_10_gram336_run0_eq

def box27031_10_gram336 : Tree 12 := .close 13 0xa084a07484a3804184a0a470a3708073a471734173a071407130
private theorem box27031_10_gram336_checked : box27031_10_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram335_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram336_run (by decide +kernel)

private def box27031_10_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram335_right.bind (run row27031Orientation.signs 17 0x74a0a48074204297927480a374a042a0a470a3707340a4717341a270714071307320))).map Grid.toRows)
private def box27031_10_gram337_run0 : Option (Grid 12) := box27031_10_gram337_run0Rows.map Grid.ofRows
private theorem box27031_10_gram337_run0_eq : (box27031_10_gram335_right.bind (run row27031Orientation.signs 17 0x74a0a48074204297927480a374a042a0a470a3707340a4717341a270714071307320)) = box27031_10_gram337_run0 := by decide +kernel

private theorem box27031_10_gram337_run : box27031_10_gram335_right.bind (run row27031Orientation.signs 17 0x74a0a48074204297927480a374a042a0a470a3707340a4717341a270714071307320) = box27031_10_gram337_run0 :=
  box27031_10_gram337_run0_eq

def box27031_10_gram337 : Tree 12 := .close 17 0x74a0a48074204297927480a374a042a0a470a3707340a4717341a270714071307320
private theorem box27031_10_gram337_checked : box27031_10_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram335_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram337_run (by decide +kernel)

def box27031_10_gram335 : Tree 12 := .split 3 0xa130a410a310 0 7 (139059443395827) box27031_10_gram336 box27031_10_gram337
private theorem box27031_10_gram335_checked : box27031_10_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram334_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram335_run box27031_10_gram335_left_eq box27031_10_gram335_right_eq box27031_10_gram336_checked box27031_10_gram337_checked

private def box27031_10_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram334_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310))).map Grid.toRows)
private def box27031_10_gram338_run0 : Option (Grid 12) := box27031_10_gram338_run0Rows.map Grid.ofRows
private theorem box27031_10_gram338_run0_eq : (box27031_10_gram334_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310)) = box27031_10_gram338_run0 := by decide +kernel

private theorem box27031_10_gram338_run : box27031_10_gram334_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310) = box27031_10_gram338_run0 :=
  box27031_10_gram338_run0_eq

private def box27031_10_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram338_run0 0 0 0 7 (139059443395827) false).map Grid.toRows)
private def box27031_10_gram338_left : Option (Grid 12) := box27031_10_gram338_leftRows.map Grid.ofRows
private theorem box27031_10_gram338_left_eq : splitChild? row27031Orientation.signs box27031_10_gram338_run0 0 0 0 7 (139059443395827) false = box27031_10_gram338_left := by decide +kernel

private def box27031_10_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram338_run0 0 0 0 7 (139059443395827) true).map Grid.toRows)
private def box27031_10_gram338_right : Option (Grid 12) := box27031_10_gram338_rightRows.map Grid.ofRows
private theorem box27031_10_gram338_right_eq : splitChild? row27031Orientation.signs box27031_10_gram338_run0 0 0 0 7 (139059443395827) true = box27031_10_gram338_right := by decide +kernel

private def box27031_10_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram338_left.bind (run row27031Orientation.signs 13 0xa084807487a1804184a0a1408073734187a0a470734071407130))).map Grid.toRows)
private def box27031_10_gram339_run0 : Option (Grid 12) := box27031_10_gram339_run0Rows.map Grid.ofRows
private theorem box27031_10_gram339_run0_eq : (box27031_10_gram338_left.bind (run row27031Orientation.signs 13 0xa084807487a1804184a0a1408073734187a0a470734071407130)) = box27031_10_gram339_run0 := by decide +kernel

private theorem box27031_10_gram339_run : box27031_10_gram338_left.bind (run row27031Orientation.signs 13 0xa084807487a1804184a0a1408073734187a0a470734071407130) = box27031_10_gram339_run0 :=
  box27031_10_gram339_run0_eq

def box27031_10_gram339 : Tree 12 := .close 13 0xa084807487a1804184a0a1408073734187a0a470734071407130
private theorem box27031_10_gram339_checked : box27031_10_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram338_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram339_run (by decide +kernel)

private def box27031_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram338_right.bind (run row27031Orientation.signs 16 0x4297927474a042a0a480804384a080a3a470a370a4717341a270714071307320))).map Grid.toRows)
private def box27031_10_gram340_run0 : Option (Grid 12) := box27031_10_gram340_run0Rows.map Grid.ofRows
private theorem box27031_10_gram340_run0_eq : (box27031_10_gram338_right.bind (run row27031Orientation.signs 16 0x4297927474a042a0a480804384a080a3a470a370a4717341a270714071307320)) = box27031_10_gram340_run0 := by decide +kernel

private theorem box27031_10_gram340_run : box27031_10_gram338_right.bind (run row27031Orientation.signs 16 0x4297927474a042a0a480804384a080a3a470a370a4717341a270714071307320) = box27031_10_gram340_run0 :=
  box27031_10_gram340_run0_eq

def box27031_10_gram340 : Tree 12 := .close 16 0x4297927474a042a0a480804384a080a3a470a370a4717341a270714071307320
private theorem box27031_10_gram340_checked : box27031_10_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram338_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram340_run (by decide +kernel)

def box27031_10_gram338 : Tree 12 := .split 5 0x80a3a430a130a410a310 0 7 (139059443395827) box27031_10_gram339 box27031_10_gram340
private theorem box27031_10_gram338_checked : box27031_10_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram334_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram338_run box27031_10_gram338_left_eq box27031_10_gram338_right_eq box27031_10_gram339_checked box27031_10_gram340_checked

def box27031_10_gram334 : Tree 12 := .split 0 0x0 0 10 (-43736083636276) box27031_10_gram335 box27031_10_gram338
private theorem box27031_10_gram334_checked : box27031_10_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram326_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram334_run box27031_10_gram334_left_eq box27031_10_gram334_right_eq box27031_10_gram335_checked box27031_10_gram338_checked

def box27031_10_gram326 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box27031_10_gram327 box27031_10_gram334
private theorem box27031_10_gram326_checked : box27031_10_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram325_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram326_run box27031_10_gram326_left_eq box27031_10_gram326_right_eq box27031_10_gram327_checked box27031_10_gram334_checked

private def box27031_10_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram325_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_10_gram341_run0 : Option (Grid 12) := box27031_10_gram341_run0Rows.map Grid.ofRows
private theorem box27031_10_gram341_run0_eq : (box27031_10_gram325_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram341_run0 := by decide +kernel

private theorem box27031_10_gram341_run : box27031_10_gram325_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram341_run0 :=
  box27031_10_gram341_run0_eq

private def box27031_10_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram341_run0 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27031_10_gram341_left : Option (Grid 12) := box27031_10_gram341_leftRows.map Grid.ofRows
private theorem box27031_10_gram341_left_eq : splitChild? row27031Orientation.signs box27031_10_gram341_run0 0 0 4 7 (-70267208676881) false = box27031_10_gram341_left := by decide +kernel

private def box27031_10_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram341_run0 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27031_10_gram341_right : Option (Grid 12) := box27031_10_gram341_rightRows.map Grid.ofRows
private theorem box27031_10_gram341_right_eq : splitChild? row27031Orientation.signs box27031_10_gram341_run0 0 0 4 7 (-70267208676881) true = box27031_10_gram341_right := by decide +kernel

private def box27031_10_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram341_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_10_gram342_run0 : Option (Grid 12) := box27031_10_gram342_run0Rows.map Grid.ofRows
private theorem box27031_10_gram342_run0_eq : (box27031_10_gram341_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_10_gram342_run0 := by decide +kernel

private theorem box27031_10_gram342_run : box27031_10_gram341_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_10_gram342_run0 :=
  box27031_10_gram342_run0_eq

private def box27031_10_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram342_run0 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram342_left : Option (Grid 12) := box27031_10_gram342_leftRows.map Grid.ofRows
private theorem box27031_10_gram342_left_eq : splitChild? row27031Orientation.signs box27031_10_gram342_run0 0 0 0 7 (184920933208458) false = box27031_10_gram342_left := by decide +kernel

private def box27031_10_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram342_run0 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram342_right : Option (Grid 12) := box27031_10_gram342_rightRows.map Grid.ofRows
private theorem box27031_10_gram342_right_eq : splitChild? row27031Orientation.signs box27031_10_gram342_run0 0 0 0 7 (184920933208458) true = box27031_10_gram342_right := by decide +kernel

private def box27031_10_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram342_left.bind (run row27031Orientation.signs 6 0x42a0a2704230327073407130))).map Grid.toRows)
private def box27031_10_gram343_run0 : Option (Grid 12) := box27031_10_gram343_run0Rows.map Grid.ofRows
private theorem box27031_10_gram343_run0_eq : (box27031_10_gram342_left.bind (run row27031Orientation.signs 6 0x42a0a2704230327073407130)) = box27031_10_gram343_run0 := by decide +kernel

private theorem box27031_10_gram343_run : box27031_10_gram342_left.bind (run row27031Orientation.signs 6 0x42a0a2704230327073407130) = box27031_10_gram343_run0 :=
  box27031_10_gram343_run0_eq

private def box27031_10_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram343_run0 0 0 4 7 (-93197953583197) false).map Grid.toRows)
private def box27031_10_gram343_left : Option (Grid 12) := box27031_10_gram343_leftRows.map Grid.ofRows
private theorem box27031_10_gram343_left_eq : splitChild? row27031Orientation.signs box27031_10_gram343_run0 0 0 4 7 (-93197953583197) false = box27031_10_gram343_left := by decide +kernel

private def box27031_10_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram343_run0 0 0 4 7 (-93197953583197) true).map Grid.toRows)
private def box27031_10_gram343_right : Option (Grid 12) := box27031_10_gram343_rightRows.map Grid.ofRows
private theorem box27031_10_gram343_right_eq : splitChild? row27031Orientation.signs box27031_10_gram343_run0 0 0 4 7 (-93197953583197) true = box27031_10_gram343_right := by decide +kernel

private def box27031_10_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram343_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_10_gram344_run0 : Option (Grid 12) := box27031_10_gram344_run0Rows.map Grid.ofRows
private theorem box27031_10_gram344_run0_eq : (box27031_10_gram343_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140)) = box27031_10_gram344_run0 := by decide +kernel

private theorem box27031_10_gram344_run : box27031_10_gram343_left.bind (run row27031Orientation.signs 9 0x429792312130937491744270327073407140) = box27031_10_gram344_run0 :=
  box27031_10_gram344_run0_eq

def box27031_10_gram344 : Tree 12 := .close 9 0x429792312130937491744270327073407140
private theorem box27031_10_gram344_checked : box27031_10_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram343_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram344_run (by decide +kernel)

private def box27031_10_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram343_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_10_gram345_run0 : Option (Grid 12) := box27031_10_gram345_run0Rows.map Grid.ofRows
private theorem box27031_10_gram345_run0_eq : (box27031_10_gram343_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_10_gram345_run0 := by decide +kernel

private theorem box27031_10_gram345_run : box27031_10_gram343_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_10_gram345_run0 :=
  box27031_10_gram345_run0_eq

def box27031_10_gram345 : Tree 12 := .close 3 0x429792744270
private theorem box27031_10_gram345_checked : box27031_10_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram343_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram345_run (by decide +kernel)

def box27031_10_gram343 : Tree 12 := .split 6 0x42a0a2704230327073407130 4 7 (-93197953583197) box27031_10_gram344 box27031_10_gram345
private theorem box27031_10_gram343_checked : box27031_10_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram342_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram343_run box27031_10_gram343_left_eq box27031_10_gram343_right_eq box27031_10_gram344_checked box27031_10_gram345_checked

private def box27031_10_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram342_right.bind (run row27031Orientation.signs 13 0x74204297927442a0a470a270a43070a2a072a27070a2a072a270))).map Grid.toRows)
private def box27031_10_gram346_run0 : Option (Grid 12) := box27031_10_gram346_run0Rows.map Grid.ofRows
private theorem box27031_10_gram346_run0_eq : (box27031_10_gram342_right.bind (run row27031Orientation.signs 13 0x74204297927442a0a470a270a43070a2a072a27070a2a072a270)) = box27031_10_gram346_run0 := by decide +kernel

private theorem box27031_10_gram346_run : box27031_10_gram342_right.bind (run row27031Orientation.signs 13 0x74204297927442a0a470a270a43070a2a072a27070a2a072a270) = box27031_10_gram346_run0 :=
  box27031_10_gram346_run0_eq

def box27031_10_gram346 : Tree 12 := .close 13 0x74204297927442a0a470a270a43070a2a072a27070a2a072a270
private theorem box27031_10_gram346_checked : box27031_10_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram346_run (by decide +kernel)

def box27031_10_gram342 : Tree 12 := .split 2 0x42977340 0 7 (184920933208458) box27031_10_gram343 box27031_10_gram346
private theorem box27031_10_gram342_checked : box27031_10_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram341_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram342_run box27031_10_gram342_left_eq box27031_10_gram342_right_eq box27031_10_gram343_checked box27031_10_gram346_checked

private theorem box27031_10_gram347_run : box27031_10_gram341_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram341_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram341_right

private def box27031_10_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram341_right 0 0 0 7 (184920933208458) false).map Grid.toRows)
private def box27031_10_gram347_left : Option (Grid 12) := box27031_10_gram347_leftRows.map Grid.ofRows
private theorem box27031_10_gram347_left_eq : splitChild? row27031Orientation.signs box27031_10_gram341_right 0 0 0 7 (184920933208458) false = box27031_10_gram347_left := by decide +kernel

private def box27031_10_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram341_right 0 0 0 7 (184920933208458) true).map Grid.toRows)
private def box27031_10_gram347_right : Option (Grid 12) := box27031_10_gram347_rightRows.map Grid.ofRows
private theorem box27031_10_gram347_right_eq : splitChild? row27031Orientation.signs box27031_10_gram341_right 0 0 0 7 (184920933208458) true = box27031_10_gram347_right := by decide +kernel

private def box27031_10_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_10_gram348_run0 : Option (Grid 12) := box27031_10_gram348_run0Rows.map Grid.ofRows
private theorem box27031_10_gram348_run0_eq : (box27031_10_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_10_gram348_run0 := by decide +kernel

private theorem box27031_10_gram348_run : box27031_10_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_10_gram348_run0 :=
  box27031_10_gram348_run0_eq

private def box27031_10_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram348_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27031_10_gram348_left : Option (Grid 12) := box27031_10_gram348_leftRows.map Grid.ofRows
private theorem box27031_10_gram348_left_eq : splitChild? row27031Orientation.signs box27031_10_gram348_run0 0 0 4 7 (-47336463770566) false = box27031_10_gram348_left := by decide +kernel

private def box27031_10_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram348_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27031_10_gram348_right : Option (Grid 12) := box27031_10_gram348_rightRows.map Grid.ofRows
private theorem box27031_10_gram348_right_eq : splitChild? row27031Orientation.signs box27031_10_gram348_run0 0 0 4 7 (-47336463770566) true = box27031_10_gram348_right := by decide +kernel

private def box27031_10_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_10_gram349_run0 : Option (Grid 12) := box27031_10_gram349_run0Rows.map Grid.ofRows
private theorem box27031_10_gram349_run0_eq : (box27031_10_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_10_gram349_run0 := by decide +kernel

private theorem box27031_10_gram349_run : box27031_10_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_10_gram349_run0 :=
  box27031_10_gram349_run0_eq

def box27031_10_gram349 : Tree 12 := .close 3 0x429792744270
private theorem box27031_10_gram349_checked : box27031_10_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram348_left = true :=
  Tree.checkToFrom_close_eq box27031_10_gram349_run (by decide +kernel)

private def box27031_10_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram348_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_10_gram350_run0 : Option (Grid 12) := box27031_10_gram350_run0Rows.map Grid.ofRows
private theorem box27031_10_gram350_run0_eq : (box27031_10_gram348_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_10_gram350_run0 := by decide +kernel

private theorem box27031_10_gram350_run : box27031_10_gram348_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_10_gram350_run0 :=
  box27031_10_gram350_run0_eq

def box27031_10_gram350 : Tree 12 := .close 2 0x74204297
private theorem box27031_10_gram350_checked : box27031_10_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram348_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram350_run (by decide +kernel)

def box27031_10_gram348 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-47336463770566) box27031_10_gram349 box27031_10_gram350
private theorem box27031_10_gram348_checked : box27031_10_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_10_gram348_run box27031_10_gram348_left_eq box27031_10_gram348_right_eq box27031_10_gram349_checked box27031_10_gram350_checked

private def box27031_10_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram347_right.bind (run row27031Orientation.signs 26 0x31949172923121a0a14071309374917470a2a072a470a2703270734070a2a072a2707140a43070a2a372a072a270327073407320))).map Grid.toRows)
private def box27031_10_gram351_run0 : Option (Grid 12) := box27031_10_gram351_run0Rows.map Grid.ofRows
private theorem box27031_10_gram351_run0_eq : (box27031_10_gram347_right.bind (run row27031Orientation.signs 26 0x31949172923121a0a14071309374917470a2a072a470a2703270734070a2a072a2707140a43070a2a372a072a270327073407320)) = box27031_10_gram351_run0 := by decide +kernel

private theorem box27031_10_gram351_run : box27031_10_gram347_right.bind (run row27031Orientation.signs 26 0x31949172923121a0a14071309374917470a2a072a470a2703270734070a2a072a2707140a43070a2a372a072a270327073407320) = box27031_10_gram351_run0 :=
  box27031_10_gram351_run0_eq

def box27031_10_gram351 : Tree 12 := .close 26 0x31949172923121a0a14071309374917470a2a072a470a2703270734070a2a072a2707140a43070a2a372a072a270327073407320
private theorem box27031_10_gram351_checked : box27031_10_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram347_right = true :=
  Tree.checkToFrom_close_eq box27031_10_gram351_run (by decide +kernel)

def box27031_10_gram347 : Tree 12 := .split 0 0x0 0 7 (184920933208458) box27031_10_gram348 box27031_10_gram351
private theorem box27031_10_gram347_checked : box27031_10_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram341_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram347_run box27031_10_gram347_left_eq box27031_10_gram347_right_eq box27031_10_gram348_checked box27031_10_gram351_checked

def box27031_10_gram341 : Tree 12 := .split 1 0x7320 4 7 (-70267208676881) box27031_10_gram342 box27031_10_gram347
private theorem box27031_10_gram341_checked : box27031_10_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram325_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram341_run box27031_10_gram341_left_eq box27031_10_gram341_right_eq box27031_10_gram342_checked box27031_10_gram347_checked

def box27031_10_gram325 : Tree 12 := .split 0 0x0 0 7 (161990188302143) box27031_10_gram326 box27031_10_gram341
private theorem box27031_10_gram325_checked : box27031_10_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram289_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram325_run box27031_10_gram325_left_eq box27031_10_gram325_right_eq box27031_10_gram326_checked box27031_10_gram341_checked

def box27031_10_gram289 : Tree 12 := .split 0 0x0 0 10 (-67181168561776) box27031_10_gram290 box27031_10_gram325
theorem box27031_10_gram289_checked : box27031_10_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_10_gram209_right = true :=
  Tree.checkToFrom_split_eq box27031_10_gram289_run box27031_10_gram289_left_eq box27031_10_gram289_right_eq box27031_10_gram290_checked box27031_10_gram325_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
