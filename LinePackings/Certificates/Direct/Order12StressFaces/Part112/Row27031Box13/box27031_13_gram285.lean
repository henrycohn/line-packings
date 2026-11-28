module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box13.Bounds

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_13_gram285_run : box27031_13_gram207_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram207_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram207_right

private def box27031_13_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram207_right 0 0 0 10 (-69250730031355) false).map Grid.toRows)
private def box27031_13_gram285_left : Option (Grid 12) := box27031_13_gram285_leftRows.map Grid.ofRows
private theorem box27031_13_gram285_left_eq : splitChild? row27031Orientation.signs box27031_13_gram207_right 0 0 0 10 (-69250730031355) false = box27031_13_gram285_left := by decide +kernel

private def box27031_13_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram207_right 0 0 0 10 (-69250730031355) true).map Grid.toRows)
private def box27031_13_gram285_right : Option (Grid 12) := box27031_13_gram285_rightRows.map Grid.ofRows
private theorem box27031_13_gram285_right_eq : splitChild? row27031Orientation.signs box27031_13_gram207_right 0 0 0 10 (-69250730031355) true = box27031_13_gram285_right := by decide +kernel

private theorem box27031_13_gram286_run : box27031_13_gram285_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram285_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram285_left

private def box27031_13_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram285_left 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram286_left : Option (Grid 12) := box27031_13_gram286_leftRows.map Grid.ofRows
private theorem box27031_13_gram286_left_eq : splitChild? row27031Orientation.signs box27031_13_gram285_left 0 0 0 7 (163640562402261) false = box27031_13_gram286_left := by decide +kernel

private def box27031_13_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram285_left 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram286_right : Option (Grid 12) := box27031_13_gram286_rightRows.map Grid.ofRows
private theorem box27031_13_gram286_right_eq : splitChild? row27031Orientation.signs box27031_13_gram285_left 0 0 0 7 (163640562402261) true = box27031_13_gram286_right := by decide +kernel

private theorem box27031_13_gram287_run : box27031_13_gram286_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram286_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram286_left

private def box27031_13_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram286_left 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram287_left : Option (Grid 12) := box27031_13_gram287_leftRows.map Grid.ofRows
private theorem box27031_13_gram287_left_eq : splitChild? row27031Orientation.signs box27031_13_gram286_left 0 0 4 7 (-73001715535640) false = box27031_13_gram287_left := by decide +kernel

private def box27031_13_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram286_left 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram287_right : Option (Grid 12) := box27031_13_gram287_rightRows.map Grid.ofRows
private theorem box27031_13_gram287_right_eq : splitChild? row27031Orientation.signs box27031_13_gram286_left 0 0 4 7 (-73001715535640) true = box27031_13_gram287_right := by decide +kernel

private def box27031_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram287_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_13_gram288_run0 : Option (Grid 12) := box27031_13_gram288_run0Rows.map Grid.ofRows
private theorem box27031_13_gram288_run0_eq : (box27031_13_gram287_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_13_gram288_run0 := by decide +kernel

private theorem box27031_13_gram288_run : box27031_13_gram287_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_13_gram288_run0 :=
  box27031_13_gram288_run0_eq

private def box27031_13_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram288_run0 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram288_left : Option (Grid 12) := box27031_13_gram288_leftRows.map Grid.ofRows
private theorem box27031_13_gram288_left_eq : splitChild? row27031Orientation.signs box27031_13_gram288_run0 0 0 0 10 (-92535605998725) false = box27031_13_gram288_left := by decide +kernel

private def box27031_13_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram288_run0 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram288_right : Option (Grid 12) := box27031_13_gram288_rightRows.map Grid.ofRows
private theorem box27031_13_gram288_right_eq : splitChild? row27031Orientation.signs box27031_13_gram288_run0 0 0 0 10 (-92535605998725) true = box27031_13_gram288_right := by decide +kernel

private def box27031_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram288_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_13_gram289_run0 : Option (Grid 12) := box27031_13_gram289_run0Rows.map Grid.ofRows
private theorem box27031_13_gram289_run0_eq : (box27031_13_gram288_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_13_gram289_run0 := by decide +kernel

private theorem box27031_13_gram289_run : box27031_13_gram288_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_13_gram289_run0 :=
  box27031_13_gram289_run0_eq

private def box27031_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram289_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram289_left : Option (Grid 12) := box27031_13_gram289_leftRows.map Grid.ofRows
private theorem box27031_13_gram289_left_eq : splitChild? row27031Orientation.signs box27031_13_gram289_run0 0 0 0 7 (140980850685605) false = box27031_13_gram289_left := by decide +kernel

private def box27031_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram289_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram289_right : Option (Grid 12) := box27031_13_gram289_rightRows.map Grid.ofRows
private theorem box27031_13_gram289_right_eq : splitChild? row27031Orientation.signs box27031_13_gram289_run0 0 0 0 7 (140980850685605) true = box27031_13_gram289_right := by decide +kernel

private def box27031_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram289_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram290_run0 : Option (Grid 12) := box27031_13_gram290_run0Rows.map Grid.ofRows
private theorem box27031_13_gram290_run0_eq : (box27031_13_gram289_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram290_run0 := by decide +kernel

private theorem box27031_13_gram290_run : box27031_13_gram289_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram290_run0 :=
  box27031_13_gram290_run0_eq

def box27031_13_gram290 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram290_checked : box27031_13_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram289_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram290_run (by decide +kernel)

private def box27031_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram289_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a1302130a3209174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_13_gram291_run0 : Option (Grid 12) := box27031_13_gram291_run0Rows.map Grid.ofRows
private theorem box27031_13_gram291_run0_eq : (box27031_13_gram289_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a1302130a3209174a47132a0a270714071307320)) = box27031_13_gram291_run0 := by decide +kernel

private theorem box27031_13_gram291_run : box27031_13_gram289_right.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a971a04174a0a470a1302130a3209174a47132a0a270714071307320) = box27031_13_gram291_run0 :=
  box27031_13_gram291_run0_eq

def box27031_13_gram291 : Tree 12 := .close 19 0xa094a9749074907292a1a971a04174a0a470a1302130a3209174a47132a0a270714071307320
private theorem box27031_13_gram291_checked : box27031_13_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram289_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram291_run (by decide +kernel)

def box27031_13_gram289 : Tree 12 := .split 3 0xa430a130a410 0 7 (140980850685605) box27031_13_gram290 box27031_13_gram291
private theorem box27031_13_gram289_checked : box27031_13_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram288_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram289_run box27031_13_gram289_left_eq box27031_13_gram289_right_eq box27031_13_gram290_checked box27031_13_gram291_checked

private def box27031_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram288_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_13_gram292_run0 : Option (Grid 12) := box27031_13_gram292_run0Rows.map Grid.ofRows
private theorem box27031_13_gram292_run0_eq : (box27031_13_gram288_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_13_gram292_run0 := by decide +kernel

private theorem box27031_13_gram292_run : box27031_13_gram288_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_13_gram292_run0 :=
  box27031_13_gram292_run0_eq

private def box27031_13_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram292_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram292_left : Option (Grid 12) := box27031_13_gram292_leftRows.map Grid.ofRows
private theorem box27031_13_gram292_left_eq : splitChild? row27031Orientation.signs box27031_13_gram292_run0 0 0 0 7 (140980850685605) false = box27031_13_gram292_left := by decide +kernel

private def box27031_13_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram292_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram292_right : Option (Grid 12) := box27031_13_gram292_rightRows.map Grid.ofRows
private theorem box27031_13_gram292_right_eq : splitChild? row27031Orientation.signs box27031_13_gram292_run0 0 0 0 7 (140980850685605) true = box27031_13_gram292_right := by decide +kernel

private def box27031_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram292_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130))).map Grid.toRows)
private def box27031_13_gram293_run0 : Option (Grid 12) := box27031_13_gram293_run0Rows.map Grid.ofRows
private theorem box27031_13_gram293_run0_eq : (box27031_13_gram292_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130)) = box27031_13_gram293_run0 := by decide +kernel

private theorem box27031_13_gram293_run : box27031_13_gram292_left.bind (run row27031Orientation.signs 8 0x4297927442a0a470a471a27071407130) = box27031_13_gram293_run0 :=
  box27031_13_gram293_run0_eq

def box27031_13_gram293 : Tree 12 := .close 8 0x4297927442a0a470a471a27071407130
private theorem box27031_13_gram293_checked : box27031_13_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram292_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram293_run (by decide +kernel)

private def box27031_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram292_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_13_gram294_run0 : Option (Grid 12) := box27031_13_gram294_run0Rows.map Grid.ofRows
private theorem box27031_13_gram294_run0_eq : (box27031_13_gram292_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320)) = box27031_13_gram294_run0 := by decide +kernel

private theorem box27031_13_gram294_run : box27031_13_gram292_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320) = box27031_13_gram294_run0 :=
  box27031_13_gram294_run0_eq

def box27031_13_gram294 : Tree 12 := .close 10 0x74204297927442a0a470a471a270714071307320
private theorem box27031_13_gram294_checked : box27031_13_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram292_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram294_run (by decide +kernel)

def box27031_13_gram292 : Tree 12 := .split 2 0xa130a410 0 7 (140980850685605) box27031_13_gram293 box27031_13_gram294
private theorem box27031_13_gram292_checked : box27031_13_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram288_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram292_run box27031_13_gram292_left_eq box27031_13_gram292_right_eq box27031_13_gram293_checked box27031_13_gram294_checked

def box27031_13_gram288 : Tree 12 := .split 1 0x7340 0 10 (-92535605998725) box27031_13_gram289 box27031_13_gram292
private theorem box27031_13_gram288_checked : box27031_13_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram287_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram288_run box27031_13_gram288_left_eq box27031_13_gram288_right_eq box27031_13_gram289_checked box27031_13_gram292_checked

private theorem box27031_13_gram295_run : box27031_13_gram287_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram287_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram287_right

private def box27031_13_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram287_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram295_left : Option (Grid 12) := box27031_13_gram295_leftRows.map Grid.ofRows
private theorem box27031_13_gram295_left_eq : splitChild? row27031Orientation.signs box27031_13_gram287_right 0 0 0 10 (-92535605998725) false = box27031_13_gram295_left := by decide +kernel

private def box27031_13_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram287_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram295_right : Option (Grid 12) := box27031_13_gram295_rightRows.map Grid.ofRows
private theorem box27031_13_gram295_right_eq : splitChild? row27031Orientation.signs box27031_13_gram287_right 0 0 0 10 (-92535605998725) true = box27031_13_gram295_right := by decide +kernel

private def box27031_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_13_gram296_run0 : Option (Grid 12) := box27031_13_gram296_run0Rows.map Grid.ofRows
private theorem box27031_13_gram296_run0_eq : (box27031_13_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_13_gram296_run0 := by decide +kernel

private theorem box27031_13_gram296_run : box27031_13_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_13_gram296_run0 :=
  box27031_13_gram296_run0_eq

def box27031_13_gram296 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_13_gram296_checked : box27031_13_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram295_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram296_run (by decide +kernel)

private def box27031_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram295_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310))).map Grid.toRows)
private def box27031_13_gram297_run0 : Option (Grid 12) := box27031_13_gram297_run0Rows.map Grid.ofRows
private theorem box27031_13_gram297_run0_eq : (box27031_13_gram295_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310)) = box27031_13_gram297_run0 := by decide +kernel

private theorem box27031_13_gram297_run : box27031_13_gram295_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310) = box27031_13_gram297_run0 :=
  box27031_13_gram297_run0_eq

private def box27031_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram297_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram297_left : Option (Grid 12) := box27031_13_gram297_leftRows.map Grid.ofRows
private theorem box27031_13_gram297_left_eq : splitChild? row27031Orientation.signs box27031_13_gram297_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram297_left := by decide +kernel

private def box27031_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram297_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram297_right : Option (Grid 12) := box27031_13_gram297_rightRows.map Grid.ofRows
private theorem box27031_13_gram297_right_eq : splitChild? row27031Orientation.signs box27031_13_gram297_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram297_right := by decide +kernel

private def box27031_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram297_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram298_run0 : Option (Grid 12) := box27031_13_gram298_run0Rows.map Grid.ofRows
private theorem box27031_13_gram298_run0_eq : (box27031_13_gram297_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram298_run0 := by decide +kernel

private theorem box27031_13_gram298_run : box27031_13_gram297_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram298_run0 :=
  box27031_13_gram298_run0_eq

def box27031_13_gram298 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram298_checked : box27031_13_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram297_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram298_run (by decide +kernel)

private def box27031_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram297_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_13_gram299_run0 : Option (Grid 12) := box27031_13_gram299_run0Rows.map Grid.ofRows
private theorem box27031_13_gram299_run0_eq : (box27031_13_gram297_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_13_gram299_run0 := by decide +kernel

private theorem box27031_13_gram299_run : box27031_13_gram297_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_13_gram299_run0 :=
  box27031_13_gram299_run0_eq

def box27031_13_gram299 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_13_gram299_checked : box27031_13_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram297_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram299_run (by decide +kernel)

def box27031_13_gram297 : Tree 12 := .split 7 0x42a0423032a0a270a430a410a310 4 7 (-50342003818984) box27031_13_gram298 box27031_13_gram299
private theorem box27031_13_gram297_checked : box27031_13_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram295_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram297_run box27031_13_gram297_left_eq box27031_13_gram297_right_eq box27031_13_gram298_checked box27031_13_gram299_checked

def box27031_13_gram295 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram296 box27031_13_gram297
private theorem box27031_13_gram295_checked : box27031_13_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram287_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram295_run box27031_13_gram295_left_eq box27031_13_gram295_right_eq box27031_13_gram296_checked box27031_13_gram297_checked

def box27031_13_gram287 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box27031_13_gram288 box27031_13_gram295
private theorem box27031_13_gram287_checked : box27031_13_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram286_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram287_run box27031_13_gram287_left_eq box27031_13_gram287_right_eq box27031_13_gram288_checked box27031_13_gram295_checked

private def box27031_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram286_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_13_gram300_run0 : Option (Grid 12) := box27031_13_gram300_run0Rows.map Grid.ofRows
private theorem box27031_13_gram300_run0_eq : (box27031_13_gram286_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_13_gram300_run0 := by decide +kernel

private theorem box27031_13_gram300_run : box27031_13_gram286_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_13_gram300_run0 :=
  box27031_13_gram300_run0_eq

private def box27031_13_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram300_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram300_left : Option (Grid 12) := box27031_13_gram300_leftRows.map Grid.ofRows
private theorem box27031_13_gram300_left_eq : splitChild? row27031Orientation.signs box27031_13_gram300_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram300_left := by decide +kernel

private def box27031_13_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram300_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram300_right : Option (Grid 12) := box27031_13_gram300_rightRows.map Grid.ofRows
private theorem box27031_13_gram300_right_eq : splitChild? row27031Orientation.signs box27031_13_gram300_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram300_right := by decide +kernel

private def box27031_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram300_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_13_gram301_run0 : Option (Grid 12) := box27031_13_gram301_run0Rows.map Grid.ofRows
private theorem box27031_13_gram301_run0_eq : (box27031_13_gram300_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_13_gram301_run0 := by decide +kernel

private theorem box27031_13_gram301_run : box27031_13_gram300_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_13_gram301_run0 :=
  box27031_13_gram301_run0_eq

private def box27031_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram301_run0 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram301_left : Option (Grid 12) := box27031_13_gram301_leftRows.map Grid.ofRows
private theorem box27031_13_gram301_left_eq : splitChild? row27031Orientation.signs box27031_13_gram301_run0 0 0 0 10 (-92535605998725) false = box27031_13_gram301_left := by decide +kernel

private def box27031_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram301_run0 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram301_right : Option (Grid 12) := box27031_13_gram301_rightRows.map Grid.ofRows
private theorem box27031_13_gram301_right_eq : splitChild? row27031Orientation.signs box27031_13_gram301_run0 0 0 0 10 (-92535605998725) true = box27031_13_gram301_right := by decide +kernel

private def box27031_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram301_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310))).map Grid.toRows)
private def box27031_13_gram302_run0 : Option (Grid 12) := box27031_13_gram302_run0Rows.map Grid.ofRows
private theorem box27031_13_gram302_run0_eq : (box27031_13_gram301_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310)) = box27031_13_gram302_run0 := by decide +kernel

private theorem box27031_13_gram302_run : box27031_13_gram301_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310) = box27031_13_gram302_run0 :=
  box27031_13_gram302_run0_eq

private def box27031_13_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram302_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram302_left : Option (Grid 12) := box27031_13_gram302_leftRows.map Grid.ofRows
private theorem box27031_13_gram302_left_eq : splitChild? row27031Orientation.signs box27031_13_gram302_run0 0 0 0 7 (186300274118917) false = box27031_13_gram302_left := by decide +kernel

private def box27031_13_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram302_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram302_right : Option (Grid 12) := box27031_13_gram302_rightRows.map Grid.ofRows
private theorem box27031_13_gram302_right_eq : splitChild? row27031Orientation.signs box27031_13_gram302_run0 0 0 0 7 (186300274118917) true = box27031_13_gram302_right := by decide +kernel

private def box27031_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram302_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a130713021309174a370a270734071407130))).map Grid.toRows)
private def box27031_13_gram303_run0 : Option (Grid 12) := box27031_13_gram303_run0Rows.map Grid.ofRows
private theorem box27031_13_gram303_run0_eq : (box27031_13_gram302_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a130713021309174a370a270734071407130)) = box27031_13_gram303_run0 := by decide +kernel

private theorem box27031_13_gram303_run : box27031_13_gram302_left.bind (run row27031Orientation.signs 17 0x7420429792a1a97142a0a4707140a430a130713021309174a370a270734071407130) = box27031_13_gram303_run0 :=
  box27031_13_gram303_run0_eq

def box27031_13_gram303 : Tree 12 := .close 17 0x7420429792a1a97142a0a4707140a430a130713021309174a370a270734071407130
private theorem box27031_13_gram303_checked : box27031_13_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram302_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram303_run (by decide +kernel)

private def box27031_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram302_right.bind (run row27031Orientation.signs 10 0x4231213032a021a0a1307130a320a27073407320))).map Grid.toRows)
private def box27031_13_gram304_run0 : Option (Grid 12) := box27031_13_gram304_run0Rows.map Grid.ofRows
private theorem box27031_13_gram304_run0_eq : (box27031_13_gram302_right.bind (run row27031Orientation.signs 10 0x4231213032a021a0a1307130a320a27073407320)) = box27031_13_gram304_run0 := by decide +kernel

private theorem box27031_13_gram304_run : box27031_13_gram302_right.bind (run row27031Orientation.signs 10 0x4231213032a021a0a1307130a320a27073407320) = box27031_13_gram304_run0 :=
  box27031_13_gram304_run0_eq

private def box27031_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram304_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram304_left : Option (Grid 12) := box27031_13_gram304_leftRows.map Grid.ofRows
private theorem box27031_13_gram304_left_eq : splitChild? row27031Orientation.signs box27031_13_gram304_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram304_left := by decide +kernel

private def box27031_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram304_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram304_right : Option (Grid 12) := box27031_13_gram304_rightRows.map Grid.ofRows
private theorem box27031_13_gram304_right_eq : splitChild? row27031Orientation.signs box27031_13_gram304_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram304_right := by decide +kernel

private def box27031_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram304_left.bind (run row27031Orientation.signs 7 0x4321214042979231937491747140))).map Grid.toRows)
private def box27031_13_gram305_run0 : Option (Grid 12) := box27031_13_gram305_run0Rows.map Grid.ofRows
private theorem box27031_13_gram305_run0_eq : (box27031_13_gram304_left.bind (run row27031Orientation.signs 7 0x4321214042979231937491747140)) = box27031_13_gram305_run0 := by decide +kernel

private theorem box27031_13_gram305_run : box27031_13_gram304_left.bind (run row27031Orientation.signs 7 0x4321214042979231937491747140) = box27031_13_gram305_run0 :=
  box27031_13_gram305_run0_eq

def box27031_13_gram305 : Tree 12 := .close 7 0x4321214042979231937491747140
private theorem box27031_13_gram305_checked : box27031_13_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram304_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram305_run (by decide +kernel)

private def box27031_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram304_right.bind (run row27031Orientation.signs 18 0xa094a9749072a9429271923142a0a4703240a4204297937492749174a471427073407140))).map Grid.toRows)
private def box27031_13_gram306_run0 : Option (Grid 12) := box27031_13_gram306_run0Rows.map Grid.ofRows
private theorem box27031_13_gram306_run0_eq : (box27031_13_gram304_right.bind (run row27031Orientation.signs 18 0xa094a9749072a9429271923142a0a4703240a4204297937492749174a471427073407140)) = box27031_13_gram306_run0 := by decide +kernel

private theorem box27031_13_gram306_run : box27031_13_gram304_right.bind (run row27031Orientation.signs 18 0xa094a9749072a9429271923142a0a4703240a4204297937492749174a471427073407140) = box27031_13_gram306_run0 :=
  box27031_13_gram306_run0_eq

def box27031_13_gram306 : Tree 12 := .close 18 0xa094a9749072a9429271923142a0a4703240a4204297937492749174a471427073407140
private theorem box27031_13_gram306_checked : box27031_13_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram304_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram306_run (by decide +kernel)

def box27031_13_gram304 : Tree 12 := .split 10 0x4231213032a021a0a1307130a320a27073407320 4 7 (-95661427252296) box27031_13_gram305 box27031_13_gram306
private theorem box27031_13_gram304_checked : box27031_13_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram302_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram304_run box27031_13_gram304_left_eq box27031_13_gram304_right_eq box27031_13_gram305_checked box27031_13_gram306_checked

def box27031_13_gram302 : Tree 12 := .split 4 0x423032a0a270a310 0 7 (186300274118917) box27031_13_gram303 box27031_13_gram304
private theorem box27031_13_gram302_checked : box27031_13_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram301_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram302_run box27031_13_gram302_left_eq box27031_13_gram302_right_eq box27031_13_gram303_checked box27031_13_gram304_checked

private def box27031_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram301_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310))).map Grid.toRows)
private def box27031_13_gram307_run0 : Option (Grid 12) := box27031_13_gram307_run0Rows.map Grid.ofRows
private theorem box27031_13_gram307_run0_eq : (box27031_13_gram301_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310)) = box27031_13_gram307_run0 := by decide +kernel

private theorem box27031_13_gram307_run : box27031_13_gram301_right.bind (run row27031Orientation.signs 6 0x42314230213032a0a270a310) = box27031_13_gram307_run0 :=
  box27031_13_gram307_run0_eq

private def box27031_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram307_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram307_left : Option (Grid 12) := box27031_13_gram307_leftRows.map Grid.ofRows
private theorem box27031_13_gram307_left_eq : splitChild? row27031Orientation.signs box27031_13_gram307_run0 0 0 0 7 (186300274118917) false = box27031_13_gram307_left := by decide +kernel

private def box27031_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram307_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram307_right : Option (Grid 12) := box27031_13_gram307_rightRows.map Grid.ofRows
private theorem box27031_13_gram307_right_eq : splitChild? row27031Orientation.signs box27031_13_gram307_run0 0 0 0 7 (186300274118917) true = box27031_13_gram307_right := by decide +kernel

private def box27031_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram307_left.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a4707140a4307130a370a2707340))).map Grid.toRows)
private def box27031_13_gram308_run0 : Option (Grid 12) := box27031_13_gram308_run0Rows.map Grid.ofRows
private theorem box27031_13_gram308_run0_eq : (box27031_13_gram307_left.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a4707140a4307130a370a2707340)) = box27031_13_gram308_run0 := by decide +kernel

private theorem box27031_13_gram308_run : box27031_13_gram307_left.bind (run row27031Orientation.signs 14 0x429792a1a971a1402140917442a0a4707140a4307130a370a2707340) = box27031_13_gram308_run0 :=
  box27031_13_gram308_run0_eq

def box27031_13_gram308 : Tree 12 := .close 14 0x429792a1a971a1402140917442a0a4707140a4307130a370a2707340
private theorem box27031_13_gram308_checked : box27031_13_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram307_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram308_run (by decide +kernel)

private def box27031_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram307_right.bind (run row27031Orientation.signs 5 0x713070a2a27073407320))).map Grid.toRows)
private def box27031_13_gram309_run0 : Option (Grid 12) := box27031_13_gram309_run0Rows.map Grid.ofRows
private theorem box27031_13_gram309_run0_eq : (box27031_13_gram307_right.bind (run row27031Orientation.signs 5 0x713070a2a27073407320)) = box27031_13_gram309_run0 := by decide +kernel

private theorem box27031_13_gram309_run : box27031_13_gram307_right.bind (run row27031Orientation.signs 5 0x713070a2a27073407320) = box27031_13_gram309_run0 :=
  box27031_13_gram309_run0_eq

private def box27031_13_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram309_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram309_left : Option (Grid 12) := box27031_13_gram309_leftRows.map Grid.ofRows
private theorem box27031_13_gram309_left_eq : splitChild? row27031Orientation.signs box27031_13_gram309_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram309_left := by decide +kernel

private def box27031_13_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram309_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram309_right : Option (Grid 12) := box27031_13_gram309_rightRows.map Grid.ofRows
private theorem box27031_13_gram309_right_eq : splitChild? row27031Orientation.signs box27031_13_gram309_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram309_right := by decide +kernel

private def box27031_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram309_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270))).map Grid.toRows)
private def box27031_13_gram310_run0 : Option (Grid 12) := box27031_13_gram310_run0Rows.map Grid.ofRows
private theorem box27031_13_gram310_run0_eq : (box27031_13_gram309_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270)) = box27031_13_gram310_run0 := by decide +kernel

private theorem box27031_13_gram310_run : box27031_13_gram309_left.bind (run row27031Orientation.signs 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270) = box27031_13_gram310_run0 :=
  box27031_13_gram310_run0_eq

def box27031_13_gram310 : Tree 12 := .close 19 0x421042972143923132a0a3402130a42042979174923132a0a3402130719493749174a4703270
private theorem box27031_13_gram310_checked : box27031_13_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram310_run (by decide +kernel)

private def box27031_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram309_right.bind (run row27031Orientation.signs 4 0x7240429792744270))).map Grid.toRows)
private def box27031_13_gram311_run0 : Option (Grid 12) := box27031_13_gram311_run0Rows.map Grid.ofRows
private theorem box27031_13_gram311_run0_eq : (box27031_13_gram309_right.bind (run row27031Orientation.signs 4 0x7240429792744270)) = box27031_13_gram311_run0 := by decide +kernel

private theorem box27031_13_gram311_run : box27031_13_gram309_right.bind (run row27031Orientation.signs 4 0x7240429792744270) = box27031_13_gram311_run0 :=
  box27031_13_gram311_run0_eq

def box27031_13_gram311 : Tree 12 := .close 4 0x7240429792744270
private theorem box27031_13_gram311_checked : box27031_13_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram309_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram311_run (by decide +kernel)

def box27031_13_gram309 : Tree 12 := .split 5 0x713070a2a27073407320 4 7 (-95661427252296) box27031_13_gram310 box27031_13_gram311
private theorem box27031_13_gram309_checked : box27031_13_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram307_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram309_run box27031_13_gram309_left_eq box27031_13_gram309_right_eq box27031_13_gram310_checked box27031_13_gram311_checked

def box27031_13_gram307 : Tree 12 := .split 6 0x42314230213032a0a270a310 0 7 (186300274118917) box27031_13_gram308 box27031_13_gram309
private theorem box27031_13_gram307_checked : box27031_13_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram301_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram307_run box27031_13_gram307_left_eq box27031_13_gram307_right_eq box27031_13_gram308_checked box27031_13_gram309_checked

def box27031_13_gram301 : Tree 12 := .split 2 0x42977340 0 10 (-92535605998725) box27031_13_gram302 box27031_13_gram307
private theorem box27031_13_gram301_checked : box27031_13_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram300_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram301_run box27031_13_gram301_left_eq box27031_13_gram301_right_eq box27031_13_gram302_checked box27031_13_gram307_checked

private theorem box27031_13_gram312_run : box27031_13_gram300_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram300_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram300_right

private def box27031_13_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram300_right 0 0 0 10 (-92535605998725) false).map Grid.toRows)
private def box27031_13_gram312_left : Option (Grid 12) := box27031_13_gram312_leftRows.map Grid.ofRows
private theorem box27031_13_gram312_left_eq : splitChild? row27031Orientation.signs box27031_13_gram300_right 0 0 0 10 (-92535605998725) false = box27031_13_gram312_left := by decide +kernel

private def box27031_13_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram300_right 0 0 0 10 (-92535605998725) true).map Grid.toRows)
private def box27031_13_gram312_right : Option (Grid 12) := box27031_13_gram312_rightRows.map Grid.ofRows
private theorem box27031_13_gram312_right_eq : splitChild? row27031Orientation.signs box27031_13_gram300_right 0 0 0 10 (-92535605998725) true = box27031_13_gram312_right := by decide +kernel

private def box27031_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram312_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_13_gram313_run0 : Option (Grid 12) := box27031_13_gram313_run0Rows.map Grid.ofRows
private theorem box27031_13_gram313_run0_eq : (box27031_13_gram312_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_13_gram313_run0 := by decide +kernel

private theorem box27031_13_gram313_run : box27031_13_gram312_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_13_gram313_run0 :=
  box27031_13_gram313_run0_eq

private def box27031_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram313_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram313_left : Option (Grid 12) := box27031_13_gram313_leftRows.map Grid.ofRows
private theorem box27031_13_gram313_left_eq : splitChild? row27031Orientation.signs box27031_13_gram313_run0 0 0 0 7 (186300274118917) false = box27031_13_gram313_left := by decide +kernel

private def box27031_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram313_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram313_right : Option (Grid 12) := box27031_13_gram313_rightRows.map Grid.ofRows
private theorem box27031_13_gram313_right_eq : splitChild? row27031Orientation.signs box27031_13_gram313_run0 0 0 0 7 (186300274118917) true = box27031_13_gram313_right := by decide +kernel

private def box27031_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram313_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_13_gram314_run0 : Option (Grid 12) := box27031_13_gram314_run0Rows.map Grid.ofRows
private theorem box27031_13_gram314_run0_eq : (box27031_13_gram313_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_13_gram314_run0 := by decide +kernel

private theorem box27031_13_gram314_run : box27031_13_gram313_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_13_gram314_run0 :=
  box27031_13_gram314_run0_eq

def box27031_13_gram314 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_13_gram314_checked : box27031_13_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram313_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram314_run (by decide +kernel)

private def box27031_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram313_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_13_gram315_run0 : Option (Grid 12) := box27031_13_gram315_run0Rows.map Grid.ofRows
private theorem box27031_13_gram315_run0_eq : (box27031_13_gram313_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320)) = box27031_13_gram315_run0 := by decide +kernel

private theorem box27031_13_gram315_run : box27031_13_gram313_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320) = box27031_13_gram315_run0 :=
  box27031_13_gram315_run0_eq

def box27031_13_gram315 : Tree 12 := .close 11 0x74204297927474a042a0a470a430a370a27073407320
private theorem box27031_13_gram315_checked : box27031_13_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram313_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram315_run (by decide +kernel)

def box27031_13_gram313 : Tree 12 := .split 2 0xa130a410 0 7 (186300274118917) box27031_13_gram314 box27031_13_gram315
private theorem box27031_13_gram313_checked : box27031_13_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram312_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram313_run box27031_13_gram313_left_eq box27031_13_gram313_right_eq box27031_13_gram314_checked box27031_13_gram315_checked

private def box27031_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram312_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_13_gram316_run0 : Option (Grid 12) := box27031_13_gram316_run0Rows.map Grid.ofRows
private theorem box27031_13_gram316_run0_eq : (box27031_13_gram312_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_13_gram316_run0 := by decide +kernel

private theorem box27031_13_gram316_run : box27031_13_gram312_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_13_gram316_run0 :=
  box27031_13_gram316_run0_eq

private def box27031_13_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram316_run0 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram316_left : Option (Grid 12) := box27031_13_gram316_leftRows.map Grid.ofRows
private theorem box27031_13_gram316_left_eq : splitChild? row27031Orientation.signs box27031_13_gram316_run0 0 0 0 7 (186300274118917) false = box27031_13_gram316_left := by decide +kernel

private def box27031_13_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram316_run0 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram316_right : Option (Grid 12) := box27031_13_gram316_rightRows.map Grid.ofRows
private theorem box27031_13_gram316_right_eq : splitChild? row27031Orientation.signs box27031_13_gram316_run0 0 0 0 7 (186300274118917) true = box27031_13_gram316_right := by decide +kernel

private def box27031_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram316_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_13_gram317_run0 : Option (Grid 12) := box27031_13_gram317_run0Rows.map Grid.ofRows
private theorem box27031_13_gram317_run0_eq : (box27031_13_gram316_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_13_gram317_run0 := by decide +kernel

private theorem box27031_13_gram317_run : box27031_13_gram316_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_13_gram317_run0 :=
  box27031_13_gram317_run0_eq

def box27031_13_gram317 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_13_gram317_checked : box27031_13_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram316_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram317_run (by decide +kernel)

private def box27031_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram316_right.bind (run row27031Orientation.signs 8 0x42a0a470a43070a2a370a27073407320))).map Grid.toRows)
private def box27031_13_gram318_run0 : Option (Grid 12) := box27031_13_gram318_run0Rows.map Grid.ofRows
private theorem box27031_13_gram318_run0_eq : (box27031_13_gram316_right.bind (run row27031Orientation.signs 8 0x42a0a470a43070a2a370a27073407320)) = box27031_13_gram318_run0 := by decide +kernel

private theorem box27031_13_gram318_run : box27031_13_gram316_right.bind (run row27031Orientation.signs 8 0x42a0a470a43070a2a370a27073407320) = box27031_13_gram318_run0 :=
  box27031_13_gram318_run0_eq

private def box27031_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram318_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram318_left : Option (Grid 12) := box27031_13_gram318_leftRows.map Grid.ofRows
private theorem box27031_13_gram318_left_eq : splitChild? row27031Orientation.signs box27031_13_gram318_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram318_left := by decide +kernel

private def box27031_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram318_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram318_right : Option (Grid 12) := box27031_13_gram318_rightRows.map Grid.ofRows
private theorem box27031_13_gram318_right_eq : splitChild? row27031Orientation.signs box27031_13_gram318_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram318_right := by decide +kernel

private def box27031_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram318_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_13_gram319_run0 : Option (Grid 12) := box27031_13_gram319_run0Rows.map Grid.ofRows
private theorem box27031_13_gram319_run0_eq : (box27031_13_gram318_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_13_gram319_run0 := by decide +kernel

private theorem box27031_13_gram319_run : box27031_13_gram318_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_13_gram319_run0 :=
  box27031_13_gram319_run0_eq

def box27031_13_gram319 : Tree 12 := .close 2 0x42979274
private theorem box27031_13_gram319_checked : box27031_13_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram318_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram319_run (by decide +kernel)

private def box27031_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram318_right.bind (run row27031Orientation.signs 2 0x74204297))).map Grid.toRows)
private def box27031_13_gram320_run0 : Option (Grid 12) := box27031_13_gram320_run0Rows.map Grid.ofRows
private theorem box27031_13_gram320_run0_eq : (box27031_13_gram318_right.bind (run row27031Orientation.signs 2 0x74204297)) = box27031_13_gram320_run0 := by decide +kernel

private theorem box27031_13_gram320_run : box27031_13_gram318_right.bind (run row27031Orientation.signs 2 0x74204297) = box27031_13_gram320_run0 :=
  box27031_13_gram320_run0_eq

def box27031_13_gram320 : Tree 12 := .close 2 0x74204297
private theorem box27031_13_gram320_checked : box27031_13_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram318_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram320_run (by decide +kernel)

def box27031_13_gram318 : Tree 12 := .split 8 0x42a0a470a43070a2a370a27073407320 4 7 (-50342003818984) box27031_13_gram319 box27031_13_gram320
private theorem box27031_13_gram318_checked : box27031_13_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram316_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram318_run box27031_13_gram318_left_eq box27031_13_gram318_right_eq box27031_13_gram319_checked box27031_13_gram320_checked

def box27031_13_gram316 : Tree 12 := .split 2 0xa130a410 0 7 (186300274118917) box27031_13_gram317 box27031_13_gram318
private theorem box27031_13_gram316_checked : box27031_13_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram312_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram316_run box27031_13_gram316_left_eq box27031_13_gram316_right_eq box27031_13_gram317_checked box27031_13_gram318_checked

def box27031_13_gram312 : Tree 12 := .split 0 0x0 0 10 (-92535605998725) box27031_13_gram313 box27031_13_gram316
private theorem box27031_13_gram312_checked : box27031_13_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram300_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram312_run box27031_13_gram312_left_eq box27031_13_gram312_right_eq box27031_13_gram313_checked box27031_13_gram316_checked

def box27031_13_gram300 : Tree 12 := .split 1 0x7320 4 7 (-73001715535640) box27031_13_gram301 box27031_13_gram312
private theorem box27031_13_gram300_checked : box27031_13_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram286_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram300_run box27031_13_gram300_left_eq box27031_13_gram300_right_eq box27031_13_gram301_checked box27031_13_gram312_checked

def box27031_13_gram286 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box27031_13_gram287 box27031_13_gram300
private theorem box27031_13_gram286_checked : box27031_13_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram285_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram286_run box27031_13_gram286_left_eq box27031_13_gram286_right_eq box27031_13_gram287_checked box27031_13_gram300_checked

private theorem box27031_13_gram321_run : box27031_13_gram285_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram285_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram285_right

private def box27031_13_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram285_right 0 0 0 7 (163640562402261) false).map Grid.toRows)
private def box27031_13_gram321_left : Option (Grid 12) := box27031_13_gram321_leftRows.map Grid.ofRows
private theorem box27031_13_gram321_left_eq : splitChild? row27031Orientation.signs box27031_13_gram285_right 0 0 0 7 (163640562402261) false = box27031_13_gram321_left := by decide +kernel

private def box27031_13_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram285_right 0 0 0 7 (163640562402261) true).map Grid.toRows)
private def box27031_13_gram321_right : Option (Grid 12) := box27031_13_gram321_rightRows.map Grid.ofRows
private theorem box27031_13_gram321_right_eq : splitChild? row27031Orientation.signs box27031_13_gram285_right 0 0 0 7 (163640562402261) true = box27031_13_gram321_right := by decide +kernel

private def box27031_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram321_left.bind (run row27031Orientation.signs 2 0x73407120))).map Grid.toRows)
private def box27031_13_gram322_run0 : Option (Grid 12) := box27031_13_gram322_run0Rows.map Grid.ofRows
private theorem box27031_13_gram322_run0_eq : (box27031_13_gram321_left.bind (run row27031Orientation.signs 2 0x73407120)) = box27031_13_gram322_run0 := by decide +kernel

private theorem box27031_13_gram322_run : box27031_13_gram321_left.bind (run row27031Orientation.signs 2 0x73407120) = box27031_13_gram322_run0 :=
  box27031_13_gram322_run0_eq

private def box27031_13_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram322_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram322_left : Option (Grid 12) := box27031_13_gram322_leftRows.map Grid.ofRows
private theorem box27031_13_gram322_left_eq : splitChild? row27031Orientation.signs box27031_13_gram322_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram322_left := by decide +kernel

private def box27031_13_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram322_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram322_right : Option (Grid 12) := box27031_13_gram322_rightRows.map Grid.ofRows
private theorem box27031_13_gram322_right_eq : splitChild? row27031Orientation.signs box27031_13_gram322_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram322_right := by decide +kernel

private def box27031_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram322_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_13_gram323_run0 : Option (Grid 12) := box27031_13_gram323_run0Rows.map Grid.ofRows
private theorem box27031_13_gram323_run0_eq : (box27031_13_gram322_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_13_gram323_run0 := by decide +kernel

private theorem box27031_13_gram323_run : box27031_13_gram322_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_13_gram323_run0 :=
  box27031_13_gram323_run0_eq

private def box27031_13_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram323_run0 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram323_left : Option (Grid 12) := box27031_13_gram323_leftRows.map Grid.ofRows
private theorem box27031_13_gram323_left_eq : splitChild? row27031Orientation.signs box27031_13_gram323_run0 0 0 0 10 (-45965854063985) false = box27031_13_gram323_left := by decide +kernel

private def box27031_13_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram323_run0 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram323_right : Option (Grid 12) := box27031_13_gram323_rightRows.map Grid.ofRows
private theorem box27031_13_gram323_right_eq : splitChild? row27031Orientation.signs box27031_13_gram323_run0 0 0 0 10 (-45965854063985) true = box27031_13_gram323_right := by decide +kernel

private def box27031_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram323_left.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_13_gram324_run0 : Option (Grid 12) := box27031_13_gram324_run0Rows.map Grid.ofRows
private theorem box27031_13_gram324_run0_eq : (box27031_13_gram323_left.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_13_gram324_run0 := by decide +kernel

private theorem box27031_13_gram324_run : box27031_13_gram323_left.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_13_gram324_run0 :=
  box27031_13_gram324_run0_eq

private def box27031_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram324_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram324_left : Option (Grid 12) := box27031_13_gram324_leftRows.map Grid.ofRows
private theorem box27031_13_gram324_left_eq : splitChild? row27031Orientation.signs box27031_13_gram324_run0 0 0 0 7 (140980850685605) false = box27031_13_gram324_left := by decide +kernel

private def box27031_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram324_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram324_right : Option (Grid 12) := box27031_13_gram324_rightRows.map Grid.ofRows
private theorem box27031_13_gram324_right_eq : splitChild? row27031Orientation.signs box27031_13_gram324_run0 0 0 0 7 (140980850685605) true = box27031_13_gram324_right := by decide +kernel

private def box27031_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram324_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram325_run0 : Option (Grid 12) := box27031_13_gram325_run0Rows.map Grid.ofRows
private theorem box27031_13_gram325_run0_eq : (box27031_13_gram324_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_13_gram325_run0 := by decide +kernel

private theorem box27031_13_gram325_run : box27031_13_gram324_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_13_gram325_run0 :=
  box27031_13_gram325_run0_eq

def box27031_13_gram325 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_13_gram325_checked : box27031_13_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram325_run (by decide +kernel)

private def box27031_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram324_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram326_run0 : Option (Grid 12) := box27031_13_gram326_run0Rows.map Grid.ofRows
private theorem box27031_13_gram326_run0_eq : (box27031_13_gram324_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_13_gram326_run0 := by decide +kernel

private theorem box27031_13_gram326_run : box27031_13_gram324_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_13_gram326_run0 :=
  box27031_13_gram326_run0_eq

def box27031_13_gram326 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_13_gram326_checked : box27031_13_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram324_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram326_run (by decide +kernel)

def box27031_13_gram324 : Tree 12 := .split 2 0xa430a410 0 7 (140980850685605) box27031_13_gram325 box27031_13_gram326
private theorem box27031_13_gram324_checked : box27031_13_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram323_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram324_run box27031_13_gram324_left_eq box27031_13_gram324_right_eq box27031_13_gram325_checked box27031_13_gram326_checked

private def box27031_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram323_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_13_gram327_run0 : Option (Grid 12) := box27031_13_gram327_run0Rows.map Grid.ofRows
private theorem box27031_13_gram327_run0_eq : (box27031_13_gram323_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_13_gram327_run0 := by decide +kernel

private theorem box27031_13_gram327_run : box27031_13_gram323_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_13_gram327_run0 :=
  box27031_13_gram327_run0_eq

private def box27031_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram327_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram327_left : Option (Grid 12) := box27031_13_gram327_leftRows.map Grid.ofRows
private theorem box27031_13_gram327_left_eq : splitChild? row27031Orientation.signs box27031_13_gram327_run0 0 0 0 7 (140980850685605) false = box27031_13_gram327_left := by decide +kernel

private def box27031_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram327_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram327_right : Option (Grid 12) := box27031_13_gram327_rightRows.map Grid.ofRows
private theorem box27031_13_gram327_right_eq : splitChild? row27031Orientation.signs box27031_13_gram327_run0 0 0 0 7 (140980850685605) true = box27031_13_gram327_right := by decide +kernel

private def box27031_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram327_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130))).map Grid.toRows)
private def box27031_13_gram328_run0 : Option (Grid 12) := box27031_13_gram328_run0Rows.map Grid.ofRows
private theorem box27031_13_gram328_run0_eq : (box27031_13_gram327_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130)) = box27031_13_gram328_run0 := by decide +kernel

private theorem box27031_13_gram328_run : box27031_13_gram327_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130) = box27031_13_gram328_run0 :=
  box27031_13_gram328_run0_eq

def box27031_13_gram328 : Tree 12 := .close 11 0x429792a1a97121a0a140917442a0a470a27071407130
private theorem box27031_13_gram328_checked : box27031_13_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram327_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram328_run (by decide +kernel)

private def box27031_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram327_right.bind (run row27031Orientation.signs 8 0x4297927474204297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram329_run0 : Option (Grid 12) := box27031_13_gram329_run0Rows.map Grid.ofRows
private theorem box27031_13_gram329_run0_eq : (box27031_13_gram327_right.bind (run row27031Orientation.signs 8 0x4297927474204297927442a0a470a270)) = box27031_13_gram329_run0 := by decide +kernel

private theorem box27031_13_gram329_run : box27031_13_gram327_right.bind (run row27031Orientation.signs 8 0x4297927474204297927442a0a470a270) = box27031_13_gram329_run0 :=
  box27031_13_gram329_run0_eq

def box27031_13_gram329 : Tree 12 := .close 8 0x4297927474204297927442a0a470a270
private theorem box27031_13_gram329_checked : box27031_13_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram327_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram329_run (by decide +kernel)

def box27031_13_gram327 : Tree 12 := .split 1 0xa430 0 7 (140980850685605) box27031_13_gram328 box27031_13_gram329
private theorem box27031_13_gram327_checked : box27031_13_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram323_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram327_run box27031_13_gram327_left_eq box27031_13_gram327_right_eq box27031_13_gram328_checked box27031_13_gram329_checked

def box27031_13_gram323 : Tree 12 := .split 1 0x7340 0 10 (-45965854063985) box27031_13_gram324 box27031_13_gram327
private theorem box27031_13_gram323_checked : box27031_13_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram322_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram323_run box27031_13_gram323_left_eq box27031_13_gram323_right_eq box27031_13_gram324_checked box27031_13_gram327_checked

private theorem box27031_13_gram330_run : box27031_13_gram322_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram322_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram322_right

private def box27031_13_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram322_right 0 0 0 10 (-45965854063985) false).map Grid.toRows)
private def box27031_13_gram330_left : Option (Grid 12) := box27031_13_gram330_leftRows.map Grid.ofRows
private theorem box27031_13_gram330_left_eq : splitChild? row27031Orientation.signs box27031_13_gram322_right 0 0 0 10 (-45965854063985) false = box27031_13_gram330_left := by decide +kernel

private def box27031_13_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram322_right 0 0 0 10 (-45965854063985) true).map Grid.toRows)
private def box27031_13_gram330_right : Option (Grid 12) := box27031_13_gram330_rightRows.map Grid.ofRows
private theorem box27031_13_gram330_right_eq : splitChild? row27031Orientation.signs box27031_13_gram322_right 0 0 0 10 (-45965854063985) true = box27031_13_gram330_right := by decide +kernel

private def box27031_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram330_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_13_gram331_run0 : Option (Grid 12) := box27031_13_gram331_run0Rows.map Grid.ofRows
private theorem box27031_13_gram331_run0_eq : (box27031_13_gram330_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_13_gram331_run0 := by decide +kernel

private theorem box27031_13_gram331_run : box27031_13_gram330_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_13_gram331_run0 :=
  box27031_13_gram331_run0_eq

private def box27031_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram331_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram331_left : Option (Grid 12) := box27031_13_gram331_leftRows.map Grid.ofRows
private theorem box27031_13_gram331_left_eq : splitChild? row27031Orientation.signs box27031_13_gram331_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram331_left := by decide +kernel

private def box27031_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram331_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram331_right : Option (Grid 12) := box27031_13_gram331_rightRows.map Grid.ofRows
private theorem box27031_13_gram331_right_eq : splitChild? row27031Orientation.signs box27031_13_gram331_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram331_right := by decide +kernel

private def box27031_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram331_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_13_gram332_run0 : Option (Grid 12) := box27031_13_gram332_run0Rows.map Grid.ofRows
private theorem box27031_13_gram332_run0_eq : (box27031_13_gram331_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_13_gram332_run0 := by decide +kernel

private theorem box27031_13_gram332_run : box27031_13_gram331_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_13_gram332_run0 :=
  box27031_13_gram332_run0_eq

private def box27031_13_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram332_run0 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram332_left : Option (Grid 12) := box27031_13_gram332_leftRows.map Grid.ofRows
private theorem box27031_13_gram332_left_eq : splitChild? row27031Orientation.signs box27031_13_gram332_run0 0 0 0 7 (140980850685605) false = box27031_13_gram332_left := by decide +kernel

private def box27031_13_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram332_run0 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram332_right : Option (Grid 12) := box27031_13_gram332_rightRows.map Grid.ofRows
private theorem box27031_13_gram332_right_eq : splitChild? row27031Orientation.signs box27031_13_gram332_run0 0 0 0 7 (140980850685605) true = box27031_13_gram332_right := by decide +kernel

private def box27031_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram332_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270))).map Grid.toRows)
private def box27031_13_gram333_run0 : Option (Grid 12) := box27031_13_gram333_run0Rows.map Grid.ofRows
private theorem box27031_13_gram333_run0_eq : (box27031_13_gram332_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270)) = box27031_13_gram333_run0 := by decide +kernel

private theorem box27031_13_gram333_run : box27031_13_gram332_left.bind (run row27031Orientation.signs 7 0xa294a974927474a042a0a470a270) = box27031_13_gram333_run0 :=
  box27031_13_gram333_run0_eq

def box27031_13_gram333 : Tree 12 := .close 7 0xa294a974927474a042a0a470a270
private theorem box27031_13_gram333_checked : box27031_13_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram332_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram333_run (by decide +kernel)

private def box27031_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram332_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram334_run0 : Option (Grid 12) := box27031_13_gram334_run0Rows.map Grid.ofRows
private theorem box27031_13_gram334_run0_eq : (box27031_13_gram332_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_13_gram334_run0 := by decide +kernel

private theorem box27031_13_gram334_run : box27031_13_gram332_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_13_gram334_run0 :=
  box27031_13_gram334_run0_eq

def box27031_13_gram334 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_13_gram334_checked : box27031_13_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram332_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram334_run (by decide +kernel)

def box27031_13_gram332 : Tree 12 := .split 1 0x4297 0 7 (140980850685605) box27031_13_gram333 box27031_13_gram334
private theorem box27031_13_gram332_checked : box27031_13_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram331_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram332_run box27031_13_gram332_left_eq box27031_13_gram332_right_eq box27031_13_gram333_checked box27031_13_gram334_checked

private def box27031_13_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram331_right.bind (run row27031Orientation.signs 14 0x4297927474a042a0a470a270a41070a4a074a4717140713073417140))).map Grid.toRows)
private def box27031_13_gram335_run0 : Option (Grid 12) := box27031_13_gram335_run0Rows.map Grid.ofRows
private theorem box27031_13_gram335_run0_eq : (box27031_13_gram331_right.bind (run row27031Orientation.signs 14 0x4297927474a042a0a470a270a41070a4a074a4717140713073417140)) = box27031_13_gram335_run0 := by decide +kernel

private theorem box27031_13_gram335_run : box27031_13_gram331_right.bind (run row27031Orientation.signs 14 0x4297927474a042a0a470a270a41070a4a074a4717140713073417140) = box27031_13_gram335_run0 :=
  box27031_13_gram335_run0_eq

def box27031_13_gram335 : Tree 12 := .close 14 0x4297927474a042a0a470a270a41070a4a074a4717140713073417140
private theorem box27031_13_gram335_checked : box27031_13_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram331_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram335_run (by decide +kernel)

def box27031_13_gram331 : Tree 12 := .split 3 0xa430a130a410 4 7 (-50342003818984) box27031_13_gram332 box27031_13_gram335
private theorem box27031_13_gram331_checked : box27031_13_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram330_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram331_run box27031_13_gram331_left_eq box27031_13_gram331_right_eq box27031_13_gram332_checked box27031_13_gram335_checked

private def box27031_13_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram330_right.bind (run row27031Orientation.signs 6 0x80a3a270a430a130a410a310))).map Grid.toRows)
private def box27031_13_gram336_run0 : Option (Grid 12) := box27031_13_gram336_run0Rows.map Grid.ofRows
private theorem box27031_13_gram336_run0_eq : (box27031_13_gram330_right.bind (run row27031Orientation.signs 6 0x80a3a270a430a130a410a310)) = box27031_13_gram336_run0 := by decide +kernel

private theorem box27031_13_gram336_run : box27031_13_gram330_right.bind (run row27031Orientation.signs 6 0x80a3a270a430a130a410a310) = box27031_13_gram336_run0 :=
  box27031_13_gram336_run0_eq

private def box27031_13_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram336_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram336_left : Option (Grid 12) := box27031_13_gram336_leftRows.map Grid.ofRows
private theorem box27031_13_gram336_left_eq : splitChild? row27031Orientation.signs box27031_13_gram336_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram336_left := by decide +kernel

private def box27031_13_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram336_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram336_right : Option (Grid 12) := box27031_13_gram336_rightRows.map Grid.ofRows
private theorem box27031_13_gram336_right_eq : splitChild? row27031Orientation.signs box27031_13_gram336_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram336_right := by decide +kernel

private theorem box27031_13_gram337_run : box27031_13_gram336_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram336_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram336_left

private def box27031_13_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram336_left 0 0 0 7 (140980850685605) false).map Grid.toRows)
private def box27031_13_gram337_left : Option (Grid 12) := box27031_13_gram337_leftRows.map Grid.ofRows
private theorem box27031_13_gram337_left_eq : splitChild? row27031Orientation.signs box27031_13_gram336_left 0 0 0 7 (140980850685605) false = box27031_13_gram337_left := by decide +kernel

private def box27031_13_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram336_left 0 0 0 7 (140980850685605) true).map Grid.toRows)
private def box27031_13_gram337_right : Option (Grid 12) := box27031_13_gram337_rightRows.map Grid.ofRows
private theorem box27031_13_gram337_right_eq : splitChild? row27031Orientation.signs box27031_13_gram336_left 0 0 0 7 (140980850685605) true = box27031_13_gram337_right := by decide +kernel

private def box27031_13_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram337_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram338_run0 : Option (Grid 12) := box27031_13_gram338_run0Rows.map Grid.ofRows
private theorem box27031_13_gram338_run0_eq : (box27031_13_gram337_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_13_gram338_run0 := by decide +kernel

private theorem box27031_13_gram338_run : box27031_13_gram337_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_13_gram338_run0 :=
  box27031_13_gram338_run0_eq

def box27031_13_gram338 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_13_gram338_checked : box27031_13_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram337_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram338_run (by decide +kernel)

private def box27031_13_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram337_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_13_gram339_run0 : Option (Grid 12) := box27031_13_gram339_run0Rows.map Grid.ofRows
private theorem box27031_13_gram339_run0_eq : (box27031_13_gram337_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_13_gram339_run0 := by decide +kernel

private theorem box27031_13_gram339_run : box27031_13_gram337_right.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_13_gram339_run0 :=
  box27031_13_gram339_run0_eq

def box27031_13_gram339 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_13_gram339_checked : box27031_13_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram337_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram339_run (by decide +kernel)

def box27031_13_gram337 : Tree 12 := .split 0 0x0 0 7 (140980850685605) box27031_13_gram338 box27031_13_gram339
private theorem box27031_13_gram337_checked : box27031_13_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram336_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram337_run box27031_13_gram337_left_eq box27031_13_gram337_right_eq box27031_13_gram338_checked box27031_13_gram339_checked

private def box27031_13_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram336_right.bind (run row27031Orientation.signs 32 0x80748493704287a1934174a0a48091809840a140714070a4987481438043907284a0a480a470927490748043704284a042a0a4709174a471847171407130429773417140))).map Grid.toRows)
private def box27031_13_gram340_run0 : Option (Grid 12) := box27031_13_gram340_run0Rows.map Grid.ofRows
private theorem box27031_13_gram340_run0_eq : (box27031_13_gram336_right.bind (run row27031Orientation.signs 32 0x80748493704287a1934174a0a48091809840a140714070a4987481438043907284a0a480a470927490748043704284a042a0a4709174a471847171407130429773417140)) = box27031_13_gram340_run0 := by decide +kernel

private def box27031_13_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram340_run0.bind (run row27031Orientation.signs 2 0x80748493))).map Grid.toRows)
private def box27031_13_gram340_run32 : Option (Grid 12) := box27031_13_gram340_run32Rows.map Grid.ofRows
private theorem box27031_13_gram340_run32_eq : (box27031_13_gram340_run0.bind (run row27031Orientation.signs 2 0x80748493)) = box27031_13_gram340_run32 := by decide +kernel

private theorem box27031_13_gram340_run : box27031_13_gram336_right.bind (run row27031Orientation.signs 34 0x80748493704287a1934174a0a48091809840a140714070a4987481438043907284a0a480a470927490748043704284a042a0a4709174a471847171407130429773417140) = box27031_13_gram340_run32 :=
  run_from_eq row27031Orientation.signs 32 2 0x80748493704287a1934174a0a48091809840a140714070a4987481438043907284a0a480a470927490748043704284a042a0a4709174a471847171407130429773417140 box27031_13_gram340_run0_eq (box27031_13_gram340_run32_eq)

def box27031_13_gram340 : Tree 12 := .close 34 0x80748493704287a1934174a0a48091809840a140714070a4987481438043907284a0a480a470927490748043704284a042a0a4709174a471847171407130429773417140
private theorem box27031_13_gram340_checked : box27031_13_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram336_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram340_run (by decide +kernel)

def box27031_13_gram336 : Tree 12 := .split 6 0x80a3a270a430a130a410a310 4 7 (-50342003818984) box27031_13_gram337 box27031_13_gram340
private theorem box27031_13_gram336_checked : box27031_13_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram330_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram336_run box27031_13_gram336_left_eq box27031_13_gram336_right_eq box27031_13_gram337_checked box27031_13_gram340_checked

def box27031_13_gram330 : Tree 12 := .split 0 0x0 0 10 (-45965854063985) box27031_13_gram331 box27031_13_gram336
private theorem box27031_13_gram330_checked : box27031_13_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram322_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram330_run box27031_13_gram330_left_eq box27031_13_gram330_right_eq box27031_13_gram331_checked box27031_13_gram336_checked

def box27031_13_gram322 : Tree 12 := .split 2 0x73407120 4 7 (-73001715535640) box27031_13_gram323 box27031_13_gram330
private theorem box27031_13_gram322_checked : box27031_13_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram321_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram322_run box27031_13_gram322_left_eq box27031_13_gram322_right_eq box27031_13_gram323_checked box27031_13_gram330_checked

private def box27031_13_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram321_right.bind (run row27031Orientation.signs 2 0xa0727320))).map Grid.toRows)
private def box27031_13_gram341_run0 : Option (Grid 12) := box27031_13_gram341_run0Rows.map Grid.ofRows
private theorem box27031_13_gram341_run0_eq : (box27031_13_gram321_right.bind (run row27031Orientation.signs 2 0xa0727320)) = box27031_13_gram341_run0 := by decide +kernel

private theorem box27031_13_gram341_run : box27031_13_gram321_right.bind (run row27031Orientation.signs 2 0xa0727320) = box27031_13_gram341_run0 :=
  box27031_13_gram341_run0_eq

private def box27031_13_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_run0 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27031_13_gram341_left : Option (Grid 12) := box27031_13_gram341_leftRows.map Grid.ofRows
private theorem box27031_13_gram341_left_eq : splitChild? row27031Orientation.signs box27031_13_gram341_run0 0 0 4 7 (-73001715535640) false = box27031_13_gram341_left := by decide +kernel

private def box27031_13_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_run0 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27031_13_gram341_right : Option (Grid 12) := box27031_13_gram341_rightRows.map Grid.ofRows
private theorem box27031_13_gram341_right_eq : splitChild? row27031Orientation.signs box27031_13_gram341_run0 0 0 4 7 (-73001715535640) true = box27031_13_gram341_right := by decide +kernel

private theorem box27031_13_gram342_run : box27031_13_gram341_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram341_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram341_left

private def box27031_13_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_left 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram342_left : Option (Grid 12) := box27031_13_gram342_leftRows.map Grid.ofRows
private theorem box27031_13_gram342_left_eq : splitChild? row27031Orientation.signs box27031_13_gram341_left 0 0 0 7 (186300274118917) false = box27031_13_gram342_left := by decide +kernel

private def box27031_13_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_left 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram342_right : Option (Grid 12) := box27031_13_gram342_rightRows.map Grid.ofRows
private theorem box27031_13_gram342_right_eq : splitChild? row27031Orientation.signs box27031_13_gram341_left 0 0 0 7 (186300274118917) true = box27031_13_gram342_right := by decide +kernel

private def box27031_13_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram342_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340))).map Grid.toRows)
private def box27031_13_gram343_run0 : Option (Grid 12) := box27031_13_gram343_run0Rows.map Grid.ofRows
private theorem box27031_13_gram343_run0_eq : (box27031_13_gram342_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340)) = box27031_13_gram343_run0 := by decide +kernel

private theorem box27031_13_gram343_run : box27031_13_gram342_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340) = box27031_13_gram343_run0 :=
  box27031_13_gram343_run0_eq

private def box27031_13_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram343_run0 0 0 4 7 (-95661427252296) false).map Grid.toRows)
private def box27031_13_gram343_left : Option (Grid 12) := box27031_13_gram343_leftRows.map Grid.ofRows
private theorem box27031_13_gram343_left_eq : splitChild? row27031Orientation.signs box27031_13_gram343_run0 0 0 4 7 (-95661427252296) false = box27031_13_gram343_left := by decide +kernel

private def box27031_13_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram343_run0 0 0 4 7 (-95661427252296) true).map Grid.toRows)
private def box27031_13_gram343_right : Option (Grid 12) := box27031_13_gram343_rightRows.map Grid.ofRows
private theorem box27031_13_gram343_right_eq : splitChild? row27031Orientation.signs box27031_13_gram343_run0 0 0 4 7 (-95661427252296) true = box27031_13_gram343_right := by decide +kernel

private def box27031_13_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram343_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340))).map Grid.toRows)
private def box27031_13_gram344_run0 : Option (Grid 12) := box27031_13_gram344_run0Rows.map Grid.ofRows
private theorem box27031_13_gram344_run0_eq : (box27031_13_gram343_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340)) = box27031_13_gram344_run0 := by decide +kernel

private theorem box27031_13_gram344_run : box27031_13_gram343_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340) = box27031_13_gram344_run0 :=
  box27031_13_gram344_run0_eq

def box27031_13_gram344 : Tree 12 := .close 9 0x742042979231213093749174427032707340
private theorem box27031_13_gram344_checked : box27031_13_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram343_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram344_run (by decide +kernel)

private def box27031_13_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram343_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_13_gram345_run0 : Option (Grid 12) := box27031_13_gram345_run0Rows.map Grid.ofRows
private theorem box27031_13_gram345_run0_eq : (box27031_13_gram343_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_13_gram345_run0 := by decide +kernel

private theorem box27031_13_gram345_run : box27031_13_gram343_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_13_gram345_run0 :=
  box27031_13_gram345_run0_eq

def box27031_13_gram345 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_13_gram345_checked : box27031_13_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram343_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram345_run (by decide +kernel)

def box27031_13_gram343 : Tree 12 := .split 7 0x42a0a270a4304230713032707340 4 7 (-95661427252296) box27031_13_gram344 box27031_13_gram345
private theorem box27031_13_gram343_checked : box27031_13_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram342_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram343_run box27031_13_gram343_left_eq box27031_13_gram343_right_eq box27031_13_gram344_checked box27031_13_gram345_checked

private def box27031_13_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram342_right.bind (run row27031Orientation.signs 32 0x907470a2749290729271923174a042a032a021a0a470a270a340714021407130a4207420429793749274917470a2a07242a0a470a27073407140a430713070a2a072a270734070a2a072a270))).map Grid.toRows)
private def box27031_13_gram346_run0 : Option (Grid 12) := box27031_13_gram346_run0Rows.map Grid.ofRows
private theorem box27031_13_gram346_run0_eq : (box27031_13_gram342_right.bind (run row27031Orientation.signs 32 0x907470a2749290729271923174a042a032a021a0a470a270a340714021407130a4207420429793749274917470a2a07242a0a470a27073407140a430713070a2a072a270734070a2a072a270)) = box27031_13_gram346_run0 := by decide +kernel

private def box27031_13_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram346_run0.bind (run row27031Orientation.signs 6 0x907470a27492907292719231))).map Grid.toRows)
private def box27031_13_gram346_run32 : Option (Grid 12) := box27031_13_gram346_run32Rows.map Grid.ofRows
private theorem box27031_13_gram346_run32_eq : (box27031_13_gram346_run0.bind (run row27031Orientation.signs 6 0x907470a27492907292719231)) = box27031_13_gram346_run32 := by decide +kernel

private theorem box27031_13_gram346_run : box27031_13_gram342_right.bind (run row27031Orientation.signs 38 0x907470a2749290729271923174a042a032a021a0a470a270a340714021407130a4207420429793749274917470a2a07242a0a470a27073407140a430713070a2a072a270734070a2a072a270) = box27031_13_gram346_run32 :=
  run_from_eq row27031Orientation.signs 32 6 0x907470a2749290729271923174a042a032a021a0a470a270a340714021407130a4207420429793749274917470a2a07242a0a470a27073407140a430713070a2a072a270734070a2a072a270 box27031_13_gram346_run0_eq (box27031_13_gram346_run32_eq)

def box27031_13_gram346 : Tree 12 := .close 38 0x907470a2749290729271923174a042a032a021a0a470a270a340714021407130a4207420429793749274917470a2a07242a0a470a27073407140a430713070a2a072a270734070a2a072a270
private theorem box27031_13_gram346_checked : box27031_13_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram342_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram346_run (by decide +kernel)

def box27031_13_gram342 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box27031_13_gram343 box27031_13_gram346
private theorem box27031_13_gram342_checked : box27031_13_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram341_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram342_run box27031_13_gram342_left_eq box27031_13_gram342_right_eq box27031_13_gram343_checked box27031_13_gram346_checked

private theorem box27031_13_gram347_run : box27031_13_gram341_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram341_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram341_right

private def box27031_13_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_right 0 0 0 7 (186300274118917) false).map Grid.toRows)
private def box27031_13_gram347_left : Option (Grid 12) := box27031_13_gram347_leftRows.map Grid.ofRows
private theorem box27031_13_gram347_left_eq : splitChild? row27031Orientation.signs box27031_13_gram341_right 0 0 0 7 (186300274118917) false = box27031_13_gram347_left := by decide +kernel

private def box27031_13_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram341_right 0 0 0 7 (186300274118917) true).map Grid.toRows)
private def box27031_13_gram347_right : Option (Grid 12) := box27031_13_gram347_rightRows.map Grid.ofRows
private theorem box27031_13_gram347_right_eq : splitChild? row27031Orientation.signs box27031_13_gram341_right 0 0 0 7 (186300274118917) true = box27031_13_gram347_right := by decide +kernel

private def box27031_13_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_13_gram348_run0 : Option (Grid 12) := box27031_13_gram348_run0Rows.map Grid.ofRows
private theorem box27031_13_gram348_run0_eq : (box27031_13_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_13_gram348_run0 := by decide +kernel

private theorem box27031_13_gram348_run : box27031_13_gram347_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_13_gram348_run0 :=
  box27031_13_gram348_run0_eq

private def box27031_13_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram348_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27031_13_gram348_left : Option (Grid 12) := box27031_13_gram348_leftRows.map Grid.ofRows
private theorem box27031_13_gram348_left_eq : splitChild? row27031Orientation.signs box27031_13_gram348_run0 0 0 4 7 (-50342003818984) false = box27031_13_gram348_left := by decide +kernel

private def box27031_13_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram348_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27031_13_gram348_right : Option (Grid 12) := box27031_13_gram348_rightRows.map Grid.ofRows
private theorem box27031_13_gram348_right_eq : splitChild? row27031Orientation.signs box27031_13_gram348_run0 0 0 4 7 (-50342003818984) true = box27031_13_gram348_right := by decide +kernel

private def box27031_13_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_13_gram349_run0 : Option (Grid 12) := box27031_13_gram349_run0Rows.map Grid.ofRows
private theorem box27031_13_gram349_run0_eq : (box27031_13_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_13_gram349_run0 := by decide +kernel

private theorem box27031_13_gram349_run : box27031_13_gram348_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_13_gram349_run0 :=
  box27031_13_gram349_run0_eq

def box27031_13_gram349 : Tree 12 := .close 3 0x429792744270
private theorem box27031_13_gram349_checked : box27031_13_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram348_left = true :=
  Tree.checkToFrom_close_eq box27031_13_gram349_run (by decide +kernel)

private def box27031_13_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram348_right.bind (run row27031Orientation.signs 3 0x742042974270))).map Grid.toRows)
private def box27031_13_gram350_run0 : Option (Grid 12) := box27031_13_gram350_run0Rows.map Grid.ofRows
private theorem box27031_13_gram350_run0_eq : (box27031_13_gram348_right.bind (run row27031Orientation.signs 3 0x742042974270)) = box27031_13_gram350_run0 := by decide +kernel

private theorem box27031_13_gram350_run : box27031_13_gram348_right.bind (run row27031Orientation.signs 3 0x742042974270) = box27031_13_gram350_run0 :=
  box27031_13_gram350_run0_eq

def box27031_13_gram350 : Tree 12 := .close 3 0x742042974270
private theorem box27031_13_gram350_checked : box27031_13_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram348_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram350_run (by decide +kernel)

def box27031_13_gram348 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-50342003818984) box27031_13_gram349 box27031_13_gram350
private theorem box27031_13_gram348_checked : box27031_13_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram347_left = true :=
  Tree.checkToFrom_split_eq box27031_13_gram348_run box27031_13_gram348_left_eq box27031_13_gram348_right_eq box27031_13_gram349_checked box27031_13_gram350_checked

private def box27031_13_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram347_right.bind (run row27031Orientation.signs 19 0x429774a0a410927470a2a07242a0a470a270a43070a2a372a072a270a072a270327073407320))).map Grid.toRows)
private def box27031_13_gram351_run0 : Option (Grid 12) := box27031_13_gram351_run0Rows.map Grid.ofRows
private theorem box27031_13_gram351_run0_eq : (box27031_13_gram347_right.bind (run row27031Orientation.signs 19 0x429774a0a410927470a2a07242a0a470a270a43070a2a372a072a270a072a270327073407320)) = box27031_13_gram351_run0 := by decide +kernel

private theorem box27031_13_gram351_run : box27031_13_gram347_right.bind (run row27031Orientation.signs 19 0x429774a0a410927470a2a07242a0a470a270a43070a2a372a072a270a072a270327073407320) = box27031_13_gram351_run0 :=
  box27031_13_gram351_run0_eq

def box27031_13_gram351 : Tree 12 := .close 19 0x429774a0a410927470a2a07242a0a470a270a43070a2a372a072a270a072a270327073407320
private theorem box27031_13_gram351_checked : box27031_13_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram347_right = true :=
  Tree.checkToFrom_close_eq box27031_13_gram351_run (by decide +kernel)

def box27031_13_gram347 : Tree 12 := .split 0 0x0 0 7 (186300274118917) box27031_13_gram348 box27031_13_gram351
private theorem box27031_13_gram347_checked : box27031_13_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram341_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram347_run box27031_13_gram347_left_eq box27031_13_gram347_right_eq box27031_13_gram348_checked box27031_13_gram351_checked

def box27031_13_gram341 : Tree 12 := .split 2 0xa0727320 4 7 (-73001715535640) box27031_13_gram342 box27031_13_gram347
private theorem box27031_13_gram341_checked : box27031_13_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram321_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram341_run box27031_13_gram341_left_eq box27031_13_gram341_right_eq box27031_13_gram342_checked box27031_13_gram347_checked

def box27031_13_gram321 : Tree 12 := .split 0 0x0 0 7 (163640562402261) box27031_13_gram322 box27031_13_gram341
private theorem box27031_13_gram321_checked : box27031_13_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram285_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram321_run box27031_13_gram321_left_eq box27031_13_gram321_right_eq box27031_13_gram322_checked box27031_13_gram341_checked

def box27031_13_gram285 : Tree 12 := .split 0 0x0 0 10 (-69250730031355) box27031_13_gram286 box27031_13_gram321
theorem box27031_13_gram285_checked : box27031_13_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_13_gram207_right = true :=
  Tree.checkToFrom_split_eq box27031_13_gram285_run box27031_13_gram285_left_eq box27031_13_gram285_right_eq box27031_13_gram286_checked box27031_13_gram321_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
