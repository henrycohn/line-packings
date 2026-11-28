module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box07.Bounds

/-! # Gram checks for row 27031 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_7_gram285_run : box27031_7_gram211_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram211_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram211_right

private def box27031_7_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram211_right 0 0 0 10 (-65142783726486) false).map Grid.toRows)
private def box27031_7_gram285_left : Option (Grid 12) := box27031_7_gram285_leftRows.map Grid.ofRows
private theorem box27031_7_gram285_left_eq : splitChild? row27031Orientation.signs box27031_7_gram211_right 0 0 0 10 (-65142783726486) false = box27031_7_gram285_left := by decide +kernel

private def box27031_7_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram211_right 0 0 0 10 (-65142783726486) true).map Grid.toRows)
private def box27031_7_gram285_right : Option (Grid 12) := box27031_7_gram285_rightRows.map Grid.ofRows
private theorem box27031_7_gram285_right_eq : splitChild? row27031Orientation.signs box27031_7_gram211_right 0 0 0 10 (-65142783726486) true = box27031_7_gram285_right := by decide +kernel

private theorem box27031_7_gram286_run : box27031_7_gram285_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram285_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram285_left

private def box27031_7_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram285_left 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram286_left : Option (Grid 12) := box27031_7_gram286_leftRows.map Grid.ofRows
private theorem box27031_7_gram286_left_eq : splitChild? row27031Orientation.signs box27031_7_gram285_left 0 0 0 7 (160344178163677) false = box27031_7_gram286_left := by decide +kernel

private def box27031_7_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram285_left 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram286_right : Option (Grid 12) := box27031_7_gram286_rightRows.map Grid.ofRows
private theorem box27031_7_gram286_right_eq : splitChild? row27031Orientation.signs box27031_7_gram285_left 0 0 0 7 (160344178163677) true = box27031_7_gram286_right := by decide +kernel

private theorem box27031_7_gram287_run : box27031_7_gram286_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram286_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram286_left

private def box27031_7_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram286_left 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram287_left : Option (Grid 12) := box27031_7_gram287_leftRows.map Grid.ofRows
private theorem box27031_7_gram287_left_eq : splitChild? row27031Orientation.signs box27031_7_gram286_left 0 0 4 7 (-67545793703079) false = box27031_7_gram287_left := by decide +kernel

private def box27031_7_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram286_left 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram287_right : Option (Grid 12) := box27031_7_gram287_rightRows.map Grid.ofRows
private theorem box27031_7_gram287_right_eq : splitChild? row27031Orientation.signs box27031_7_gram286_left 0 0 4 7 (-67545793703079) true = box27031_7_gram287_right := by decide +kernel

private def box27031_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram287_left.bind (run row27031Orientation.signs 2 0x42977340))).map Grid.toRows)
private def box27031_7_gram288_run0 : Option (Grid 12) := box27031_7_gram288_run0Rows.map Grid.ofRows
private theorem box27031_7_gram288_run0_eq : (box27031_7_gram287_left.bind (run row27031Orientation.signs 2 0x42977340)) = box27031_7_gram288_run0 := by decide +kernel

private theorem box27031_7_gram288_run : box27031_7_gram287_left.bind (run row27031Orientation.signs 2 0x42977340) = box27031_7_gram288_run0 :=
  box27031_7_gram288_run0_eq

private def box27031_7_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram288_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram288_left : Option (Grid 12) := box27031_7_gram288_leftRows.map Grid.ofRows
private theorem box27031_7_gram288_left_eq : splitChild? row27031Orientation.signs box27031_7_gram288_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram288_left := by decide +kernel

private def box27031_7_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram288_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram288_right : Option (Grid 12) := box27031_7_gram288_rightRows.map Grid.ofRows
private theorem box27031_7_gram288_right_eq : splitChild? row27031Orientation.signs box27031_7_gram288_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram288_right := by decide +kernel

private def box27031_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram288_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_7_gram289_run0 : Option (Grid 12) := box27031_7_gram289_run0Rows.map Grid.ofRows
private theorem box27031_7_gram289_run0_eq : (box27031_7_gram288_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_7_gram289_run0 := by decide +kernel

private theorem box27031_7_gram289_run : box27031_7_gram288_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_7_gram289_run0 :=
  box27031_7_gram289_run0_eq

private def box27031_7_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram289_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram289_left : Option (Grid 12) := box27031_7_gram289_leftRows.map Grid.ofRows
private theorem box27031_7_gram289_left_eq : splitChild? row27031Orientation.signs box27031_7_gram289_run0 0 0 0 7 (137144582048527) false = box27031_7_gram289_left := by decide +kernel

private def box27031_7_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram289_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram289_right : Option (Grid 12) := box27031_7_gram289_rightRows.map Grid.ofRows
private theorem box27031_7_gram289_right_eq : splitChild? row27031Orientation.signs box27031_7_gram289_run0 0 0 0 7 (137144582048527) true = box27031_7_gram289_right := by decide +kernel

private def box27031_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram289_left.bind (run row27031Orientation.signs 4 0xa074a47171407130))).map Grid.toRows)
private def box27031_7_gram290_run0 : Option (Grid 12) := box27031_7_gram290_run0Rows.map Grid.ofRows
private theorem box27031_7_gram290_run0_eq : (box27031_7_gram289_left.bind (run row27031Orientation.signs 4 0xa074a47171407130)) = box27031_7_gram290_run0 := by decide +kernel

private theorem box27031_7_gram290_run : box27031_7_gram289_left.bind (run row27031Orientation.signs 4 0xa074a47171407130) = box27031_7_gram290_run0 :=
  box27031_7_gram290_run0_eq

def box27031_7_gram290 : Tree 12 := .close 4 0xa074a47171407130
private theorem box27031_7_gram290_checked : box27031_7_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram289_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram290_run (by decide +kernel)

private def box27031_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram289_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_7_gram291_run0 : Option (Grid 12) := box27031_7_gram291_run0Rows.map Grid.ofRows
private theorem box27031_7_gram291_run0_eq : (box27031_7_gram289_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320)) = box27031_7_gram291_run0 := by decide +kernel

private theorem box27031_7_gram291_run : box27031_7_gram289_right.bind (run row27031Orientation.signs 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320) = box27031_7_gram291_run0 :=
  box27031_7_gram291_run0_eq

def box27031_7_gram291 : Tree 12 := .close 16 0xa094a974907292a1a97174a0a470a14021309174a47132a0a270714071307320
private theorem box27031_7_gram291_checked : box27031_7_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram289_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram291_run (by decide +kernel)

def box27031_7_gram289 : Tree 12 := .split 2 0xa130a410 0 7 (137144582048527) box27031_7_gram290 box27031_7_gram291
private theorem box27031_7_gram289_checked : box27031_7_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram288_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram289_run box27031_7_gram289_left_eq box27031_7_gram289_right_eq box27031_7_gram290_checked box27031_7_gram291_checked

private def box27031_7_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram288_right.bind (run row27031Orientation.signs 8 0x42a0423032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_7_gram292_run0 : Option (Grid 12) := box27031_7_gram292_run0Rows.map Grid.ofRows
private theorem box27031_7_gram292_run0_eq : (box27031_7_gram288_right.bind (run row27031Orientation.signs 8 0x42a0423032a0a270a430a130a410a310)) = box27031_7_gram292_run0 := by decide +kernel

private theorem box27031_7_gram292_run : box27031_7_gram288_right.bind (run row27031Orientation.signs 8 0x42a0423032a0a270a430a130a410a310) = box27031_7_gram292_run0 :=
  box27031_7_gram292_run0_eq

private def box27031_7_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram292_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram292_left : Option (Grid 12) := box27031_7_gram292_leftRows.map Grid.ofRows
private theorem box27031_7_gram292_left_eq : splitChild? row27031Orientation.signs box27031_7_gram292_run0 0 0 0 7 (137144582048527) false = box27031_7_gram292_left := by decide +kernel

private def box27031_7_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram292_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram292_right : Option (Grid 12) := box27031_7_gram292_rightRows.map Grid.ofRows
private theorem box27031_7_gram292_right_eq : splitChild? row27031Orientation.signs box27031_7_gram292_run0 0 0 0 7 (137144582048527) true = box27031_7_gram292_right := by decide +kernel

private def box27031_7_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram292_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97174a0a470a14021407420429792749174a471a270427071407130))).map Grid.toRows)
private def box27031_7_gram293_run0 : Option (Grid 12) := box27031_7_gram293_run0Rows.map Grid.ofRows
private theorem box27031_7_gram293_run0_eq : (box27031_7_gram292_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97174a0a470a14021407420429792749174a471a270427071407130)) = box27031_7_gram293_run0 := by decide +kernel

private theorem box27031_7_gram293_run : box27031_7_gram292_left.bind (run row27031Orientation.signs 19 0xa094a9749074907292a1a97174a0a470a14021407420429792749174a471a270427071407130) = box27031_7_gram293_run0 :=
  box27031_7_gram293_run0_eq

def box27031_7_gram293 : Tree 12 := .close 19 0xa094a9749074907292a1a97174a0a470a14021407420429792749174a471a270427071407130
private theorem box27031_7_gram293_checked : box27031_7_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram292_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram293_run (by decide +kernel)

private def box27031_7_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram292_right.bind (run row27031Orientation.signs 11 0x4297927442a0a47042979274a4714270714071307320))).map Grid.toRows)
private def box27031_7_gram294_run0 : Option (Grid 12) := box27031_7_gram294_run0Rows.map Grid.ofRows
private theorem box27031_7_gram294_run0_eq : (box27031_7_gram292_right.bind (run row27031Orientation.signs 11 0x4297927442a0a47042979274a4714270714071307320)) = box27031_7_gram294_run0 := by decide +kernel

private theorem box27031_7_gram294_run : box27031_7_gram292_right.bind (run row27031Orientation.signs 11 0x4297927442a0a47042979274a4714270714071307320) = box27031_7_gram294_run0 :=
  box27031_7_gram294_run0_eq

def box27031_7_gram294 : Tree 12 := .close 11 0x4297927442a0a47042979274a4714270714071307320
private theorem box27031_7_gram294_checked : box27031_7_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram292_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram294_run (by decide +kernel)

def box27031_7_gram292 : Tree 12 := .split 8 0x42a0423032a0a270a430a130a410a310 0 7 (137144582048527) box27031_7_gram293 box27031_7_gram294
private theorem box27031_7_gram292_checked : box27031_7_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram288_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram292_run box27031_7_gram292_left_eq box27031_7_gram292_right_eq box27031_7_gram293_checked box27031_7_gram294_checked

def box27031_7_gram288 : Tree 12 := .split 2 0x42977340 0 10 (-88742881504401) box27031_7_gram289 box27031_7_gram292
private theorem box27031_7_gram288_checked : box27031_7_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram287_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram288_run box27031_7_gram288_left_eq box27031_7_gram288_right_eq box27031_7_gram289_checked box27031_7_gram292_checked

private def box27031_7_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram287_right.bind (run row27031Orientation.signs 1 0x7140))).map Grid.toRows)
private def box27031_7_gram295_run0 : Option (Grid 12) := box27031_7_gram295_run0Rows.map Grid.ofRows
private theorem box27031_7_gram295_run0_eq : (box27031_7_gram287_right.bind (run row27031Orientation.signs 1 0x7140)) = box27031_7_gram295_run0 := by decide +kernel

private theorem box27031_7_gram295_run : box27031_7_gram287_right.bind (run row27031Orientation.signs 1 0x7140) = box27031_7_gram295_run0 :=
  box27031_7_gram295_run0_eq

private def box27031_7_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram295_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram295_left : Option (Grid 12) := box27031_7_gram295_leftRows.map Grid.ofRows
private theorem box27031_7_gram295_left_eq : splitChild? row27031Orientation.signs box27031_7_gram295_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram295_left := by decide +kernel

private def box27031_7_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram295_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram295_right : Option (Grid 12) := box27031_7_gram295_rightRows.map Grid.ofRows
private theorem box27031_7_gram295_right_eq : splitChild? row27031Orientation.signs box27031_7_gram295_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram295_right := by decide +kernel

private def box27031_7_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310))).map Grid.toRows)
private def box27031_7_gram296_run0 : Option (Grid 12) := box27031_7_gram296_run0Rows.map Grid.ofRows
private theorem box27031_7_gram296_run0_eq : (box27031_7_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310)) = box27031_7_gram296_run0 := by decide +kernel

private theorem box27031_7_gram296_run : box27031_7_gram295_left.bind (run row27031Orientation.signs 10 0x4270423042a774a032a0a470a270a430a410a310) = box27031_7_gram296_run0 :=
  box27031_7_gram296_run0_eq

def box27031_7_gram296 : Tree 12 := .close 10 0x4270423042a774a032a0a470a270a430a410a310
private theorem box27031_7_gram296_checked : box27031_7_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram295_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram296_run (by decide +kernel)

private def box27031_7_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram295_right.bind (run row27031Orientation.signs 15 0xa074a471714071307341713073417120213073a032a0a270a130a410a310))).map Grid.toRows)
private def box27031_7_gram297_run0 : Option (Grid 12) := box27031_7_gram297_run0Rows.map Grid.ofRows
private theorem box27031_7_gram297_run0_eq : (box27031_7_gram295_right.bind (run row27031Orientation.signs 15 0xa074a471714071307341713073417120213073a032a0a270a130a410a310)) = box27031_7_gram297_run0 := by decide +kernel

private theorem box27031_7_gram297_run : box27031_7_gram295_right.bind (run row27031Orientation.signs 15 0xa074a471714071307341713073417120213073a032a0a270a130a410a310) = box27031_7_gram297_run0 :=
  box27031_7_gram297_run0_eq

def box27031_7_gram297 : Tree 12 := .close 15 0xa074a471714071307341713073417120213073a032a0a270a130a410a310
private theorem box27031_7_gram297_checked : box27031_7_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram295_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram297_run (by decide +kernel)

def box27031_7_gram295 : Tree 12 := .split 1 0x7140 0 10 (-88742881504401) box27031_7_gram296 box27031_7_gram297
private theorem box27031_7_gram295_checked : box27031_7_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram287_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram295_run box27031_7_gram295_left_eq box27031_7_gram295_right_eq box27031_7_gram296_checked box27031_7_gram297_checked

def box27031_7_gram287 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box27031_7_gram288 box27031_7_gram295
private theorem box27031_7_gram287_checked : box27031_7_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram286_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram287_run box27031_7_gram287_left_eq box27031_7_gram287_right_eq box27031_7_gram288_checked box27031_7_gram295_checked

private def box27031_7_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram286_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram298_run0 : Option (Grid 12) := box27031_7_gram298_run0Rows.map Grid.ofRows
private theorem box27031_7_gram298_run0_eq : (box27031_7_gram286_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram298_run0 := by decide +kernel

private theorem box27031_7_gram298_run : box27031_7_gram286_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram298_run0 :=
  box27031_7_gram298_run0_eq

private def box27031_7_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram298_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram298_left : Option (Grid 12) := box27031_7_gram298_leftRows.map Grid.ofRows
private theorem box27031_7_gram298_left_eq : splitChild? row27031Orientation.signs box27031_7_gram298_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram298_left := by decide +kernel

private def box27031_7_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram298_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram298_right : Option (Grid 12) := box27031_7_gram298_rightRows.map Grid.ofRows
private theorem box27031_7_gram298_right_eq : splitChild? row27031Orientation.signs box27031_7_gram298_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram298_right := by decide +kernel

private def box27031_7_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram298_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram299_run0 : Option (Grid 12) := box27031_7_gram299_run0Rows.map Grid.ofRows
private theorem box27031_7_gram299_run0_eq : (box27031_7_gram298_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram299_run0 := by decide +kernel

private theorem box27031_7_gram299_run : box27031_7_gram298_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram299_run0 :=
  box27031_7_gram299_run0_eq

private def box27031_7_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram299_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram299_left : Option (Grid 12) := box27031_7_gram299_leftRows.map Grid.ofRows
private theorem box27031_7_gram299_left_eq : splitChild? row27031Orientation.signs box27031_7_gram299_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram299_left := by decide +kernel

private def box27031_7_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram299_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram299_right : Option (Grid 12) := box27031_7_gram299_rightRows.map Grid.ofRows
private theorem box27031_7_gram299_right_eq : splitChild? row27031Orientation.signs box27031_7_gram299_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram299_right := by decide +kernel

private def box27031_7_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram299_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310))).map Grid.toRows)
private def box27031_7_gram300_run0 : Option (Grid 12) := box27031_7_gram300_run0Rows.map Grid.ofRows
private theorem box27031_7_gram300_run0_eq : (box27031_7_gram299_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310)) = box27031_7_gram300_run0 := by decide +kernel

private theorem box27031_7_gram300_run : box27031_7_gram299_left.bind (run row27031Orientation.signs 6 0x4231423032a0a270a410a310) = box27031_7_gram300_run0 :=
  box27031_7_gram300_run0_eq

private def box27031_7_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram300_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram300_left : Option (Grid 12) := box27031_7_gram300_leftRows.map Grid.ofRows
private theorem box27031_7_gram300_left_eq : splitChild? row27031Orientation.signs box27031_7_gram300_run0 0 0 0 7 (183543774278826) false = box27031_7_gram300_left := by decide +kernel

private def box27031_7_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram300_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram300_right : Option (Grid 12) := box27031_7_gram300_rightRows.map Grid.ofRows
private theorem box27031_7_gram300_right_eq : splitChild? row27031Orientation.signs box27031_7_gram300_run0 0 0 0 7 (183543774278826) true = box27031_7_gram300_right := by decide +kernel

private def box27031_7_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram300_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130))).map Grid.toRows)
private def box27031_7_gram301_run0 : Option (Grid 12) := box27031_7_gram301_run0Rows.map Grid.ofRows
private theorem box27031_7_gram301_run0_eq : (box27031_7_gram300_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130)) = box27031_7_gram301_run0 := by decide +kernel

private theorem box27031_7_gram301_run : box27031_7_gram300_left.bind (run row27031Orientation.signs 12 0x429792a1a97142a0a470a430a1309174a370734071407130) = box27031_7_gram301_run0 :=
  box27031_7_gram301_run0_eq

def box27031_7_gram301 : Tree 12 := .close 12 0x429792a1a97142a0a470a430a1309174a370734071407130
private theorem box27031_7_gram301_checked : box27031_7_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram300_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram301_run (by decide +kernel)

private def box27031_7_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram300_right.bind (run row27031Orientation.signs 29 0x7240429792312143324021307420429792a13240213032a0a340a420429792a1934121309174a1307130a32032a0a370a2704270734071407320))).map Grid.toRows)
private def box27031_7_gram302_run0 : Option (Grid 12) := box27031_7_gram302_run0Rows.map Grid.ofRows
private theorem box27031_7_gram302_run0_eq : (box27031_7_gram300_right.bind (run row27031Orientation.signs 29 0x7240429792312143324021307420429792a13240213032a0a340a420429792a1934121309174a1307130a32032a0a370a2704270734071407320)) = box27031_7_gram302_run0 := by decide +kernel

private theorem box27031_7_gram302_run : box27031_7_gram300_right.bind (run row27031Orientation.signs 29 0x7240429792312143324021307420429792a13240213032a0a340a420429792a1934121309174a1307130a32032a0a370a2704270734071407320) = box27031_7_gram302_run0 :=
  box27031_7_gram302_run0_eq

def box27031_7_gram302 : Tree 12 := .close 29 0x7240429792312143324021307420429792a13240213032a0a340a420429792a1934121309174a1307130a32032a0a370a2704270734071407320
private theorem box27031_7_gram302_checked : box27031_7_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram300_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram302_run (by decide +kernel)

def box27031_7_gram300 : Tree 12 := .split 6 0x4231423032a0a270a410a310 0 7 (183543774278826) box27031_7_gram301 box27031_7_gram302
private theorem box27031_7_gram300_checked : box27031_7_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram299_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram300_run box27031_7_gram300_left_eq box27031_7_gram300_right_eq box27031_7_gram301_checked box27031_7_gram302_checked

private def box27031_7_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram299_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410))).map Grid.toRows)
private def box27031_7_gram303_run0 : Option (Grid 12) := box27031_7_gram303_run0Rows.map Grid.ofRows
private theorem box27031_7_gram303_run0_eq : (box27031_7_gram299_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410)) = box27031_7_gram303_run0 := by decide +kernel

private theorem box27031_7_gram303_run : box27031_7_gram299_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a410) = box27031_7_gram303_run0 :=
  box27031_7_gram303_run0_eq

private def box27031_7_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram303_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram303_left : Option (Grid 12) := box27031_7_gram303_leftRows.map Grid.ofRows
private theorem box27031_7_gram303_left_eq : splitChild? row27031Orientation.signs box27031_7_gram303_run0 0 0 0 7 (183543774278826) false = box27031_7_gram303_left := by decide +kernel

private def box27031_7_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram303_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram303_right : Option (Grid 12) := box27031_7_gram303_rightRows.map Grid.ofRows
private theorem box27031_7_gram303_right_eq : splitChild? row27031Orientation.signs box27031_7_gram303_run0 0 0 0 7 (183543774278826) true = box27031_7_gram303_right := by decide +kernel

private def box27031_7_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram303_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130))).map Grid.toRows)
private def box27031_7_gram304_run0 : Option (Grid 12) := box27031_7_gram304_run0Rows.map Grid.ofRows
private theorem box27031_7_gram304_run0_eq : (box27031_7_gram303_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130)) = box27031_7_gram304_run0 := by decide +kernel

private theorem box27031_7_gram304_run : box27031_7_gram303_left.bind (run row27031Orientation.signs 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130) = box27031_7_gram304_run0 :=
  box27031_7_gram304_run0_eq

def box27031_7_gram304 : Tree 12 := .close 14 0x429792a1a97142a0a430a13021309174a370a2703270734071407130
private theorem box27031_7_gram304_checked : box27031_7_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram303_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram304_run (by decide +kernel)

private def box27031_7_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram303_right.bind (run row27031Orientation.signs 12 0xa130a370a270734070a2a270713070a242a0a27073407320))).map Grid.toRows)
private def box27031_7_gram305_run0 : Option (Grid 12) := box27031_7_gram305_run0Rows.map Grid.ofRows
private theorem box27031_7_gram305_run0_eq : (box27031_7_gram303_right.bind (run row27031Orientation.signs 12 0xa130a370a270734070a2a270713070a242a0a27073407320)) = box27031_7_gram305_run0 := by decide +kernel

private theorem box27031_7_gram305_run : box27031_7_gram303_right.bind (run row27031Orientation.signs 12 0xa130a370a270734070a2a270713070a242a0a27073407320) = box27031_7_gram305_run0 :=
  box27031_7_gram305_run0_eq

private def box27031_7_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram305_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box27031_7_gram305_left : Option (Grid 12) := box27031_7_gram305_leftRows.map Grid.ofRows
private theorem box27031_7_gram305_left_eq : splitChild? row27031Orientation.signs box27031_7_gram305_run0 0 0 4 7 (-90745389818229) false = box27031_7_gram305_left := by decide +kernel

private def box27031_7_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram305_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box27031_7_gram305_right : Option (Grid 12) := box27031_7_gram305_rightRows.map Grid.ofRows
private theorem box27031_7_gram305_right_eq : splitChild? row27031Orientation.signs box27031_7_gram305_run0 0 0 4 7 (-90745389818229) true = box27031_7_gram305_right := by decide +kernel

private def box27031_7_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram305_left.bind (run row27031Orientation.signs 9 0x429792a1a971213091744270327073407140))).map Grid.toRows)
private def box27031_7_gram306_run0 : Option (Grid 12) := box27031_7_gram306_run0Rows.map Grid.ofRows
private theorem box27031_7_gram306_run0_eq : (box27031_7_gram305_left.bind (run row27031Orientation.signs 9 0x429792a1a971213091744270327073407140)) = box27031_7_gram306_run0 := by decide +kernel

private theorem box27031_7_gram306_run : box27031_7_gram305_left.bind (run row27031Orientation.signs 9 0x429792a1a971213091744270327073407140) = box27031_7_gram306_run0 :=
  box27031_7_gram306_run0_eq

def box27031_7_gram306 : Tree 12 := .close 9 0x429792a1a971213091744270327073407140
private theorem box27031_7_gram306_checked : box27031_7_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram305_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram306_run (by decide +kernel)

private def box27031_7_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_7_gram307_run0 : Option (Grid 12) := box27031_7_gram307_run0Rows.map Grid.ofRows
private theorem box27031_7_gram307_run0_eq : (box27031_7_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_7_gram307_run0 := by decide +kernel

private theorem box27031_7_gram307_run : box27031_7_gram305_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_7_gram307_run0 :=
  box27031_7_gram307_run0_eq

def box27031_7_gram307 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_7_gram307_checked : box27031_7_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram305_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram307_run (by decide +kernel)

def box27031_7_gram305 : Tree 12 := .split 12 0xa130a370a270734070a2a270713070a242a0a27073407320 4 7 (-90745389818229) box27031_7_gram306 box27031_7_gram307
private theorem box27031_7_gram305_checked : box27031_7_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram305_run box27031_7_gram305_left_eq box27031_7_gram305_right_eq box27031_7_gram306_checked box27031_7_gram307_checked

def box27031_7_gram303 : Tree 12 := .split 5 0x423032a0a270a430a410 0 7 (183543774278826) box27031_7_gram304 box27031_7_gram305
private theorem box27031_7_gram303_checked : box27031_7_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram299_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram303_run box27031_7_gram303_left_eq box27031_7_gram303_right_eq box27031_7_gram304_checked box27031_7_gram305_checked

def box27031_7_gram299 : Tree 12 := .split 1 0x7340 0 10 (-88742881504401) box27031_7_gram300 box27031_7_gram303
private theorem box27031_7_gram299_checked : box27031_7_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram298_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram299_run box27031_7_gram299_left_eq box27031_7_gram299_right_eq box27031_7_gram300_checked box27031_7_gram303_checked

private def box27031_7_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram298_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_7_gram308_run0 : Option (Grid 12) := box27031_7_gram308_run0Rows.map Grid.ofRows
private theorem box27031_7_gram308_run0_eq : (box27031_7_gram298_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_7_gram308_run0 := by decide +kernel

private theorem box27031_7_gram308_run : box27031_7_gram298_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_7_gram308_run0 :=
  box27031_7_gram308_run0_eq

private def box27031_7_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram308_run0 0 0 0 10 (-88742881504401) false).map Grid.toRows)
private def box27031_7_gram308_left : Option (Grid 12) := box27031_7_gram308_leftRows.map Grid.ofRows
private theorem box27031_7_gram308_left_eq : splitChild? row27031Orientation.signs box27031_7_gram308_run0 0 0 0 10 (-88742881504401) false = box27031_7_gram308_left := by decide +kernel

private def box27031_7_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram308_run0 0 0 0 10 (-88742881504401) true).map Grid.toRows)
private def box27031_7_gram308_right : Option (Grid 12) := box27031_7_gram308_rightRows.map Grid.ofRows
private theorem box27031_7_gram308_right_eq : splitChild? row27031Orientation.signs box27031_7_gram308_run0 0 0 0 10 (-88742881504401) true = box27031_7_gram308_right := by decide +kernel

private def box27031_7_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_7_gram309_run0 : Option (Grid 12) := box27031_7_gram309_run0Rows.map Grid.ofRows
private theorem box27031_7_gram309_run0_eq : (box27031_7_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_7_gram309_run0 := by decide +kernel

private theorem box27031_7_gram309_run : box27031_7_gram308_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_7_gram309_run0 :=
  box27031_7_gram309_run0_eq

private def box27031_7_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram309_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram309_left : Option (Grid 12) := box27031_7_gram309_leftRows.map Grid.ofRows
private theorem box27031_7_gram309_left_eq : splitChild? row27031Orientation.signs box27031_7_gram309_run0 0 0 0 7 (183543774278826) false = box27031_7_gram309_left := by decide +kernel

private def box27031_7_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram309_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram309_right : Option (Grid 12) := box27031_7_gram309_rightRows.map Grid.ofRows
private theorem box27031_7_gram309_right_eq : splitChild? row27031Orientation.signs box27031_7_gram309_run0 0 0 0 7 (183543774278826) true = box27031_7_gram309_right := by decide +kernel

private def box27031_7_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_7_gram310_run0 : Option (Grid 12) := box27031_7_gram310_run0Rows.map Grid.ofRows
private theorem box27031_7_gram310_run0_eq : (box27031_7_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_7_gram310_run0 := by decide +kernel

private theorem box27031_7_gram310_run : box27031_7_gram309_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_7_gram310_run0 :=
  box27031_7_gram310_run0_eq

def box27031_7_gram310 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_7_gram310_checked : box27031_7_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram310_run (by decide +kernel)

private def box27031_7_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram309_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_7_gram311_run0 : Option (Grid 12) := box27031_7_gram311_run0Rows.map Grid.ofRows
private theorem box27031_7_gram311_run0_eq : (box27031_7_gram309_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320)) = box27031_7_gram311_run0 := by decide +kernel

private theorem box27031_7_gram311_run : box27031_7_gram309_right.bind (run row27031Orientation.signs 10 0x4297927474a042a0a470a430a370a27073407320) = box27031_7_gram311_run0 :=
  box27031_7_gram311_run0_eq

def box27031_7_gram311 : Tree 12 := .close 10 0x4297927474a042a0a470a430a370a27073407320
private theorem box27031_7_gram311_checked : box27031_7_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram309_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram311_run (by decide +kernel)

def box27031_7_gram309 : Tree 12 := .split 2 0xa130a410 0 7 (183543774278826) box27031_7_gram310 box27031_7_gram311
private theorem box27031_7_gram309_checked : box27031_7_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram308_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram309_run box27031_7_gram309_left_eq box27031_7_gram309_right_eq box27031_7_gram310_checked box27031_7_gram311_checked

private def box27031_7_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_7_gram312_run0 : Option (Grid 12) := box27031_7_gram312_run0Rows.map Grid.ofRows
private theorem box27031_7_gram312_run0_eq : (box27031_7_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_7_gram312_run0 := by decide +kernel

private theorem box27031_7_gram312_run : box27031_7_gram308_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_7_gram312_run0 :=
  box27031_7_gram312_run0_eq

private def box27031_7_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram312_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram312_left : Option (Grid 12) := box27031_7_gram312_leftRows.map Grid.ofRows
private theorem box27031_7_gram312_left_eq : splitChild? row27031Orientation.signs box27031_7_gram312_run0 0 0 0 7 (183543774278826) false = box27031_7_gram312_left := by decide +kernel

private def box27031_7_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram312_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram312_right : Option (Grid 12) := box27031_7_gram312_rightRows.map Grid.ofRows
private theorem box27031_7_gram312_right_eq : splitChild? row27031Orientation.signs box27031_7_gram312_run0 0 0 0 7 (183543774278826) true = box27031_7_gram312_right := by decide +kernel

private def box27031_7_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_7_gram313_run0 : Option (Grid 12) := box27031_7_gram313_run0Rows.map Grid.ofRows
private theorem box27031_7_gram313_run0_eq : (box27031_7_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_7_gram313_run0 := by decide +kernel

private theorem box27031_7_gram313_run : box27031_7_gram312_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_7_gram313_run0 :=
  box27031_7_gram313_run0_eq

def box27031_7_gram313 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_7_gram313_checked : box27031_7_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram312_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram313_run (by decide +kernel)

private def box27031_7_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram312_right.bind (run row27031Orientation.signs 18 0xa94042a0a4808043907284a09274804370a284a042a0a470a43080a3a370a27073407320))).map Grid.toRows)
private def box27031_7_gram314_run0 : Option (Grid 12) := box27031_7_gram314_run0Rows.map Grid.ofRows
private theorem box27031_7_gram314_run0_eq : (box27031_7_gram312_right.bind (run row27031Orientation.signs 18 0xa94042a0a4808043907284a09274804370a284a042a0a470a43080a3a370a27073407320)) = box27031_7_gram314_run0 := by decide +kernel

private theorem box27031_7_gram314_run : box27031_7_gram312_right.bind (run row27031Orientation.signs 18 0xa94042a0a4808043907284a09274804370a284a042a0a470a43080a3a370a27073407320) = box27031_7_gram314_run0 :=
  box27031_7_gram314_run0_eq

private def box27031_7_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram314_run0 0 0 4 7 (-44346197587930) false).map Grid.toRows)
private def box27031_7_gram314_left : Option (Grid 12) := box27031_7_gram314_leftRows.map Grid.ofRows
private theorem box27031_7_gram314_left_eq : splitChild? row27031Orientation.signs box27031_7_gram314_run0 0 0 4 7 (-44346197587930) false = box27031_7_gram314_left := by decide +kernel

private def box27031_7_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram314_run0 0 0 4 7 (-44346197587930) true).map Grid.toRows)
private def box27031_7_gram314_right : Option (Grid 12) := box27031_7_gram314_rightRows.map Grid.ofRows
private theorem box27031_7_gram314_right_eq : splitChild? row27031Orientation.signs box27031_7_gram314_run0 0 0 4 7 (-44346197587930) true = box27031_7_gram314_right := by decide +kernel

private def box27031_7_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram314_left.bind (run row27031Orientation.signs 4 0xa094a97490747420))).map Grid.toRows)
private def box27031_7_gram315_run0 : Option (Grid 12) := box27031_7_gram315_run0Rows.map Grid.ofRows
private theorem box27031_7_gram315_run0_eq : (box27031_7_gram314_left.bind (run row27031Orientation.signs 4 0xa094a97490747420)) = box27031_7_gram315_run0 := by decide +kernel

private theorem box27031_7_gram315_run : box27031_7_gram314_left.bind (run row27031Orientation.signs 4 0xa094a97490747420) = box27031_7_gram315_run0 :=
  box27031_7_gram315_run0_eq

def box27031_7_gram315 : Tree 12 := .close 4 0xa094a97490747420
private theorem box27031_7_gram315_checked : box27031_7_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram314_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram315_run (by decide +kernel)

private def box27031_7_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram314_right.bind (run row27031Orientation.signs 3 0xa07470427420))).map Grid.toRows)
private def box27031_7_gram316_run0 : Option (Grid 12) := box27031_7_gram316_run0Rows.map Grid.ofRows
private theorem box27031_7_gram316_run0_eq : (box27031_7_gram314_right.bind (run row27031Orientation.signs 3 0xa07470427420)) = box27031_7_gram316_run0 := by decide +kernel

private theorem box27031_7_gram316_run : box27031_7_gram314_right.bind (run row27031Orientation.signs 3 0xa07470427420) = box27031_7_gram316_run0 :=
  box27031_7_gram316_run0_eq

def box27031_7_gram316 : Tree 12 := .close 3 0xa07470427420
private theorem box27031_7_gram316_checked : box27031_7_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram314_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram316_run (by decide +kernel)

def box27031_7_gram314 : Tree 12 := .split 18 0xa94042a0a4808043907284a09274804370a284a042a0a470a43080a3a370a27073407320 4 7 (-44346197587930) box27031_7_gram315 box27031_7_gram316
private theorem box27031_7_gram314_checked : box27031_7_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram312_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram314_run box27031_7_gram314_left_eq box27031_7_gram314_right_eq box27031_7_gram315_checked box27031_7_gram316_checked

def box27031_7_gram312 : Tree 12 := .split 2 0xa130a410 0 7 (183543774278826) box27031_7_gram313 box27031_7_gram314
private theorem box27031_7_gram312_checked : box27031_7_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram308_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram312_run box27031_7_gram312_left_eq box27031_7_gram312_right_eq box27031_7_gram313_checked box27031_7_gram314_checked

def box27031_7_gram308 : Tree 12 := .split 1 0x4297 0 10 (-88742881504401) box27031_7_gram309 box27031_7_gram312
private theorem box27031_7_gram308_checked : box27031_7_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram298_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram308_run box27031_7_gram308_left_eq box27031_7_gram308_right_eq box27031_7_gram309_checked box27031_7_gram312_checked

def box27031_7_gram298 : Tree 12 := .split 1 0x7320 4 7 (-67545793703079) box27031_7_gram299 box27031_7_gram308
private theorem box27031_7_gram298_checked : box27031_7_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram286_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram298_run box27031_7_gram298_left_eq box27031_7_gram298_right_eq box27031_7_gram299_checked box27031_7_gram308_checked

def box27031_7_gram286 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27031_7_gram287 box27031_7_gram298
private theorem box27031_7_gram286_checked : box27031_7_gram286.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram285_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram286_run box27031_7_gram286_left_eq box27031_7_gram286_right_eq box27031_7_gram287_checked box27031_7_gram298_checked

private theorem box27031_7_gram317_run : box27031_7_gram285_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram285_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram285_right

private def box27031_7_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram285_right 0 0 0 7 (160344178163677) false).map Grid.toRows)
private def box27031_7_gram317_left : Option (Grid 12) := box27031_7_gram317_leftRows.map Grid.ofRows
private theorem box27031_7_gram317_left_eq : splitChild? row27031Orientation.signs box27031_7_gram285_right 0 0 0 7 (160344178163677) false = box27031_7_gram317_left := by decide +kernel

private def box27031_7_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram285_right 0 0 0 7 (160344178163677) true).map Grid.toRows)
private def box27031_7_gram317_right : Option (Grid 12) := box27031_7_gram317_rightRows.map Grid.ofRows
private theorem box27031_7_gram317_right_eq : splitChild? row27031Orientation.signs box27031_7_gram285_right 0 0 0 7 (160344178163677) true = box27031_7_gram317_right := by decide +kernel

private theorem box27031_7_gram318_run : box27031_7_gram317_left.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram317_left :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram317_left

private def box27031_7_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram317_left 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram318_left : Option (Grid 12) := box27031_7_gram318_leftRows.map Grid.ofRows
private theorem box27031_7_gram318_left_eq : splitChild? row27031Orientation.signs box27031_7_gram317_left 0 0 4 7 (-67545793703079) false = box27031_7_gram318_left := by decide +kernel

private def box27031_7_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram317_left 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram318_right : Option (Grid 12) := box27031_7_gram318_rightRows.map Grid.ofRows
private theorem box27031_7_gram318_right_eq : splitChild? row27031Orientation.signs box27031_7_gram317_left 0 0 4 7 (-67545793703079) true = box27031_7_gram318_right := by decide +kernel

private def box27031_7_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram318_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_7_gram319_run0 : Option (Grid 12) := box27031_7_gram319_run0Rows.map Grid.ofRows
private theorem box27031_7_gram319_run0_eq : (box27031_7_gram318_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_7_gram319_run0 := by decide +kernel

private theorem box27031_7_gram319_run : box27031_7_gram318_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_7_gram319_run0 :=
  box27031_7_gram319_run0_eq

private def box27031_7_gram319_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram319_run0 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram319_left : Option (Grid 12) := box27031_7_gram319_leftRows.map Grid.ofRows
private theorem box27031_7_gram319_left_eq : splitChild? row27031Orientation.signs box27031_7_gram319_run0 0 0 0 10 (-41542685948571) false = box27031_7_gram319_left := by decide +kernel

private def box27031_7_gram319_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram319_run0 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram319_right : Option (Grid 12) := box27031_7_gram319_rightRows.map Grid.ofRows
private theorem box27031_7_gram319_right_eq : splitChild? row27031Orientation.signs box27031_7_gram319_run0 0 0 0 10 (-41542685948571) true = box27031_7_gram319_right := by decide +kernel

private def box27031_7_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram319_left.bind (run row27031Orientation.signs 3 0xa430a130a410))).map Grid.toRows)
private def box27031_7_gram320_run0 : Option (Grid 12) := box27031_7_gram320_run0Rows.map Grid.ofRows
private theorem box27031_7_gram320_run0_eq : (box27031_7_gram319_left.bind (run row27031Orientation.signs 3 0xa430a130a410)) = box27031_7_gram320_run0 := by decide +kernel

private theorem box27031_7_gram320_run : box27031_7_gram319_left.bind (run row27031Orientation.signs 3 0xa430a130a410) = box27031_7_gram320_run0 :=
  box27031_7_gram320_run0_eq

private def box27031_7_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram320_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram320_left : Option (Grid 12) := box27031_7_gram320_leftRows.map Grid.ofRows
private theorem box27031_7_gram320_left_eq : splitChild? row27031Orientation.signs box27031_7_gram320_run0 0 0 0 7 (137144582048527) false = box27031_7_gram320_left := by decide +kernel

private def box27031_7_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram320_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram320_right : Option (Grid 12) := box27031_7_gram320_rightRows.map Grid.ofRows
private theorem box27031_7_gram320_right_eq : splitChild? row27031Orientation.signs box27031_7_gram320_run0 0 0 0 7 (137144582048527) true = box27031_7_gram320_right := by decide +kernel

private def box27031_7_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_7_gram321_run0 : Option (Grid 12) := box27031_7_gram321_run0Rows.map Grid.ofRows
private theorem box27031_7_gram321_run0_eq : (box27031_7_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_7_gram321_run0 := by decide +kernel

private theorem box27031_7_gram321_run : box27031_7_gram320_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_7_gram321_run0 :=
  box27031_7_gram321_run0_eq

def box27031_7_gram321 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_7_gram321_checked : box27031_7_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram320_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram321_run (by decide +kernel)

private def box27031_7_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram320_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_7_gram322_run0 : Option (Grid 12) := box27031_7_gram322_run0Rows.map Grid.ofRows
private theorem box27031_7_gram322_run0_eq : (box27031_7_gram320_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320)) = box27031_7_gram322_run0 := by decide +kernel

private theorem box27031_7_gram322_run : box27031_7_gram320_right.bind (run row27031Orientation.signs 9 0x4297927442a0a470a471a270714071307320) = box27031_7_gram322_run0 :=
  box27031_7_gram322_run0_eq

def box27031_7_gram322 : Tree 12 := .close 9 0x4297927442a0a470a471a270714071307320
private theorem box27031_7_gram322_checked : box27031_7_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram320_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram322_run (by decide +kernel)

def box27031_7_gram320 : Tree 12 := .split 3 0xa430a130a410 0 7 (137144582048527) box27031_7_gram321 box27031_7_gram322
private theorem box27031_7_gram320_checked : box27031_7_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram319_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram320_run box27031_7_gram320_left_eq box27031_7_gram320_right_eq box27031_7_gram321_checked box27031_7_gram322_checked

private def box27031_7_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram319_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_7_gram323_run0 : Option (Grid 12) := box27031_7_gram323_run0Rows.map Grid.ofRows
private theorem box27031_7_gram323_run0_eq : (box27031_7_gram319_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_7_gram323_run0 := by decide +kernel

private theorem box27031_7_gram323_run : box27031_7_gram319_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_7_gram323_run0 :=
  box27031_7_gram323_run0_eq

private def box27031_7_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram323_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram323_left : Option (Grid 12) := box27031_7_gram323_leftRows.map Grid.ofRows
private theorem box27031_7_gram323_left_eq : splitChild? row27031Orientation.signs box27031_7_gram323_run0 0 0 0 7 (137144582048527) false = box27031_7_gram323_left := by decide +kernel

private def box27031_7_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram323_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram323_right : Option (Grid 12) := box27031_7_gram323_rightRows.map Grid.ofRows
private theorem box27031_7_gram323_right_eq : splitChild? row27031Orientation.signs box27031_7_gram323_run0 0 0 0 7 (137144582048527) true = box27031_7_gram323_right := by decide +kernel

private def box27031_7_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram323_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_7_gram324_run0 : Option (Grid 12) := box27031_7_gram324_run0Rows.map Grid.ofRows
private theorem box27031_7_gram324_run0_eq : (box27031_7_gram323_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_7_gram324_run0 := by decide +kernel

private theorem box27031_7_gram324_run : box27031_7_gram323_left.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_7_gram324_run0 :=
  box27031_7_gram324_run0_eq

def box27031_7_gram324 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_7_gram324_checked : box27031_7_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram323_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram324_run (by decide +kernel)

private def box27031_7_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram323_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270))).map Grid.toRows)
private def box27031_7_gram325_run0 : Option (Grid 12) := box27031_7_gram325_run0Rows.map Grid.ofRows
private theorem box27031_7_gram325_run0_eq : (box27031_7_gram323_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270)) = box27031_7_gram325_run0 := by decide +kernel

private theorem box27031_7_gram325_run : box27031_7_gram323_right.bind (run row27031Orientation.signs 6 0x74204297927442a0a470a270) = box27031_7_gram325_run0 :=
  box27031_7_gram325_run0_eq

def box27031_7_gram325 : Tree 12 := .close 6 0x74204297927442a0a470a270
private theorem box27031_7_gram325_checked : box27031_7_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram323_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram325_run (by decide +kernel)

def box27031_7_gram323 : Tree 12 := .split 1 0xa430 0 7 (137144582048527) box27031_7_gram324 box27031_7_gram325
private theorem box27031_7_gram323_checked : box27031_7_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram319_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram323_run box27031_7_gram323_left_eq box27031_7_gram323_right_eq box27031_7_gram324_checked box27031_7_gram325_checked

def box27031_7_gram319 : Tree 12 := .split 1 0x7340 0 10 (-41542685948571) box27031_7_gram320 box27031_7_gram323
private theorem box27031_7_gram319_checked : box27031_7_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram318_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram319_run box27031_7_gram319_left_eq box27031_7_gram319_right_eq box27031_7_gram320_checked box27031_7_gram323_checked

private theorem box27031_7_gram326_run : box27031_7_gram318_right.bind (run row27031Orientation.signs 0 0x0) = box27031_7_gram318_right :=
  run_from_zero row27031Orientation.signs 0 box27031_7_gram318_right

private def box27031_7_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram318_right 0 0 0 10 (-41542685948571) false).map Grid.toRows)
private def box27031_7_gram326_left : Option (Grid 12) := box27031_7_gram326_leftRows.map Grid.ofRows
private theorem box27031_7_gram326_left_eq : splitChild? row27031Orientation.signs box27031_7_gram318_right 0 0 0 10 (-41542685948571) false = box27031_7_gram326_left := by decide +kernel

private def box27031_7_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram318_right 0 0 0 10 (-41542685948571) true).map Grid.toRows)
private def box27031_7_gram326_right : Option (Grid 12) := box27031_7_gram326_rightRows.map Grid.ofRows
private theorem box27031_7_gram326_right_eq : splitChild? row27031Orientation.signs box27031_7_gram318_right 0 0 0 10 (-41542685948571) true = box27031_7_gram326_right := by decide +kernel

private def box27031_7_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram326_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_7_gram327_run0 : Option (Grid 12) := box27031_7_gram327_run0Rows.map Grid.ofRows
private theorem box27031_7_gram327_run0_eq : (box27031_7_gram326_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_7_gram327_run0 := by decide +kernel

private theorem box27031_7_gram327_run : box27031_7_gram326_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_7_gram327_run0 :=
  box27031_7_gram327_run0_eq

private def box27031_7_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram327_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram327_left : Option (Grid 12) := box27031_7_gram327_leftRows.map Grid.ofRows
private theorem box27031_7_gram327_left_eq : splitChild? row27031Orientation.signs box27031_7_gram327_run0 0 0 0 7 (137144582048527) false = box27031_7_gram327_left := by decide +kernel

private def box27031_7_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram327_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram327_right : Option (Grid 12) := box27031_7_gram327_rightRows.map Grid.ofRows
private theorem box27031_7_gram327_right_eq : splitChild? row27031Orientation.signs box27031_7_gram327_run0 0 0 0 7 (137144582048527) true = box27031_7_gram327_right := by decide +kernel

private def box27031_7_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram327_left.bind (run row27031Orientation.signs 13 0xa074a48384a0a470a3707340a3108073a4717341734071407130))).map Grid.toRows)
private def box27031_7_gram328_run0 : Option (Grid 12) := box27031_7_gram328_run0Rows.map Grid.ofRows
private theorem box27031_7_gram328_run0_eq : (box27031_7_gram327_left.bind (run row27031Orientation.signs 13 0xa074a48384a0a470a3707340a3108073a4717341734071407130)) = box27031_7_gram328_run0 := by decide +kernel

private theorem box27031_7_gram328_run : box27031_7_gram327_left.bind (run row27031Orientation.signs 13 0xa074a48384a0a470a3707340a3108073a4717341734071407130) = box27031_7_gram328_run0 :=
  box27031_7_gram328_run0_eq

def box27031_7_gram328 : Tree 12 := .close 13 0xa074a48384a0a470a3707340a3108073a4717341734071407130
private theorem box27031_7_gram328_checked : box27031_7_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram327_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram328_run (by decide +kernel)

private def box27031_7_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram327_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_7_gram329_run0 : Option (Grid 12) := box27031_7_gram329_run0Rows.map Grid.ofRows
private theorem box27031_7_gram329_run0_eq : (box27031_7_gram327_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320)) = box27031_7_gram329_run0 := by decide +kernel

private theorem box27031_7_gram329_run : box27031_7_gram327_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a471a270714071307320) = box27031_7_gram329_run0 :=
  box27031_7_gram329_run0_eq

def box27031_7_gram329 : Tree 12 := .close 11 0x74204297927474a042a0a470a471a270714071307320
private theorem box27031_7_gram329_checked : box27031_7_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram327_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram329_run (by decide +kernel)

def box27031_7_gram327 : Tree 12 := .split 2 0xa130a410 0 7 (137144582048527) box27031_7_gram328 box27031_7_gram329
private theorem box27031_7_gram327_checked : box27031_7_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram326_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram327_run box27031_7_gram327_left_eq box27031_7_gram327_right_eq box27031_7_gram328_checked box27031_7_gram329_checked

private def box27031_7_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram326_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310))).map Grid.toRows)
private def box27031_7_gram330_run0 : Option (Grid 12) := box27031_7_gram330_run0Rows.map Grid.ofRows
private theorem box27031_7_gram330_run0_eq : (box27031_7_gram326_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310)) = box27031_7_gram330_run0 := by decide +kernel

private theorem box27031_7_gram330_run : box27031_7_gram326_right.bind (run row27031Orientation.signs 5 0x80a3a430a130a410a310) = box27031_7_gram330_run0 :=
  box27031_7_gram330_run0_eq

private def box27031_7_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram330_run0 0 0 0 7 (137144582048527) false).map Grid.toRows)
private def box27031_7_gram330_left : Option (Grid 12) := box27031_7_gram330_leftRows.map Grid.ofRows
private theorem box27031_7_gram330_left_eq : splitChild? row27031Orientation.signs box27031_7_gram330_run0 0 0 0 7 (137144582048527) false = box27031_7_gram330_left := by decide +kernel

private def box27031_7_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram330_run0 0 0 0 7 (137144582048527) true).map Grid.toRows)
private def box27031_7_gram330_right : Option (Grid 12) := box27031_7_gram330_rightRows.map Grid.ofRows
private theorem box27031_7_gram330_right_eq : splitChild? row27031Orientation.signs box27031_7_gram330_run0 0 0 0 7 (137144582048527) true = box27031_7_gram330_right := by decide +kernel

private def box27031_7_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram330_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130))).map Grid.toRows)
private def box27031_7_gram331_run0 : Option (Grid 12) := box27031_7_gram331_run0Rows.map Grid.ofRows
private theorem box27031_7_gram331_run0_eq : (box27031_7_gram330_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130)) = box27031_7_gram331_run0 := by decide +kernel

private theorem box27031_7_gram331_run : box27031_7_gram330_left.bind (run row27031Orientation.signs 10 0x807487a18740a1408043847187a0a47071407130) = box27031_7_gram331_run0 :=
  box27031_7_gram331_run0_eq

def box27031_7_gram331 : Tree 12 := .close 10 0x807487a18740a1408043847187a0a47071407130
private theorem box27031_7_gram331_checked : box27031_7_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram330_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram331_run (by decide +kernel)

private def box27031_7_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram330_right.bind (run row27031Orientation.signs 29 0x9074904174a0a480914380439172934184a092a091a021a0a940a14090a7a97480a39072a470a37092749174a471734142a0a270714071307320))).map Grid.toRows)
private def box27031_7_gram332_run0 : Option (Grid 12) := box27031_7_gram332_run0Rows.map Grid.ofRows
private theorem box27031_7_gram332_run0_eq : (box27031_7_gram330_right.bind (run row27031Orientation.signs 29 0x9074904174a0a480914380439172934184a092a091a021a0a940a14090a7a97480a39072a470a37092749174a471734142a0a270714071307320)) = box27031_7_gram332_run0 := by decide +kernel

private theorem box27031_7_gram332_run : box27031_7_gram330_right.bind (run row27031Orientation.signs 29 0x9074904174a0a480914380439172934184a092a091a021a0a940a14090a7a97480a39072a470a37092749174a471734142a0a270714071307320) = box27031_7_gram332_run0 :=
  box27031_7_gram332_run0_eq

def box27031_7_gram332 : Tree 12 := .close 29 0x9074904174a0a480914380439172934184a092a091a021a0a940a14090a7a97480a39072a470a37092749174a471734142a0a270714071307320
private theorem box27031_7_gram332_checked : box27031_7_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram330_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram332_run (by decide +kernel)

def box27031_7_gram330 : Tree 12 := .split 5 0x80a3a430a130a410a310 0 7 (137144582048527) box27031_7_gram331 box27031_7_gram332
private theorem box27031_7_gram330_checked : box27031_7_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram326_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram330_run box27031_7_gram330_left_eq box27031_7_gram330_right_eq box27031_7_gram331_checked box27031_7_gram332_checked

def box27031_7_gram326 : Tree 12 := .split 0 0x0 0 10 (-41542685948571) box27031_7_gram327 box27031_7_gram330
private theorem box27031_7_gram326_checked : box27031_7_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram318_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram326_run box27031_7_gram326_left_eq box27031_7_gram326_right_eq box27031_7_gram327_checked box27031_7_gram330_checked

def box27031_7_gram318 : Tree 12 := .split 0 0x0 4 7 (-67545793703079) box27031_7_gram319 box27031_7_gram326
private theorem box27031_7_gram318_checked : box27031_7_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram317_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram318_run box27031_7_gram318_left_eq box27031_7_gram318_right_eq box27031_7_gram319_checked box27031_7_gram326_checked

private def box27031_7_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram317_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_7_gram333_run0 : Option (Grid 12) := box27031_7_gram333_run0Rows.map Grid.ofRows
private theorem box27031_7_gram333_run0_eq : (box27031_7_gram317_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_7_gram333_run0 := by decide +kernel

private theorem box27031_7_gram333_run : box27031_7_gram317_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_7_gram333_run0 :=
  box27031_7_gram333_run0_eq

private def box27031_7_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram333_run0 0 0 4 7 (-67545793703079) false).map Grid.toRows)
private def box27031_7_gram333_left : Option (Grid 12) := box27031_7_gram333_leftRows.map Grid.ofRows
private theorem box27031_7_gram333_left_eq : splitChild? row27031Orientation.signs box27031_7_gram333_run0 0 0 4 7 (-67545793703079) false = box27031_7_gram333_left := by decide +kernel

private def box27031_7_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram333_run0 0 0 4 7 (-67545793703079) true).map Grid.toRows)
private def box27031_7_gram333_right : Option (Grid 12) := box27031_7_gram333_rightRows.map Grid.ofRows
private theorem box27031_7_gram333_right_eq : splitChild? row27031Orientation.signs box27031_7_gram333_run0 0 0 4 7 (-67545793703079) true = box27031_7_gram333_right := by decide +kernel

private def box27031_7_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram333_left.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_7_gram334_run0 : Option (Grid 12) := box27031_7_gram334_run0Rows.map Grid.ofRows
private theorem box27031_7_gram334_run0_eq : (box27031_7_gram333_left.bind (run row27031Orientation.signs 1 0x4297)) = box27031_7_gram334_run0 := by decide +kernel

private theorem box27031_7_gram334_run : box27031_7_gram333_left.bind (run row27031Orientation.signs 1 0x4297) = box27031_7_gram334_run0 :=
  box27031_7_gram334_run0_eq

private def box27031_7_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram334_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram334_left : Option (Grid 12) := box27031_7_gram334_leftRows.map Grid.ofRows
private theorem box27031_7_gram334_left_eq : splitChild? row27031Orientation.signs box27031_7_gram334_run0 0 0 0 7 (183543774278826) false = box27031_7_gram334_left := by decide +kernel

private def box27031_7_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram334_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram334_right : Option (Grid 12) := box27031_7_gram334_rightRows.map Grid.ofRows
private theorem box27031_7_gram334_right_eq : splitChild? row27031Orientation.signs box27031_7_gram334_run0 0 0 0 7 (183543774278826) true = box27031_7_gram334_right := by decide +kernel

private def box27031_7_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram334_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340))).map Grid.toRows)
private def box27031_7_gram335_run0 : Option (Grid 12) := box27031_7_gram335_run0Rows.map Grid.ofRows
private theorem box27031_7_gram335_run0_eq : (box27031_7_gram334_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340)) = box27031_7_gram335_run0 := by decide +kernel

private theorem box27031_7_gram335_run : box27031_7_gram334_left.bind (run row27031Orientation.signs 5 0x42a0a270423032707340) = box27031_7_gram335_run0 :=
  box27031_7_gram335_run0_eq

private def box27031_7_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram335_run0 0 0 4 7 (-90745389818229) false).map Grid.toRows)
private def box27031_7_gram335_left : Option (Grid 12) := box27031_7_gram335_leftRows.map Grid.ofRows
private theorem box27031_7_gram335_left_eq : splitChild? row27031Orientation.signs box27031_7_gram335_run0 0 0 4 7 (-90745389818229) false = box27031_7_gram335_left := by decide +kernel

private def box27031_7_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram335_run0 0 0 4 7 (-90745389818229) true).map Grid.toRows)
private def box27031_7_gram335_right : Option (Grid 12) := box27031_7_gram335_rightRows.map Grid.ofRows
private theorem box27031_7_gram335_right_eq : splitChild? row27031Orientation.signs box27031_7_gram335_run0 0 0 4 7 (-90745389818229) true = box27031_7_gram335_right := by decide +kernel

private def box27031_7_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram335_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_7_gram336_run0 : Option (Grid 12) := box27031_7_gram336_run0Rows.map Grid.ofRows
private theorem box27031_7_gram336_run0_eq : (box27031_7_gram335_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_7_gram336_run0 := by decide +kernel

private theorem box27031_7_gram336_run : box27031_7_gram335_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_7_gram336_run0 :=
  box27031_7_gram336_run0_eq

def box27031_7_gram336 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_7_gram336_checked : box27031_7_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram335_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram336_run (by decide +kernel)

private def box27031_7_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram335_right.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_7_gram337_run0 : Option (Grid 12) := box27031_7_gram337_run0Rows.map Grid.ofRows
private theorem box27031_7_gram337_run0_eq : (box27031_7_gram335_right.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_7_gram337_run0 := by decide +kernel

private theorem box27031_7_gram337_run : box27031_7_gram335_right.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_7_gram337_run0 :=
  box27031_7_gram337_run0_eq

def box27031_7_gram337 : Tree 12 := .close 3 0x429792744270
private theorem box27031_7_gram337_checked : box27031_7_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram335_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram337_run (by decide +kernel)

def box27031_7_gram335 : Tree 12 := .split 5 0x42a0a270423032707340 4 7 (-90745389818229) box27031_7_gram336 box27031_7_gram337
private theorem box27031_7_gram335_checked : box27031_7_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram334_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram335_run box27031_7_gram335_left_eq box27031_7_gram335_right_eq box27031_7_gram336_checked box27031_7_gram337_checked

private def box27031_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram334_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270))).map Grid.toRows)
private def box27031_7_gram338_run0 : Option (Grid 12) := box27031_7_gram338_run0Rows.map Grid.ofRows
private theorem box27031_7_gram338_run0_eq : (box27031_7_gram334_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270)) = box27031_7_gram338_run0 := by decide +kernel

private theorem box27031_7_gram338_run : box27031_7_gram334_right.bind (run row27031Orientation.signs 11 0x4297927442a0a470a270a43070a2a072a270a072a270) = box27031_7_gram338_run0 :=
  box27031_7_gram338_run0_eq

def box27031_7_gram338 : Tree 12 := .close 11 0x4297927442a0a470a270a43070a2a072a270a072a270
private theorem box27031_7_gram338_checked : box27031_7_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram334_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram338_run (by decide +kernel)

def box27031_7_gram334 : Tree 12 := .split 1 0x4297 0 7 (183543774278826) box27031_7_gram335 box27031_7_gram338
private theorem box27031_7_gram334_checked : box27031_7_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram333_left = true :=
  Tree.checkToFrom_split_eq box27031_7_gram334_run box27031_7_gram334_left_eq box27031_7_gram334_right_eq box27031_7_gram335_checked box27031_7_gram338_checked

private def box27031_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram333_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_7_gram339_run0 : Option (Grid 12) := box27031_7_gram339_run0Rows.map Grid.ofRows
private theorem box27031_7_gram339_run0_eq : (box27031_7_gram333_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_7_gram339_run0 := by decide +kernel

private theorem box27031_7_gram339_run : box27031_7_gram333_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_7_gram339_run0 :=
  box27031_7_gram339_run0_eq

private def box27031_7_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram339_run0 0 0 0 7 (183543774278826) false).map Grid.toRows)
private def box27031_7_gram339_left : Option (Grid 12) := box27031_7_gram339_leftRows.map Grid.ofRows
private theorem box27031_7_gram339_left_eq : splitChild? row27031Orientation.signs box27031_7_gram339_run0 0 0 0 7 (183543774278826) false = box27031_7_gram339_left := by decide +kernel

private def box27031_7_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_7_gram339_run0 0 0 0 7 (183543774278826) true).map Grid.toRows)
private def box27031_7_gram339_right : Option (Grid 12) := box27031_7_gram339_rightRows.map Grid.ofRows
private theorem box27031_7_gram339_right_eq : splitChild? row27031Orientation.signs box27031_7_gram339_run0 0 0 0 7 (183543774278826) true = box27031_7_gram339_right := by decide +kernel

private def box27031_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram339_left.bind (run row27031Orientation.signs 23 0x74204297742042a0a480804384a0804384a0a470a430a410a3708073a072a2707340a07284717341a27071407130))).map Grid.toRows)
private def box27031_7_gram340_run0 : Option (Grid 12) := box27031_7_gram340_run0Rows.map Grid.ofRows
private theorem box27031_7_gram340_run0_eq : (box27031_7_gram339_left.bind (run row27031Orientation.signs 23 0x74204297742042a0a480804384a0804384a0a470a430a410a3708073a072a2707340a07284717341a27071407130)) = box27031_7_gram340_run0 := by decide +kernel

private theorem box27031_7_gram340_run : box27031_7_gram339_left.bind (run row27031Orientation.signs 23 0x74204297742042a0a480804384a0804384a0a470a430a410a3708073a072a2707340a07284717341a27071407130) = box27031_7_gram340_run0 :=
  box27031_7_gram340_run0_eq

def box27031_7_gram340 : Tree 12 := .close 23 0x74204297742042a0a480804384a0804384a0a470a430a410a3708073a072a2707340a07284717341a27071407130
private theorem box27031_7_gram340_checked : box27031_7_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram339_left = true :=
  Tree.checkToFrom_close_eq box27031_7_gram340_run (by decide +kernel)

private def box27031_7_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_7_gram339_right.bind (run row27031Orientation.signs 18 0xa7407420a072704242a0a470a270a430a41070a2a072a370a270734070a2a072a2707320))).map Grid.toRows)
private def box27031_7_gram341_run0 : Option (Grid 12) := box27031_7_gram341_run0Rows.map Grid.ofRows
private theorem box27031_7_gram341_run0_eq : (box27031_7_gram339_right.bind (run row27031Orientation.signs 18 0xa7407420a072704242a0a470a270a430a41070a2a072a370a270734070a2a072a2707320)) = box27031_7_gram341_run0 := by decide +kernel

private theorem box27031_7_gram341_run : box27031_7_gram339_right.bind (run row27031Orientation.signs 18 0xa7407420a072704242a0a470a270a430a41070a2a072a370a270734070a2a072a2707320) = box27031_7_gram341_run0 :=
  box27031_7_gram341_run0_eq

def box27031_7_gram341 : Tree 12 := .close 18 0xa7407420a072704242a0a470a270a430a41070a2a072a370a270734070a2a072a2707320
private theorem box27031_7_gram341_checked : box27031_7_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram339_right = true :=
  Tree.checkToFrom_close_eq box27031_7_gram341_run (by decide +kernel)

def box27031_7_gram339 : Tree 12 := .split 1 0x4297 0 7 (183543774278826) box27031_7_gram340 box27031_7_gram341
private theorem box27031_7_gram339_checked : box27031_7_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram333_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram339_run box27031_7_gram339_left_eq box27031_7_gram339_right_eq box27031_7_gram340_checked box27031_7_gram341_checked

def box27031_7_gram333 : Tree 12 := .split 1 0x7320 4 7 (-67545793703079) box27031_7_gram334 box27031_7_gram339
private theorem box27031_7_gram333_checked : box27031_7_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram317_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram333_run box27031_7_gram333_left_eq box27031_7_gram333_right_eq box27031_7_gram334_checked box27031_7_gram339_checked

def box27031_7_gram317 : Tree 12 := .split 0 0x0 0 7 (160344178163677) box27031_7_gram318 box27031_7_gram333
private theorem box27031_7_gram317_checked : box27031_7_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram285_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram317_run box27031_7_gram317_left_eq box27031_7_gram317_right_eq box27031_7_gram318_checked box27031_7_gram333_checked

def box27031_7_gram285 : Tree 12 := .split 0 0x0 0 10 (-65142783726486) box27031_7_gram286 box27031_7_gram317
theorem box27031_7_gram285_checked : box27031_7_gram285.checkToFrom row27031Orientation.signs (fun _ => false) box27031_7_gram211_right = true :=
  Tree.checkToFrom_split_eq box27031_7_gram285_run box27031_7_gram285_left_eq box27031_7_gram285_right_eq box27031_7_gram286_checked box27031_7_gram317_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
