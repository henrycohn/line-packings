module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box15.Bounds

/-! # Gram checks for row 27031 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_15_gram287_run : box27031_15_gram209_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram209_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram209_right

private def box27031_15_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram209_right 0 0 0 10 (-70647831499354) false).map Grid.toRows)
private def box27031_15_gram287_left : Option (Grid 12) := box27031_15_gram287_leftRows.map Grid.ofRows
private theorem box27031_15_gram287_left_eq : splitChild? row27031Orientation.signs box27031_15_gram209_right 0 0 0 10 (-70647831499354) false = box27031_15_gram287_left := by decide +kernel

private def box27031_15_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram209_right 0 0 0 10 (-70647831499354) true).map Grid.toRows)
private def box27031_15_gram287_right : Option (Grid 12) := box27031_15_gram287_rightRows.map Grid.ofRows
private theorem box27031_15_gram287_right_eq : splitChild? row27031Orientation.signs box27031_15_gram209_right 0 0 0 10 (-70647831499354) true = box27031_15_gram287_right := by decide +kernel

private theorem box27031_15_gram288_run : box27031_15_gram287_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram287_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram287_left

private def box27031_15_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram287_left 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram288_left : Option (Grid 12) := box27031_15_gram288_leftRows.map Grid.ofRows
private theorem box27031_15_gram288_left_eq : splitChild? row27031Orientation.signs box27031_15_gram287_left 0 0 0 7 (164743236225479) false = box27031_15_gram288_left := by decide +kernel

private def box27031_15_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram287_left 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram288_right : Option (Grid 12) := box27031_15_gram288_rightRows.map Grid.ofRows
private theorem box27031_15_gram288_right_eq : splitChild? row27031Orientation.signs box27031_15_gram287_left 0 0 0 7 (164743236225479) true = box27031_15_gram288_right := by decide +kernel

private theorem box27031_15_gram289_run : box27031_15_gram288_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram288_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram288_left

private def box27031_15_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram288_left 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram289_left : Option (Grid 12) := box27031_15_gram289_leftRows.map Grid.ofRows
private theorem box27031_15_gram289_left_eq : splitChild? row27031Orientation.signs box27031_15_gram288_left 0 0 4 7 (-74831993377562) false = box27031_15_gram289_left := by decide +kernel

private def box27031_15_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram288_left 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram289_right : Option (Grid 12) := box27031_15_gram289_rightRows.map Grid.ofRows
private theorem box27031_15_gram289_right_eq : splitChild? row27031Orientation.signs box27031_15_gram288_left 0 0 4 7 (-74831993377562) true = box27031_15_gram289_right := by decide +kernel

private def box27031_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram289_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram290_run0 : Option (Grid 12) := box27031_15_gram290_run0Rows.map Grid.ofRows
private theorem box27031_15_gram290_run0_eq : (box27031_15_gram289_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram290_run0 := by decide +kernel

private theorem box27031_15_gram290_run : box27031_15_gram289_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram290_run0 :=
  box27031_15_gram290_run0_eq

private def box27031_15_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram290_run0 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram290_left : Option (Grid 12) := box27031_15_gram290_leftRows.map Grid.ofRows
private theorem box27031_15_gram290_left_eq : splitChild? row27031Orientation.signs box27031_15_gram290_run0 0 0 0 10 (-93823002524368) false = box27031_15_gram290_left := by decide +kernel

private def box27031_15_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram290_run0 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram290_right : Option (Grid 12) := box27031_15_gram290_rightRows.map Grid.ofRows
private theorem box27031_15_gram290_right_eq : splitChild? row27031Orientation.signs box27031_15_gram290_run0 0 0 0 10 (-93823002524368) true = box27031_15_gram290_right := by decide +kernel

private def box27031_15_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram290_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310))).map Grid.toRows)
private def box27031_15_gram291_run0 : Option (Grid 12) := box27031_15_gram291_run0Rows.map Grid.ofRows
private theorem box27031_15_gram291_run0_eq : (box27031_15_gram290_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310)) = box27031_15_gram291_run0 := by decide +kernel

private theorem box27031_15_gram291_run : box27031_15_gram290_left.bind (run row27031Orientation.signs 4 0xa430a130a410a310) = box27031_15_gram291_run0 :=
  box27031_15_gram291_run0_eq

private def box27031_15_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram291_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram291_left : Option (Grid 12) := box27031_15_gram291_leftRows.map Grid.ofRows
private theorem box27031_15_gram291_left_eq : splitChild? row27031Orientation.signs box27031_15_gram291_run0 0 0 0 7 (142265425513499) false = box27031_15_gram291_left := by decide +kernel

private def box27031_15_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram291_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram291_right : Option (Grid 12) := box27031_15_gram291_rightRows.map Grid.ofRows
private theorem box27031_15_gram291_right_eq : splitChild? row27031Orientation.signs box27031_15_gram291_run0 0 0 0 7 (142265425513499) true = box27031_15_gram291_right := by decide +kernel

private def box27031_15_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram291_left.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram292_run0 : Option (Grid 12) := box27031_15_gram292_run0Rows.map Grid.ofRows
private theorem box27031_15_gram292_run0_eq : (box27031_15_gram291_left.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram292_run0 := by decide +kernel

private theorem box27031_15_gram292_run : box27031_15_gram291_left.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram292_run0 :=
  box27031_15_gram292_run0_eq

def box27031_15_gram292 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram292_checked : box27031_15_gram292.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram291_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram292_run (by decide +kernel)

private def box27031_15_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram291_right.bind (run row27031Orientation.signs 18 0xa094a974907292a1a97174a0a470a1302130a32090a79174a47132a0a270714071307320))).map Grid.toRows)
private def box27031_15_gram293_run0 : Option (Grid 12) := box27031_15_gram293_run0Rows.map Grid.ofRows
private theorem box27031_15_gram293_run0_eq : (box27031_15_gram291_right.bind (run row27031Orientation.signs 18 0xa094a974907292a1a97174a0a470a1302130a32090a79174a47132a0a270714071307320)) = box27031_15_gram293_run0 := by decide +kernel

private theorem box27031_15_gram293_run : box27031_15_gram291_right.bind (run row27031Orientation.signs 18 0xa094a974907292a1a97174a0a470a1302130a32090a79174a47132a0a270714071307320) = box27031_15_gram293_run0 :=
  box27031_15_gram293_run0_eq

def box27031_15_gram293 : Tree 12 := .close 18 0xa094a974907292a1a97174a0a470a1302130a32090a79174a47132a0a270714071307320
private theorem box27031_15_gram293_checked : box27031_15_gram293.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram291_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram293_run (by decide +kernel)

def box27031_15_gram291 : Tree 12 := .split 4 0xa430a130a410a310 0 7 (142265425513499) box27031_15_gram292 box27031_15_gram293
private theorem box27031_15_gram291_checked : box27031_15_gram291.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram290_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram291_run box27031_15_gram291_left_eq box27031_15_gram291_right_eq box27031_15_gram292_checked box27031_15_gram293_checked

private def box27031_15_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram290_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_15_gram294_run0 : Option (Grid 12) := box27031_15_gram294_run0Rows.map Grid.ofRows
private theorem box27031_15_gram294_run0_eq : (box27031_15_gram290_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_15_gram294_run0 := by decide +kernel

private theorem box27031_15_gram294_run : box27031_15_gram290_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_15_gram294_run0 :=
  box27031_15_gram294_run0_eq

private def box27031_15_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram294_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram294_left : Option (Grid 12) := box27031_15_gram294_leftRows.map Grid.ofRows
private theorem box27031_15_gram294_left_eq : splitChild? row27031Orientation.signs box27031_15_gram294_run0 0 0 0 7 (142265425513499) false = box27031_15_gram294_left := by decide +kernel

private def box27031_15_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram294_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram294_right : Option (Grid 12) := box27031_15_gram294_rightRows.map Grid.ofRows
private theorem box27031_15_gram294_right_eq : splitChild? row27031Orientation.signs box27031_15_gram294_run0 0 0 0 7 (142265425513499) true = box27031_15_gram294_right := by decide +kernel

private def box27031_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram294_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_15_gram295_run0 : Option (Grid 12) := box27031_15_gram295_run0Rows.map Grid.ofRows
private theorem box27031_15_gram295_run0_eq : (box27031_15_gram294_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_15_gram295_run0 := by decide +kernel

private theorem box27031_15_gram295_run : box27031_15_gram294_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_15_gram295_run0 :=
  box27031_15_gram295_run0_eq

def box27031_15_gram295 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_15_gram295_checked : box27031_15_gram295.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram294_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram295_run (by decide +kernel)

private def box27031_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram294_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320))).map Grid.toRows)
private def box27031_15_gram296_run0 : Option (Grid 12) := box27031_15_gram296_run0Rows.map Grid.ofRows
private theorem box27031_15_gram296_run0_eq : (box27031_15_gram294_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320)) = box27031_15_gram296_run0 := by decide +kernel

private theorem box27031_15_gram296_run : box27031_15_gram294_right.bind (run row27031Orientation.signs 10 0x74204297927442a0a470a471a270714071307320) = box27031_15_gram296_run0 :=
  box27031_15_gram296_run0_eq

def box27031_15_gram296 : Tree 12 := .close 10 0x74204297927442a0a470a471a270714071307320
private theorem box27031_15_gram296_checked : box27031_15_gram296.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram294_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram296_run (by decide +kernel)

def box27031_15_gram294 : Tree 12 := .split 2 0xa130a410 0 7 (142265425513499) box27031_15_gram295 box27031_15_gram296
private theorem box27031_15_gram294_checked : box27031_15_gram294.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram290_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram294_run box27031_15_gram294_left_eq box27031_15_gram294_right_eq box27031_15_gram295_checked box27031_15_gram296_checked

def box27031_15_gram290 : Tree 12 := .split 1 0x7340 0 10 (-93823002524368) box27031_15_gram291 box27031_15_gram294
private theorem box27031_15_gram290_checked : box27031_15_gram290.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram289_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram290_run box27031_15_gram290_left_eq box27031_15_gram290_right_eq box27031_15_gram291_checked box27031_15_gram294_checked

private theorem box27031_15_gram297_run : box27031_15_gram289_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram289_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram289_right

private def box27031_15_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram289_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram297_left : Option (Grid 12) := box27031_15_gram297_leftRows.map Grid.ofRows
private theorem box27031_15_gram297_left_eq : splitChild? row27031Orientation.signs box27031_15_gram289_right 0 0 0 10 (-93823002524368) false = box27031_15_gram297_left := by decide +kernel

private def box27031_15_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram289_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram297_right : Option (Grid 12) := box27031_15_gram297_rightRows.map Grid.ofRows
private theorem box27031_15_gram297_right_eq : splitChild? row27031Orientation.signs box27031_15_gram289_right 0 0 0 10 (-93823002524368) true = box27031_15_gram297_right := by decide +kernel

private def box27031_15_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram297_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410))).map Grid.toRows)
private def box27031_15_gram298_run0 : Option (Grid 12) := box27031_15_gram298_run0Rows.map Grid.ofRows
private theorem box27031_15_gram298_run0_eq : (box27031_15_gram297_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410)) = box27031_15_gram298_run0 := by decide +kernel

private theorem box27031_15_gram298_run : box27031_15_gram297_left.bind (run row27031Orientation.signs 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410) = box27031_15_gram298_run0 :=
  box27031_15_gram298_run0_eq

def box27031_15_gram298 : Tree 12 := .close 13 0x984098a784a790a780a787a4a974907484a074a0a470a430a410
private theorem box27031_15_gram298_checked : box27031_15_gram298.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram297_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram298_run (by decide +kernel)

private def box27031_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram297_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310))).map Grid.toRows)
private def box27031_15_gram299_run0 : Option (Grid 12) := box27031_15_gram299_run0Rows.map Grid.ofRows
private theorem box27031_15_gram299_run0_eq : (box27031_15_gram297_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310)) = box27031_15_gram299_run0 := by decide +kernel

private theorem box27031_15_gram299_run : box27031_15_gram297_right.bind (run row27031Orientation.signs 7 0x42a0423032a0a270a430a410a310) = box27031_15_gram299_run0 :=
  box27031_15_gram299_run0_eq

private def box27031_15_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram299_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram299_left : Option (Grid 12) := box27031_15_gram299_leftRows.map Grid.ofRows
private theorem box27031_15_gram299_left_eq : splitChild? row27031Orientation.signs box27031_15_gram299_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram299_left := by decide +kernel

private def box27031_15_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram299_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram299_right : Option (Grid 12) := box27031_15_gram299_rightRows.map Grid.ofRows
private theorem box27031_15_gram299_right_eq : splitChild? row27031Orientation.signs box27031_15_gram299_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram299_right := by decide +kernel

private def box27031_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram299_left.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram300_run0 : Option (Grid 12) := box27031_15_gram300_run0Rows.map Grid.ofRows
private theorem box27031_15_gram300_run0_eq : (box27031_15_gram299_left.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram300_run0 := by decide +kernel

private theorem box27031_15_gram300_run : box27031_15_gram299_left.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram300_run0 :=
  box27031_15_gram300_run0_eq

def box27031_15_gram300 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram300_checked : box27031_15_gram300.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram299_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram300_run (by decide +kernel)

private def box27031_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram299_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_15_gram301_run0 : Option (Grid 12) := box27031_15_gram301_run0Rows.map Grid.ofRows
private theorem box27031_15_gram301_run0_eq : (box27031_15_gram299_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_15_gram301_run0 := by decide +kernel

private theorem box27031_15_gram301_run : box27031_15_gram299_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_15_gram301_run0 :=
  box27031_15_gram301_run0_eq

def box27031_15_gram301 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_15_gram301_checked : box27031_15_gram301.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram299_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram301_run (by decide +kernel)

def box27031_15_gram299 : Tree 12 := .split 7 0x42a0423032a0a270a430a410a310 4 7 (-52354182665582) box27031_15_gram300 box27031_15_gram301
private theorem box27031_15_gram299_checked : box27031_15_gram299.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram297_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram299_run box27031_15_gram299_left_eq box27031_15_gram299_right_eq box27031_15_gram300_checked box27031_15_gram301_checked

def box27031_15_gram297 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram298 box27031_15_gram299
private theorem box27031_15_gram297_checked : box27031_15_gram297.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram289_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram297_run box27031_15_gram297_left_eq box27031_15_gram297_right_eq box27031_15_gram298_checked box27031_15_gram299_checked

def box27031_15_gram289 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box27031_15_gram290 box27031_15_gram297
private theorem box27031_15_gram289_checked : box27031_15_gram289.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram288_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram289_run box27031_15_gram289_left_eq box27031_15_gram289_right_eq box27031_15_gram290_checked box27031_15_gram297_checked

private def box27031_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram288_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_15_gram302_run0 : Option (Grid 12) := box27031_15_gram302_run0Rows.map Grid.ofRows
private theorem box27031_15_gram302_run0_eq : (box27031_15_gram288_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_15_gram302_run0 := by decide +kernel

private theorem box27031_15_gram302_run : box27031_15_gram288_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_15_gram302_run0 :=
  box27031_15_gram302_run0_eq

private def box27031_15_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram302_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram302_left : Option (Grid 12) := box27031_15_gram302_leftRows.map Grid.ofRows
private theorem box27031_15_gram302_left_eq : splitChild? row27031Orientation.signs box27031_15_gram302_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram302_left := by decide +kernel

private def box27031_15_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram302_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram302_right : Option (Grid 12) := box27031_15_gram302_rightRows.map Grid.ofRows
private theorem box27031_15_gram302_right_eq : splitChild? row27031Orientation.signs box27031_15_gram302_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram302_right := by decide +kernel

private def box27031_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram302_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram303_run0 : Option (Grid 12) := box27031_15_gram303_run0Rows.map Grid.ofRows
private theorem box27031_15_gram303_run0_eq : (box27031_15_gram302_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram303_run0 := by decide +kernel

private theorem box27031_15_gram303_run : box27031_15_gram302_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram303_run0 :=
  box27031_15_gram303_run0_eq

private def box27031_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram303_run0 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram303_left : Option (Grid 12) := box27031_15_gram303_leftRows.map Grid.ofRows
private theorem box27031_15_gram303_left_eq : splitChild? row27031Orientation.signs box27031_15_gram303_run0 0 0 0 10 (-93823002524368) false = box27031_15_gram303_left := by decide +kernel

private def box27031_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram303_run0 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram303_right : Option (Grid 12) := box27031_15_gram303_rightRows.map Grid.ofRows
private theorem box27031_15_gram303_right_eq : splitChild? row27031Orientation.signs box27031_15_gram303_run0 0 0 0 10 (-93823002524368) true = box27031_15_gram303_right := by decide +kernel

private def box27031_15_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram303_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310))).map Grid.toRows)
private def box27031_15_gram304_run0 : Option (Grid 12) := box27031_15_gram304_run0Rows.map Grid.ofRows
private theorem box27031_15_gram304_run0_eq : (box27031_15_gram303_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310)) = box27031_15_gram304_run0 := by decide +kernel

private theorem box27031_15_gram304_run : box27031_15_gram303_left.bind (run row27031Orientation.signs 4 0x423032a0a270a310) = box27031_15_gram304_run0 :=
  box27031_15_gram304_run0_eq

private def box27031_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram304_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram304_left : Option (Grid 12) := box27031_15_gram304_leftRows.map Grid.ofRows
private theorem box27031_15_gram304_left_eq : splitChild? row27031Orientation.signs box27031_15_gram304_run0 0 0 0 7 (187221046937459) false = box27031_15_gram304_left := by decide +kernel

private def box27031_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram304_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram304_right : Option (Grid 12) := box27031_15_gram304_rightRows.map Grid.ofRows
private theorem box27031_15_gram304_right_eq : splitChild? row27031Orientation.signs box27031_15_gram304_run0 0 0 0 7 (187221046937459) true = box27031_15_gram304_right := by decide +kernel

private def box27031_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram304_left.bind (run row27031Orientation.signs 18 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130))).map Grid.toRows)
private def box27031_15_gram305_run0 : Option (Grid 12) := box27031_15_gram305_run0Rows.map Grid.ofRows
private theorem box27031_15_gram305_run0_eq : (box27031_15_gram304_left.bind (run row27031Orientation.signs 18 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130)) = box27031_15_gram305_run0 := by decide +kernel

private theorem box27031_15_gram305_run : box27031_15_gram304_left.bind (run row27031Orientation.signs 18 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130) = box27031_15_gram305_run0 :=
  box27031_15_gram305_run0_eq

def box27031_15_gram305 : Tree 12 := .close 18 0x7240429792a1a97142a0a4707140a430a13071302130917432a0a370a270734071407130
private theorem box27031_15_gram305_checked : box27031_15_gram305.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram304_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram305_run (by decide +kernel)

private def box27031_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram304_right.bind (run row27031Orientation.signs 8 0x4231213032a07130a320a27073407320))).map Grid.toRows)
private def box27031_15_gram306_run0 : Option (Grid 12) := box27031_15_gram306_run0Rows.map Grid.ofRows
private theorem box27031_15_gram306_run0_eq : (box27031_15_gram304_right.bind (run row27031Orientation.signs 8 0x4231213032a07130a320a27073407320)) = box27031_15_gram306_run0 := by decide +kernel

private theorem box27031_15_gram306_run : box27031_15_gram304_right.bind (run row27031Orientation.signs 8 0x4231213032a07130a320a27073407320) = box27031_15_gram306_run0 :=
  box27031_15_gram306_run0_eq

private def box27031_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram306_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram306_left : Option (Grid 12) := box27031_15_gram306_leftRows.map Grid.ofRows
private theorem box27031_15_gram306_left_eq : splitChild? row27031Orientation.signs box27031_15_gram306_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram306_left := by decide +kernel

private def box27031_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram306_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram306_right : Option (Grid 12) := box27031_15_gram306_rightRows.map Grid.ofRows
private theorem box27031_15_gram306_right_eq : splitChild? row27031Orientation.signs box27031_15_gram306_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram306_right := by decide +kernel

private def box27031_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram306_left.bind (run row27031Orientation.signs 12 0x421042972143923132404297917492317194937491747140))).map Grid.toRows)
private def box27031_15_gram307_run0 : Option (Grid 12) := box27031_15_gram307_run0Rows.map Grid.ofRows
private theorem box27031_15_gram307_run0_eq : (box27031_15_gram306_left.bind (run row27031Orientation.signs 12 0x421042972143923132404297917492317194937491747140)) = box27031_15_gram307_run0 := by decide +kernel

private theorem box27031_15_gram307_run : box27031_15_gram306_left.bind (run row27031Orientation.signs 12 0x421042972143923132404297917492317194937491747140) = box27031_15_gram307_run0 :=
  box27031_15_gram307_run0_eq

def box27031_15_gram307 : Tree 12 := .close 12 0x421042972143923132404297917492317194937491747140
private theorem box27031_15_gram307_checked : box27031_15_gram307.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram306_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram307_run (by decide +kernel)

private def box27031_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram306_right.bind (run row27031Orientation.signs 7 0x7420429792319374917473407140))).map Grid.toRows)
private def box27031_15_gram308_run0 : Option (Grid 12) := box27031_15_gram308_run0Rows.map Grid.ofRows
private theorem box27031_15_gram308_run0_eq : (box27031_15_gram306_right.bind (run row27031Orientation.signs 7 0x7420429792319374917473407140)) = box27031_15_gram308_run0 := by decide +kernel

private theorem box27031_15_gram308_run : box27031_15_gram306_right.bind (run row27031Orientation.signs 7 0x7420429792319374917473407140) = box27031_15_gram308_run0 :=
  box27031_15_gram308_run0_eq

def box27031_15_gram308 : Tree 12 := .close 7 0x7420429792319374917473407140
private theorem box27031_15_gram308_checked : box27031_15_gram308.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram306_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram308_run (by decide +kernel)

def box27031_15_gram306 : Tree 12 := .split 8 0x4231213032a07130a320a27073407320 4 7 (-97309804089542) box27031_15_gram307 box27031_15_gram308
private theorem box27031_15_gram306_checked : box27031_15_gram306.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram304_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram306_run box27031_15_gram306_left_eq box27031_15_gram306_right_eq box27031_15_gram307_checked box27031_15_gram308_checked

def box27031_15_gram304 : Tree 12 := .split 4 0x423032a0a270a310 0 7 (187221046937459) box27031_15_gram305 box27031_15_gram306
private theorem box27031_15_gram304_checked : box27031_15_gram304.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram303_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram304_run box27031_15_gram304_left_eq box27031_15_gram304_right_eq box27031_15_gram305_checked box27031_15_gram306_checked

private def box27031_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram303_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310))).map Grid.toRows)
private def box27031_15_gram309_run0 : Option (Grid 12) := box27031_15_gram309_run0Rows.map Grid.ofRows
private theorem box27031_15_gram309_run0_eq : (box27031_15_gram303_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310)) = box27031_15_gram309_run0 := by decide +kernel

private theorem box27031_15_gram309_run : box27031_15_gram303_right.bind (run row27031Orientation.signs 5 0x423032a0a270a430a310) = box27031_15_gram309_run0 :=
  box27031_15_gram309_run0_eq

private def box27031_15_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram309_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram309_left : Option (Grid 12) := box27031_15_gram309_leftRows.map Grid.ofRows
private theorem box27031_15_gram309_left_eq : splitChild? row27031Orientation.signs box27031_15_gram309_run0 0 0 0 7 (187221046937459) false = box27031_15_gram309_left := by decide +kernel

private def box27031_15_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram309_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram309_right : Option (Grid 12) := box27031_15_gram309_rightRows.map Grid.ofRows
private theorem box27031_15_gram309_right_eq : splitChild? row27031Orientation.signs box27031_15_gram309_run0 0 0 0 7 (187221046937459) true = box27031_15_gram309_right := by decide +kernel

private def box27031_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram309_left.bind (run row27031Orientation.signs 15 0x7420429792a1a971a1402140917442a0a4707140a4307130a370a2707340))).map Grid.toRows)
private def box27031_15_gram310_run0 : Option (Grid 12) := box27031_15_gram310_run0Rows.map Grid.ofRows
private theorem box27031_15_gram310_run0_eq : (box27031_15_gram309_left.bind (run row27031Orientation.signs 15 0x7420429792a1a971a1402140917442a0a4707140a4307130a370a2707340)) = box27031_15_gram310_run0 := by decide +kernel

private theorem box27031_15_gram310_run : box27031_15_gram309_left.bind (run row27031Orientation.signs 15 0x7420429792a1a971a1402140917442a0a4707140a4307130a370a2707340) = box27031_15_gram310_run0 :=
  box27031_15_gram310_run0_eq

def box27031_15_gram310 : Tree 12 := .close 15 0x7420429792a1a971a1402140917442a0a4707140a4307130a370a2707340
private theorem box27031_15_gram310_checked : box27031_15_gram310.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram309_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram310_run (by decide +kernel)

private def box27031_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram309_right.bind (run row27031Orientation.signs 5 0x713042a0a27073407320))).map Grid.toRows)
private def box27031_15_gram311_run0 : Option (Grid 12) := box27031_15_gram311_run0Rows.map Grid.ofRows
private theorem box27031_15_gram311_run0_eq : (box27031_15_gram309_right.bind (run row27031Orientation.signs 5 0x713042a0a27073407320)) = box27031_15_gram311_run0 := by decide +kernel

private theorem box27031_15_gram311_run : box27031_15_gram309_right.bind (run row27031Orientation.signs 5 0x713042a0a27073407320) = box27031_15_gram311_run0 :=
  box27031_15_gram311_run0_eq

private def box27031_15_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram311_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram311_left : Option (Grid 12) := box27031_15_gram311_leftRows.map Grid.ofRows
private theorem box27031_15_gram311_left_eq : splitChild? row27031Orientation.signs box27031_15_gram311_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram311_left := by decide +kernel

private def box27031_15_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram311_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram311_right : Option (Grid 12) := box27031_15_gram311_rightRows.map Grid.ofRows
private theorem box27031_15_gram311_right_eq : splitChild? row27031Orientation.signs box27031_15_gram311_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram311_right := by decide +kernel

private def box27031_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram311_left.bind (run row27031Orientation.signs 21 0x421042972143923132a0a3402130a42042979174923132a0a3407130213093749174a470327073407140))).map Grid.toRows)
private def box27031_15_gram312_run0 : Option (Grid 12) := box27031_15_gram312_run0Rows.map Grid.ofRows
private theorem box27031_15_gram312_run0_eq : (box27031_15_gram311_left.bind (run row27031Orientation.signs 21 0x421042972143923132a0a3402130a42042979174923132a0a3407130213093749174a470327073407140)) = box27031_15_gram312_run0 := by decide +kernel

private theorem box27031_15_gram312_run : box27031_15_gram311_left.bind (run row27031Orientation.signs 21 0x421042972143923132a0a3402130a42042979174923132a0a3407130213093749174a470327073407140) = box27031_15_gram312_run0 :=
  box27031_15_gram312_run0_eq

def box27031_15_gram312 : Tree 12 := .close 21 0x421042972143923132a0a3402130a42042979174923132a0a3407130213093749174a470327073407140
private theorem box27031_15_gram312_checked : box27031_15_gram312.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram311_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram312_run (by decide +kernel)

private def box27031_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram311_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140))).map Grid.toRows)
private def box27031_15_gram313_run0 : Option (Grid 12) := box27031_15_gram313_run0Rows.map Grid.ofRows
private theorem box27031_15_gram313_run0_eq : (box27031_15_gram311_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140)) = box27031_15_gram313_run0 := by decide +kernel

private theorem box27031_15_gram313_run : box27031_15_gram311_right.bind (run row27031Orientation.signs 10 0x7420429792312130937491744270327073407140) = box27031_15_gram313_run0 :=
  box27031_15_gram313_run0_eq

def box27031_15_gram313 : Tree 12 := .close 10 0x7420429792312130937491744270327073407140
private theorem box27031_15_gram313_checked : box27031_15_gram313.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram311_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram313_run (by decide +kernel)

def box27031_15_gram311 : Tree 12 := .split 5 0x713042a0a27073407320 4 7 (-97309804089542) box27031_15_gram312 box27031_15_gram313
private theorem box27031_15_gram311_checked : box27031_15_gram311.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram309_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram311_run box27031_15_gram311_left_eq box27031_15_gram311_right_eq box27031_15_gram312_checked box27031_15_gram313_checked

def box27031_15_gram309 : Tree 12 := .split 5 0x423032a0a270a430a310 0 7 (187221046937459) box27031_15_gram310 box27031_15_gram311
private theorem box27031_15_gram309_checked : box27031_15_gram309.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram303_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram309_run box27031_15_gram309_left_eq box27031_15_gram309_right_eq box27031_15_gram310_checked box27031_15_gram311_checked

def box27031_15_gram303 : Tree 12 := .split 1 0x7340 0 10 (-93823002524368) box27031_15_gram304 box27031_15_gram309
private theorem box27031_15_gram303_checked : box27031_15_gram303.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram302_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram303_run box27031_15_gram303_left_eq box27031_15_gram303_right_eq box27031_15_gram304_checked box27031_15_gram309_checked

private theorem box27031_15_gram314_run : box27031_15_gram302_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram302_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram302_right

private def box27031_15_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram302_right 0 0 0 10 (-93823002524368) false).map Grid.toRows)
private def box27031_15_gram314_left : Option (Grid 12) := box27031_15_gram314_leftRows.map Grid.ofRows
private theorem box27031_15_gram314_left_eq : splitChild? row27031Orientation.signs box27031_15_gram302_right 0 0 0 10 (-93823002524368) false = box27031_15_gram314_left := by decide +kernel

private def box27031_15_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram302_right 0 0 0 10 (-93823002524368) true).map Grid.toRows)
private def box27031_15_gram314_right : Option (Grid 12) := box27031_15_gram314_rightRows.map Grid.ofRows
private theorem box27031_15_gram314_right_eq : splitChild? row27031Orientation.signs box27031_15_gram302_right 0 0 0 10 (-93823002524368) true = box27031_15_gram314_right := by decide +kernel

private def box27031_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram314_left.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_15_gram315_run0 : Option (Grid 12) := box27031_15_gram315_run0Rows.map Grid.ofRows
private theorem box27031_15_gram315_run0_eq : (box27031_15_gram314_left.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_15_gram315_run0 := by decide +kernel

private theorem box27031_15_gram315_run : box27031_15_gram314_left.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_15_gram315_run0 :=
  box27031_15_gram315_run0_eq

private def box27031_15_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram315_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram315_left : Option (Grid 12) := box27031_15_gram315_leftRows.map Grid.ofRows
private theorem box27031_15_gram315_left_eq : splitChild? row27031Orientation.signs box27031_15_gram315_run0 0 0 0 7 (187221046937459) false = box27031_15_gram315_left := by decide +kernel

private def box27031_15_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram315_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram315_right : Option (Grid 12) := box27031_15_gram315_rightRows.map Grid.ofRows
private theorem box27031_15_gram315_right_eq : splitChild? row27031Orientation.signs box27031_15_gram315_run0 0 0 0 7 (187221046937459) true = box27031_15_gram315_right := by decide +kernel

private def box27031_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130))).map Grid.toRows)
private def box27031_15_gram316_run0 : Option (Grid 12) := box27031_15_gram316_run0Rows.map Grid.ofRows
private theorem box27031_15_gram316_run0_eq : (box27031_15_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130)) = box27031_15_gram316_run0 := by decide +kernel

private theorem box27031_15_gram316_run : box27031_15_gram315_left.bind (run row27031Orientation.signs 4 0xa471a47071407130) = box27031_15_gram316_run0 :=
  box27031_15_gram316_run0_eq

def box27031_15_gram316 : Tree 12 := .close 4 0xa471a47071407130
private theorem box27031_15_gram316_checked : box27031_15_gram316.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram315_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram316_run (by decide +kernel)

private def box27031_15_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram315_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320))).map Grid.toRows)
private def box27031_15_gram317_run0 : Option (Grid 12) := box27031_15_gram317_run0Rows.map Grid.ofRows
private theorem box27031_15_gram317_run0_eq : (box27031_15_gram315_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320)) = box27031_15_gram317_run0 := by decide +kernel

private theorem box27031_15_gram317_run : box27031_15_gram315_right.bind (run row27031Orientation.signs 11 0x74204297927474a042a0a470a430a370a27073407320) = box27031_15_gram317_run0 :=
  box27031_15_gram317_run0_eq

def box27031_15_gram317 : Tree 12 := .close 11 0x74204297927474a042a0a470a430a370a27073407320
private theorem box27031_15_gram317_checked : box27031_15_gram317.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram315_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram317_run (by decide +kernel)

def box27031_15_gram315 : Tree 12 := .split 2 0xa130a410 0 7 (187221046937459) box27031_15_gram316 box27031_15_gram317
private theorem box27031_15_gram315_checked : box27031_15_gram315.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram314_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram315_run box27031_15_gram315_left_eq box27031_15_gram315_right_eq box27031_15_gram316_checked box27031_15_gram317_checked

private def box27031_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram314_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_15_gram318_run0 : Option (Grid 12) := box27031_15_gram318_run0Rows.map Grid.ofRows
private theorem box27031_15_gram318_run0_eq : (box27031_15_gram314_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_15_gram318_run0 := by decide +kernel

private theorem box27031_15_gram318_run : box27031_15_gram314_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_15_gram318_run0 :=
  box27031_15_gram318_run0_eq

private def box27031_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram318_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram318_left : Option (Grid 12) := box27031_15_gram318_leftRows.map Grid.ofRows
private theorem box27031_15_gram318_left_eq : splitChild? row27031Orientation.signs box27031_15_gram318_run0 0 0 0 7 (187221046937459) false = box27031_15_gram318_left := by decide +kernel

private def box27031_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram318_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram318_right : Option (Grid 12) := box27031_15_gram318_rightRows.map Grid.ofRows
private theorem box27031_15_gram318_right_eq : splitChild? row27031Orientation.signs box27031_15_gram318_run0 0 0 0 7 (187221046937459) true = box27031_15_gram318_right := by decide +kernel

private def box27031_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram318_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130))).map Grid.toRows)
private def box27031_15_gram319_run0 : Option (Grid 12) := box27031_15_gram319_run0Rows.map Grid.ofRows
private theorem box27031_15_gram319_run0_eq : (box27031_15_gram318_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130)) = box27031_15_gram319_run0 := by decide +kernel

private theorem box27031_15_gram319_run : box27031_15_gram318_left.bind (run row27031Orientation.signs 9 0x4297927474a042a0a470a471a27071407130) = box27031_15_gram319_run0 :=
  box27031_15_gram319_run0_eq

def box27031_15_gram319 : Tree 12 := .close 9 0x4297927474a042a0a470a471a27071407130
private theorem box27031_15_gram319_checked : box27031_15_gram319.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram319_run (by decide +kernel)

private def box27031_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram318_right.bind (run row27031Orientation.signs 10 0x42a0a470a430a370734070a2a27070a2a2707320))).map Grid.toRows)
private def box27031_15_gram320_run0 : Option (Grid 12) := box27031_15_gram320_run0Rows.map Grid.ofRows
private theorem box27031_15_gram320_run0_eq : (box27031_15_gram318_right.bind (run row27031Orientation.signs 10 0x42a0a470a430a370734070a2a27070a2a2707320)) = box27031_15_gram320_run0 := by decide +kernel

private theorem box27031_15_gram320_run : box27031_15_gram318_right.bind (run row27031Orientation.signs 10 0x42a0a470a430a370734070a2a27070a2a2707320) = box27031_15_gram320_run0 :=
  box27031_15_gram320_run0_eq

private def box27031_15_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram320_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram320_left : Option (Grid 12) := box27031_15_gram320_leftRows.map Grid.ofRows
private theorem box27031_15_gram320_left_eq : splitChild? row27031Orientation.signs box27031_15_gram320_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram320_left := by decide +kernel

private def box27031_15_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram320_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram320_right : Option (Grid 12) := box27031_15_gram320_rightRows.map Grid.ofRows
private theorem box27031_15_gram320_right_eq : splitChild? row27031Orientation.signs box27031_15_gram320_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram320_right := by decide +kernel

private def box27031_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram320_left.bind (run row27031Orientation.signs 2 0x42979274))).map Grid.toRows)
private def box27031_15_gram321_run0 : Option (Grid 12) := box27031_15_gram321_run0Rows.map Grid.ofRows
private theorem box27031_15_gram321_run0_eq : (box27031_15_gram320_left.bind (run row27031Orientation.signs 2 0x42979274)) = box27031_15_gram321_run0 := by decide +kernel

private theorem box27031_15_gram321_run : box27031_15_gram320_left.bind (run row27031Orientation.signs 2 0x42979274) = box27031_15_gram321_run0 :=
  box27031_15_gram321_run0_eq

def box27031_15_gram321 : Tree 12 := .close 2 0x42979274
private theorem box27031_15_gram321_checked : box27031_15_gram321.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram320_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram321_run (by decide +kernel)

private def box27031_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram320_right.bind (run row27031Orientation.signs 5 0x72407420429742a0a470))).map Grid.toRows)
private def box27031_15_gram322_run0 : Option (Grid 12) := box27031_15_gram322_run0Rows.map Grid.ofRows
private theorem box27031_15_gram322_run0_eq : (box27031_15_gram320_right.bind (run row27031Orientation.signs 5 0x72407420429742a0a470)) = box27031_15_gram322_run0 := by decide +kernel

private theorem box27031_15_gram322_run : box27031_15_gram320_right.bind (run row27031Orientation.signs 5 0x72407420429742a0a470) = box27031_15_gram322_run0 :=
  box27031_15_gram322_run0_eq

def box27031_15_gram322 : Tree 12 := .close 5 0x72407420429742a0a470
private theorem box27031_15_gram322_checked : box27031_15_gram322.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram320_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram322_run (by decide +kernel)

def box27031_15_gram320 : Tree 12 := .split 10 0x42a0a470a430a370734070a2a27070a2a2707320 4 7 (-52354182665582) box27031_15_gram321 box27031_15_gram322
private theorem box27031_15_gram320_checked : box27031_15_gram320.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram318_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram320_run box27031_15_gram320_left_eq box27031_15_gram320_right_eq box27031_15_gram321_checked box27031_15_gram322_checked

def box27031_15_gram318 : Tree 12 := .split 2 0xa130a410 0 7 (187221046937459) box27031_15_gram319 box27031_15_gram320
private theorem box27031_15_gram318_checked : box27031_15_gram318.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram314_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram318_run box27031_15_gram318_left_eq box27031_15_gram318_right_eq box27031_15_gram319_checked box27031_15_gram320_checked

def box27031_15_gram314 : Tree 12 := .split 0 0x0 0 10 (-93823002524368) box27031_15_gram315 box27031_15_gram318
private theorem box27031_15_gram314_checked : box27031_15_gram314.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram302_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram314_run box27031_15_gram314_left_eq box27031_15_gram314_right_eq box27031_15_gram315_checked box27031_15_gram318_checked

def box27031_15_gram302 : Tree 12 := .split 1 0x7320 4 7 (-74831993377562) box27031_15_gram303 box27031_15_gram314
private theorem box27031_15_gram302_checked : box27031_15_gram302.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram288_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram302_run box27031_15_gram302_left_eq box27031_15_gram302_right_eq box27031_15_gram303_checked box27031_15_gram314_checked

def box27031_15_gram288 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27031_15_gram289 box27031_15_gram302
private theorem box27031_15_gram288_checked : box27031_15_gram288.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram287_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram288_run box27031_15_gram288_left_eq box27031_15_gram288_right_eq box27031_15_gram289_checked box27031_15_gram302_checked

private theorem box27031_15_gram323_run : box27031_15_gram287_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram287_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram287_right

private def box27031_15_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram287_right 0 0 0 7 (164743236225479) false).map Grid.toRows)
private def box27031_15_gram323_left : Option (Grid 12) := box27031_15_gram323_leftRows.map Grid.ofRows
private theorem box27031_15_gram323_left_eq : splitChild? row27031Orientation.signs box27031_15_gram287_right 0 0 0 7 (164743236225479) false = box27031_15_gram323_left := by decide +kernel

private def box27031_15_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram287_right 0 0 0 7 (164743236225479) true).map Grid.toRows)
private def box27031_15_gram323_right : Option (Grid 12) := box27031_15_gram323_rightRows.map Grid.ofRows
private theorem box27031_15_gram323_right_eq : splitChild? row27031Orientation.signs box27031_15_gram287_right 0 0 0 7 (164743236225479) true = box27031_15_gram323_right := by decide +kernel

private def box27031_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram323_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram324_run0 : Option (Grid 12) := box27031_15_gram324_run0Rows.map Grid.ofRows
private theorem box27031_15_gram324_run0_eq : (box27031_15_gram323_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram324_run0 := by decide +kernel

private theorem box27031_15_gram324_run : box27031_15_gram323_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram324_run0 :=
  box27031_15_gram324_run0_eq

private def box27031_15_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram324_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram324_left : Option (Grid 12) := box27031_15_gram324_leftRows.map Grid.ofRows
private theorem box27031_15_gram324_left_eq : splitChild? row27031Orientation.signs box27031_15_gram324_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram324_left := by decide +kernel

private def box27031_15_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram324_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram324_right : Option (Grid 12) := box27031_15_gram324_rightRows.map Grid.ofRows
private theorem box27031_15_gram324_right_eq : splitChild? row27031Orientation.signs box27031_15_gram324_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram324_right := by decide +kernel

private def box27031_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram324_left.bind (run row27031Orientation.signs 1 0x7340))).map Grid.toRows)
private def box27031_15_gram325_run0 : Option (Grid 12) := box27031_15_gram325_run0Rows.map Grid.ofRows
private theorem box27031_15_gram325_run0_eq : (box27031_15_gram324_left.bind (run row27031Orientation.signs 1 0x7340)) = box27031_15_gram325_run0 := by decide +kernel

private theorem box27031_15_gram325_run : box27031_15_gram324_left.bind (run row27031Orientation.signs 1 0x7340) = box27031_15_gram325_run0 :=
  box27031_15_gram325_run0_eq

private def box27031_15_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram325_run0 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram325_left : Option (Grid 12) := box27031_15_gram325_leftRows.map Grid.ofRows
private theorem box27031_15_gram325_left_eq : splitChild? row27031Orientation.signs box27031_15_gram325_run0 0 0 0 10 (-47472660474340) false = box27031_15_gram325_left := by decide +kernel

private def box27031_15_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram325_run0 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram325_right : Option (Grid 12) := box27031_15_gram325_rightRows.map Grid.ofRows
private theorem box27031_15_gram325_right_eq : splitChild? row27031Orientation.signs box27031_15_gram325_run0 0 0 0 10 (-47472660474340) true = box27031_15_gram325_right := by decide +kernel

private def box27031_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram325_left.bind (run row27031Orientation.signs 2 0xa430a410))).map Grid.toRows)
private def box27031_15_gram326_run0 : Option (Grid 12) := box27031_15_gram326_run0Rows.map Grid.ofRows
private theorem box27031_15_gram326_run0_eq : (box27031_15_gram325_left.bind (run row27031Orientation.signs 2 0xa430a410)) = box27031_15_gram326_run0 := by decide +kernel

private theorem box27031_15_gram326_run : box27031_15_gram325_left.bind (run row27031Orientation.signs 2 0xa430a410) = box27031_15_gram326_run0 :=
  box27031_15_gram326_run0_eq

private def box27031_15_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram326_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram326_left : Option (Grid 12) := box27031_15_gram326_leftRows.map Grid.ofRows
private theorem box27031_15_gram326_left_eq : splitChild? row27031Orientation.signs box27031_15_gram326_run0 0 0 0 7 (142265425513499) false = box27031_15_gram326_left := by decide +kernel

private def box27031_15_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram326_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram326_right : Option (Grid 12) := box27031_15_gram326_rightRows.map Grid.ofRows
private theorem box27031_15_gram326_right_eq : splitChild? row27031Orientation.signs box27031_15_gram326_run0 0 0 0 7 (142265425513499) true = box27031_15_gram326_right := by decide +kernel

private def box27031_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram326_left.bind (run row27031Orientation.signs 18 0x90749072704292a1a97121a0a240a140a420742042979274917442a0a470a27071407130))).map Grid.toRows)
private def box27031_15_gram327_run0 : Option (Grid 12) := box27031_15_gram327_run0Rows.map Grid.ofRows
private theorem box27031_15_gram327_run0_eq : (box27031_15_gram326_left.bind (run row27031Orientation.signs 18 0x90749072704292a1a97121a0a240a140a420742042979274917442a0a470a27071407130)) = box27031_15_gram327_run0 := by decide +kernel

private theorem box27031_15_gram327_run : box27031_15_gram326_left.bind (run row27031Orientation.signs 18 0x90749072704292a1a97121a0a240a140a420742042979274917442a0a470a27071407130) = box27031_15_gram327_run0 :=
  box27031_15_gram327_run0_eq

def box27031_15_gram327 : Tree 12 := .close 18 0x90749072704292a1a97121a0a240a140a420742042979274917442a0a470a27071407130
private theorem box27031_15_gram327_checked : box27031_15_gram327.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram326_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram327_run (by decide +kernel)

private def box27031_15_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram326_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270))).map Grid.toRows)
private def box27031_15_gram328_run0 : Option (Grid 12) := box27031_15_gram328_run0Rows.map Grid.ofRows
private theorem box27031_15_gram328_run0_eq : (box27031_15_gram326_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270)) = box27031_15_gram328_run0 := by decide +kernel

private theorem box27031_15_gram328_run : box27031_15_gram326_right.bind (run row27031Orientation.signs 7 0x724074204297927442a0a470a270) = box27031_15_gram328_run0 :=
  box27031_15_gram328_run0_eq

def box27031_15_gram328 : Tree 12 := .close 7 0x724074204297927442a0a470a270
private theorem box27031_15_gram328_checked : box27031_15_gram328.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram326_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram328_run (by decide +kernel)

def box27031_15_gram326 : Tree 12 := .split 2 0xa430a410 0 7 (142265425513499) box27031_15_gram327 box27031_15_gram328
private theorem box27031_15_gram326_checked : box27031_15_gram326.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram325_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram326_run box27031_15_gram326_left_eq box27031_15_gram326_right_eq box27031_15_gram327_checked box27031_15_gram328_checked

private def box27031_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram325_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_15_gram329_run0 : Option (Grid 12) := box27031_15_gram329_run0Rows.map Grid.ofRows
private theorem box27031_15_gram329_run0_eq : (box27031_15_gram325_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_15_gram329_run0 := by decide +kernel

private theorem box27031_15_gram329_run : box27031_15_gram325_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_15_gram329_run0 :=
  box27031_15_gram329_run0_eq

private def box27031_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram329_run0 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram329_left : Option (Grid 12) := box27031_15_gram329_leftRows.map Grid.ofRows
private theorem box27031_15_gram329_left_eq : splitChild? row27031Orientation.signs box27031_15_gram329_run0 0 0 0 7 (142265425513499) false = box27031_15_gram329_left := by decide +kernel

private def box27031_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram329_run0 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram329_right : Option (Grid 12) := box27031_15_gram329_rightRows.map Grid.ofRows
private theorem box27031_15_gram329_right_eq : splitChild? row27031Orientation.signs box27031_15_gram329_run0 0 0 0 7 (142265425513499) true = box27031_15_gram329_right := by decide +kernel

private def box27031_15_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram329_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130))).map Grid.toRows)
private def box27031_15_gram330_run0 : Option (Grid 12) := box27031_15_gram330_run0Rows.map Grid.ofRows
private theorem box27031_15_gram330_run0_eq : (box27031_15_gram329_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130)) = box27031_15_gram330_run0 := by decide +kernel

private theorem box27031_15_gram330_run : box27031_15_gram329_left.bind (run row27031Orientation.signs 11 0x429792a1a97121a0a140917442a0a470a27071407130) = box27031_15_gram330_run0 :=
  box27031_15_gram330_run0_eq

def box27031_15_gram330 : Tree 12 := .close 11 0x429792a1a97121a0a140917442a0a470a27071407130
private theorem box27031_15_gram330_checked : box27031_15_gram330.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram329_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram330_run (by decide +kernel)

private def box27031_15_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram329_right.bind (run row27031Orientation.signs 16 0x7420429792a092a790a79072a971a1409274917442a0a470a270714071307320))).map Grid.toRows)
private def box27031_15_gram331_run0 : Option (Grid 12) := box27031_15_gram331_run0Rows.map Grid.ofRows
private theorem box27031_15_gram331_run0_eq : (box27031_15_gram329_right.bind (run row27031Orientation.signs 16 0x7420429792a092a790a79072a971a1409274917442a0a470a270714071307320)) = box27031_15_gram331_run0 := by decide +kernel

private theorem box27031_15_gram331_run : box27031_15_gram329_right.bind (run row27031Orientation.signs 16 0x7420429792a092a790a79072a971a1409274917442a0a470a270714071307320) = box27031_15_gram331_run0 :=
  box27031_15_gram331_run0_eq

def box27031_15_gram331 : Tree 12 := .close 16 0x7420429792a092a790a79072a971a1409274917442a0a470a270714071307320
private theorem box27031_15_gram331_checked : box27031_15_gram331.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram329_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram331_run (by decide +kernel)

def box27031_15_gram329 : Tree 12 := .split 1 0xa430 0 7 (142265425513499) box27031_15_gram330 box27031_15_gram331
private theorem box27031_15_gram329_checked : box27031_15_gram329.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram325_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram329_run box27031_15_gram329_left_eq box27031_15_gram329_right_eq box27031_15_gram330_checked box27031_15_gram331_checked

def box27031_15_gram325 : Tree 12 := .split 1 0x7340 0 10 (-47472660474340) box27031_15_gram326 box27031_15_gram329
private theorem box27031_15_gram325_checked : box27031_15_gram325.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram324_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram325_run box27031_15_gram325_left_eq box27031_15_gram325_right_eq box27031_15_gram326_checked box27031_15_gram329_checked

private theorem box27031_15_gram332_run : box27031_15_gram324_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram324_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram324_right

private def box27031_15_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram324_right 0 0 0 10 (-47472660474340) false).map Grid.toRows)
private def box27031_15_gram332_left : Option (Grid 12) := box27031_15_gram332_leftRows.map Grid.ofRows
private theorem box27031_15_gram332_left_eq : splitChild? row27031Orientation.signs box27031_15_gram324_right 0 0 0 10 (-47472660474340) false = box27031_15_gram332_left := by decide +kernel

private def box27031_15_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram324_right 0 0 0 10 (-47472660474340) true).map Grid.toRows)
private def box27031_15_gram332_right : Option (Grid 12) := box27031_15_gram332_rightRows.map Grid.ofRows
private theorem box27031_15_gram332_right_eq : splitChild? row27031Orientation.signs box27031_15_gram324_right 0 0 0 10 (-47472660474340) true = box27031_15_gram332_right := by decide +kernel

private def box27031_15_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram332_left.bind (run row27031Orientation.signs 8 0x7120213032a0a270a430a130a410a310))).map Grid.toRows)
private def box27031_15_gram333_run0 : Option (Grid 12) := box27031_15_gram333_run0Rows.map Grid.ofRows
private theorem box27031_15_gram333_run0_eq : (box27031_15_gram332_left.bind (run row27031Orientation.signs 8 0x7120213032a0a270a430a130a410a310)) = box27031_15_gram333_run0 := by decide +kernel

private theorem box27031_15_gram333_run : box27031_15_gram332_left.bind (run row27031Orientation.signs 8 0x7120213032a0a270a430a130a410a310) = box27031_15_gram333_run0 :=
  box27031_15_gram333_run0_eq

private def box27031_15_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram333_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram333_left : Option (Grid 12) := box27031_15_gram333_leftRows.map Grid.ofRows
private theorem box27031_15_gram333_left_eq : splitChild? row27031Orientation.signs box27031_15_gram333_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram333_left := by decide +kernel

private def box27031_15_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram333_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram333_right : Option (Grid 12) := box27031_15_gram333_rightRows.map Grid.ofRows
private theorem box27031_15_gram333_right_eq : splitChild? row27031Orientation.signs box27031_15_gram333_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram333_right := by decide +kernel

private theorem box27031_15_gram334_run : box27031_15_gram333_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram333_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram333_left

private def box27031_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram333_left 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram334_left : Option (Grid 12) := box27031_15_gram334_leftRows.map Grid.ofRows
private theorem box27031_15_gram334_left_eq : splitChild? row27031Orientation.signs box27031_15_gram333_left 0 0 0 7 (142265425513499) false = box27031_15_gram334_left := by decide +kernel

private def box27031_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram333_left 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram334_right : Option (Grid 12) := box27031_15_gram334_rightRows.map Grid.ofRows
private theorem box27031_15_gram334_right_eq : splitChild? row27031Orientation.signs box27031_15_gram333_left 0 0 0 7 (142265425513499) true = box27031_15_gram334_right := by decide +kernel

private def box27031_15_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram334_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_15_gram335_run0 : Option (Grid 12) := box27031_15_gram335_run0Rows.map Grid.ofRows
private theorem box27031_15_gram335_run0_eq : (box27031_15_gram334_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_15_gram335_run0 := by decide +kernel

private theorem box27031_15_gram335_run : box27031_15_gram334_left.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_15_gram335_run0 :=
  box27031_15_gram335_run0_eq

def box27031_15_gram335 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_15_gram335_checked : box27031_15_gram335.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram334_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram335_run (by decide +kernel)

private def box27031_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram334_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470))).map Grid.toRows)
private def box27031_15_gram336_run0 : Option (Grid 12) := box27031_15_gram336_run0Rows.map Grid.ofRows
private theorem box27031_15_gram336_run0_eq : (box27031_15_gram334_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470)) = box27031_15_gram336_run0 := by decide +kernel

private theorem box27031_15_gram336_run : box27031_15_gram334_right.bind (run row27031Orientation.signs 4 0x4297927442a0a470) = box27031_15_gram336_run0 :=
  box27031_15_gram336_run0_eq

def box27031_15_gram336 : Tree 12 := .close 4 0x4297927442a0a470
private theorem box27031_15_gram336_checked : box27031_15_gram336.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram334_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram336_run (by decide +kernel)

def box27031_15_gram334 : Tree 12 := .split 0 0x0 0 7 (142265425513499) box27031_15_gram335 box27031_15_gram336
private theorem box27031_15_gram334_checked : box27031_15_gram334.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram334_run box27031_15_gram334_left_eq box27031_15_gram334_right_eq box27031_15_gram335_checked box27031_15_gram336_checked

private def box27031_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram333_right.bind (run row27031Orientation.signs 13 0x74204297927474a042a0a47070a4a074a4717140713073417140))).map Grid.toRows)
private def box27031_15_gram337_run0 : Option (Grid 12) := box27031_15_gram337_run0Rows.map Grid.ofRows
private theorem box27031_15_gram337_run0_eq : (box27031_15_gram333_right.bind (run row27031Orientation.signs 13 0x74204297927474a042a0a47070a4a074a4717140713073417140)) = box27031_15_gram337_run0 := by decide +kernel

private theorem box27031_15_gram337_run : box27031_15_gram333_right.bind (run row27031Orientation.signs 13 0x74204297927474a042a0a47070a4a074a4717140713073417140) = box27031_15_gram337_run0 :=
  box27031_15_gram337_run0_eq

def box27031_15_gram337 : Tree 12 := .close 13 0x74204297927474a042a0a47070a4a074a4717140713073417140
private theorem box27031_15_gram337_checked : box27031_15_gram337.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram333_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram337_run (by decide +kernel)

def box27031_15_gram333 : Tree 12 := .split 8 0x7120213032a0a270a430a130a410a310 4 7 (-52354182665582) box27031_15_gram334 box27031_15_gram337
private theorem box27031_15_gram333_checked : box27031_15_gram333.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram332_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram333_run box27031_15_gram333_left_eq box27031_15_gram333_right_eq box27031_15_gram334_checked box27031_15_gram337_checked

private def box27031_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram332_right.bind (run row27031Orientation.signs 4 0x80a3a270a430a410))).map Grid.toRows)
private def box27031_15_gram338_run0 : Option (Grid 12) := box27031_15_gram338_run0Rows.map Grid.ofRows
private theorem box27031_15_gram338_run0_eq : (box27031_15_gram332_right.bind (run row27031Orientation.signs 4 0x80a3a270a430a410)) = box27031_15_gram338_run0 := by decide +kernel

private theorem box27031_15_gram338_run : box27031_15_gram332_right.bind (run row27031Orientation.signs 4 0x80a3a270a430a410) = box27031_15_gram338_run0 :=
  box27031_15_gram338_run0_eq

private def box27031_15_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram338_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram338_left : Option (Grid 12) := box27031_15_gram338_leftRows.map Grid.ofRows
private theorem box27031_15_gram338_left_eq : splitChild? row27031Orientation.signs box27031_15_gram338_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram338_left := by decide +kernel

private def box27031_15_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram338_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram338_right : Option (Grid 12) := box27031_15_gram338_rightRows.map Grid.ofRows
private theorem box27031_15_gram338_right_eq : splitChild? row27031Orientation.signs box27031_15_gram338_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram338_right := by decide +kernel

private def box27031_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram338_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470))).map Grid.toRows)
private def box27031_15_gram339_run0 : Option (Grid 12) := box27031_15_gram339_run0Rows.map Grid.ofRows
private theorem box27031_15_gram339_run0_eq : (box27031_15_gram338_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470)) = box27031_15_gram339_run0 := by decide +kernel

private theorem box27031_15_gram339_run : box27031_15_gram338_left.bind (run row27031Orientation.signs 5 0x74204297927442a0a470) = box27031_15_gram339_run0 :=
  box27031_15_gram339_run0_eq

def box27031_15_gram339 : Tree 12 := .close 5 0x74204297927442a0a470
private theorem box27031_15_gram339_checked : box27031_15_gram339.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram338_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram339_run (by decide +kernel)

private theorem box27031_15_gram340_run : box27031_15_gram338_right.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram338_right :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram338_right

private def box27031_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram338_right 0 0 0 7 (142265425513499) false).map Grid.toRows)
private def box27031_15_gram340_left : Option (Grid 12) := box27031_15_gram340_leftRows.map Grid.ofRows
private theorem box27031_15_gram340_left_eq : splitChild? row27031Orientation.signs box27031_15_gram338_right 0 0 0 7 (142265425513499) false = box27031_15_gram340_left := by decide +kernel

private def box27031_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram338_right 0 0 0 7 (142265425513499) true).map Grid.toRows)
private def box27031_15_gram340_right : Option (Grid 12) := box27031_15_gram340_rightRows.map Grid.ofRows
private theorem box27031_15_gram340_right_eq : splitChild? row27031Orientation.signs box27031_15_gram338_right 0 0 0 7 (142265425513499) true = box27031_15_gram340_right := by decide +kernel

private def box27031_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram340_left.bind (run row27031Orientation.signs 7 0x40a880a480438471a47071407130))).map Grid.toRows)
private def box27031_15_gram341_run0 : Option (Grid 12) := box27031_15_gram341_run0Rows.map Grid.ofRows
private theorem box27031_15_gram341_run0_eq : (box27031_15_gram340_left.bind (run row27031Orientation.signs 7 0x40a880a480438471a47071407130)) = box27031_15_gram341_run0 := by decide +kernel

private theorem box27031_15_gram341_run : box27031_15_gram340_left.bind (run row27031Orientation.signs 7 0x40a880a480438471a47071407130) = box27031_15_gram341_run0 :=
  box27031_15_gram341_run0_eq

def box27031_15_gram341 : Tree 12 := .close 7 0x40a880a480438471a47071407130
private theorem box27031_15_gram341_checked : box27031_15_gram341.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram341_run (by decide +kernel)

private def box27031_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram340_right.bind (run row27031Orientation.signs 16 0x9143934191409172907221a0a14092749174907442a0a470a270714071307320))).map Grid.toRows)
private def box27031_15_gram342_run0 : Option (Grid 12) := box27031_15_gram342_run0Rows.map Grid.ofRows
private theorem box27031_15_gram342_run0_eq : (box27031_15_gram340_right.bind (run row27031Orientation.signs 16 0x9143934191409172907221a0a14092749174907442a0a470a270714071307320)) = box27031_15_gram342_run0 := by decide +kernel

private theorem box27031_15_gram342_run : box27031_15_gram340_right.bind (run row27031Orientation.signs 16 0x9143934191409172907221a0a14092749174907442a0a470a270714071307320) = box27031_15_gram342_run0 :=
  box27031_15_gram342_run0_eq

def box27031_15_gram342 : Tree 12 := .close 16 0x9143934191409172907221a0a14092749174907442a0a470a270714071307320
private theorem box27031_15_gram342_checked : box27031_15_gram342.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram342_run (by decide +kernel)

def box27031_15_gram340 : Tree 12 := .split 0 0x0 0 7 (142265425513499) box27031_15_gram341 box27031_15_gram342
private theorem box27031_15_gram340_checked : box27031_15_gram340.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram338_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram340_run box27031_15_gram340_left_eq box27031_15_gram340_right_eq box27031_15_gram341_checked box27031_15_gram342_checked

def box27031_15_gram338 : Tree 12 := .split 4 0x80a3a270a430a410 4 7 (-52354182665582) box27031_15_gram339 box27031_15_gram340
private theorem box27031_15_gram338_checked : box27031_15_gram338.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram332_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram338_run box27031_15_gram338_left_eq box27031_15_gram338_right_eq box27031_15_gram339_checked box27031_15_gram340_checked

def box27031_15_gram332 : Tree 12 := .split 0 0x0 0 10 (-47472660474340) box27031_15_gram333 box27031_15_gram338
private theorem box27031_15_gram332_checked : box27031_15_gram332.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram324_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram332_run box27031_15_gram332_left_eq box27031_15_gram332_right_eq box27031_15_gram333_checked box27031_15_gram338_checked

def box27031_15_gram324 : Tree 12 := .split 1 0x7340 4 7 (-74831993377562) box27031_15_gram325 box27031_15_gram332
private theorem box27031_15_gram324_checked : box27031_15_gram324.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram323_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram324_run box27031_15_gram324_left_eq box27031_15_gram324_right_eq box27031_15_gram325_checked box27031_15_gram332_checked

private def box27031_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram323_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_15_gram343_run0 : Option (Grid 12) := box27031_15_gram343_run0Rows.map Grid.ofRows
private theorem box27031_15_gram343_run0_eq : (box27031_15_gram323_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_15_gram343_run0 := by decide +kernel

private theorem box27031_15_gram343_run : box27031_15_gram323_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_15_gram343_run0 :=
  box27031_15_gram343_run0_eq

private def box27031_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram343_run0 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27031_15_gram343_left : Option (Grid 12) := box27031_15_gram343_leftRows.map Grid.ofRows
private theorem box27031_15_gram343_left_eq : splitChild? row27031Orientation.signs box27031_15_gram343_run0 0 0 4 7 (-74831993377562) false = box27031_15_gram343_left := by decide +kernel

private def box27031_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram343_run0 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27031_15_gram343_right : Option (Grid 12) := box27031_15_gram343_rightRows.map Grid.ofRows
private theorem box27031_15_gram343_right_eq : splitChild? row27031Orientation.signs box27031_15_gram343_run0 0 0 4 7 (-74831993377562) true = box27031_15_gram343_right := by decide +kernel

private theorem box27031_15_gram344_run : box27031_15_gram343_left.bind (run row27031Orientation.signs 0 0x0) = box27031_15_gram343_left :=
  run_from_zero row27031Orientation.signs 0 box27031_15_gram343_left

private def box27031_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram343_left 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram344_left : Option (Grid 12) := box27031_15_gram344_leftRows.map Grid.ofRows
private theorem box27031_15_gram344_left_eq : splitChild? row27031Orientation.signs box27031_15_gram343_left 0 0 0 7 (187221046937459) false = box27031_15_gram344_left := by decide +kernel

private def box27031_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram343_left 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram344_right : Option (Grid 12) := box27031_15_gram344_rightRows.map Grid.ofRows
private theorem box27031_15_gram344_right_eq : splitChild? row27031Orientation.signs box27031_15_gram343_left 0 0 0 7 (187221046937459) true = box27031_15_gram344_right := by decide +kernel

private def box27031_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram344_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340))).map Grid.toRows)
private def box27031_15_gram345_run0 : Option (Grid 12) := box27031_15_gram345_run0Rows.map Grid.ofRows
private theorem box27031_15_gram345_run0_eq : (box27031_15_gram344_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340)) = box27031_15_gram345_run0 := by decide +kernel

private theorem box27031_15_gram345_run : box27031_15_gram344_left.bind (run row27031Orientation.signs 7 0x42a0a270a4304230713032707340) = box27031_15_gram345_run0 :=
  box27031_15_gram345_run0_eq

private def box27031_15_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram345_run0 0 0 4 7 (-97309804089542) false).map Grid.toRows)
private def box27031_15_gram345_left : Option (Grid 12) := box27031_15_gram345_leftRows.map Grid.ofRows
private theorem box27031_15_gram345_left_eq : splitChild? row27031Orientation.signs box27031_15_gram345_run0 0 0 4 7 (-97309804089542) false = box27031_15_gram345_left := by decide +kernel

private def box27031_15_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram345_run0 0 0 4 7 (-97309804089542) true).map Grid.toRows)
private def box27031_15_gram345_right : Option (Grid 12) := box27031_15_gram345_rightRows.map Grid.ofRows
private theorem box27031_15_gram345_right_eq : splitChild? row27031Orientation.signs box27031_15_gram345_run0 0 0 4 7 (-97309804089542) true = box27031_15_gram345_right := by decide +kernel

private def box27031_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram345_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340))).map Grid.toRows)
private def box27031_15_gram346_run0 : Option (Grid 12) := box27031_15_gram346_run0Rows.map Grid.ofRows
private theorem box27031_15_gram346_run0_eq : (box27031_15_gram345_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340)) = box27031_15_gram346_run0 := by decide +kernel

private theorem box27031_15_gram346_run : box27031_15_gram345_left.bind (run row27031Orientation.signs 9 0x742042979231213093749174427032707340) = box27031_15_gram346_run0 :=
  box27031_15_gram346_run0_eq

def box27031_15_gram346 : Tree 12 := .close 9 0x742042979231213093749174427032707340
private theorem box27031_15_gram346_checked : box27031_15_gram346.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram345_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram346_run (by decide +kernel)

private def box27031_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram345_right.bind (run row27031Orientation.signs 4 0x7420429792744270))).map Grid.toRows)
private def box27031_15_gram347_run0 : Option (Grid 12) := box27031_15_gram347_run0Rows.map Grid.ofRows
private theorem box27031_15_gram347_run0_eq : (box27031_15_gram345_right.bind (run row27031Orientation.signs 4 0x7420429792744270)) = box27031_15_gram347_run0 := by decide +kernel

private theorem box27031_15_gram347_run : box27031_15_gram345_right.bind (run row27031Orientation.signs 4 0x7420429792744270) = box27031_15_gram347_run0 :=
  box27031_15_gram347_run0_eq

def box27031_15_gram347 : Tree 12 := .close 4 0x7420429792744270
private theorem box27031_15_gram347_checked : box27031_15_gram347.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram345_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram347_run (by decide +kernel)

def box27031_15_gram345 : Tree 12 := .split 7 0x42a0a270a4304230713032707340 4 7 (-97309804089542) box27031_15_gram346 box27031_15_gram347
private theorem box27031_15_gram345_checked : box27031_15_gram345.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram344_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram345_run box27031_15_gram345_left_eq box27031_15_gram345_right_eq box27031_15_gram346_checked box27031_15_gram347_checked

private def box27031_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram344_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a270734021309374917470a2a07232a0a370a270a430713070a2a072a270a072a27073407320))).map Grid.toRows)
private def box27031_15_gram348_run0 : Option (Grid 12) := box27031_15_gram348_run0Rows.map Grid.ofRows
private theorem box27031_15_gram348_run0_eq : (box27031_15_gram344_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a270734021309374917470a2a07232a0a370a270a430713070a2a072a270a072a27073407320)) = box27031_15_gram348_run0 := by decide +kernel

private theorem box27031_15_gram348_run : box27031_15_gram344_right.bind (run row27031Orientation.signs 26 0x4297923142a032a021a0a470a370a270734021309374917470a2a07232a0a370a270a430713070a2a072a270a072a27073407320) = box27031_15_gram348_run0 :=
  box27031_15_gram348_run0_eq

def box27031_15_gram348 : Tree 12 := .close 26 0x4297923142a032a021a0a470a370a270734021309374917470a2a07232a0a370a270a430713070a2a072a270a072a27073407320
private theorem box27031_15_gram348_checked : box27031_15_gram348.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram344_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram348_run (by decide +kernel)

def box27031_15_gram344 : Tree 12 := .split 0 0x0 0 7 (187221046937459) box27031_15_gram345 box27031_15_gram348
private theorem box27031_15_gram344_checked : box27031_15_gram344.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram344_run box27031_15_gram344_left_eq box27031_15_gram344_right_eq box27031_15_gram345_checked box27031_15_gram348_checked

private def box27031_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram343_right.bind (run row27031Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27031_15_gram349_run0 : Option (Grid 12) := box27031_15_gram349_run0Rows.map Grid.ofRows
private theorem box27031_15_gram349_run0_eq : (box27031_15_gram343_right.bind (run row27031Orientation.signs 1 0x4297)) = box27031_15_gram349_run0 := by decide +kernel

private theorem box27031_15_gram349_run : box27031_15_gram343_right.bind (run row27031Orientation.signs 1 0x4297) = box27031_15_gram349_run0 :=
  box27031_15_gram349_run0_eq

private def box27031_15_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram349_run0 0 0 0 7 (187221046937459) false).map Grid.toRows)
private def box27031_15_gram349_left : Option (Grid 12) := box27031_15_gram349_leftRows.map Grid.ofRows
private theorem box27031_15_gram349_left_eq : splitChild? row27031Orientation.signs box27031_15_gram349_run0 0 0 0 7 (187221046937459) false = box27031_15_gram349_left := by decide +kernel

private def box27031_15_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram349_run0 0 0 0 7 (187221046937459) true).map Grid.toRows)
private def box27031_15_gram349_right : Option (Grid 12) := box27031_15_gram349_rightRows.map Grid.ofRows
private theorem box27031_15_gram349_right_eq : splitChild? row27031Orientation.signs box27031_15_gram349_run0 0 0 0 7 (187221046937459) true = box27031_15_gram349_right := by decide +kernel

private def box27031_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram349_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340))).map Grid.toRows)
private def box27031_15_gram350_run0 : Option (Grid 12) := box27031_15_gram350_run0Rows.map Grid.ofRows
private theorem box27031_15_gram350_run0_eq : (box27031_15_gram349_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340)) = box27031_15_gram350_run0 := by decide +kernel

private theorem box27031_15_gram350_run : box27031_15_gram349_left.bind (run row27031Orientation.signs 9 0x42a0a270a4304230a410a072a27032707340) = box27031_15_gram350_run0 :=
  box27031_15_gram350_run0_eq

private def box27031_15_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram350_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27031_15_gram350_left : Option (Grid 12) := box27031_15_gram350_leftRows.map Grid.ofRows
private theorem box27031_15_gram350_left_eq : splitChild? row27031Orientation.signs box27031_15_gram350_run0 0 0 4 7 (-52354182665582) false = box27031_15_gram350_left := by decide +kernel

private def box27031_15_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_15_gram350_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27031_15_gram350_right : Option (Grid 12) := box27031_15_gram350_rightRows.map Grid.ofRows
private theorem box27031_15_gram350_right_eq : splitChild? row27031Orientation.signs box27031_15_gram350_run0 0 0 4 7 (-52354182665582) true = box27031_15_gram350_right := by decide +kernel

private def box27031_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram350_left.bind (run row27031Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box27031_15_gram351_run0 : Option (Grid 12) := box27031_15_gram351_run0Rows.map Grid.ofRows
private theorem box27031_15_gram351_run0_eq : (box27031_15_gram350_left.bind (run row27031Orientation.signs 3 0x429792744270)) = box27031_15_gram351_run0 := by decide +kernel

private theorem box27031_15_gram351_run : box27031_15_gram350_left.bind (run row27031Orientation.signs 3 0x429792744270) = box27031_15_gram351_run0 :=
  box27031_15_gram351_run0_eq

def box27031_15_gram351 : Tree 12 := .close 3 0x429792744270
private theorem box27031_15_gram351_checked : box27031_15_gram351.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram350_left = true :=
  Tree.checkToFrom_close_eq box27031_15_gram351_run (by decide +kernel)

private def box27031_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram350_right.bind (run row27031Orientation.signs 5 0x74204297742042974270))).map Grid.toRows)
private def box27031_15_gram352_run0 : Option (Grid 12) := box27031_15_gram352_run0Rows.map Grid.ofRows
private theorem box27031_15_gram352_run0_eq : (box27031_15_gram350_right.bind (run row27031Orientation.signs 5 0x74204297742042974270)) = box27031_15_gram352_run0 := by decide +kernel

private theorem box27031_15_gram352_run : box27031_15_gram350_right.bind (run row27031Orientation.signs 5 0x74204297742042974270) = box27031_15_gram352_run0 :=
  box27031_15_gram352_run0_eq

def box27031_15_gram352 : Tree 12 := .close 5 0x74204297742042974270
private theorem box27031_15_gram352_checked : box27031_15_gram352.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram350_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram352_run (by decide +kernel)

def box27031_15_gram350 : Tree 12 := .split 9 0x42a0a270a4304230a410a072a27032707340 4 7 (-52354182665582) box27031_15_gram351 box27031_15_gram352
private theorem box27031_15_gram350_checked : box27031_15_gram350.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram349_left = true :=
  Tree.checkToFrom_split_eq box27031_15_gram350_run box27031_15_gram350_left_eq box27031_15_gram350_right_eq box27031_15_gram351_checked box27031_15_gram352_checked

private def box27031_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_15_gram349_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270))).map Grid.toRows)
private def box27031_15_gram353_run0 : Option (Grid 12) := box27031_15_gram353_run0Rows.map Grid.ofRows
private theorem box27031_15_gram353_run0_eq : (box27031_15_gram349_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270)) = box27031_15_gram353_run0 := by decide +kernel

private theorem box27031_15_gram353_run : box27031_15_gram349_right.bind (run row27031Orientation.signs 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270) = box27031_15_gram353_run0 :=
  box27031_15_gram353_run0_eq

def box27031_15_gram353 : Tree 12 := .close 15 0x4297927474a042a0a470a41070a2a072a270a43070a2a072a270a072a270
private theorem box27031_15_gram353_checked : box27031_15_gram353.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram349_right = true :=
  Tree.checkToFrom_close_eq box27031_15_gram353_run (by decide +kernel)

def box27031_15_gram349 : Tree 12 := .split 1 0x4297 0 7 (187221046937459) box27031_15_gram350 box27031_15_gram353
private theorem box27031_15_gram349_checked : box27031_15_gram349.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram349_run box27031_15_gram349_left_eq box27031_15_gram349_right_eq box27031_15_gram350_checked box27031_15_gram353_checked

def box27031_15_gram343 : Tree 12 := .split 1 0x7320 4 7 (-74831993377562) box27031_15_gram344 box27031_15_gram349
private theorem box27031_15_gram343_checked : box27031_15_gram343.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram323_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram343_run box27031_15_gram343_left_eq box27031_15_gram343_right_eq box27031_15_gram344_checked box27031_15_gram349_checked

def box27031_15_gram323 : Tree 12 := .split 0 0x0 0 7 (164743236225479) box27031_15_gram324 box27031_15_gram343
private theorem box27031_15_gram323_checked : box27031_15_gram323.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram287_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram323_run box27031_15_gram323_left_eq box27031_15_gram323_right_eq box27031_15_gram324_checked box27031_15_gram343_checked

def box27031_15_gram287 : Tree 12 := .split 0 0x0 0 10 (-70647831499354) box27031_15_gram288 box27031_15_gram323
theorem box27031_15_gram287_checked : box27031_15_gram287.checkToFrom row27031Orientation.signs (fun _ => false) box27031_15_gram209_right = true :=
  Tree.checkToFrom_split_eq box27031_15_gram287_run box27031_15_gram287_left_eq box27031_15_gram287_right_eq box27031_15_gram288_checked box27031_15_gram323_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
