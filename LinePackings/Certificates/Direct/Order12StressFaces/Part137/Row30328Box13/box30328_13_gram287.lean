module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box13.Bounds

/-! # Gram checks for row 30328 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_13_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram101_right.bind (run row30328Orientation.signs 4 0x65b775a665a771b5))).map Grid.toRows)
private def box30328_13_gram287_run0 : Option (Grid 12) := box30328_13_gram287_run0Rows.map Grid.ofRows
private theorem box30328_13_gram287_run0_eq : (box30328_13_gram101_right.bind (run row30328Orientation.signs 4 0x65b775a665a771b5)) = box30328_13_gram287_run0 := by decide +kernel

private theorem box30328_13_gram287_run : box30328_13_gram101_right.bind (run row30328Orientation.signs 4 0x65b775a665a771b5) = box30328_13_gram287_run0 :=
  box30328_13_gram287_run0_eq

private def box30328_13_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram287_run0 0 0 0 5 (159931728949547) false).map Grid.toRows)
private def box30328_13_gram287_left : Option (Grid 12) := box30328_13_gram287_leftRows.map Grid.ofRows
private theorem box30328_13_gram287_left_eq : splitChild? row30328Orientation.signs box30328_13_gram287_run0 0 0 0 5 (159931728949547) false = box30328_13_gram287_left := by decide +kernel

private def box30328_13_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram287_run0 0 0 0 5 (159931728949547) true).map Grid.toRows)
private def box30328_13_gram287_right : Option (Grid 12) := box30328_13_gram287_rightRows.map Grid.ofRows
private theorem box30328_13_gram287_right_eq : splitChild? row30328Orientation.signs box30328_13_gram287_run0 0 0 0 5 (159931728949547) true = box30328_13_gram287_right := by decide +kernel

private def box30328_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram287_left.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_13_gram288_run0 : Option (Grid 12) := box30328_13_gram288_run0Rows.map Grid.ofRows
private theorem box30328_13_gram288_run0_eq : (box30328_13_gram287_left.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_13_gram288_run0 := by decide +kernel

private theorem box30328_13_gram288_run : box30328_13_gram287_left.bind (run row30328Orientation.signs 2 0x60522150) = box30328_13_gram288_run0 :=
  box30328_13_gram288_run0_eq

private def box30328_13_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram288_run0 0 0 0 7 (67903515110447) false).map Grid.toRows)
private def box30328_13_gram288_left : Option (Grid 12) := box30328_13_gram288_leftRows.map Grid.ofRows
private theorem box30328_13_gram288_left_eq : splitChild? row30328Orientation.signs box30328_13_gram288_run0 0 0 0 7 (67903515110447) false = box30328_13_gram288_left := by decide +kernel

private def box30328_13_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram288_run0 0 0 0 7 (67903515110447) true).map Grid.toRows)
private def box30328_13_gram288_right : Option (Grid 12) := box30328_13_gram288_rightRows.map Grid.ofRows
private theorem box30328_13_gram288_right_eq : splitChild? row30328Orientation.signs box30328_13_gram288_run0 0 0 0 7 (67903515110447) true = box30328_13_gram288_right := by decide +kernel

private def box30328_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram288_left.bind (run row30328Orientation.signs 1 0x7650))).map Grid.toRows)
private def box30328_13_gram289_run0 : Option (Grid 12) := box30328_13_gram289_run0Rows.map Grid.ofRows
private theorem box30328_13_gram289_run0_eq : (box30328_13_gram288_left.bind (run row30328Orientation.signs 1 0x7650)) = box30328_13_gram289_run0 := by decide +kernel

private theorem box30328_13_gram289_run : box30328_13_gram288_left.bind (run row30328Orientation.signs 1 0x7650) = box30328_13_gram289_run0 :=
  box30328_13_gram289_run0_eq

def box30328_13_gram289 : Tree 12 := .close 1 0x7650
private theorem box30328_13_gram289_checked : box30328_13_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram289_run (by decide +kernel)

private def box30328_13_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram288_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_13_gram290_run0 : Option (Grid 12) := box30328_13_gram290_run0Rows.map Grid.ofRows
private theorem box30328_13_gram290_run0_eq : (box30328_13_gram288_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram290_run0 := by decide +kernel

private theorem box30328_13_gram290_run : box30328_13_gram288_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram290_run0 :=
  box30328_13_gram290_run0_eq

private def box30328_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram290_run0 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram290_left : Option (Grid 12) := box30328_13_gram290_leftRows.map Grid.ofRows
private theorem box30328_13_gram290_left_eq : splitChild? row30328Orientation.signs box30328_13_gram290_run0 0 0 5 7 (-78497427463298) false = box30328_13_gram290_left := by decide +kernel

private def box30328_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram290_run0 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram290_right : Option (Grid 12) := box30328_13_gram290_rightRows.map Grid.ofRows
private theorem box30328_13_gram290_right_eq : splitChild? row30328Orientation.signs box30328_13_gram290_run0 0 0 5 7 (-78497427463298) true = box30328_13_gram290_right := by decide +kernel

private def box30328_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram290_left.bind (run row30328Orientation.signs 16 0x765272a0657070a6a6b56052a0516570a120a076a6b5a0626052657065b7ba75))).map Grid.toRows)
private def box30328_13_gram291_run0 : Option (Grid 12) := box30328_13_gram291_run0Rows.map Grid.ofRows
private theorem box30328_13_gram291_run0_eq : (box30328_13_gram290_left.bind (run row30328Orientation.signs 16 0x765272a0657070a6a6b56052a0516570a120a076a6b5a0626052657065b7ba75)) = box30328_13_gram291_run0 := by decide +kernel

private theorem box30328_13_gram291_run : box30328_13_gram290_left.bind (run row30328Orientation.signs 16 0x765272a0657070a6a6b56052a0516570a120a076a6b5a0626052657065b7ba75) = box30328_13_gram291_run0 :=
  box30328_13_gram291_run0_eq

def box30328_13_gram291 : Tree 12 := .close 16 0x765272a0657070a6a6b56052a0516570a120a076a6b5a0626052657065b7ba75
private theorem box30328_13_gram291_checked : box30328_13_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram290_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram291_run (by decide +kernel)

private def box30328_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram290_right.bind (run row30328Orientation.signs 4 0x7065605265707650))).map Grid.toRows)
private def box30328_13_gram292_run0 : Option (Grid 12) := box30328_13_gram292_run0Rows.map Grid.ofRows
private theorem box30328_13_gram292_run0_eq : (box30328_13_gram290_right.bind (run row30328Orientation.signs 4 0x7065605265707650)) = box30328_13_gram292_run0 := by decide +kernel

private theorem box30328_13_gram292_run : box30328_13_gram290_right.bind (run row30328Orientation.signs 4 0x7065605265707650) = box30328_13_gram292_run0 :=
  box30328_13_gram292_run0_eq

def box30328_13_gram292 : Tree 12 := .close 4 0x7065605265707650
private theorem box30328_13_gram292_checked : box30328_13_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram290_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram292_run (by decide +kernel)

def box30328_13_gram290 : Tree 12 := .split 1 0xa073 5 7 (-78497427463298) box30328_13_gram291 box30328_13_gram292
private theorem box30328_13_gram290_checked : box30328_13_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram288_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram290_run box30328_13_gram290_left_eq box30328_13_gram290_right_eq box30328_13_gram291_checked box30328_13_gram292_checked

def box30328_13_gram288 : Tree 12 := .split 2 0x60522150 0 7 (67903515110447) box30328_13_gram289 box30328_13_gram290
private theorem box30328_13_gram288_checked : box30328_13_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram287_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram288_run box30328_13_gram288_left_eq box30328_13_gram288_right_eq box30328_13_gram289_checked box30328_13_gram290_checked

private def box30328_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram287_right.bind (run row30328Orientation.signs 4 0x6120a05260522150))).map Grid.toRows)
private def box30328_13_gram293_run0 : Option (Grid 12) := box30328_13_gram293_run0Rows.map Grid.ofRows
private theorem box30328_13_gram293_run0_eq : (box30328_13_gram287_right.bind (run row30328Orientation.signs 4 0x6120a05260522150)) = box30328_13_gram293_run0 := by decide +kernel

private theorem box30328_13_gram293_run : box30328_13_gram287_right.bind (run row30328Orientation.signs 4 0x6120a05260522150) = box30328_13_gram293_run0 :=
  box30328_13_gram293_run0_eq

private def box30328_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram293_run0 0 0 0 7 (67047317874557) false).map Grid.toRows)
private def box30328_13_gram293_left : Option (Grid 12) := box30328_13_gram293_leftRows.map Grid.ofRows
private theorem box30328_13_gram293_left_eq : splitChild? row30328Orientation.signs box30328_13_gram293_run0 0 0 0 7 (67047317874557) false = box30328_13_gram293_left := by decide +kernel

private def box30328_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram293_run0 0 0 0 7 (67047317874557) true).map Grid.toRows)
private def box30328_13_gram293_right : Option (Grid 12) := box30328_13_gram293_rightRows.map Grid.ofRows
private theorem box30328_13_gram293_right_eq : splitChild? row30328Orientation.signs box30328_13_gram293_run0 0 0 0 7 (67047317874557) true = box30328_13_gram293_right := by decide +kernel

private theorem box30328_13_gram294_run : box30328_13_gram293_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram293_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram293_left

private def box30328_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram293_left 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram294_left : Option (Grid 12) := box30328_13_gram294_leftRows.map Grid.ofRows
private theorem box30328_13_gram294_left_eq : splitChild? row30328Orientation.signs box30328_13_gram293_left 0 0 5 7 (-78497427463298) false = box30328_13_gram294_left := by decide +kernel

private def box30328_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram293_left 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram294_right : Option (Grid 12) := box30328_13_gram294_rightRows.map Grid.ofRows
private theorem box30328_13_gram294_right_eq : splitChild? row30328Orientation.signs box30328_13_gram293_left 0 0 5 7 (-78497427463298) true = box30328_13_gram294_right := by decide +kernel

private def box30328_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram294_left.bind (run row30328Orientation.signs 32 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a672a6a076a6b571a5a165605265706170652071a5a165605265706170652071a5a1656052657061706520605265706520712072b56052657065b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_13_gram295_run0 : Option (Grid 12) := box30328_13_gram295_run0Rows.map Grid.ofRows
private theorem box30328_13_gram295_run0_eq : (box30328_13_gram294_left.bind (run row30328Orientation.signs 32 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a672a6a076a6b571a5a165605265706170652071a5a165605265706170652071a5a1656052657061706520605265706520712072b56052657065b7b2a6a6b5ba75)) = box30328_13_gram295_run0 := by decide +kernel

private def box30328_13_gram295_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram295_run0.bind (run row30328Orientation.signs 23 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a6))).map Grid.toRows)
private def box30328_13_gram295_run32 : Option (Grid 12) := box30328_13_gram295_run32Rows.map Grid.ofRows
private theorem box30328_13_gram295_run32_eq : (box30328_13_gram295_run0.bind (run row30328Orientation.signs 23 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a6)) = box30328_13_gram295_run32 := by decide +kernel

private theorem box30328_13_gram295_run : box30328_13_gram294_left.bind (run row30328Orientation.signs 55 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a672a6a076a6b571a5a165605265706170652071a5a165605265706170652071a5a1656052657061706520605265706520712072b56052657065b7b2a6a6b5ba75) = box30328_13_gram295_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a672a6a076a6b571a5a165605265706170652071a5a165605265706170652071a5a1656052657061706520605265706520712072b56052657065b7b2a6a6b5ba75 box30328_13_gram295_run0_eq (box30328_13_gram295_run32_eq)

def box30328_13_gram295 : Tree 12 := .close 55 0x217072507150215075207120507660757265706565727562765272a0a05172b571a5a1656570617065207120b2a672a6a076a6b571a5a165605265706170652071a5a165605265706170652071a5a1656052657061706520605265706520712072b56052657065b7b2a6a6b5ba75
private theorem box30328_13_gram295_checked : box30328_13_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram294_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram295_run (by decide +kernel)

private def box30328_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram294_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_13_gram296_run0 : Option (Grid 12) := box30328_13_gram296_run0Rows.map Grid.ofRows
private theorem box30328_13_gram296_run0_eq : (box30328_13_gram294_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_13_gram296_run0 := by decide +kernel

private theorem box30328_13_gram296_run : box30328_13_gram294_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_13_gram296_run0 :=
  box30328_13_gram296_run0_eq

def box30328_13_gram296 : Tree 12 := .close 3 0x706550626570
private theorem box30328_13_gram296_checked : box30328_13_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram294_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram296_run (by decide +kernel)

def box30328_13_gram294 : Tree 12 := .split 0 0x0 5 7 (-78497427463298) box30328_13_gram295 box30328_13_gram296
private theorem box30328_13_gram294_checked : box30328_13_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram294_run box30328_13_gram294_left_eq box30328_13_gram294_right_eq box30328_13_gram295_checked box30328_13_gram296_checked

private def box30328_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram293_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_13_gram297_run0 : Option (Grid 12) := box30328_13_gram297_run0Rows.map Grid.ofRows
private theorem box30328_13_gram297_run0_eq : (box30328_13_gram293_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_13_gram297_run0 := by decide +kernel

private theorem box30328_13_gram297_run : box30328_13_gram293_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_13_gram297_run0 :=
  box30328_13_gram297_run0_eq

private def box30328_13_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram297_run0 0 0 5 7 (-78497427463298) false).map Grid.toRows)
private def box30328_13_gram297_left : Option (Grid 12) := box30328_13_gram297_leftRows.map Grid.ofRows
private theorem box30328_13_gram297_left_eq : splitChild? row30328Orientation.signs box30328_13_gram297_run0 0 0 5 7 (-78497427463298) false = box30328_13_gram297_left := by decide +kernel

private def box30328_13_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram297_run0 0 0 5 7 (-78497427463298) true).map Grid.toRows)
private def box30328_13_gram297_right : Option (Grid 12) := box30328_13_gram297_rightRows.map Grid.ofRows
private theorem box30328_13_gram297_right_eq : splitChild? row30328Orientation.signs box30328_13_gram297_run0 0 0 5 7 (-78497427463298) true = box30328_13_gram297_right := by decide +kernel

private def box30328_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram297_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_13_gram298_run0 : Option (Grid 12) := box30328_13_gram298_run0Rows.map Grid.ofRows
private theorem box30328_13_gram298_run0_eq : (box30328_13_gram297_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75)) = box30328_13_gram298_run0 := by decide +kernel

private theorem box30328_13_gram298_run : box30328_13_gram297_left.bind (run row30328Orientation.signs 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75) = box30328_13_gram298_run0 :=
  box30328_13_gram298_run0_eq

private def box30328_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram298_run0 0 0 0 5 (183152831718295) false).map Grid.toRows)
private def box30328_13_gram298_left : Option (Grid 12) := box30328_13_gram298_leftRows.map Grid.ofRows
private theorem box30328_13_gram298_left_eq : splitChild? row30328Orientation.signs box30328_13_gram298_run0 0 0 0 5 (183152831718295) false = box30328_13_gram298_left := by decide +kernel

private def box30328_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram298_run0 0 0 0 5 (183152831718295) true).map Grid.toRows)
private def box30328_13_gram298_right : Option (Grid 12) := box30328_13_gram298_rightRows.map Grid.ofRows
private theorem box30328_13_gram298_right_eq : splitChild? row30328Orientation.signs box30328_13_gram298_run0 0 0 0 5 (183152831718295) true = box30328_13_gram298_right := by decide +kernel

private def box30328_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram298_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_13_gram299_run0 : Option (Grid 12) := box30328_13_gram299_run0Rows.map Grid.ofRows
private theorem box30328_13_gram299_run0_eq : (box30328_13_gram298_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_13_gram299_run0 := by decide +kernel

private theorem box30328_13_gram299_run : box30328_13_gram298_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_13_gram299_run0 :=
  box30328_13_gram299_run0_eq

private def box30328_13_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram299_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram299_left : Option (Grid 12) := box30328_13_gram299_leftRows.map Grid.ofRows
private theorem box30328_13_gram299_left_eq : splitChild? row30328Orientation.signs box30328_13_gram299_run0 0 0 0 7 (90268420643304) false = box30328_13_gram299_left := by decide +kernel

private def box30328_13_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram299_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram299_right : Option (Grid 12) := box30328_13_gram299_rightRows.map Grid.ofRows
private theorem box30328_13_gram299_right_eq : splitChild? row30328Orientation.signs box30328_13_gram299_run0 0 0 0 7 (90268420643304) true = box30328_13_gram299_right := by decide +kernel

private def box30328_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram299_left.bind (run row30328Orientation.signs 17 0x50a770a6a076a6b5ba756052a051657075607650a1506520a120a076a6b560526570))).map Grid.toRows)
private def box30328_13_gram300_run0 : Option (Grid 12) := box30328_13_gram300_run0Rows.map Grid.ofRows
private theorem box30328_13_gram300_run0_eq : (box30328_13_gram299_left.bind (run row30328Orientation.signs 17 0x50a770a6a076a6b5ba756052a051657075607650a1506520a120a076a6b560526570)) = box30328_13_gram300_run0 := by decide +kernel

private theorem box30328_13_gram300_run : box30328_13_gram299_left.bind (run row30328Orientation.signs 17 0x50a770a6a076a6b5ba756052a051657075607650a1506520a120a076a6b560526570) = box30328_13_gram300_run0 :=
  box30328_13_gram300_run0_eq

def box30328_13_gram300 : Tree 12 := .close 17 0x50a770a6a076a6b5ba756052a051657075607650a1506520a120a076a6b560526570
private theorem box30328_13_gram300_checked : box30328_13_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram299_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram300_run (by decide +kernel)

private def box30328_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram299_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073))).map Grid.toRows)
private def box30328_13_gram301_run0 : Option (Grid 12) := box30328_13_gram301_run0Rows.map Grid.ofRows
private theorem box30328_13_gram301_run0_eq : (box30328_13_gram299_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073)) = box30328_13_gram301_run0 := by decide +kernel

private theorem box30328_13_gram301_run : box30328_13_gram299_right.bind (run row30328Orientation.signs 8 0x80528230327082b672a08670a0738073) = box30328_13_gram301_run0 :=
  box30328_13_gram301_run0_eq

private def box30328_13_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram301_run0 0 0 5 7 (-98560584342696) false).map Grid.toRows)
private def box30328_13_gram301_left : Option (Grid 12) := box30328_13_gram301_leftRows.map Grid.ofRows
private theorem box30328_13_gram301_left_eq : splitChild? row30328Orientation.signs box30328_13_gram301_run0 0 0 5 7 (-98560584342696) false = box30328_13_gram301_left := by decide +kernel

private def box30328_13_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram301_run0 0 0 5 7 (-98560584342696) true).map Grid.toRows)
private def box30328_13_gram301_right : Option (Grid 12) := box30328_13_gram301_rightRows.map Grid.ofRows
private theorem box30328_13_gram301_right_eq : splitChild? row30328Orientation.signs box30328_13_gram301_run0 0 0 5 7 (-98560584342696) true = box30328_13_gram301_right := by decide +kernel

private def box30328_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram301_left.bind (run row30328Orientation.signs 31 0x607560737063657272a06370763063b8b376a2b58670637087306372a0728052605282a063b8a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b572b5ba75))).map Grid.toRows)
private def box30328_13_gram302_run0 : Option (Grid 12) := box30328_13_gram302_run0Rows.map Grid.ofRows
private theorem box30328_13_gram302_run0_eq : (box30328_13_gram301_left.bind (run row30328Orientation.signs 31 0x607560737063657272a06370763063b8b376a2b58670637087306372a0728052605282a063b8a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b572b5ba75)) = box30328_13_gram302_run0 := by decide +kernel

private theorem box30328_13_gram302_run : box30328_13_gram301_left.bind (run row30328Orientation.signs 31 0x607560737063657272a06370763063b8b376a2b58670637087306372a0728052605282a063b8a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b572b5ba75) = box30328_13_gram302_run0 :=
  box30328_13_gram302_run0_eq

def box30328_13_gram302 : Tree 12 := .close 31 0x607560737063657272a06370763063b8b376a2b58670637087306372a0728052605282a063b8a8b765b7b3a782b6b2a6a076a8b587b5a6b5a2b572b5ba75
private theorem box30328_13_gram302_checked : box30328_13_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram301_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram302_run (by decide +kernel)

private def box30328_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram301_right.bind (run row30328Orientation.signs 12 0x8760873080b6b0a6a076a6b5ba758675b065657260526570))).map Grid.toRows)
private def box30328_13_gram303_run0 : Option (Grid 12) := box30328_13_gram303_run0Rows.map Grid.ofRows
private theorem box30328_13_gram303_run0_eq : (box30328_13_gram301_right.bind (run row30328Orientation.signs 12 0x8760873080b6b0a6a076a6b5ba758675b065657260526570)) = box30328_13_gram303_run0 := by decide +kernel

private theorem box30328_13_gram303_run : box30328_13_gram301_right.bind (run row30328Orientation.signs 12 0x8760873080b6b0a6a076a6b5ba758675b065657260526570) = box30328_13_gram303_run0 :=
  box30328_13_gram303_run0_eq

def box30328_13_gram303 : Tree 12 := .close 12 0x8760873080b6b0a6a076a6b5ba758675b065657260526570
private theorem box30328_13_gram303_checked : box30328_13_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram303_run (by decide +kernel)

def box30328_13_gram301 : Tree 12 := .split 8 0x80528230327082b672a08670a0738073 5 7 (-98560584342696) box30328_13_gram302 box30328_13_gram303
private theorem box30328_13_gram301_checked : box30328_13_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram299_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram301_run box30328_13_gram301_left_eq box30328_13_gram301_right_eq box30328_13_gram302_checked box30328_13_gram303_checked

def box30328_13_gram299 : Tree 12 := .split 3 0xb05260522150 0 7 (90268420643304) box30328_13_gram300 box30328_13_gram301
private theorem box30328_13_gram299_checked : box30328_13_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram298_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram299_run box30328_13_gram299_left_eq box30328_13_gram299_right_eq box30328_13_gram300_checked box30328_13_gram301_checked

private def box30328_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram298_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520))).map Grid.toRows)
private def box30328_13_gram304_run0 : Option (Grid 12) := box30328_13_gram304_run0Rows.map Grid.ofRows
private theorem box30328_13_gram304_run0_eq : (box30328_13_gram298_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520)) = box30328_13_gram304_run0 := by decide +kernel

private theorem box30328_13_gram304_run : box30328_13_gram298_right.bind (run row30328Orientation.signs 6 0x60526520a052605221506520) = box30328_13_gram304_run0 :=
  box30328_13_gram304_run0_eq

private def box30328_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram304_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram304_left : Option (Grid 12) := box30328_13_gram304_leftRows.map Grid.ofRows
private theorem box30328_13_gram304_left_eq : splitChild? row30328Orientation.signs box30328_13_gram304_run0 0 0 0 7 (90268420643304) false = box30328_13_gram304_left := by decide +kernel

private def box30328_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram304_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram304_right : Option (Grid 12) := box30328_13_gram304_rightRows.map Grid.ofRows
private theorem box30328_13_gram304_right_eq : splitChild? row30328Orientation.signs box30328_13_gram304_run0 0 0 0 7 (90268420643304) true = box30328_13_gram304_right := by decide +kernel

private def box30328_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram304_left.bind (run row30328Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box30328_13_gram305_run0 : Option (Grid 12) := box30328_13_gram305_run0Rows.map Grid.ofRows
private theorem box30328_13_gram305_run0_eq : (box30328_13_gram304_left.bind (run row30328Orientation.signs 2 0x60526520)) = box30328_13_gram305_run0 := by decide +kernel

private theorem box30328_13_gram305_run : box30328_13_gram304_left.bind (run row30328Orientation.signs 2 0x60526520) = box30328_13_gram305_run0 :=
  box30328_13_gram305_run0_eq

private def box30328_13_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram305_run0 0 0 5 7 (-98560584342696) false).map Grid.toRows)
private def box30328_13_gram305_left : Option (Grid 12) := box30328_13_gram305_leftRows.map Grid.ofRows
private theorem box30328_13_gram305_left_eq : splitChild? row30328Orientation.signs box30328_13_gram305_run0 0 0 5 7 (-98560584342696) false = box30328_13_gram305_left := by decide +kernel

private def box30328_13_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram305_run0 0 0 5 7 (-98560584342696) true).map Grid.toRows)
private def box30328_13_gram305_right : Option (Grid 12) := box30328_13_gram305_rightRows.map Grid.ofRows
private theorem box30328_13_gram305_right_eq : splitChild? row30328Orientation.signs box30328_13_gram305_run0 0 0 5 7 (-98560584342696) true = box30328_13_gram305_right := by decide +kernel

private def box30328_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram305_left.bind (run row30328Orientation.signs 14 0x8765b1a5a15232706520a2b5605272a065b7b3a7b2a6a6b572b5ba75))).map Grid.toRows)
private def box30328_13_gram306_run0 : Option (Grid 12) := box30328_13_gram306_run0Rows.map Grid.ofRows
private theorem box30328_13_gram306_run0_eq : (box30328_13_gram305_left.bind (run row30328Orientation.signs 14 0x8765b1a5a15232706520a2b5605272a065b7b3a7b2a6a6b572b5ba75)) = box30328_13_gram306_run0 := by decide +kernel

private theorem box30328_13_gram306_run : box30328_13_gram305_left.bind (run row30328Orientation.signs 14 0x8765b1a5a15232706520a2b5605272a065b7b3a7b2a6a6b572b5ba75) = box30328_13_gram306_run0 :=
  box30328_13_gram306_run0_eq

private def box30328_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram306_run0 0 0 0 5 (194763383102669) false).map Grid.toRows)
private def box30328_13_gram306_left : Option (Grid 12) := box30328_13_gram306_leftRows.map Grid.ofRows
private theorem box30328_13_gram306_left_eq : splitChild? row30328Orientation.signs box30328_13_gram306_run0 0 0 0 5 (194763383102669) false = box30328_13_gram306_left := by decide +kernel

private def box30328_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram306_run0 0 0 0 5 (194763383102669) true).map Grid.toRows)
private def box30328_13_gram306_right : Option (Grid 12) := box30328_13_gram306_rightRows.map Grid.ofRows
private theorem box30328_13_gram306_right_eq : splitChild? row30328Orientation.signs box30328_13_gram306_run0 0 0 0 5 (194763383102669) true = box30328_13_gram306_right := by decide +kernel

private def box30328_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram306_left.bind (run row30328Orientation.signs 13 0x21707250715072b571a5b275a1757120721071a5a152b2512150))).map Grid.toRows)
private def box30328_13_gram307_run0 : Option (Grid 12) := box30328_13_gram307_run0Rows.map Grid.ofRows
private theorem box30328_13_gram307_run0_eq : (box30328_13_gram306_left.bind (run row30328Orientation.signs 13 0x21707250715072b571a5b275a1757120721071a5a152b2512150)) = box30328_13_gram307_run0 := by decide +kernel

private theorem box30328_13_gram307_run : box30328_13_gram306_left.bind (run row30328Orientation.signs 13 0x21707250715072b571a5b275a1757120721071a5a152b2512150) = box30328_13_gram307_run0 :=
  box30328_13_gram307_run0_eq

def box30328_13_gram307 : Tree 12 := .close 13 0x21707250715072b571a5b275a1757120721071a5a152b2512150
private theorem box30328_13_gram307_checked : box30328_13_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram306_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram307_run (by decide +kernel)

private def box30328_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram306_right.bind (run row30328Orientation.signs 32 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b686758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520))).map Grid.toRows)
private def box30328_13_gram308_run0 : Option (Grid 12) := box30328_13_gram308_run0Rows.map Grid.ofRows
private theorem box30328_13_gram308_run0_eq : (box30328_13_gram306_right.bind (run row30328Orientation.signs 32 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b686758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520)) = box30328_13_gram308_run0 := by decide +kernel

private def box30328_13_gram308_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram308_run0.bind (run row30328Orientation.signs 18 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b68675))).map Grid.toRows)
private def box30328_13_gram308_run32 : Option (Grid 12) := box30328_13_gram308_run32Rows.map Grid.ofRows
private theorem box30328_13_gram308_run32_eq : (box30328_13_gram308_run0.bind (run row30328Orientation.signs 18 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b68675)) = box30328_13_gram308_run32 := by decide +kernel

private theorem box30328_13_gram308_run : box30328_13_gram306_right.bind (run row30328Orientation.signs 50 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b686758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520) = box30328_13_gram308_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b686758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520 box30328_13_gram308_run0_eq (box30328_13_gram308_run32_eq)

def box30328_13_gram308 : Tree 12 := .close 50 0x76207285768360738760873063b882b68073805282a0867063708730b310a8b782b686758765807380a263723172a0726072b052b251b051a05182a032708230652071207210a8b782b6a2b572b5b1a571a5867587658073a152a0526052b25121506520
private theorem box30328_13_gram308_checked : box30328_13_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram306_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram308_run (by decide +kernel)

def box30328_13_gram306 : Tree 12 := .split 14 0x8765b1a5a15232706520a2b5605272a065b7b3a7b2a6a6b572b5ba75 0 5 (194763383102669) box30328_13_gram307 box30328_13_gram308
private theorem box30328_13_gram306_checked : box30328_13_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram305_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram306_run box30328_13_gram306_left_eq box30328_13_gram306_right_eq box30328_13_gram307_checked box30328_13_gram308_checked

private def box30328_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram305_right.bind (run row30328Orientation.signs 25 0x80738052827087607250873082b680b6b2a672a6a6b58675b2657265b0658073b052605265706520b0a787b5ba7560526570))).map Grid.toRows)
private def box30328_13_gram309_run0 : Option (Grid 12) := box30328_13_gram309_run0Rows.map Grid.ofRows
private theorem box30328_13_gram309_run0_eq : (box30328_13_gram305_right.bind (run row30328Orientation.signs 25 0x80738052827087607250873082b680b6b2a672a6a6b58675b2657265b0658073b052605265706520b0a787b5ba7560526570)) = box30328_13_gram309_run0 := by decide +kernel

private theorem box30328_13_gram309_run : box30328_13_gram305_right.bind (run row30328Orientation.signs 25 0x80738052827087607250873082b680b6b2a672a6a6b58675b2657265b0658073b052605265706520b0a787b5ba7560526570) = box30328_13_gram309_run0 :=
  box30328_13_gram309_run0_eq

def box30328_13_gram309 : Tree 12 := .close 25 0x80738052827087607250873082b680b6b2a672a6a6b58675b2657265b0658073b052605265706520b0a787b5ba7560526570
private theorem box30328_13_gram309_checked : box30328_13_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram309_run (by decide +kernel)

def box30328_13_gram305 : Tree 12 := .split 2 0x60526520 5 7 (-98560584342696) box30328_13_gram306 box30328_13_gram309
private theorem box30328_13_gram305_checked : box30328_13_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram305_run box30328_13_gram305_left_eq box30328_13_gram305_right_eq box30328_13_gram306_checked box30328_13_gram309_checked

private def box30328_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram304_right.bind (run row30328Orientation.signs 6 0x807372a06520a07360526520))).map Grid.toRows)
private def box30328_13_gram310_run0 : Option (Grid 12) := box30328_13_gram310_run0Rows.map Grid.ofRows
private theorem box30328_13_gram310_run0_eq : (box30328_13_gram304_right.bind (run row30328Orientation.signs 6 0x807372a06520a07360526520)) = box30328_13_gram310_run0 := by decide +kernel

private theorem box30328_13_gram310_run : box30328_13_gram304_right.bind (run row30328Orientation.signs 6 0x807372a06520a07360526520) = box30328_13_gram310_run0 :=
  box30328_13_gram310_run0_eq

private def box30328_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram310_run0 0 0 5 7 (-98560584342696) false).map Grid.toRows)
private def box30328_13_gram310_left : Option (Grid 12) := box30328_13_gram310_leftRows.map Grid.ofRows
private theorem box30328_13_gram310_left_eq : splitChild? row30328Orientation.signs box30328_13_gram310_run0 0 0 5 7 (-98560584342696) false = box30328_13_gram310_left := by decide +kernel

private def box30328_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram310_run0 0 0 5 7 (-98560584342696) true).map Grid.toRows)
private def box30328_13_gram310_right : Option (Grid 12) := box30328_13_gram310_rightRows.map Grid.ofRows
private theorem box30328_13_gram310_right_eq : splitChild? row30328Orientation.signs box30328_13_gram310_run0 0 0 5 7 (-98560584342696) true = box30328_13_gram310_right := by decide +kernel

private def box30328_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram310_left.bind (run row30328Orientation.signs 22 0x763063b8b376867360736370763063b8b37660526370652063b863726052327065b7b3a772b5ba7586758765))).map Grid.toRows)
private def box30328_13_gram311_run0 : Option (Grid 12) := box30328_13_gram311_run0Rows.map Grid.ofRows
private theorem box30328_13_gram311_run0_eq : (box30328_13_gram310_left.bind (run row30328Orientation.signs 22 0x763063b8b376867360736370763063b8b37660526370652063b863726052327065b7b3a772b5ba7586758765)) = box30328_13_gram311_run0 := by decide +kernel

private theorem box30328_13_gram311_run : box30328_13_gram310_left.bind (run row30328Orientation.signs 22 0x763063b8b376867360736370763063b8b37660526370652063b863726052327065b7b3a772b5ba7586758765) = box30328_13_gram311_run0 :=
  box30328_13_gram311_run0_eq

def box30328_13_gram311 : Tree 12 := .close 22 0x763063b8b376867360736370763063b8b37660526370652063b863726052327065b7b3a772b5ba7586758765
private theorem box30328_13_gram311_checked : box30328_13_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram310_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram311_run (by decide +kernel)

private def box30328_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram310_right.bind (run row30328Orientation.signs 16 0x7680873080738052605282a0a8b765b782b6b2a6a076a6b5ba75867587656572))).map Grid.toRows)
private def box30328_13_gram312_run0 : Option (Grid 12) := box30328_13_gram312_run0Rows.map Grid.ofRows
private theorem box30328_13_gram312_run0_eq : (box30328_13_gram310_right.bind (run row30328Orientation.signs 16 0x7680873080738052605282a0a8b765b782b6b2a6a076a6b5ba75867587656572)) = box30328_13_gram312_run0 := by decide +kernel

private theorem box30328_13_gram312_run : box30328_13_gram310_right.bind (run row30328Orientation.signs 16 0x7680873080738052605282a0a8b765b782b6b2a6a076a6b5ba75867587656572) = box30328_13_gram312_run0 :=
  box30328_13_gram312_run0_eq

def box30328_13_gram312 : Tree 12 := .close 16 0x7680873080738052605282a0a8b765b782b6b2a6a076a6b5ba75867587656572
private theorem box30328_13_gram312_checked : box30328_13_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram310_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram312_run (by decide +kernel)

def box30328_13_gram310 : Tree 12 := .split 6 0x807372a06520a07360526520 5 7 (-98560584342696) box30328_13_gram311 box30328_13_gram312
private theorem box30328_13_gram310_checked : box30328_13_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram310_run box30328_13_gram310_left_eq box30328_13_gram310_right_eq box30328_13_gram311_checked box30328_13_gram312_checked

def box30328_13_gram304 : Tree 12 := .split 6 0x60526520a052605221506520 0 7 (90268420643304) box30328_13_gram305 box30328_13_gram310
private theorem box30328_13_gram304_checked : box30328_13_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram298_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram304_run box30328_13_gram304_left_eq box30328_13_gram304_right_eq box30328_13_gram305_checked box30328_13_gram310_checked

def box30328_13_gram298 : Tree 12 := .split 8 0xb2a672b5a6b765b7b2a687b5a6b5ba75 0 5 (183152831718295) box30328_13_gram299 box30328_13_gram304
private theorem box30328_13_gram298_checked : box30328_13_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram297_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram298_run box30328_13_gram298_left_eq box30328_13_gram298_right_eq box30328_13_gram299_checked box30328_13_gram304_checked

private def box30328_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram297_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_13_gram313_run0 : Option (Grid 12) := box30328_13_gram313_run0Rows.map Grid.ofRows
private theorem box30328_13_gram313_run0_eq : (box30328_13_gram297_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_13_gram313_run0 := by decide +kernel

private theorem box30328_13_gram313_run : box30328_13_gram297_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_13_gram313_run0 :=
  box30328_13_gram313_run0_eq

def box30328_13_gram313 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_13_gram313_checked : box30328_13_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram297_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram313_run (by decide +kernel)

def box30328_13_gram297 : Tree 12 := .split 1 0xa073 5 7 (-78497427463298) box30328_13_gram298 box30328_13_gram313
private theorem box30328_13_gram297_checked : box30328_13_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram297_run box30328_13_gram297_left_eq box30328_13_gram297_right_eq box30328_13_gram298_checked box30328_13_gram313_checked

def box30328_13_gram293 : Tree 12 := .split 4 0x6120a05260522150 0 7 (67047317874557) box30328_13_gram294 box30328_13_gram297
private theorem box30328_13_gram293_checked : box30328_13_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram287_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram293_run box30328_13_gram293_left_eq box30328_13_gram293_right_eq box30328_13_gram294_checked box30328_13_gram297_checked

def box30328_13_gram287 : Tree 12 := .split 4 0x65b775a665a771b5 0 5 (159931728949547) box30328_13_gram288 box30328_13_gram293
theorem box30328_13_gram287_checked : box30328_13_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram101_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram287_run box30328_13_gram287_left_eq box30328_13_gram287_right_eq box30328_13_gram288_checked box30328_13_gram293_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
