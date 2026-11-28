module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7))).map Grid.toRows)
private def box30328_15_gram295_run0 : Option (Grid 12) := box30328_15_gram295_run0Rows.map Grid.ofRows
private theorem box30328_15_gram295_run0_eq : (box30328_15_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7)) = box30328_15_gram295_run0 := by decide +kernel

private theorem box30328_15_gram295_run : box30328_15_gram103_right.bind (run row30328Orientation.signs 4 0x65b775a665b765a7) = box30328_15_gram295_run0 :=
  box30328_15_gram295_run0_eq

private def box30328_15_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram295_run0 0 0 0 5 (160479671668762) false).map Grid.toRows)
private def box30328_15_gram295_left : Option (Grid 12) := box30328_15_gram295_leftRows.map Grid.ofRows
private theorem box30328_15_gram295_left_eq : splitChild? row30328Orientation.signs box30328_15_gram295_run0 0 0 0 5 (160479671668762) false = box30328_15_gram295_left := by decide +kernel

private def box30328_15_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram295_run0 0 0 0 5 (160479671668762) true).map Grid.toRows)
private def box30328_15_gram295_right : Option (Grid 12) := box30328_15_gram295_rightRows.map Grid.ofRows
private theorem box30328_15_gram295_right_eq : splitChild? row30328Orientation.signs box30328_15_gram295_run0 0 0 0 5 (160479671668762) true = box30328_15_gram295_right := by decide +kernel

private def box30328_15_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram295_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_15_gram296_run0 : Option (Grid 12) := box30328_15_gram296_run0Rows.map Grid.ofRows
private theorem box30328_15_gram296_run0_eq : (box30328_15_gram295_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_15_gram296_run0 := by decide +kernel

private theorem box30328_15_gram296_run : box30328_15_gram295_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_15_gram296_run0 :=
  box30328_15_gram296_run0_eq

private def box30328_15_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram296_run0 0 0 0 7 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram296_left : Option (Grid 12) := box30328_15_gram296_leftRows.map Grid.ofRows
private theorem box30328_15_gram296_left_eq : splitChild? row30328Orientation.signs box30328_15_gram296_run0 0 0 0 7 (67952274218334) false = box30328_15_gram296_left := by decide +kernel

private def box30328_15_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram296_run0 0 0 0 7 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram296_right : Option (Grid 12) := box30328_15_gram296_rightRows.map Grid.ofRows
private theorem box30328_15_gram296_right_eq : splitChild? row30328Orientation.signs box30328_15_gram296_run0 0 0 0 7 (67952274218334) true = box30328_15_gram296_right := by decide +kernel

private def box30328_15_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram296_left.bind (run row30328Orientation.signs 1 0x7650))).map Grid.toRows)
private def box30328_15_gram297_run0 : Option (Grid 12) := box30328_15_gram297_run0Rows.map Grid.ofRows
private theorem box30328_15_gram297_run0_eq : (box30328_15_gram296_left.bind (run row30328Orientation.signs 1 0x7650)) = box30328_15_gram297_run0 := by decide +kernel

private theorem box30328_15_gram297_run : box30328_15_gram296_left.bind (run row30328Orientation.signs 1 0x7650) = box30328_15_gram297_run0 :=
  box30328_15_gram297_run0_eq

def box30328_15_gram297 : Tree 12 := .close 1 0x7650
private theorem box30328_15_gram297_checked : box30328_15_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram296_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram297_run (by decide +kernel)

private theorem box30328_15_gram298_run : box30328_15_gram296_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram296_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram296_right

private def box30328_15_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram296_right 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram298_left : Option (Grid 12) := box30328_15_gram298_leftRows.map Grid.ofRows
private theorem box30328_15_gram298_left_eq : splitChild? row30328Orientation.signs box30328_15_gram296_right 0 0 5 7 (-80133297376361) false = box30328_15_gram298_left := by decide +kernel

private def box30328_15_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram296_right 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram298_right : Option (Grid 12) := box30328_15_gram298_rightRows.map Grid.ofRows
private theorem box30328_15_gram298_right_eq : splitChild? row30328Orientation.signs box30328_15_gram296_right 0 0 5 7 (-80133297376361) true = box30328_15_gram298_right := by decide +kernel

private def box30328_15_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram298_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_15_gram299_run0 : Option (Grid 12) := box30328_15_gram299_run0Rows.map Grid.ofRows
private theorem box30328_15_gram299_run0_eq : (box30328_15_gram298_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_15_gram299_run0 := by decide +kernel

private theorem box30328_15_gram299_run : box30328_15_gram298_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_15_gram299_run0 :=
  box30328_15_gram299_run0_eq

private def box30328_15_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram299_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
private def box30328_15_gram299_left : Option (Grid 12) := box30328_15_gram299_leftRows.map Grid.ofRows
private theorem box30328_15_gram299_left_eq : splitChild? row30328Orientation.signs box30328_15_gram299_run0 0 0 0 5 (137347822306155) false = box30328_15_gram299_left := by decide +kernel

private def box30328_15_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram299_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
private def box30328_15_gram299_right : Option (Grid 12) := box30328_15_gram299_rightRows.map Grid.ofRows
private theorem box30328_15_gram299_right_eq : splitChild? row30328Orientation.signs box30328_15_gram299_run0 0 0 0 5 (137347822306155) true = box30328_15_gram299_right := by decide +kernel

private def box30328_15_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram299_left.bind (run row30328Orientation.signs 2 0x60756570))).map Grid.toRows)
private def box30328_15_gram300_run0 : Option (Grid 12) := box30328_15_gram300_run0Rows.map Grid.ofRows
private theorem box30328_15_gram300_run0_eq : (box30328_15_gram299_left.bind (run row30328Orientation.signs 2 0x60756570)) = box30328_15_gram300_run0 := by decide +kernel

private theorem box30328_15_gram300_run : box30328_15_gram299_left.bind (run row30328Orientation.signs 2 0x60756570) = box30328_15_gram300_run0 :=
  box30328_15_gram300_run0_eq

def box30328_15_gram300 : Tree 12 := .close 2 0x60756570
private theorem box30328_15_gram300_checked : box30328_15_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram299_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram300_run (by decide +kernel)

private def box30328_15_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram299_right.bind (run row30328Orientation.signs 14 0x75a0a076a6b56052a0516570a120a076a6b5a0626052657060522150))).map Grid.toRows)
private def box30328_15_gram301_run0 : Option (Grid 12) := box30328_15_gram301_run0Rows.map Grid.ofRows
private theorem box30328_15_gram301_run0_eq : (box30328_15_gram299_right.bind (run row30328Orientation.signs 14 0x75a0a076a6b56052a0516570a120a076a6b5a0626052657060522150)) = box30328_15_gram301_run0 := by decide +kernel

private theorem box30328_15_gram301_run : box30328_15_gram299_right.bind (run row30328Orientation.signs 14 0x75a0a076a6b56052a0516570a120a076a6b5a0626052657060522150) = box30328_15_gram301_run0 :=
  box30328_15_gram301_run0_eq

def box30328_15_gram301 : Tree 12 := .close 14 0x75a0a076a6b56052a0516570a120a076a6b5a0626052657060522150
private theorem box30328_15_gram301_checked : box30328_15_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram299_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram301_run (by decide +kernel)

def box30328_15_gram299 : Tree 12 := .split 1 0xba75 0 5 (137347822306155) box30328_15_gram300 box30328_15_gram301
private theorem box30328_15_gram299_checked : box30328_15_gram299.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram298_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram299_run box30328_15_gram299_left_eq box30328_15_gram299_right_eq box30328_15_gram300_checked box30328_15_gram301_checked

private def box30328_15_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram298_right.bind (run row30328Orientation.signs 4 0x7065605265707650))).map Grid.toRows)
private def box30328_15_gram302_run0 : Option (Grid 12) := box30328_15_gram302_run0Rows.map Grid.ofRows
private theorem box30328_15_gram302_run0_eq : (box30328_15_gram298_right.bind (run row30328Orientation.signs 4 0x7065605265707650)) = box30328_15_gram302_run0 := by decide +kernel

private theorem box30328_15_gram302_run : box30328_15_gram298_right.bind (run row30328Orientation.signs 4 0x7065605265707650) = box30328_15_gram302_run0 :=
  box30328_15_gram302_run0_eq

def box30328_15_gram302 : Tree 12 := .close 4 0x7065605265707650
private theorem box30328_15_gram302_checked : box30328_15_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram298_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram302_run (by decide +kernel)

def box30328_15_gram298 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram299 box30328_15_gram302
private theorem box30328_15_gram298_checked : box30328_15_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram296_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram298_run box30328_15_gram298_left_eq box30328_15_gram298_right_eq box30328_15_gram299_checked box30328_15_gram302_checked

def box30328_15_gram296 : Tree 12 := .split 1 0x6052 0 7 (67952274218334) box30328_15_gram297 box30328_15_gram298
private theorem box30328_15_gram296_checked : box30328_15_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram295_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram296_run box30328_15_gram296_left_eq box30328_15_gram296_right_eq box30328_15_gram297_checked box30328_15_gram298_checked

private def box30328_15_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram295_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_15_gram303_run0 : Option (Grid 12) := box30328_15_gram303_run0Rows.map Grid.ofRows
private theorem box30328_15_gram303_run0_eq : (box30328_15_gram295_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_15_gram303_run0 := by decide +kernel

private theorem box30328_15_gram303_run : box30328_15_gram295_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_15_gram303_run0 :=
  box30328_15_gram303_run0_eq

private def box30328_15_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_run0 0 0 0 7 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram303_left : Option (Grid 12) := box30328_15_gram303_leftRows.map Grid.ofRows
private theorem box30328_15_gram303_left_eq : splitChild? row30328Orientation.signs box30328_15_gram303_run0 0 0 0 7 (67952274218334) false = box30328_15_gram303_left := by decide +kernel

private def box30328_15_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_run0 0 0 0 7 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram303_right : Option (Grid 12) := box30328_15_gram303_rightRows.map Grid.ofRows
private theorem box30328_15_gram303_right_eq : splitChild? row30328Orientation.signs box30328_15_gram303_run0 0 0 0 7 (67952274218334) true = box30328_15_gram303_right := by decide +kernel

private theorem box30328_15_gram304_run : box30328_15_gram303_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram303_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram303_left

private def box30328_15_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_left 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram304_left : Option (Grid 12) := box30328_15_gram304_leftRows.map Grid.ofRows
private theorem box30328_15_gram304_left_eq : splitChild? row30328Orientation.signs box30328_15_gram303_left 0 0 5 7 (-80133297376361) false = box30328_15_gram304_left := by decide +kernel

private def box30328_15_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_left 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram304_right : Option (Grid 12) := box30328_15_gram304_rightRows.map Grid.ofRows
private theorem box30328_15_gram304_right_eq : splitChild? row30328Orientation.signs box30328_15_gram303_left 0 0 5 7 (-80133297376361) true = box30328_15_gram304_right := by decide +kernel

private def box30328_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram304_left.bind (run row30328Orientation.signs 5 0x72b565b7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_15_gram305_run0 : Option (Grid 12) := box30328_15_gram305_run0Rows.map Grid.ofRows
private theorem box30328_15_gram305_run0_eq : (box30328_15_gram304_left.bind (run row30328Orientation.signs 5 0x72b565b7b2a6a6b5ba75)) = box30328_15_gram305_run0 := by decide +kernel

private theorem box30328_15_gram305_run : box30328_15_gram304_left.bind (run row30328Orientation.signs 5 0x72b565b7b2a6a6b5ba75) = box30328_15_gram305_run0 :=
  box30328_15_gram305_run0_eq

private def box30328_15_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram305_run0 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram305_left : Option (Grid 12) := box30328_15_gram305_leftRows.map Grid.ofRows
private theorem box30328_15_gram305_left_eq : splitChild? row30328Orientation.signs box30328_15_gram305_run0 0 0 0 5 (183611521031369) false = box30328_15_gram305_left := by decide +kernel

private def box30328_15_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram305_run0 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram305_right : Option (Grid 12) := box30328_15_gram305_rightRows.map Grid.ofRows
private theorem box30328_15_gram305_right_eq : splitChild? row30328Orientation.signs box30328_15_gram305_run0 0 0 0 5 (183611521031369) true = box30328_15_gram305_right := by decide +kernel

private def box30328_15_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram305_left.bind (run row30328Orientation.signs 9 0x7150712072a6a6b571a5a165615265702150))).map Grid.toRows)
private def box30328_15_gram306_run0 : Option (Grid 12) := box30328_15_gram306_run0Rows.map Grid.ofRows
private theorem box30328_15_gram306_run0_eq : (box30328_15_gram305_left.bind (run row30328Orientation.signs 9 0x7150712072a6a6b571a5a165615265702150)) = box30328_15_gram306_run0 := by decide +kernel

private theorem box30328_15_gram306_run : box30328_15_gram305_left.bind (run row30328Orientation.signs 9 0x7150712072a6a6b571a5a165615265702150) = box30328_15_gram306_run0 :=
  box30328_15_gram306_run0_eq

def box30328_15_gram306 : Tree 12 := .close 9 0x7150712072a6a6b571a5a165615265702150
private theorem box30328_15_gram306_checked : box30328_15_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram305_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram306_run (by decide +kernel)

private def box30328_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram305_right.bind (run row30328Orientation.signs 32 0x207572657065657250727562765272a06570a07672657065a051657075606520a16560526570617075606520a6b571a5a16560526570617065206052657060526520605265207120612071a5a152605221506520))).map Grid.toRows)
private def box30328_15_gram307_run0 : Option (Grid 12) := box30328_15_gram307_run0Rows.map Grid.ofRows
private theorem box30328_15_gram307_run0_eq : (box30328_15_gram305_right.bind (run row30328Orientation.signs 32 0x207572657065657250727562765272a06570a07672657065a051657075606520a16560526570617075606520a6b571a5a16560526570617065206052657060526520605265207120612071a5a152605221506520)) = box30328_15_gram307_run0 := by decide +kernel

private def box30328_15_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram307_run0.bind (run row30328Orientation.signs 10 0x207572657065657250727562765272a06570a076))).map Grid.toRows)
private def box30328_15_gram307_run32 : Option (Grid 12) := box30328_15_gram307_run32Rows.map Grid.ofRows
private theorem box30328_15_gram307_run32_eq : (box30328_15_gram307_run0.bind (run row30328Orientation.signs 10 0x207572657065657250727562765272a06570a076)) = box30328_15_gram307_run32 := by decide +kernel

private theorem box30328_15_gram307_run : box30328_15_gram305_right.bind (run row30328Orientation.signs 42 0x207572657065657250727562765272a06570a07672657065a051657075606520a16560526570617075606520a6b571a5a16560526570617065206052657060526520605265207120612071a5a152605221506520) = box30328_15_gram307_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x207572657065657250727562765272a06570a07672657065a051657075606520a16560526570617075606520a6b571a5a16560526570617065206052657060526520605265207120612071a5a152605221506520 box30328_15_gram307_run0_eq (box30328_15_gram307_run32_eq)

def box30328_15_gram307 : Tree 12 := .close 42 0x207572657065657250727562765272a06570a07672657065a051657075606520a16560526570617075606520a6b571a5a16560526570617065206052657060526520605265207120612071a5a152605221506520
private theorem box30328_15_gram307_checked : box30328_15_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram307_run (by decide +kernel)

def box30328_15_gram305 : Tree 12 := .split 5 0x72b565b7b2a6a6b5ba75 0 5 (183611521031369) box30328_15_gram306 box30328_15_gram307
private theorem box30328_15_gram305_checked : box30328_15_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram305_run box30328_15_gram305_left_eq box30328_15_gram305_right_eq box30328_15_gram306_checked box30328_15_gram307_checked

private def box30328_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570))).map Grid.toRows)
private def box30328_15_gram308_run0 : Option (Grid 12) := box30328_15_gram308_run0Rows.map Grid.ofRows
private theorem box30328_15_gram308_run0_eq : (box30328_15_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570)) = box30328_15_gram308_run0 := by decide +kernel

private theorem box30328_15_gram308_run : box30328_15_gram304_right.bind (run row30328Orientation.signs 3 0x706550626570) = box30328_15_gram308_run0 :=
  box30328_15_gram308_run0_eq

def box30328_15_gram308 : Tree 12 := .close 3 0x706550626570
private theorem box30328_15_gram308_checked : box30328_15_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram304_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram308_run (by decide +kernel)

def box30328_15_gram304 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram305 box30328_15_gram308
private theorem box30328_15_gram304_checked : box30328_15_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram303_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram304_run box30328_15_gram304_left_eq box30328_15_gram304_right_eq box30328_15_gram305_checked box30328_15_gram308_checked

private theorem box30328_15_gram309_run : box30328_15_gram303_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram303_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram303_right

private def box30328_15_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_right 0 0 5 7 (-80133297376361) false).map Grid.toRows)
private def box30328_15_gram309_left : Option (Grid 12) := box30328_15_gram309_leftRows.map Grid.ofRows
private theorem box30328_15_gram309_left_eq : splitChild? row30328Orientation.signs box30328_15_gram303_right 0 0 5 7 (-80133297376361) false = box30328_15_gram309_left := by decide +kernel

private def box30328_15_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram303_right 0 0 5 7 (-80133297376361) true).map Grid.toRows)
private def box30328_15_gram309_right : Option (Grid 12) := box30328_15_gram309_rightRows.map Grid.ofRows
private theorem box30328_15_gram309_right_eq : splitChild? row30328Orientation.signs box30328_15_gram303_right 0 0 5 7 (-80133297376361) true = box30328_15_gram309_right := by decide +kernel

private def box30328_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram309_left.bind (run row30328Orientation.signs 7 0x72b565b7b2a672a687b5a6b5ba75))).map Grid.toRows)
private def box30328_15_gram310_run0 : Option (Grid 12) := box30328_15_gram310_run0Rows.map Grid.ofRows
private theorem box30328_15_gram310_run0_eq : (box30328_15_gram309_left.bind (run row30328Orientation.signs 7 0x72b565b7b2a672a687b5a6b5ba75)) = box30328_15_gram310_run0 := by decide +kernel

private theorem box30328_15_gram310_run : box30328_15_gram309_left.bind (run row30328Orientation.signs 7 0x72b565b7b2a672a687b5a6b5ba75) = box30328_15_gram310_run0 :=
  box30328_15_gram310_run0_eq

private def box30328_15_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram310_run0 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram310_left : Option (Grid 12) := box30328_15_gram310_leftRows.map Grid.ofRows
private theorem box30328_15_gram310_left_eq : splitChild? row30328Orientation.signs box30328_15_gram310_run0 0 0 0 5 (183611521031369) false = box30328_15_gram310_left := by decide +kernel

private def box30328_15_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram310_run0 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram310_right : Option (Grid 12) := box30328_15_gram310_rightRows.map Grid.ofRows
private theorem box30328_15_gram310_right_eq : splitChild? row30328Orientation.signs box30328_15_gram310_run0 0 0 0 5 (183611521031369) true = box30328_15_gram310_right := by decide +kernel

private def box30328_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150))).map Grid.toRows)
private def box30328_15_gram311_run0 : Option (Grid 12) := box30328_15_gram311_run0Rows.map Grid.ofRows
private theorem box30328_15_gram311_run0_eq : (box30328_15_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150)) = box30328_15_gram311_run0 := by decide +kernel

private theorem box30328_15_gram311_run : box30328_15_gram310_left.bind (run row30328Orientation.signs 3 0xb05260522150) = box30328_15_gram311_run0 :=
  box30328_15_gram311_run0_eq

private def box30328_15_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram311_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram311_left : Option (Grid 12) := box30328_15_gram311_leftRows.map Grid.ofRows
private theorem box30328_15_gram311_left_eq : splitChild? row30328Orientation.signs box30328_15_gram311_run0 0 0 0 7 (91084123580941) false = box30328_15_gram311_left := by decide +kernel

private def box30328_15_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram311_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram311_right : Option (Grid 12) := box30328_15_gram311_rightRows.map Grid.ofRows
private theorem box30328_15_gram311_right_eq : splitChild? row30328Orientation.signs box30328_15_gram311_run0 0 0 0 7 (91084123580941) true = box30328_15_gram311_right := by decide +kernel

private def box30328_15_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram311_left.bind (run row30328Orientation.signs 13 0x51707150712071a57265657075606520a120a076a6b560526570))).map Grid.toRows)
private def box30328_15_gram312_run0 : Option (Grid 12) := box30328_15_gram312_run0Rows.map Grid.ofRows
private theorem box30328_15_gram312_run0_eq : (box30328_15_gram311_left.bind (run row30328Orientation.signs 13 0x51707150712071a57265657075606520a120a076a6b560526570)) = box30328_15_gram312_run0 := by decide +kernel

private theorem box30328_15_gram312_run : box30328_15_gram311_left.bind (run row30328Orientation.signs 13 0x51707150712071a57265657075606520a120a076a6b560526570) = box30328_15_gram312_run0 :=
  box30328_15_gram312_run0_eq

def box30328_15_gram312 : Tree 12 := .close 13 0x51707150712071a57265657075606520a120a076a6b560526570
private theorem box30328_15_gram312_checked : box30328_15_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram311_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram312_run (by decide +kernel)

private def box30328_15_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram311_right.bind (run row30328Orientation.signs 3 0x72a0a0738073))).map Grid.toRows)
private def box30328_15_gram313_run0 : Option (Grid 12) := box30328_15_gram313_run0Rows.map Grid.ofRows
private theorem box30328_15_gram313_run0_eq : (box30328_15_gram311_right.bind (run row30328Orientation.signs 3 0x72a0a0738073)) = box30328_15_gram313_run0 := by decide +kernel

private theorem box30328_15_gram313_run : box30328_15_gram311_right.bind (run row30328Orientation.signs 3 0x72a0a0738073) = box30328_15_gram313_run0 :=
  box30328_15_gram313_run0_eq

private def box30328_15_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram313_run0 0 0 5 7 (-100003196138593) false).map Grid.toRows)
private def box30328_15_gram313_left : Option (Grid 12) := box30328_15_gram313_leftRows.map Grid.ofRows
private theorem box30328_15_gram313_left_eq : splitChild? row30328Orientation.signs box30328_15_gram313_run0 0 0 5 7 (-100003196138593) false = box30328_15_gram313_left := by decide +kernel

private def box30328_15_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram313_run0 0 0 5 7 (-100003196138593) true).map Grid.toRows)
private def box30328_15_gram313_right : Option (Grid 12) := box30328_15_gram313_rightRows.map Grid.ofRows
private theorem box30328_15_gram313_right_eq : splitChild? row30328Orientation.signs box30328_15_gram313_run0 0 0 5 7 (-100003196138593) true = box30328_15_gram313_right := by decide +kernel

private def box30328_15_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram313_left.bind (run row30328Orientation.signs 16 0x763063b8b3768673607363b8b3766370637260528670327065b7b3a772b5ba75))).map Grid.toRows)
private def box30328_15_gram314_run0 : Option (Grid 12) := box30328_15_gram314_run0Rows.map Grid.ofRows
private theorem box30328_15_gram314_run0_eq : (box30328_15_gram313_left.bind (run row30328Orientation.signs 16 0x763063b8b3768673607363b8b3766370637260528670327065b7b3a772b5ba75)) = box30328_15_gram314_run0 := by decide +kernel

private theorem box30328_15_gram314_run : box30328_15_gram313_left.bind (run row30328Orientation.signs 16 0x763063b8b3768673607363b8b3766370637260528670327065b7b3a772b5ba75) = box30328_15_gram314_run0 :=
  box30328_15_gram314_run0_eq

def box30328_15_gram314 : Tree 12 := .close 16 0x763063b8b3768673607363b8b3766370637260528670327065b7b3a772b5ba75
private theorem box30328_15_gram314_checked : box30328_15_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram313_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram314_run (by decide +kernel)

private def box30328_15_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram313_right.bind (run row30328Orientation.signs 13 0x7680873080b6b0a6a07687b5a6b5ba758675b065657260526570))).map Grid.toRows)
private def box30328_15_gram315_run0 : Option (Grid 12) := box30328_15_gram315_run0Rows.map Grid.ofRows
private theorem box30328_15_gram315_run0_eq : (box30328_15_gram313_right.bind (run row30328Orientation.signs 13 0x7680873080b6b0a6a07687b5a6b5ba758675b065657260526570)) = box30328_15_gram315_run0 := by decide +kernel

private theorem box30328_15_gram315_run : box30328_15_gram313_right.bind (run row30328Orientation.signs 13 0x7680873080b6b0a6a07687b5a6b5ba758675b065657260526570) = box30328_15_gram315_run0 :=
  box30328_15_gram315_run0_eq

def box30328_15_gram315 : Tree 12 := .close 13 0x7680873080b6b0a6a07687b5a6b5ba758675b065657260526570
private theorem box30328_15_gram315_checked : box30328_15_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram313_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram315_run (by decide +kernel)

def box30328_15_gram313 : Tree 12 := .split 3 0x72a0a0738073 5 7 (-100003196138593) box30328_15_gram314 box30328_15_gram315
private theorem box30328_15_gram313_checked : box30328_15_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram311_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram313_run box30328_15_gram313_left_eq box30328_15_gram313_right_eq box30328_15_gram314_checked box30328_15_gram315_checked

def box30328_15_gram311 : Tree 12 := .split 3 0xb05260522150 0 7 (91084123580941) box30328_15_gram312 box30328_15_gram313
private theorem box30328_15_gram311_checked : box30328_15_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram310_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram311_run box30328_15_gram311_left_eq box30328_15_gram311_right_eq box30328_15_gram312_checked box30328_15_gram313_checked

private def box30328_15_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram310_right.bind (run row30328Orientation.signs 2 0x60522150))).map Grid.toRows)
private def box30328_15_gram316_run0 : Option (Grid 12) := box30328_15_gram316_run0Rows.map Grid.ofRows
private theorem box30328_15_gram316_run0_eq : (box30328_15_gram310_right.bind (run row30328Orientation.signs 2 0x60522150)) = box30328_15_gram316_run0 := by decide +kernel

private theorem box30328_15_gram316_run : box30328_15_gram310_right.bind (run row30328Orientation.signs 2 0x60522150) = box30328_15_gram316_run0 :=
  box30328_15_gram316_run0_eq

private def box30328_15_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram316_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram316_left : Option (Grid 12) := box30328_15_gram316_leftRows.map Grid.ofRows
private theorem box30328_15_gram316_left_eq : splitChild? row30328Orientation.signs box30328_15_gram316_run0 0 0 0 7 (91084123580941) false = box30328_15_gram316_left := by decide +kernel

private def box30328_15_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram316_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram316_right : Option (Grid 12) := box30328_15_gram316_rightRows.map Grid.ofRows
private theorem box30328_15_gram316_right_eq : splitChild? row30328Orientation.signs box30328_15_gram316_run0 0 0 0 7 (91084123580941) true = box30328_15_gram316_right := by decide +kernel

private theorem box30328_15_gram317_run : box30328_15_gram316_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram316_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram316_left

private def box30328_15_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram316_left 0 0 5 7 (-100003196138593) false).map Grid.toRows)
private def box30328_15_gram317_left : Option (Grid 12) := box30328_15_gram317_leftRows.map Grid.ofRows
private theorem box30328_15_gram317_left_eq : splitChild? row30328Orientation.signs box30328_15_gram316_left 0 0 5 7 (-100003196138593) false = box30328_15_gram317_left := by decide +kernel

private def box30328_15_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram316_left 0 0 5 7 (-100003196138593) true).map Grid.toRows)
private def box30328_15_gram317_right : Option (Grid 12) := box30328_15_gram317_rightRows.map Grid.ofRows
private theorem box30328_15_gram317_right_eq : splitChild? row30328Orientation.signs box30328_15_gram316_left 0 0 5 7 (-100003196138593) true = box30328_15_gram317_right := by decide +kernel

private def box30328_15_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram317_left.bind (run row30328Orientation.signs 10 0x71303120b1a5a152a2b53270b3a7b2a6a6b5ba75))).map Grid.toRows)
private def box30328_15_gram318_run0 : Option (Grid 12) := box30328_15_gram318_run0Rows.map Grid.ofRows
private theorem box30328_15_gram318_run0_eq : (box30328_15_gram317_left.bind (run row30328Orientation.signs 10 0x71303120b1a5a152a2b53270b3a7b2a6a6b5ba75)) = box30328_15_gram318_run0 := by decide +kernel

private theorem box30328_15_gram318_run : box30328_15_gram317_left.bind (run row30328Orientation.signs 10 0x71303120b1a5a152a2b53270b3a7b2a6a6b5ba75) = box30328_15_gram318_run0 :=
  box30328_15_gram318_run0_eq

private def box30328_15_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram318_run0 0 0 0 5 (195177445712672) false).map Grid.toRows)
private def box30328_15_gram318_left : Option (Grid 12) := box30328_15_gram318_leftRows.map Grid.ofRows
private theorem box30328_15_gram318_left_eq : splitChild? row30328Orientation.signs box30328_15_gram318_run0 0 0 0 5 (195177445712672) false = box30328_15_gram318_left := by decide +kernel

private def box30328_15_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram318_run0 0 0 0 5 (195177445712672) true).map Grid.toRows)
private def box30328_15_gram318_right : Option (Grid 12) := box30328_15_gram318_rightRows.map Grid.ofRows
private theorem box30328_15_gram318_right_eq : splitChild? row30328Orientation.signs box30328_15_gram318_run0 0 0 0 5 (195177445712672) true = box30328_15_gram318_right := by decide +kernel

private def box30328_15_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram318_left.bind (run row30328Orientation.signs 32 0x6075708380a26572a832a05182a08730a8b7a0b782b680b6a2b572b58675a175876580736572a3726072b052b271b07132707120721072b5b1a571a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_15_gram319_run0 : Option (Grid 12) := box30328_15_gram319_run0Rows.map Grid.ofRows
private theorem box30328_15_gram319_run0_eq : (box30328_15_gram318_left.bind (run row30328Orientation.signs 32 0x6075708380a26572a832a05182a08730a8b7a0b782b680b6a2b572b58675a175876580736572a3726072b052b271b07132707120721072b5b1a571a5a152b052b251a0512150)) = box30328_15_gram319_run0 := by decide +kernel

private def box30328_15_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram319_run0.bind (run row30328Orientation.signs 3 0x6075708380a2))).map Grid.toRows)
private def box30328_15_gram319_run32 : Option (Grid 12) := box30328_15_gram319_run32Rows.map Grid.ofRows
private theorem box30328_15_gram319_run32_eq : (box30328_15_gram319_run0.bind (run row30328Orientation.signs 3 0x6075708380a2)) = box30328_15_gram319_run32 := by decide +kernel

private theorem box30328_15_gram319_run : box30328_15_gram318_left.bind (run row30328Orientation.signs 35 0x6075708380a26572a832a05182a08730a8b7a0b782b680b6a2b572b58675a175876580736572a3726072b052b271b07132707120721072b5b1a571a5a152b052b251a0512150) = box30328_15_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x6075708380a26572a832a05182a08730a8b7a0b782b680b6a2b572b58675a175876580736572a3726072b052b271b07132707120721072b5b1a571a5a152b052b251a0512150 box30328_15_gram319_run0_eq (box30328_15_gram319_run32_eq)

def box30328_15_gram319 : Tree 12 := .close 35 0x6075708380a26572a832a05182a08730a8b7a0b782b680b6a2b572b58675a175876580736572a3726072b052b271b07132707120721072b5b1a571a5a152b052b251a0512150
private theorem box30328_15_gram319_checked : box30328_15_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram318_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram319_run (by decide +kernel)

private def box30328_15_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram318_right.bind (run row30328Orientation.signs 32 0x762072856073873063b882b6b37686738073805282a0637063b8a8b782b6b3768675876580736052a0516370652063b8867587656372a072a1526052327065207210a2b572b571a5a1526052b25121506520))).map Grid.toRows)
private def box30328_15_gram320_run0 : Option (Grid 12) := box30328_15_gram320_run0Rows.map Grid.ofRows
private theorem box30328_15_gram320_run0_eq : (box30328_15_gram318_right.bind (run row30328Orientation.signs 32 0x762072856073873063b882b6b37686738073805282a0637063b8a8b782b6b3768675876580736052a0516370652063b8867587656372a072a1526052327065207210a2b572b571a5a1526052b25121506520)) = box30328_15_gram320_run0 := by decide +kernel

private def box30328_15_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram320_run0.bind (run row30328Orientation.signs 9 0x762072856073873063b882b6b37686738073))).map Grid.toRows)
private def box30328_15_gram320_run32 : Option (Grid 12) := box30328_15_gram320_run32Rows.map Grid.ofRows
private theorem box30328_15_gram320_run32_eq : (box30328_15_gram320_run0.bind (run row30328Orientation.signs 9 0x762072856073873063b882b6b37686738073)) = box30328_15_gram320_run32 := by decide +kernel

private theorem box30328_15_gram320_run : box30328_15_gram318_right.bind (run row30328Orientation.signs 41 0x762072856073873063b882b6b37686738073805282a0637063b8a8b782b6b3768675876580736052a0516370652063b8867587656372a072a1526052327065207210a2b572b571a5a1526052b25121506520) = box30328_15_gram320_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x762072856073873063b882b6b37686738073805282a0637063b8a8b782b6b3768675876580736052a0516370652063b8867587656372a072a1526052327065207210a2b572b571a5a1526052b25121506520 box30328_15_gram320_run0_eq (box30328_15_gram320_run32_eq)

def box30328_15_gram320 : Tree 12 := .close 41 0x762072856073873063b882b6b37686738073805282a0637063b8a8b782b6b3768675876580736052a0516370652063b8867587656372a072a1526052327065207210a2b572b571a5a1526052b25121506520
private theorem box30328_15_gram320_checked : box30328_15_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram318_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram320_run (by decide +kernel)

def box30328_15_gram318 : Tree 12 := .split 10 0x71303120b1a5a152a2b53270b3a7b2a6a6b5ba75 0 5 (195177445712672) box30328_15_gram319 box30328_15_gram320
private theorem box30328_15_gram318_checked : box30328_15_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram317_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram318_run box30328_15_gram318_left_eq box30328_15_gram318_right_eq box30328_15_gram319_checked box30328_15_gram320_checked

private def box30328_15_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram317_right.bind (run row30328Orientation.signs 30 0x65808670857087608730652080b6b08686758073b0526052657087608730652080b6b2a6a6b586758073b0526052657065b765a7b2a687b5a6b5ba75))).map Grid.toRows)
private def box30328_15_gram321_run0 : Option (Grid 12) := box30328_15_gram321_run0Rows.map Grid.ofRows
private theorem box30328_15_gram321_run0_eq : (box30328_15_gram317_right.bind (run row30328Orientation.signs 30 0x65808670857087608730652080b6b08686758073b0526052657087608730652080b6b2a6a6b586758073b0526052657065b765a7b2a687b5a6b5ba75)) = box30328_15_gram321_run0 := by decide +kernel

private theorem box30328_15_gram321_run : box30328_15_gram317_right.bind (run row30328Orientation.signs 30 0x65808670857087608730652080b6b08686758073b0526052657087608730652080b6b2a6a6b586758073b0526052657065b765a7b2a687b5a6b5ba75) = box30328_15_gram321_run0 :=
  box30328_15_gram321_run0_eq

def box30328_15_gram321 : Tree 12 := .close 30 0x65808670857087608730652080b6b08686758073b0526052657087608730652080b6b2a6a6b586758073b0526052657065b765a7b2a687b5a6b5ba75
private theorem box30328_15_gram321_checked : box30328_15_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram321_run (by decide +kernel)

def box30328_15_gram317 : Tree 12 := .split 0 0x0 5 7 (-100003196138593) box30328_15_gram318 box30328_15_gram321
private theorem box30328_15_gram317_checked : box30328_15_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram316_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram317_run box30328_15_gram317_left_eq box30328_15_gram317_right_eq box30328_15_gram318_checked box30328_15_gram321_checked

private def box30328_15_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520))).map Grid.toRows)
private def box30328_15_gram322_run0 : Option (Grid 12) := box30328_15_gram322_run0Rows.map Grid.ofRows
private theorem box30328_15_gram322_run0_eq : (box30328_15_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520)) = box30328_15_gram322_run0 := by decide +kernel

private theorem box30328_15_gram322_run : box30328_15_gram316_right.bind (run row30328Orientation.signs 3 0x72a0a0736520) = box30328_15_gram322_run0 :=
  box30328_15_gram322_run0_eq

private def box30328_15_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram322_run0 0 0 5 7 (-100003196138593) false).map Grid.toRows)
private def box30328_15_gram322_left : Option (Grid 12) := box30328_15_gram322_leftRows.map Grid.ofRows
private theorem box30328_15_gram322_left_eq : splitChild? row30328Orientation.signs box30328_15_gram322_run0 0 0 5 7 (-100003196138593) false = box30328_15_gram322_left := by decide +kernel

private def box30328_15_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram322_run0 0 0 5 7 (-100003196138593) true).map Grid.toRows)
private def box30328_15_gram322_right : Option (Grid 12) := box30328_15_gram322_rightRows.map Grid.ofRows
private theorem box30328_15_gram322_right_eq : splitChild? row30328Orientation.signs box30328_15_gram322_run0 0 0 5 7 (-100003196138593) true = box30328_15_gram322_right := by decide +kernel

private def box30328_15_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram322_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b882b6b37672b5867380736073a052637063b8a8b7b2a7b376a2b586758765605272a06370652063b8b2a6a2b586756372a05260523270a6b765b7b3a7b2a672b5ba75))).map Grid.toRows)
private def box30328_15_gram323_run0 : Option (Grid 12) := box30328_15_gram323_run0Rows.map Grid.ofRows
private theorem box30328_15_gram323_run0_eq : (box30328_15_gram322_left.bind (run row30328Orientation.signs 32 0x8752873282a032707260763063b882b6b37672b5867380736073a052637063b8a8b7b2a7b376a2b586758765605272a06370652063b8b2a6a2b586756372a05260523270a6b765b7b3a7b2a672b5ba75)) = box30328_15_gram323_run0 := by decide +kernel

private def box30328_15_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram323_run0.bind (run row30328Orientation.signs 8 0x8752873282a032707260763063b882b6))).map Grid.toRows)
private def box30328_15_gram323_run32 : Option (Grid 12) := box30328_15_gram323_run32Rows.map Grid.ofRows
private theorem box30328_15_gram323_run32_eq : (box30328_15_gram323_run0.bind (run row30328Orientation.signs 8 0x8752873282a032707260763063b882b6)) = box30328_15_gram323_run32 := by decide +kernel

private theorem box30328_15_gram323_run : box30328_15_gram322_left.bind (run row30328Orientation.signs 40 0x8752873282a032707260763063b882b6b37672b5867380736073a052637063b8a8b7b2a7b376a2b586758765605272a06370652063b8b2a6a2b586756372a05260523270a6b765b7b3a7b2a672b5ba75) = box30328_15_gram323_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8752873282a032707260763063b882b6b37672b5867380736073a052637063b8a8b7b2a7b376a2b586758765605272a06370652063b8b2a6a2b586756372a05260523270a6b765b7b3a7b2a672b5ba75 box30328_15_gram323_run0_eq (box30328_15_gram323_run32_eq)

def box30328_15_gram323 : Tree 12 := .close 40 0x8752873282a032707260763063b882b6b37672b5867380736073a052637063b8a8b7b2a7b376a2b586758765605272a06370652063b8b2a6a2b586756372a05260523270a6b765b7b3a7b2a672b5ba75
private theorem box30328_15_gram323_checked : box30328_15_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram322_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram323_run (by decide +kernel)

private def box30328_15_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram322_right.bind (run row30328Orientation.signs 16 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b765a787b5ba75))).map Grid.toRows)
private def box30328_15_gram324_run0 : Option (Grid 12) := box30328_15_gram324_run0Rows.map Grid.ofRows
private theorem box30328_15_gram324_run0_eq : (box30328_15_gram322_right.bind (run row30328Orientation.signs 16 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b765a787b5ba75)) = box30328_15_gram324_run0 := by decide +kernel

private theorem box30328_15_gram324_run : box30328_15_gram322_right.bind (run row30328Orientation.signs 16 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b765a787b5ba75) = box30328_15_gram324_run0 :=
  box30328_15_gram324_run0_eq

def box30328_15_gram324 : Tree 12 := .close 16 0x8073805282a08760a8b782b6b2a6a076a6b586758073605265b765a787b5ba75
private theorem box30328_15_gram324_checked : box30328_15_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram322_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram324_run (by decide +kernel)

def box30328_15_gram322 : Tree 12 := .split 3 0x72a0a0736520 5 7 (-100003196138593) box30328_15_gram323 box30328_15_gram324
private theorem box30328_15_gram322_checked : box30328_15_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram316_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram322_run box30328_15_gram322_left_eq box30328_15_gram322_right_eq box30328_15_gram323_checked box30328_15_gram324_checked

def box30328_15_gram316 : Tree 12 := .split 2 0x60522150 0 7 (91084123580941) box30328_15_gram317 box30328_15_gram322
private theorem box30328_15_gram316_checked : box30328_15_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram310_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram316_run box30328_15_gram316_left_eq box30328_15_gram316_right_eq box30328_15_gram317_checked box30328_15_gram322_checked

def box30328_15_gram310 : Tree 12 := .split 7 0x72b565b7b2a672a687b5a6b5ba75 0 5 (183611521031369) box30328_15_gram311 box30328_15_gram316
private theorem box30328_15_gram310_checked : box30328_15_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram309_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram310_run box30328_15_gram310_left_eq box30328_15_gram310_right_eq box30328_15_gram311_checked box30328_15_gram316_checked

private def box30328_15_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_15_gram325_run0 : Option (Grid 12) := box30328_15_gram325_run0Rows.map Grid.ofRows
private theorem box30328_15_gram325_run0_eq : (box30328_15_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_15_gram325_run0 := by decide +kernel

private theorem box30328_15_gram325_run : box30328_15_gram309_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_15_gram325_run0 :=
  box30328_15_gram325_run0_eq

def box30328_15_gram325 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_15_gram325_checked : box30328_15_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram309_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram325_run (by decide +kernel)

def box30328_15_gram309 : Tree 12 := .split 0 0x0 5 7 (-80133297376361) box30328_15_gram310 box30328_15_gram325
private theorem box30328_15_gram309_checked : box30328_15_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram303_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram309_run box30328_15_gram309_left_eq box30328_15_gram309_right_eq box30328_15_gram310_checked box30328_15_gram325_checked

def box30328_15_gram303 : Tree 12 := .split 2 0xa0526052 0 7 (67952274218334) box30328_15_gram304 box30328_15_gram309
private theorem box30328_15_gram303_checked : box30328_15_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram295_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram303_run box30328_15_gram303_left_eq box30328_15_gram303_right_eq box30328_15_gram304_checked box30328_15_gram309_checked

def box30328_15_gram295 : Tree 12 := .split 4 0x65b775a665b765a7 0 5 (160479671668762) box30328_15_gram296 box30328_15_gram303
theorem box30328_15_gram295_checked : box30328_15_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram103_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram295_run box30328_15_gram295_left_eq box30328_15_gram295_right_eq box30328_15_gram296_checked box30328_15_gram303_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
