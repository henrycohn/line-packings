module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram272_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram314_run0 : Option (Grid 12) := box30328_31_gram314_run0Rows.map Grid.ofRows
private theorem box30328_31_gram314_run0_eq : (box30328_31_gram272_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram314_run0 := by decide +kernel

private theorem box30328_31_gram314_run : box30328_31_gram272_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram314_run0 :=
  box30328_31_gram314_run0_eq

private def box30328_31_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram314_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram314_left : Option (Grid 12) := box30328_31_gram314_leftRows.map Grid.ofRows
private theorem box30328_31_gram314_left_eq : splitChild? row30328Orientation.signs box30328_31_gram314_run0 0 0 0 5 (142471575078895) false = box30328_31_gram314_left := by decide +kernel

private def box30328_31_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram314_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram314_right : Option (Grid 12) := box30328_31_gram314_rightRows.map Grid.ofRows
private theorem box30328_31_gram314_right_eq : splitChild? row30328Orientation.signs box30328_31_gram314_run0 0 0 0 5 (142471575078895) true = box30328_31_gram314_right := by decide +kernel

private def box30328_31_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram314_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150))).map Grid.toRows)
private def box30328_31_gram315_run0 : Option (Grid 12) := box30328_31_gram315_run0Rows.map Grid.ofRows
private theorem box30328_31_gram315_run0_eq : (box30328_31_gram314_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150)) = box30328_31_gram315_run0 := by decide +kernel

private theorem box30328_31_gram315_run : box30328_31_gram314_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150) = box30328_31_gram315_run0 :=
  box30328_31_gram315_run0_eq

private def box30328_31_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram315_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram315_left : Option (Grid 12) := box30328_31_gram315_leftRows.map Grid.ofRows
private theorem box30328_31_gram315_left_eq : splitChild? row30328Orientation.signs box30328_31_gram315_run0 0 0 0 7 (52835198318171) false = box30328_31_gram315_left := by decide +kernel

private def box30328_31_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram315_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram315_right : Option (Grid 12) := box30328_31_gram315_rightRows.map Grid.ofRows
private theorem box30328_31_gram315_right_eq : splitChild? row30328Orientation.signs box30328_31_gram315_run0 0 0 0 7 (52835198318171) true = box30328_31_gram315_right := by decide +kernel

private def box30328_31_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram315_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210))).map Grid.toRows)
private def box30328_31_gram316_run0 : Option (Grid 12) := box30328_31_gram316_run0Rows.map Grid.ofRows
private theorem box30328_31_gram316_run0_eq : (box30328_31_gram315_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210)) = box30328_31_gram316_run0 := by decide +kernel

private theorem box30328_31_gram316_run : box30328_31_gram315_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210) = box30328_31_gram316_run0 :=
  box30328_31_gram316_run0_eq

def box30328_31_gram316 : Tree 12 := .close 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210
private theorem box30328_31_gram316_checked : box30328_31_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram316_run (by decide +kernel)

private theorem box30328_31_gram317_run : box30328_31_gram315_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram315_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram315_right

private def box30328_31_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram315_right 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram317_left : Option (Grid 12) := box30328_31_gram317_leftRows.map Grid.ofRows
private theorem box30328_31_gram317_left_eq : splitChild? row30328Orientation.signs box30328_31_gram315_right 0 0 5 7 (-150627160340864) false = box30328_31_gram317_left := by decide +kernel

private def box30328_31_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram315_right 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram317_right : Option (Grid 12) := box30328_31_gram317_rightRows.map Grid.ofRows
private theorem box30328_31_gram317_right_eq : splitChild? row30328Orientation.signs box30328_31_gram315_right 0 0 5 7 (-150627160340864) true = box30328_31_gram317_right := by decide +kernel

private def box30328_31_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram317_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram318_run0 : Option (Grid 12) := box30328_31_gram318_run0Rows.map Grid.ofRows
private theorem box30328_31_gram318_run0_eq : (box30328_31_gram317_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75)) = box30328_31_gram318_run0 := by decide +kernel

private theorem box30328_31_gram318_run : box30328_31_gram317_left.bind (run row30328Orientation.signs 8 0xb0a7b075a075b052a051a1b5b2a5ba75) = box30328_31_gram318_run0 :=
  box30328_31_gram318_run0_eq

def box30328_31_gram318 : Tree 12 := .close 8 0xb0a7b075a075b052a051a1b5b2a5ba75
private theorem box30328_31_gram318_checked : box30328_31_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram317_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram318_run (by decide +kernel)

private def box30328_31_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram317_right.bind (run row30328Orientation.signs 13 0xa0727251a0517150a12071207210a0b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_31_gram319_run0 : Option (Grid 12) := box30328_31_gram319_run0Rows.map Grid.ofRows
private theorem box30328_31_gram319_run0_eq : (box30328_31_gram317_right.bind (run row30328Orientation.signs 13 0xa0727251a0517150a12071207210a0b7b0a772b5b2a571a5ba75)) = box30328_31_gram319_run0 := by decide +kernel

private theorem box30328_31_gram319_run : box30328_31_gram317_right.bind (run row30328Orientation.signs 13 0xa0727251a0517150a12071207210a0b7b0a772b5b2a571a5ba75) = box30328_31_gram319_run0 :=
  box30328_31_gram319_run0_eq

def box30328_31_gram319 : Tree 12 := .close 13 0xa0727251a0517150a12071207210a0b7b0a772b5b2a571a5ba75
private theorem box30328_31_gram319_checked : box30328_31_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram317_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram319_run (by decide +kernel)

def box30328_31_gram317 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram318 box30328_31_gram319
private theorem box30328_31_gram317_checked : box30328_31_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram315_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram317_run box30328_31_gram317_left_eq box30328_31_gram317_right_eq box30328_31_gram318_checked box30328_31_gram319_checked

def box30328_31_gram315 : Tree 12 := .split 6 0x72a0a0b57120b052a0512150 0 7 (52835198318171) box30328_31_gram316 box30328_31_gram317
private theorem box30328_31_gram315_checked : box30328_31_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram315_run box30328_31_gram315_left_eq box30328_31_gram315_right_eq box30328_31_gram316_checked box30328_31_gram317_checked

private def box30328_31_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram314_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram320_run0 : Option (Grid 12) := box30328_31_gram320_run0Rows.map Grid.ofRows
private theorem box30328_31_gram320_run0_eq : (box30328_31_gram314_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram320_run0 := by decide +kernel

private theorem box30328_31_gram320_run : box30328_31_gram314_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram320_run0 :=
  box30328_31_gram320_run0_eq

private def box30328_31_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram320_left : Option (Grid 12) := box30328_31_gram320_leftRows.map Grid.ofRows
private theorem box30328_31_gram320_left_eq : splitChild? row30328Orientation.signs box30328_31_gram320_run0 0 0 0 7 (52835198318171) false = box30328_31_gram320_left := by decide +kernel

private def box30328_31_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram320_right : Option (Grid 12) := box30328_31_gram320_rightRows.map Grid.ofRows
private theorem box30328_31_gram320_right_eq : splitChild? row30328Orientation.signs box30328_31_gram320_run0 0 0 0 7 (52835198318171) true = box30328_31_gram320_right := by decide +kernel

private theorem box30328_31_gram321_run : box30328_31_gram320_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram320_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram320_left

private def box30328_31_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram321_left : Option (Grid 12) := box30328_31_gram321_leftRows.map Grid.ofRows
private theorem box30328_31_gram321_left_eq : splitChild? row30328Orientation.signs box30328_31_gram320_left 0 0 5 7 (-150627160340864) false = box30328_31_gram321_left := by decide +kernel

private def box30328_31_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram321_right : Option (Grid 12) := box30328_31_gram321_rightRows.map Grid.ofRows
private theorem box30328_31_gram321_right_eq : splitChild? row30328Orientation.signs box30328_31_gram320_left 0 0 5 7 (-150627160340864) true = box30328_31_gram321_right := by decide +kernel

private def box30328_31_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram321_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram322_run0 : Option (Grid 12) := box30328_31_gram322_run0Rows.map Grid.ofRows
private theorem box30328_31_gram322_run0_eq : (box30328_31_gram321_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_31_gram322_run0 := by decide +kernel

private theorem box30328_31_gram322_run : box30328_31_gram321_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_31_gram322_run0 :=
  box30328_31_gram322_run0_eq

def box30328_31_gram322 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_31_gram322_checked : box30328_31_gram322.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram321_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram322_run (by decide +kernel)

private def box30328_31_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram321_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_31_gram323_run0 : Option (Grid 12) := box30328_31_gram323_run0Rows.map Grid.ofRows
private theorem box30328_31_gram323_run0_eq : (box30328_31_gram321_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_31_gram323_run0 := by decide +kernel

private theorem box30328_31_gram323_run : box30328_31_gram321_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_31_gram323_run0 :=
  box30328_31_gram323_run0_eq

def box30328_31_gram323 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_31_gram323_checked : box30328_31_gram323.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram321_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram323_run (by decide +kernel)

def box30328_31_gram321 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram322 box30328_31_gram323
private theorem box30328_31_gram321_checked : box30328_31_gram321.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram320_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram321_run box30328_31_gram321_left_eq box30328_31_gram321_right_eq box30328_31_gram322_checked box30328_31_gram323_checked

private theorem box30328_31_gram324_run : box30328_31_gram320_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram320_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram320_right

private def box30328_31_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_right 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram324_left : Option (Grid 12) := box30328_31_gram324_leftRows.map Grid.ofRows
private theorem box30328_31_gram324_left_eq : splitChild? row30328Orientation.signs box30328_31_gram320_right 0 0 5 7 (-150627160340864) false = box30328_31_gram324_left := by decide +kernel

private def box30328_31_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram320_right 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram324_right : Option (Grid 12) := box30328_31_gram324_rightRows.map Grid.ofRows
private theorem box30328_31_gram324_right_eq : splitChild? row30328Orientation.signs box30328_31_gram320_right 0 0 5 7 (-150627160340864) true = box30328_31_gram324_right := by decide +kernel

private def box30328_31_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram324_left.bind (run row30328Orientation.signs 32 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271b0715071a05171b072a0a270b170217072b571a5a175b052b271b071a051a1b071b072a071a5a172a072b052b2717210b0a771a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram325_run0 : Option (Grid 12) := box30328_31_gram325_run0Rows.map Grid.ofRows
private theorem box30328_31_gram325_run0_eq : (box30328_31_gram324_left.bind (run row30328Orientation.signs 32 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271b0715071a05171b072a0a270b170217072b571a5a175b052b271b071a051a1b071b072a071a5a172a072b052b2717210b0a771a5a051712072b5a1b5b2a5ba75)) = box30328_31_gram325_run0 := by decide +kernel

private def box30328_31_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram325_run0.bind (run row30328Orientation.signs 16 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271))).map Grid.toRows)
private def box30328_31_gram325_run32 : Option (Grid 12) := box30328_31_gram325_run32Rows.map Grid.ofRows
private theorem box30328_31_gram325_run32_eq : (box30328_31_gram325_run0.bind (run row30328Orientation.signs 16 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271)) = box30328_31_gram325_run32 := by decide +kernel

private theorem box30328_31_gram325_run : box30328_31_gram324_left.bind (run row30328Orientation.signs 48 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271b0715071a05171b072a0a270b170217072b571a5a175b052b271b071a051a1b071b072a071a5a172a072b052b2717210b0a771a5a051712072b5a1b5b2a5ba75) = box30328_31_gram325_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271b0715071a05171b072a0a270b170217072b571a5a175b052b271b071a051a1b071b072a071a5a172a072b052b2717210b0a771a5a051712072b5a1b5b2a5ba75 box30328_31_gram325_run0_eq (box30328_31_gram325_run32_eq)

def box30328_31_gram325 : Tree 12 := .close 48 0x50a770b5b075a075a072b0715071705175b071b072a0a270b170a072b052b271b0715071a05171b072a0a270b170217072b571a5a175b052b271b071a051a1b071b072a071a5a172a072b052b2717210b0a771a5a051712072b5a1b5b2a5ba75
private theorem box30328_31_gram325_checked : box30328_31_gram325.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram324_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram325_run (by decide +kernel)

private def box30328_31_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram324_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75))).map Grid.toRows)
private def box30328_31_gram326_run0 : Option (Grid 12) := box30328_31_gram326_run0Rows.map Grid.ofRows
private theorem box30328_31_gram326_run0_eq : (box30328_31_gram324_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75)) = box30328_31_gram326_run0 := by decide +kernel

private theorem box30328_31_gram326_run : box30328_31_gram324_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75) = box30328_31_gram326_run0 :=
  box30328_31_gram326_run0_eq

def box30328_31_gram326 : Tree 12 := .close 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75
private theorem box30328_31_gram326_checked : box30328_31_gram326.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram324_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram326_run (by decide +kernel)

def box30328_31_gram324 : Tree 12 := .split 0 0x0 5 7 (-150627160340864) box30328_31_gram325 box30328_31_gram326
private theorem box30328_31_gram324_checked : box30328_31_gram324.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram320_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram324_run box30328_31_gram324_left_eq box30328_31_gram324_right_eq box30328_31_gram325_checked box30328_31_gram326_checked

def box30328_31_gram320 : Tree 12 := .split 1 0x2150 0 7 (52835198318171) box30328_31_gram321 box30328_31_gram324
private theorem box30328_31_gram320_checked : box30328_31_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram320_run box30328_31_gram320_left_eq box30328_31_gram320_right_eq box30328_31_gram321_checked box30328_31_gram324_checked

def box30328_31_gram314 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (142471575078895) box30328_31_gram315 box30328_31_gram320
theorem box30328_31_gram314_checked : box30328_31_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram272_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram314_run box30328_31_gram314_left_eq box30328_31_gram314_right_eq box30328_31_gram315_checked box30328_31_gram320_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
