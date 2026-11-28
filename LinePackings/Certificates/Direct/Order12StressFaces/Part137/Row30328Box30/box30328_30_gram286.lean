module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram250_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram286_run0 : Option (Grid 12) := box30328_30_gram286_run0Rows.map Grid.ofRows
private theorem box30328_30_gram286_run0_eq : (box30328_30_gram250_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_30_gram286_run0 := by decide +kernel

private theorem box30328_30_gram286_run : box30328_30_gram250_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_30_gram286_run0 :=
  box30328_30_gram286_run0_eq

private def box30328_30_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram286_run0 0 0 0 5 (142149976792583) false).map Grid.toRows)
private def box30328_30_gram286_left : Option (Grid 12) := box30328_30_gram286_leftRows.map Grid.ofRows
private theorem box30328_30_gram286_left_eq : splitChild? row30328Orientation.signs box30328_30_gram286_run0 0 0 0 5 (142149976792583) false = box30328_30_gram286_left := by decide +kernel

private def box30328_30_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram286_run0 0 0 0 5 (142149976792583) true).map Grid.toRows)
private def box30328_30_gram286_right : Option (Grid 12) := box30328_30_gram286_rightRows.map Grid.ofRows
private theorem box30328_30_gram286_right_eq : splitChild? row30328Orientation.signs box30328_30_gram286_run0 0 0 0 5 (142149976792583) true = box30328_30_gram286_right := by decide +kernel

private def box30328_30_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram286_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150))).map Grid.toRows)
private def box30328_30_gram287_run0 : Option (Grid 12) := box30328_30_gram287_run0Rows.map Grid.ofRows
private theorem box30328_30_gram287_run0_eq : (box30328_30_gram286_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150)) = box30328_30_gram287_run0 := by decide +kernel

private theorem box30328_30_gram287_run : box30328_30_gram286_left.bind (run row30328Orientation.signs 6 0x72a0a0b57120b052a0512150) = box30328_30_gram287_run0 :=
  box30328_30_gram287_run0_eq

private def box30328_30_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram287_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
private def box30328_30_gram287_left : Option (Grid 12) := box30328_30_gram287_leftRows.map Grid.ofRows
private theorem box30328_30_gram287_left_eq : splitChild? row30328Orientation.signs box30328_30_gram287_run0 0 0 0 7 (52331092921398) false = box30328_30_gram287_left := by decide +kernel

private def box30328_30_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram287_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
private def box30328_30_gram287_right : Option (Grid 12) := box30328_30_gram287_rightRows.map Grid.ofRows
private theorem box30328_30_gram287_right_eq : splitChild? row30328Orientation.signs box30328_30_gram287_run0 0 0 0 7 (52331092921398) true = box30328_30_gram287_right := by decide +kernel

private def box30328_30_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram287_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210))).map Grid.toRows)
private def box30328_30_gram288_run0 : Option (Grid 12) := box30328_30_gram288_run0Rows.map Grid.ofRows
private theorem box30328_30_gram288_run0_eq : (box30328_30_gram287_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210)) = box30328_30_gram288_run0 := by decide +kernel

private theorem box30328_30_gram288_run : box30328_30_gram287_left.bind (run row30328Orientation.signs 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210) = box30328_30_gram288_run0 :=
  box30328_30_gram288_run0_eq

def box30328_30_gram288 : Tree 12 := .close 10 0x20a772b5a075a051a120b210a0b7b0a7a0727210
private theorem box30328_30_gram288_checked : box30328_30_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram288_run (by decide +kernel)

private theorem box30328_30_gram289_run : box30328_30_gram287_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram287_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram287_right

private def box30328_30_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram287_right 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram289_left : Option (Grid 12) := box30328_30_gram289_leftRows.map Grid.ofRows
private theorem box30328_30_gram289_left_eq : splitChild? row30328Orientation.signs box30328_30_gram287_right 0 0 5 7 (-150019060492472) false = box30328_30_gram289_left := by decide +kernel

private def box30328_30_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram287_right 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram289_right : Option (Grid 12) := box30328_30_gram289_rightRows.map Grid.ofRows
private theorem box30328_30_gram289_right_eq : splitChild? row30328Orientation.signs box30328_30_gram287_right 0 0 5 7 (-150019060492472) true = box30328_30_gram289_right := by decide +kernel

private def box30328_30_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram289_left.bind (run row30328Orientation.signs 7 0xb0a7b075b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram290_run0 : Option (Grid 12) := box30328_30_gram290_run0Rows.map Grid.ofRows
private theorem box30328_30_gram290_run0_eq : (box30328_30_gram289_left.bind (run row30328Orientation.signs 7 0xb0a7b075b052a051a1b5b2a5ba75)) = box30328_30_gram290_run0 := by decide +kernel

private theorem box30328_30_gram290_run : box30328_30_gram289_left.bind (run row30328Orientation.signs 7 0xb0a7b075b052a051a1b5b2a5ba75) = box30328_30_gram290_run0 :=
  box30328_30_gram290_run0_eq

def box30328_30_gram290 : Tree 12 := .close 7 0xb0a7b075b052a051a1b5b2a5ba75
private theorem box30328_30_gram290_checked : box30328_30_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram289_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram290_run (by decide +kernel)

private def box30328_30_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram289_right.bind (run row30328Orientation.signs 9 0x5072725171507120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram291_run0 : Option (Grid 12) := box30328_30_gram291_run0Rows.map Grid.ofRows
private theorem box30328_30_gram291_run0_eq : (box30328_30_gram289_right.bind (run row30328Orientation.signs 9 0x5072725171507120721072b5b2a571a5ba75)) = box30328_30_gram291_run0 := by decide +kernel

private theorem box30328_30_gram291_run : box30328_30_gram289_right.bind (run row30328Orientation.signs 9 0x5072725171507120721072b5b2a571a5ba75) = box30328_30_gram291_run0 :=
  box30328_30_gram291_run0_eq

def box30328_30_gram291 : Tree 12 := .close 9 0x5072725171507120721072b5b2a571a5ba75
private theorem box30328_30_gram291_checked : box30328_30_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram289_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram291_run (by decide +kernel)

def box30328_30_gram289 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram290 box30328_30_gram291
private theorem box30328_30_gram289_checked : box30328_30_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram287_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram289_run box30328_30_gram289_left_eq box30328_30_gram289_right_eq box30328_30_gram290_checked box30328_30_gram291_checked

def box30328_30_gram287 : Tree 12 := .split 6 0x72a0a0b57120b052a0512150 0 7 (52331092921398) box30328_30_gram288 box30328_30_gram289
private theorem box30328_30_gram287_checked : box30328_30_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram286_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram287_run box30328_30_gram287_left_eq box30328_30_gram287_right_eq box30328_30_gram288_checked box30328_30_gram289_checked

private def box30328_30_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram286_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_30_gram292_run0 : Option (Grid 12) := box30328_30_gram292_run0Rows.map Grid.ofRows
private theorem box30328_30_gram292_run0_eq : (box30328_30_gram286_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_30_gram292_run0 := by decide +kernel

private theorem box30328_30_gram292_run : box30328_30_gram286_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_30_gram292_run0 :=
  box30328_30_gram292_run0_eq

private def box30328_30_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_run0 0 0 0 7 (52331092921398) false).map Grid.toRows)
private def box30328_30_gram292_left : Option (Grid 12) := box30328_30_gram292_leftRows.map Grid.ofRows
private theorem box30328_30_gram292_left_eq : splitChild? row30328Orientation.signs box30328_30_gram292_run0 0 0 0 7 (52331092921398) false = box30328_30_gram292_left := by decide +kernel

private def box30328_30_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_run0 0 0 0 7 (52331092921398) true).map Grid.toRows)
private def box30328_30_gram292_right : Option (Grid 12) := box30328_30_gram292_rightRows.map Grid.ofRows
private theorem box30328_30_gram292_right_eq : splitChild? row30328Orientation.signs box30328_30_gram292_run0 0 0 0 7 (52331092921398) true = box30328_30_gram292_right := by decide +kernel

private theorem box30328_30_gram293_run : box30328_30_gram292_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram292_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram292_left

private def box30328_30_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_left 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram293_left : Option (Grid 12) := box30328_30_gram293_leftRows.map Grid.ofRows
private theorem box30328_30_gram293_left_eq : splitChild? row30328Orientation.signs box30328_30_gram292_left 0 0 5 7 (-150019060492472) false = box30328_30_gram293_left := by decide +kernel

private def box30328_30_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_left 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram293_right : Option (Grid 12) := box30328_30_gram293_rightRows.map Grid.ofRows
private theorem box30328_30_gram293_right_eq : splitChild? row30328Orientation.signs box30328_30_gram292_left 0 0 5 7 (-150019060492472) true = box30328_30_gram293_right := by decide +kernel

private def box30328_30_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram293_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram294_run0 : Option (Grid 12) := box30328_30_gram294_run0Rows.map Grid.ofRows
private theorem box30328_30_gram294_run0_eq : (box30328_30_gram293_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_30_gram294_run0 := by decide +kernel

private theorem box30328_30_gram294_run : box30328_30_gram293_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_30_gram294_run0 :=
  box30328_30_gram294_run0_eq

def box30328_30_gram294 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_30_gram294_checked : box30328_30_gram294.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram293_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram294_run (by decide +kernel)

private def box30328_30_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram293_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_30_gram295_run0 : Option (Grid 12) := box30328_30_gram295_run0Rows.map Grid.ofRows
private theorem box30328_30_gram295_run0_eq : (box30328_30_gram293_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_30_gram295_run0 := by decide +kernel

private theorem box30328_30_gram295_run : box30328_30_gram293_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_30_gram295_run0 :=
  box30328_30_gram295_run0_eq

def box30328_30_gram295 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_30_gram295_checked : box30328_30_gram295.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram293_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram295_run (by decide +kernel)

def box30328_30_gram293 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram294 box30328_30_gram295
private theorem box30328_30_gram293_checked : box30328_30_gram293.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram292_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram293_run box30328_30_gram293_left_eq box30328_30_gram293_right_eq box30328_30_gram294_checked box30328_30_gram295_checked

private theorem box30328_30_gram296_run : box30328_30_gram292_right.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram292_right :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram292_right

private def box30328_30_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_right 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram296_left : Option (Grid 12) := box30328_30_gram296_leftRows.map Grid.ofRows
private theorem box30328_30_gram296_left_eq : splitChild? row30328Orientation.signs box30328_30_gram292_right 0 0 5 7 (-150019060492472) false = box30328_30_gram296_left := by decide +kernel

private def box30328_30_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram292_right 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram296_right : Option (Grid 12) := box30328_30_gram296_rightRows.map Grid.ofRows
private theorem box30328_30_gram296_right_eq : splitChild? row30328Orientation.signs box30328_30_gram292_right 0 0 5 7 (-150019060492472) true = box30328_30_gram296_right := by decide +kernel

private def box30328_30_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram296_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a0725071a0517051a1b071b072a0ba70a270b17072b571a5a072b052b071a051a1b071b0b2a07210b0a771a5a051a1b0a0b7b0a7b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_30_gram297_run0 : Option (Grid 12) := box30328_30_gram297_run0Rows.map Grid.ofRows
private theorem box30328_30_gram297_run0_eq : (box30328_30_gram296_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a0725071a0517051a1b071b072a0ba70a270b17072b571a5a072b052b071a051a1b071b0b2a07210b0a771a5a051a1b0a0b7b0a7b052a051712072b5a1b5b2a5ba75)) = box30328_30_gram297_run0 := by decide +kernel

private def box30328_30_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram297_run0.bind (run row30328Orientation.signs 4 0x50a770a5a075a072))).map Grid.toRows)
private def box30328_30_gram297_run32 : Option (Grid 12) := box30328_30_gram297_run32Rows.map Grid.ofRows
private theorem box30328_30_gram297_run32_eq : (box30328_30_gram297_run0.bind (run row30328Orientation.signs 4 0x50a770a5a075a072)) = box30328_30_gram297_run32 := by decide +kernel

private theorem box30328_30_gram297_run : box30328_30_gram296_left.bind (run row30328Orientation.signs 36 0x50a770a5a075a0725071a0517051a1b071b072a0ba70a270b17072b571a5a072b052b071a051a1b071b0b2a07210b0a771a5a051a1b0a0b7b0a7b052a051712072b5a1b5b2a5ba75) = box30328_30_gram297_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x50a770a5a075a0725071a0517051a1b071b072a0ba70a270b17072b571a5a072b052b071a051a1b071b0b2a07210b0a771a5a051a1b0a0b7b0a7b052a051712072b5a1b5b2a5ba75 box30328_30_gram297_run0_eq (box30328_30_gram297_run32_eq)

def box30328_30_gram297 : Tree 12 := .close 36 0x50a770a5a075a0725071a0517051a1b071b072a0ba70a270b17072b571a5a072b052b071a051a1b071b0b2a07210b0a771a5a051a1b0a0b7b0a7b052a051712072b5a1b5b2a5ba75
private theorem box30328_30_gram297_checked : box30328_30_gram297.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram296_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram297_run (by decide +kernel)

private def box30328_30_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram296_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75))).map Grid.toRows)
private def box30328_30_gram298_run0 : Option (Grid 12) := box30328_30_gram298_run0Rows.map Grid.ofRows
private theorem box30328_30_gram298_run0_eq : (box30328_30_gram296_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75)) = box30328_30_gram298_run0 := by decide +kernel

private theorem box30328_30_gram298_run : box30328_30_gram296_right.bind (run row30328Orientation.signs 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75) = box30328_30_gram298_run0 :=
  box30328_30_gram298_run0_eq

def box30328_30_gram298 : Tree 12 := .close 10 0x70a5a075a051a120a0b7a0b5b052b2a6a6b5ba75
private theorem box30328_30_gram298_checked : box30328_30_gram298.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram296_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram298_run (by decide +kernel)

def box30328_30_gram296 : Tree 12 := .split 0 0x0 5 7 (-150019060492472) box30328_30_gram297 box30328_30_gram298
private theorem box30328_30_gram296_checked : box30328_30_gram296.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram292_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram296_run box30328_30_gram296_left_eq box30328_30_gram296_right_eq box30328_30_gram297_checked box30328_30_gram298_checked

def box30328_30_gram292 : Tree 12 := .split 1 0x2150 0 7 (52331092921398) box30328_30_gram293 box30328_30_gram296
private theorem box30328_30_gram292_checked : box30328_30_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram286_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram292_run box30328_30_gram292_left_eq box30328_30_gram292_right_eq box30328_30_gram293_checked box30328_30_gram296_checked

def box30328_30_gram286 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (142149976792583) box30328_30_gram287 box30328_30_gram292
theorem box30328_30_gram286_checked : box30328_30_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram250_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram286_run box30328_30_gram286_left_eq box30328_30_gram286_right_eq box30328_30_gram287_checked box30328_30_gram292_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
