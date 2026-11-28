module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_28_gram6_run : box30328_28_gram5_left.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram5_left :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram5_left

private def box30328_28_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram5_left 0 0 5 7 (-168928693962025) false).map Grid.toRows)
private def box30328_28_gram6_left : Option (Grid 12) := box30328_28_gram6_leftRows.map Grid.ofRows
private theorem box30328_28_gram6_left_eq : splitChild? row30328Orientation.signs box30328_28_gram5_left 0 0 5 7 (-168928693962025) false = box30328_28_gram6_left := by decide +kernel

private def box30328_28_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram5_left 0 0 5 7 (-168928693962025) true).map Grid.toRows)
private def box30328_28_gram6_right : Option (Grid 12) := box30328_28_gram6_rightRows.map Grid.ofRows
private theorem box30328_28_gram6_right_eq : splitChild? row30328Orientation.signs box30328_28_gram5_left 0 0 5 7 (-168928693962025) true = box30328_28_gram6_right := by decide +kernel

private def box30328_28_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram6_left.bind (run row30328Orientation.signs 7 0x71a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram7_run0 : Option (Grid 12) := box30328_28_gram7_run0Rows.map Grid.ofRows
private theorem box30328_28_gram7_run0_eq : (box30328_28_gram6_left.bind (run row30328Orientation.signs 7 0x71a5a072a05172b5a1b5b2a5ba75)) = box30328_28_gram7_run0 := by decide +kernel

private theorem box30328_28_gram7_run : box30328_28_gram6_left.bind (run row30328Orientation.signs 7 0x71a5a072a05172b5a1b5b2a5ba75) = box30328_28_gram7_run0 :=
  box30328_28_gram7_run0_eq

private def box30328_28_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram7_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram7_left : Option (Grid 12) := box30328_28_gram7_leftRows.map Grid.ofRows
private theorem box30328_28_gram7_left_eq : splitChild? row30328Orientation.signs box30328_28_gram7_run0 0 0 0 5 (96415740332583) false = box30328_28_gram7_left := by decide +kernel

private def box30328_28_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram7_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram7_right : Option (Grid 12) := box30328_28_gram7_rightRows.map Grid.ofRows
private theorem box30328_28_gram7_right_eq : splitChild? row30328Orientation.signs box30328_28_gram7_run0 0 0 0 5 (96415740332583) true = box30328_28_gram7_right := by decide +kernel

private def box30328_28_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram7_left.bind (run row30328Orientation.signs 4 0x7120a05172a02150))).map Grid.toRows)
private def box30328_28_gram8_run0 : Option (Grid 12) := box30328_28_gram8_run0Rows.map Grid.ofRows
private theorem box30328_28_gram8_run0_eq : (box30328_28_gram7_left.bind (run row30328Orientation.signs 4 0x7120a05172a02150)) = box30328_28_gram8_run0 := by decide +kernel

private theorem box30328_28_gram8_run : box30328_28_gram7_left.bind (run row30328Orientation.signs 4 0x7120a05172a02150) = box30328_28_gram8_run0 :=
  box30328_28_gram8_run0_eq

private def box30328_28_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram8_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram8_left : Option (Grid 12) := box30328_28_gram8_leftRows.map Grid.ofRows
private theorem box30328_28_gram8_left_eq : splitChild? row30328Orientation.signs box30328_28_gram8_run0 0 0 0 7 (51324154950001) false = box30328_28_gram8_left := by decide +kernel

private def box30328_28_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram8_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram8_right : Option (Grid 12) := box30328_28_gram8_rightRows.map Grid.ofRows
private theorem box30328_28_gram8_right_eq : splitChild? row30328Orientation.signs box30328_28_gram8_run0 0 0 0 7 (51324154950001) true = box30328_28_gram8_right := by decide +kernel

private def box30328_28_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram8_left.bind (run row30328Orientation.signs 7 0xa075a07250727251217071207210))).map Grid.toRows)
private def box30328_28_gram9_run0 : Option (Grid 12) := box30328_28_gram9_run0Rows.map Grid.ofRows
private theorem box30328_28_gram9_run0_eq : (box30328_28_gram8_left.bind (run row30328Orientation.signs 7 0xa075a07250727251217071207210)) = box30328_28_gram9_run0 := by decide +kernel

private theorem box30328_28_gram9_run : box30328_28_gram8_left.bind (run row30328Orientation.signs 7 0xa075a07250727251217071207210) = box30328_28_gram9_run0 :=
  box30328_28_gram9_run0_eq

def box30328_28_gram9 : Tree 12 := .close 7 0xa075a07250727251217071207210
private theorem box30328_28_gram9_checked : box30328_28_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram8_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram9_run (by decide +kernel)

private def box30328_28_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram8_right.bind (run row30328Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30328_28_gram10_run0 : Option (Grid 12) := box30328_28_gram10_run0Rows.map Grid.ofRows
private theorem box30328_28_gram10_run0_eq : (box30328_28_gram8_right.bind (run row30328Orientation.signs 1 0xa072)) = box30328_28_gram10_run0 := by decide +kernel

private theorem box30328_28_gram10_run : box30328_28_gram8_right.bind (run row30328Orientation.signs 1 0xa072) = box30328_28_gram10_run0 :=
  box30328_28_gram10_run0_eq

private def box30328_28_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram10_run0 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram10_left : Option (Grid 12) := box30328_28_gram10_leftRows.map Grid.ofRows
private theorem box30328_28_gram10_left_eq : splitChild? row30328Orientation.signs box30328_28_gram10_run0 0 0 5 7 (-189036698875532) false = box30328_28_gram10_left := by decide +kernel

private def box30328_28_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram10_run0 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram10_right : Option (Grid 12) := box30328_28_gram10_rightRows.map Grid.ofRows
private theorem box30328_28_gram10_right_eq : splitChild? row30328Orientation.signs box30328_28_gram10_run0 0 0 5 7 (-189036698875532) true = box30328_28_gram10_right := by decide +kernel

private def box30328_28_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram11_run0 : Option (Grid 12) := box30328_28_gram11_run0Rows.map Grid.ofRows
private theorem box30328_28_gram11_run0_eq : (box30328_28_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75)) = box30328_28_gram11_run0 := by decide +kernel

private theorem box30328_28_gram11_run : box30328_28_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75) = box30328_28_gram11_run0 :=
  box30328_28_gram11_run0_eq

def box30328_28_gram11 : Tree 12 := .close 7 0xa075a072a05172b5a1b5b2a5ba75
private theorem box30328_28_gram11_checked : box30328_28_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram11_run (by decide +kernel)

private def box30328_28_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_28_gram12_run0 : Option (Grid 12) := box30328_28_gram12_run0Rows.map Grid.ofRows
private theorem box30328_28_gram12_run0_eq : (box30328_28_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_28_gram12_run0 := by decide +kernel

private theorem box30328_28_gram12_run : box30328_28_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_28_gram12_run0 :=
  box30328_28_gram12_run0_eq

def box30328_28_gram12 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_28_gram12_checked : box30328_28_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram12_run (by decide +kernel)

def box30328_28_gram10 : Tree 12 := .split 1 0xa072 5 7 (-189036698875532) box30328_28_gram11 box30328_28_gram12
private theorem box30328_28_gram10_checked : box30328_28_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram8_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram10_run box30328_28_gram10_left_eq box30328_28_gram10_right_eq box30328_28_gram11_checked box30328_28_gram12_checked

def box30328_28_gram8 : Tree 12 := .split 4 0x7120a05172a02150 0 7 (51324154950001) box30328_28_gram9 box30328_28_gram10
private theorem box30328_28_gram8_checked : box30328_28_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram7_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram8_run box30328_28_gram8_left_eq box30328_28_gram8_right_eq box30328_28_gram9_checked box30328_28_gram10_checked

private def box30328_28_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150))).map Grid.toRows)
private def box30328_28_gram13_run0 : Option (Grid 12) := box30328_28_gram13_run0Rows.map Grid.ofRows
private theorem box30328_28_gram13_run0_eq : (box30328_28_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150)) = box30328_28_gram13_run0 := by decide +kernel

private theorem box30328_28_gram13_run : box30328_28_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150) = box30328_28_gram13_run0 :=
  box30328_28_gram13_run0_eq

private def box30328_28_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram13_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram13_left : Option (Grid 12) := box30328_28_gram13_leftRows.map Grid.ofRows
private theorem box30328_28_gram13_left_eq : splitChild? row30328Orientation.signs box30328_28_gram13_run0 0 0 0 7 (51324154950001) false = box30328_28_gram13_left := by decide +kernel

private def box30328_28_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram13_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram13_right : Option (Grid 12) := box30328_28_gram13_rightRows.map Grid.ofRows
private theorem box30328_28_gram13_right_eq : splitChild? row30328Orientation.signs box30328_28_gram13_run0 0 0 0 7 (51324154950001) true = box30328_28_gram13_right := by decide +kernel

private def box30328_28_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_28_gram14_run0 : Option (Grid 12) := box30328_28_gram14_run0Rows.map Grid.ofRows
private theorem box30328_28_gram14_run0_eq : (box30328_28_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210)) = box30328_28_gram14_run0 := by decide +kernel

private theorem box30328_28_gram14_run : box30328_28_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210) = box30328_28_gram14_run0 :=
  box30328_28_gram14_run0_eq

def box30328_28_gram14 : Tree 12 := .close 10 0x715075207120721072b571a5a172b27171207210
private theorem box30328_28_gram14_checked : box30328_28_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram13_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram14_run (by decide +kernel)

private theorem box30328_28_gram15_run : box30328_28_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram13_right

private def box30328_28_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram13_right 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram15_left : Option (Grid 12) := box30328_28_gram15_leftRows.map Grid.ofRows
private theorem box30328_28_gram15_left_eq : splitChild? row30328Orientation.signs box30328_28_gram13_right 0 0 5 7 (-189036698875532) false = box30328_28_gram15_left := by decide +kernel

private def box30328_28_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram13_right 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram15_right : Option (Grid 12) := box30328_28_gram15_rightRows.map Grid.ofRows
private theorem box30328_28_gram15_right_eq : splitChild? row30328Orientation.signs box30328_28_gram13_right 0 0 5 7 (-189036698875532) true = box30328_28_gram15_right := by decide +kernel

private def box30328_28_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram15_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0a27021702150a05150a770a5a072a051a270721050b772b570b571a5b052b271b071a0512170a120b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram16_run0 : Option (Grid 12) := box30328_28_gram16_run0Rows.map Grid.ofRows
private theorem box30328_28_gram16_run0_eq : (box30328_28_gram15_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0a27021702150a05150a770a5a072a051a270721050b772b570b571a5b052b271b071a0512170a120b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75)) = box30328_28_gram16_run0 := by decide +kernel

private def box30328_28_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram16_run0.bind (run row30328Orientation.signs 15 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0))).map Grid.toRows)
private def box30328_28_gram16_run32 : Option (Grid 12) := box30328_28_gram16_run32Rows.map Grid.ofRows
private theorem box30328_28_gram16_run32_eq : (box30328_28_gram16_run0.bind (run row30328Orientation.signs 15 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0)) = box30328_28_gram16_run32 := by decide +kernel

private theorem box30328_28_gram16_run : box30328_28_gram15_left.bind (run row30328Orientation.signs 47 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0a27021702150a05150a770a5a072a051a270721050b772b570b571a5b052b271b071a0512170a120b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75) = box30328_28_gram16_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0a27021702150a05150a770a5a072a051a270721050b772b570b571a5b052b271b071a0512170a120b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75 box30328_28_gram16_run0_eq (box30328_28_gram16_run32_eq)

def box30328_28_gram16 : Tree 12 := .close 47 0x50a770a5a075a05175a050a770a5a072a051721050a772b571a570a575a0a27021702150a05150a770a5a072a051a270721050b772b570b571a5b052b271b071a0512170a120b0a771a5a172a072a0517120721072b5a1b5b2a571a5ba75
private theorem box30328_28_gram16_checked : box30328_28_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram15_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram16_run (by decide +kernel)

private def box30328_28_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075))).map Grid.toRows)
private def box30328_28_gram17_run0 : Option (Grid 12) := box30328_28_gram17_run0Rows.map Grid.ofRows
private theorem box30328_28_gram17_run0_eq : (box30328_28_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075)) = box30328_28_gram17_run0 := by decide +kernel

private theorem box30328_28_gram17_run : box30328_28_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075) = box30328_28_gram17_run0 :=
  box30328_28_gram17_run0_eq

def box30328_28_gram17 : Tree 12 := .close 7 0x20a772b5a0b5b2a5ba75b075a075
private theorem box30328_28_gram17_checked : box30328_28_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram17_run (by decide +kernel)

def box30328_28_gram15 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram16 box30328_28_gram17
private theorem box30328_28_gram15_checked : box30328_28_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram15_run box30328_28_gram15_left_eq box30328_28_gram15_right_eq box30328_28_gram16_checked box30328_28_gram17_checked

def box30328_28_gram13 : Tree 12 := .split 5 0x7210b052a05172a02150 0 7 (51324154950001) box30328_28_gram14 box30328_28_gram15
private theorem box30328_28_gram13_checked : box30328_28_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram7_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram13_run box30328_28_gram13_left_eq box30328_28_gram13_right_eq box30328_28_gram14_checked box30328_28_gram15_checked

def box30328_28_gram7 : Tree 12 := .split 7 0x71a5a072a05172b5a1b5b2a5ba75 0 5 (96415740332583) box30328_28_gram8 box30328_28_gram13
private theorem box30328_28_gram7_checked : box30328_28_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram7_run box30328_28_gram7_left_eq box30328_28_gram7_right_eq box30328_28_gram8_checked box30328_28_gram13_checked

private def box30328_28_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram18_run0 : Option (Grid 12) := box30328_28_gram18_run0Rows.map Grid.ofRows
private theorem box30328_28_gram18_run0_eq : (box30328_28_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_28_gram18_run0 := by decide +kernel

private theorem box30328_28_gram18_run : box30328_28_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_28_gram18_run0 :=
  box30328_28_gram18_run0_eq

private def box30328_28_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram18_run0 0 0 0 5 (96415740332583) false).map Grid.toRows)
private def box30328_28_gram18_left : Option (Grid 12) := box30328_28_gram18_leftRows.map Grid.ofRows
private theorem box30328_28_gram18_left_eq : splitChild? row30328Orientation.signs box30328_28_gram18_run0 0 0 0 5 (96415740332583) false = box30328_28_gram18_left := by decide +kernel

private def box30328_28_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram18_run0 0 0 0 5 (96415740332583) true).map Grid.toRows)
private def box30328_28_gram18_right : Option (Grid 12) := box30328_28_gram18_rightRows.map Grid.ofRows
private theorem box30328_28_gram18_right_eq : splitChild? row30328Orientation.signs box30328_28_gram18_run0 0 0 0 5 (96415740332583) true = box30328_28_gram18_right := by decide +kernel

private def box30328_28_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram18_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250))).map Grid.toRows)
private def box30328_28_gram19_run0 : Option (Grid 12) := box30328_28_gram19_run0Rows.map Grid.ofRows
private theorem box30328_28_gram19_run0_eq : (box30328_28_gram18_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250)) = box30328_28_gram19_run0 := by decide +kernel

private theorem box30328_28_gram19_run : box30328_28_gram18_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250) = box30328_28_gram19_run0 :=
  box30328_28_gram19_run0_eq

def box30328_28_gram19 : Tree 12 := .close 6 0x75b0b0a7a072a052b0517250
private theorem box30328_28_gram19_checked : box30328_28_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram19_run (by decide +kernel)

private def box30328_28_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram18_right.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a072b05272a072b5b210b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_28_gram20_run0 : Option (Grid 12) := box30328_28_gram20_run0Rows.map Grid.ofRows
private theorem box30328_28_gram20_run0_eq : (box30328_28_gram18_right.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a072b05272a072b5b210b0a7a0b5b052a0512150)) = box30328_28_gram20_run0 := by decide +kernel

private theorem box30328_28_gram20_run : box30328_28_gram18_right.bind (run row30328Orientation.signs 15 0x70a5a075a051a120a0b7a072b05272a072b5b210b0a7a0b5b052a0512150) = box30328_28_gram20_run0 :=
  box30328_28_gram20_run0_eq

def box30328_28_gram20 : Tree 12 := .close 15 0x70a5a075a051a120a0b7a072b05272a072b5b210b0a7a0b5b052a0512150
private theorem box30328_28_gram20_checked : box30328_28_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram20_run (by decide +kernel)

def box30328_28_gram18 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (96415740332583) box30328_28_gram19 box30328_28_gram20
private theorem box30328_28_gram18_checked : box30328_28_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram18_run box30328_28_gram18_left_eq box30328_28_gram18_right_eq box30328_28_gram19_checked box30328_28_gram20_checked

def box30328_28_gram6 : Tree 12 := .split 0 0x0 5 7 (-168928693962025) box30328_28_gram7 box30328_28_gram18
theorem box30328_28_gram6_checked : box30328_28_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram6_run box30328_28_gram6_left_eq box30328_28_gram6_right_eq box30328_28_gram7_checked box30328_28_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
