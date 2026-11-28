module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_29_gram6_run : box30328_29_gram5_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram5_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram5_left

private def box30328_29_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram5_left 0 0 5 7 (-169387751724013) false).map Grid.toRows)
private def box30328_29_gram6_left : Option (Grid 12) := box30328_29_gram6_leftRows.map Grid.ofRows
private theorem box30328_29_gram6_left_eq : splitChild? row30328Orientation.signs box30328_29_gram5_left 0 0 5 7 (-169387751724013) false = box30328_29_gram6_left := by decide +kernel

private def box30328_29_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram5_left 0 0 5 7 (-169387751724013) true).map Grid.toRows)
private def box30328_29_gram6_right : Option (Grid 12) := box30328_29_gram6_rightRows.map Grid.ofRows
private theorem box30328_29_gram6_right_eq : splitChild? row30328Orientation.signs box30328_29_gram5_left 0 0 5 7 (-169387751724013) true = box30328_29_gram6_right := by decide +kernel

private def box30328_29_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram6_left.bind (run row30328Orientation.signs 7 0xa07271a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram7_run0 : Option (Grid 12) := box30328_29_gram7_run0Rows.map Grid.ofRows
private theorem box30328_29_gram7_run0_eq : (box30328_29_gram6_left.bind (run row30328Orientation.signs 7 0xa07271a5a05172b5a1b5b2a5ba75)) = box30328_29_gram7_run0 := by decide +kernel

private theorem box30328_29_gram7_run : box30328_29_gram6_left.bind (run row30328Orientation.signs 7 0xa07271a5a05172b5a1b5b2a5ba75) = box30328_29_gram7_run0 :=
  box30328_29_gram7_run0_eq

private def box30328_29_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram7_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram7_left : Option (Grid 12) := box30328_29_gram7_leftRows.map Grid.ofRows
private theorem box30328_29_gram7_left_eq : splitChild? row30328Orientation.signs box30328_29_gram7_run0 0 0 0 5 (96827986068339) false = box30328_29_gram7_left := by decide +kernel

private def box30328_29_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram7_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram7_right : Option (Grid 12) := box30328_29_gram7_rightRows.map Grid.ofRows
private theorem box30328_29_gram7_right_eq : splitChild? row30328Orientation.signs box30328_29_gram7_run0 0 0 0 5 (96827986068339) true = box30328_29_gram7_right := by decide +kernel

private def box30328_29_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram7_left.bind (run row30328Orientation.signs 5 0x72a07120a07272a02150))).map Grid.toRows)
private def box30328_29_gram8_run0 : Option (Grid 12) := box30328_29_gram8_run0Rows.map Grid.ofRows
private theorem box30328_29_gram8_run0_eq : (box30328_29_gram7_left.bind (run row30328Orientation.signs 5 0x72a07120a07272a02150)) = box30328_29_gram8_run0 := by decide +kernel

private theorem box30328_29_gram8_run : box30328_29_gram7_left.bind (run row30328Orientation.signs 5 0x72a07120a07272a02150) = box30328_29_gram8_run0 :=
  box30328_29_gram8_run0_eq

private def box30328_29_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram8_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram8_left : Option (Grid 12) := box30328_29_gram8_leftRows.map Grid.ofRows
private theorem box30328_29_gram8_left_eq : splitChild? row30328Orientation.signs box30328_29_gram8_run0 0 0 0 7 (51827411798673) false = box30328_29_gram8_left := by decide +kernel

private def box30328_29_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram8_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram8_right : Option (Grid 12) := box30328_29_gram8_rightRows.map Grid.ofRows
private theorem box30328_29_gram8_right_eq : splitChild? row30328Orientation.signs box30328_29_gram8_run0 0 0 0 7 (51827411798673) true = box30328_29_gram8_right := by decide +kernel

private def box30328_29_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram8_left.bind (run row30328Orientation.signs 6 0x217571527251217071207210))).map Grid.toRows)
private def box30328_29_gram9_run0 : Option (Grid 12) := box30328_29_gram9_run0Rows.map Grid.ofRows
private theorem box30328_29_gram9_run0_eq : (box30328_29_gram8_left.bind (run row30328Orientation.signs 6 0x217571527251217071207210)) = box30328_29_gram9_run0 := by decide +kernel

private theorem box30328_29_gram9_run : box30328_29_gram8_left.bind (run row30328Orientation.signs 6 0x217571527251217071207210) = box30328_29_gram9_run0 :=
  box30328_29_gram9_run0_eq

def box30328_29_gram9 : Tree 12 := .close 6 0x217571527251217071207210
private theorem box30328_29_gram9_checked : box30328_29_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram8_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram9_run (by decide +kernel)

private def box30328_29_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210))).map Grid.toRows)
private def box30328_29_gram10_run0 : Option (Grid 12) := box30328_29_gram10_run0Rows.map Grid.ofRows
private theorem box30328_29_gram10_run0_eq : (box30328_29_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210)) = box30328_29_gram10_run0 := by decide +kernel

private theorem box30328_29_gram10_run : box30328_29_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210) = box30328_29_gram10_run0 :=
  box30328_29_gram10_run0_eq

private def box30328_29_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram10_run0 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram10_left : Option (Grid 12) := box30328_29_gram10_leftRows.map Grid.ofRows
private theorem box30328_29_gram10_left_eq : splitChild? row30328Orientation.signs box30328_29_gram10_run0 0 0 5 7 (-189358586733260) false = box30328_29_gram10_left := by decide +kernel

private def box30328_29_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram10_run0 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram10_right : Option (Grid 12) := box30328_29_gram10_rightRows.map Grid.ofRows
private theorem box30328_29_gram10_right_eq : splitChild? row30328Orientation.signs box30328_29_gram10_run0 0 0 5 7 (-189358586733260) true = box30328_29_gram10_right := by decide +kernel

private def box30328_29_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram11_run0 : Option (Grid 12) := box30328_29_gram11_run0Rows.map Grid.ofRows
private theorem box30328_29_gram11_run0_eq : (box30328_29_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75)) = box30328_29_gram11_run0 := by decide +kernel

private theorem box30328_29_gram11_run : box30328_29_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75) = box30328_29_gram11_run0 :=
  box30328_29_gram11_run0_eq

def box30328_29_gram11 : Tree 12 := .close 7 0xa075a072a05172b5a1b5b2a5ba75
private theorem box30328_29_gram11_checked : box30328_29_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram11_run (by decide +kernel)

private def box30328_29_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_29_gram12_run0 : Option (Grid 12) := box30328_29_gram12_run0Rows.map Grid.ofRows
private theorem box30328_29_gram12_run0_eq : (box30328_29_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_29_gram12_run0 := by decide +kernel

private theorem box30328_29_gram12_run : box30328_29_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_29_gram12_run0 :=
  box30328_29_gram12_run0_eq

def box30328_29_gram12 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_29_gram12_checked : box30328_29_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram12_run (by decide +kernel)

def box30328_29_gram10 : Tree 12 := .split 2 0xa0727210 5 7 (-189358586733260) box30328_29_gram11 box30328_29_gram12
private theorem box30328_29_gram10_checked : box30328_29_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram8_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram10_run box30328_29_gram10_left_eq box30328_29_gram10_right_eq box30328_29_gram11_checked box30328_29_gram12_checked

def box30328_29_gram8 : Tree 12 := .split 5 0x72a07120a07272a02150 0 7 (51827411798673) box30328_29_gram9 box30328_29_gram10
private theorem box30328_29_gram8_checked : box30328_29_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram7_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram8_run box30328_29_gram8_left_eq box30328_29_gram8_right_eq box30328_29_gram9_checked box30328_29_gram10_checked

private def box30328_29_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150))).map Grid.toRows)
private def box30328_29_gram13_run0 : Option (Grid 12) := box30328_29_gram13_run0Rows.map Grid.ofRows
private theorem box30328_29_gram13_run0_eq : (box30328_29_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150)) = box30328_29_gram13_run0 := by decide +kernel

private theorem box30328_29_gram13_run : box30328_29_gram7_right.bind (run row30328Orientation.signs 5 0x7210b052a05172a02150) = box30328_29_gram13_run0 :=
  box30328_29_gram13_run0_eq

private def box30328_29_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram13_run0 0 0 0 7 (51827411798673) false).map Grid.toRows)
private def box30328_29_gram13_left : Option (Grid 12) := box30328_29_gram13_leftRows.map Grid.ofRows
private theorem box30328_29_gram13_left_eq : splitChild? row30328Orientation.signs box30328_29_gram13_run0 0 0 0 7 (51827411798673) false = box30328_29_gram13_left := by decide +kernel

private def box30328_29_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram13_run0 0 0 0 7 (51827411798673) true).map Grid.toRows)
private def box30328_29_gram13_right : Option (Grid 12) := box30328_29_gram13_rightRows.map Grid.ofRows
private theorem box30328_29_gram13_right_eq : splitChild? row30328Orientation.signs box30328_29_gram13_run0 0 0 0 7 (51827411798673) true = box30328_29_gram13_right := by decide +kernel

private def box30328_29_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_29_gram14_run0 : Option (Grid 12) := box30328_29_gram14_run0Rows.map Grid.ofRows
private theorem box30328_29_gram14_run0_eq : (box30328_29_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210)) = box30328_29_gram14_run0 := by decide +kernel

private theorem box30328_29_gram14_run : box30328_29_gram13_left.bind (run row30328Orientation.signs 10 0x715075207120721072b571a5a172b27171207210) = box30328_29_gram14_run0 :=
  box30328_29_gram14_run0_eq

def box30328_29_gram14 : Tree 12 := .close 10 0x715075207120721072b571a5a172b27171207210
private theorem box30328_29_gram14_checked : box30328_29_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram13_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram14_run (by decide +kernel)

private theorem box30328_29_gram15_run : box30328_29_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram13_right

private def box30328_29_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram13_right 0 0 5 7 (-189358586733260) false).map Grid.toRows)
private def box30328_29_gram15_left : Option (Grid 12) := box30328_29_gram15_leftRows.map Grid.ofRows
private theorem box30328_29_gram15_left_eq : splitChild? row30328Orientation.signs box30328_29_gram13_right 0 0 5 7 (-189358586733260) false = box30328_29_gram15_left := by decide +kernel

private def box30328_29_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram13_right 0 0 5 7 (-189358586733260) true).map Grid.toRows)
private def box30328_29_gram15_right : Option (Grid 12) := box30328_29_gram15_rightRows.map Grid.ofRows
private theorem box30328_29_gram15_right_eq : splitChild? row30328Orientation.signs box30328_29_gram13_right 0 0 5 7 (-189358586733260) true = box30328_29_gram15_right := by decide +kernel

private def box30328_29_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram15_left.bind (run row30328Orientation.signs 26 0x50a7605265b070a56172a0726072b052b071a051721072b571a5b2712170a1207210b0a771a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram16_run0 : Option (Grid 12) := box30328_29_gram16_run0Rows.map Grid.ofRows
private theorem box30328_29_gram16_run0_eq : (box30328_29_gram15_left.bind (run row30328Orientation.signs 26 0x50a7605265b070a56172a0726072b052b071a051721072b571a5b2712170a1207210b0a771a5a072a051712072b5a1b5b2a5ba75)) = box30328_29_gram16_run0 := by decide +kernel

private theorem box30328_29_gram16_run : box30328_29_gram15_left.bind (run row30328Orientation.signs 26 0x50a7605265b070a56172a0726072b052b071a051721072b571a5b2712170a1207210b0a771a5a072a051712072b5a1b5b2a5ba75) = box30328_29_gram16_run0 :=
  box30328_29_gram16_run0_eq

private def box30328_29_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram16_run0 0 0 5 7 (-199344004237883) false).map Grid.toRows)
private def box30328_29_gram16_left : Option (Grid 12) := box30328_29_gram16_leftRows.map Grid.ofRows
private theorem box30328_29_gram16_left_eq : splitChild? row30328Orientation.signs box30328_29_gram16_run0 0 0 5 7 (-199344004237883) false = box30328_29_gram16_left := by decide +kernel

private def box30328_29_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram16_run0 0 0 5 7 (-199344004237883) true).map Grid.toRows)
private def box30328_29_gram16_right : Option (Grid 12) := box30328_29_gram16_rightRows.map Grid.ofRows
private theorem box30328_29_gram16_right_eq : splitChild? row30328Orientation.signs box30328_29_gram16_run0 0 0 5 7 (-199344004237883) true = box30328_29_gram16_right := by decide +kernel

private def box30328_29_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram16_left.bind (run row30328Orientation.signs 16 0xa075a072721050a770a5a072a051a2702170721050a772b571a570a5a0512150))).map Grid.toRows)
private def box30328_29_gram17_run0 : Option (Grid 12) := box30328_29_gram17_run0Rows.map Grid.ofRows
private theorem box30328_29_gram17_run0_eq : (box30328_29_gram16_left.bind (run row30328Orientation.signs 16 0xa075a072721050a770a5a072a051a2702170721050a772b571a570a5a0512150)) = box30328_29_gram17_run0 := by decide +kernel

private theorem box30328_29_gram17_run : box30328_29_gram16_left.bind (run row30328Orientation.signs 16 0xa075a072721050a770a5a072a051a2702170721050a772b571a570a5a0512150) = box30328_29_gram17_run0 :=
  box30328_29_gram17_run0_eq

def box30328_29_gram17 : Tree 12 := .close 16 0xa075a072721050a770a5a072a051a2702170721050a772b571a570a5a0512150
private theorem box30328_29_gram17_checked : box30328_29_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram16_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram17_run (by decide +kernel)

private def box30328_29_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram16_right.bind (run row30328Orientation.signs 5 0x76516570765065207120))).map Grid.toRows)
private def box30328_29_gram18_run0 : Option (Grid 12) := box30328_29_gram18_run0Rows.map Grid.ofRows
private theorem box30328_29_gram18_run0_eq : (box30328_29_gram16_right.bind (run row30328Orientation.signs 5 0x76516570765065207120)) = box30328_29_gram18_run0 := by decide +kernel

private theorem box30328_29_gram18_run : box30328_29_gram16_right.bind (run row30328Orientation.signs 5 0x76516570765065207120) = box30328_29_gram18_run0 :=
  box30328_29_gram18_run0_eq

def box30328_29_gram18 : Tree 12 := .close 5 0x76516570765065207120
private theorem box30328_29_gram18_checked : box30328_29_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram16_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram18_run (by decide +kernel)

def box30328_29_gram16 : Tree 12 := .split 26 0x50a7605265b070a56172a0726072b052b071a051721072b571a5b2712170a1207210b0a771a5a072a051712072b5a1b5b2a5ba75 5 7 (-199344004237883) box30328_29_gram17 box30328_29_gram18
private theorem box30328_29_gram16_checked : box30328_29_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram16_run box30328_29_gram16_left_eq box30328_29_gram16_right_eq box30328_29_gram17_checked box30328_29_gram18_checked

private def box30328_29_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075))).map Grid.toRows)
private def box30328_29_gram19_run0 : Option (Grid 12) := box30328_29_gram19_run0Rows.map Grid.ofRows
private theorem box30328_29_gram19_run0_eq : (box30328_29_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075)) = box30328_29_gram19_run0 := by decide +kernel

private theorem box30328_29_gram19_run : box30328_29_gram15_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075) = box30328_29_gram19_run0 :=
  box30328_29_gram19_run0_eq

def box30328_29_gram19 : Tree 12 := .close 7 0x20a772b5a0b5b2a5ba75b075a075
private theorem box30328_29_gram19_checked : box30328_29_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram19_run (by decide +kernel)

def box30328_29_gram15 : Tree 12 := .split 0 0x0 5 7 (-189358586733260) box30328_29_gram16 box30328_29_gram19
private theorem box30328_29_gram15_checked : box30328_29_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram15_run box30328_29_gram15_left_eq box30328_29_gram15_right_eq box30328_29_gram16_checked box30328_29_gram19_checked

def box30328_29_gram13 : Tree 12 := .split 5 0x7210b052a05172a02150 0 7 (51827411798673) box30328_29_gram14 box30328_29_gram15
private theorem box30328_29_gram13_checked : box30328_29_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram7_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram13_run box30328_29_gram13_left_eq box30328_29_gram13_right_eq box30328_29_gram14_checked box30328_29_gram15_checked

def box30328_29_gram7 : Tree 12 := .split 7 0xa07271a5a05172b5a1b5b2a5ba75 0 5 (96827986068339) box30328_29_gram8 box30328_29_gram13
private theorem box30328_29_gram7_checked : box30328_29_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram7_run box30328_29_gram7_left_eq box30328_29_gram7_right_eq box30328_29_gram8_checked box30328_29_gram13_checked

private def box30328_29_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram20_run0 : Option (Grid 12) := box30328_29_gram20_run0Rows.map Grid.ofRows
private theorem box30328_29_gram20_run0_eq : (box30328_29_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_29_gram20_run0 := by decide +kernel

private theorem box30328_29_gram20_run : box30328_29_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_29_gram20_run0 :=
  box30328_29_gram20_run0_eq

private def box30328_29_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram20_run0 0 0 0 5 (96827986068339) false).map Grid.toRows)
private def box30328_29_gram20_left : Option (Grid 12) := box30328_29_gram20_leftRows.map Grid.ofRows
private theorem box30328_29_gram20_left_eq : splitChild? row30328Orientation.signs box30328_29_gram20_run0 0 0 0 5 (96827986068339) false = box30328_29_gram20_left := by decide +kernel

private def box30328_29_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram20_run0 0 0 0 5 (96827986068339) true).map Grid.toRows)
private def box30328_29_gram20_right : Option (Grid 12) := box30328_29_gram20_rightRows.map Grid.ofRows
private theorem box30328_29_gram20_right_eq : splitChild? row30328Orientation.signs box30328_29_gram20_run0 0 0 0 5 (96827986068339) true = box30328_29_gram20_right := by decide +kernel

private def box30328_29_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram20_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051))).map Grid.toRows)
private def box30328_29_gram21_run0 : Option (Grid 12) := box30328_29_gram21_run0Rows.map Grid.ofRows
private theorem box30328_29_gram21_run0_eq : (box30328_29_gram20_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051)) = box30328_29_gram21_run0 := by decide +kernel

private theorem box30328_29_gram21_run : box30328_29_gram20_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051) = box30328_29_gram21_run0 :=
  box30328_29_gram21_run0_eq

def box30328_29_gram21 : Tree 12 := .close 6 0xb07575b0b0a7a072a052b051
private theorem box30328_29_gram21_checked : box30328_29_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram21_run (by decide +kernel)

private def box30328_29_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram20_right.bind (run row30328Orientation.signs 16 0x70a5a075a051a120a0b7a072b05272a072b5a0b5b210b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_29_gram22_run0 : Option (Grid 12) := box30328_29_gram22_run0Rows.map Grid.ofRows
private theorem box30328_29_gram22_run0_eq : (box30328_29_gram20_right.bind (run row30328Orientation.signs 16 0x70a5a075a051a120a0b7a072b05272a072b5a0b5b210b0a7a0b5b052a0512150)) = box30328_29_gram22_run0 := by decide +kernel

private theorem box30328_29_gram22_run : box30328_29_gram20_right.bind (run row30328Orientation.signs 16 0x70a5a075a051a120a0b7a072b05272a072b5a0b5b210b0a7a0b5b052a0512150) = box30328_29_gram22_run0 :=
  box30328_29_gram22_run0_eq

def box30328_29_gram22 : Tree 12 := .close 16 0x70a5a075a051a120a0b7a072b05272a072b5a0b5b210b0a7a0b5b052a0512150
private theorem box30328_29_gram22_checked : box30328_29_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram22_run (by decide +kernel)

def box30328_29_gram20 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (96827986068339) box30328_29_gram21 box30328_29_gram22
private theorem box30328_29_gram20_checked : box30328_29_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram20_run box30328_29_gram20_left_eq box30328_29_gram20_right_eq box30328_29_gram21_checked box30328_29_gram22_checked

def box30328_29_gram6 : Tree 12 := .split 0 0x0 5 7 (-169387751724013) box30328_29_gram7 box30328_29_gram20
theorem box30328_29_gram6_checked : box30328_29_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram6_run box30328_29_gram6_left_eq box30328_29_gram6_right_eq box30328_29_gram7_checked box30328_29_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
