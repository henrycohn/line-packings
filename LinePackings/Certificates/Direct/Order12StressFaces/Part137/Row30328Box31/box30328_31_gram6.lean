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
private theorem box30328_31_gram6_run : box30328_31_gram5_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram5_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram5_left

private def box30328_31_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram5_left 0 0 5 7 (-170317726110389) false).map Grid.toRows)
private def box30328_31_gram6_left : Option (Grid 12) := box30328_31_gram6_leftRows.map Grid.ofRows
private theorem box30328_31_gram6_left_eq : splitChild? row30328Orientation.signs box30328_31_gram5_left 0 0 5 7 (-170317726110389) false = box30328_31_gram6_left := by decide +kernel

private def box30328_31_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram5_left 0 0 5 7 (-170317726110389) true).map Grid.toRows)
private def box30328_31_gram6_right : Option (Grid 12) := box30328_31_gram6_rightRows.map Grid.ofRows
private theorem box30328_31_gram6_right_eq : splitChild? row30328Orientation.signs box30328_31_gram5_left 0 0 5 7 (-170317726110389) true = box30328_31_gram6_right := by decide +kernel

private def box30328_31_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram6_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram7_run0 : Option (Grid 12) := box30328_31_gram7_run0Rows.map Grid.ofRows
private theorem box30328_31_gram7_run0_eq : (box30328_31_gram6_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram7_run0 := by decide +kernel

private theorem box30328_31_gram7_run : box30328_31_gram6_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram7_run0 :=
  box30328_31_gram7_run0_eq

private def box30328_31_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram7_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram7_left : Option (Grid 12) := box30328_31_gram7_leftRows.map Grid.ofRows
private theorem box30328_31_gram7_left_eq : splitChild? row30328Orientation.signs box30328_31_gram7_run0 0 0 0 5 (97653386698533) false = box30328_31_gram7_left := by decide +kernel

private def box30328_31_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram7_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram7_right : Option (Grid 12) := box30328_31_gram7_rightRows.map Grid.ofRows
private theorem box30328_31_gram7_right_eq : splitChild? row30328Orientation.signs box30328_31_gram7_run0 0 0 0 5 (97653386698533) true = box30328_31_gram7_right := by decide +kernel

private def box30328_31_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram7_left.bind (run row30328Orientation.signs 9 0x72a07120a07272a0a07272a0a072a0512150))).map Grid.toRows)
private def box30328_31_gram8_run0 : Option (Grid 12) := box30328_31_gram8_run0Rows.map Grid.ofRows
private theorem box30328_31_gram8_run0_eq : (box30328_31_gram7_left.bind (run row30328Orientation.signs 9 0x72a07120a07272a0a07272a0a072a0512150)) = box30328_31_gram8_run0 := by decide +kernel

private theorem box30328_31_gram8_run : box30328_31_gram7_left.bind (run row30328Orientation.signs 9 0x72a07120a07272a0a07272a0a072a0512150) = box30328_31_gram8_run0 :=
  box30328_31_gram8_run0_eq

private def box30328_31_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram8_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram8_left : Option (Grid 12) := box30328_31_gram8_leftRows.map Grid.ofRows
private theorem box30328_31_gram8_left_eq : splitChild? row30328Orientation.signs box30328_31_gram8_run0 0 0 0 7 (52835198318171) false = box30328_31_gram8_left := by decide +kernel

private def box30328_31_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram8_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram8_right : Option (Grid 12) := box30328_31_gram8_rightRows.map Grid.ofRows
private theorem box30328_31_gram8_right_eq : splitChild? row30328Orientation.signs box30328_31_gram8_run0 0 0 0 7 (52835198318171) true = box30328_31_gram8_right := by decide +kernel

private def box30328_31_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram8_left.bind (run row30328Orientation.signs 8 0x10a5a075a172a0727251217071207210))).map Grid.toRows)
private def box30328_31_gram9_run0 : Option (Grid 12) := box30328_31_gram9_run0Rows.map Grid.ofRows
private theorem box30328_31_gram9_run0_eq : (box30328_31_gram8_left.bind (run row30328Orientation.signs 8 0x10a5a075a172a0727251217071207210)) = box30328_31_gram9_run0 := by decide +kernel

private theorem box30328_31_gram9_run : box30328_31_gram8_left.bind (run row30328Orientation.signs 8 0x10a5a075a172a0727251217071207210) = box30328_31_gram9_run0 :=
  box30328_31_gram9_run0_eq

def box30328_31_gram9 : Tree 12 := .close 8 0x10a5a075a172a0727251217071207210
private theorem box30328_31_gram9_checked : box30328_31_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram8_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram9_run (by decide +kernel)

private def box30328_31_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210))).map Grid.toRows)
private def box30328_31_gram10_run0 : Option (Grid 12) := box30328_31_gram10_run0Rows.map Grid.ofRows
private theorem box30328_31_gram10_run0_eq : (box30328_31_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210)) = box30328_31_gram10_run0 := by decide +kernel

private theorem box30328_31_gram10_run : box30328_31_gram8_right.bind (run row30328Orientation.signs 2 0xa0727210) = box30328_31_gram10_run0 :=
  box30328_31_gram10_run0_eq

private def box30328_31_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram10_run0 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram10_left : Option (Grid 12) := box30328_31_gram10_leftRows.map Grid.ofRows
private theorem box30328_31_gram10_left_eq : splitChild? row30328Orientation.signs box30328_31_gram10_run0 0 0 5 7 (-190008291879914) false = box30328_31_gram10_left := by decide +kernel

private def box30328_31_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram10_run0 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram10_right : Option (Grid 12) := box30328_31_gram10_rightRows.map Grid.ofRows
private theorem box30328_31_gram10_right_eq : splitChild? row30328Orientation.signs box30328_31_gram10_run0 0 0 5 7 (-190008291879914) true = box30328_31_gram10_right := by decide +kernel

private def box30328_31_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram11_run0 : Option (Grid 12) := box30328_31_gram11_run0Rows.map Grid.ofRows
private theorem box30328_31_gram11_run0_eq : (box30328_31_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75)) = box30328_31_gram11_run0 := by decide +kernel

private theorem box30328_31_gram11_run : box30328_31_gram10_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75) = box30328_31_gram11_run0 :=
  box30328_31_gram11_run0_eq

def box30328_31_gram11 : Tree 12 := .close 7 0xa075a072a05172b5a1b5b2a5ba75
private theorem box30328_31_gram11_checked : box30328_31_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram11_run (by decide +kernel)

private def box30328_31_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_31_gram12_run0 : Option (Grid 12) := box30328_31_gram12_run0Rows.map Grid.ofRows
private theorem box30328_31_gram12_run0_eq : (box30328_31_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_31_gram12_run0 := by decide +kernel

private theorem box30328_31_gram12_run : box30328_31_gram10_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_31_gram12_run0 :=
  box30328_31_gram12_run0_eq

def box30328_31_gram12 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_31_gram12_checked : box30328_31_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram12_run (by decide +kernel)

def box30328_31_gram10 : Tree 12 := .split 2 0xa0727210 5 7 (-190008291879914) box30328_31_gram11 box30328_31_gram12
private theorem box30328_31_gram10_checked : box30328_31_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram8_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram10_run box30328_31_gram10_left_eq box30328_31_gram10_right_eq box30328_31_gram11_checked box30328_31_gram12_checked

def box30328_31_gram8 : Tree 12 := .split 9 0x72a07120a07272a0a07272a0a072a0512150 0 7 (52835198318171) box30328_31_gram9 box30328_31_gram10
private theorem box30328_31_gram8_checked : box30328_31_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram7_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram8_run box30328_31_gram8_left_eq box30328_31_gram8_right_eq box30328_31_gram9_checked box30328_31_gram10_checked

private def box30328_31_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram7_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram13_run0 : Option (Grid 12) := box30328_31_gram13_run0Rows.map Grid.ofRows
private theorem box30328_31_gram13_run0_eq : (box30328_31_gram7_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram13_run0 := by decide +kernel

private theorem box30328_31_gram13_run : box30328_31_gram7_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram13_run0 :=
  box30328_31_gram13_run0_eq

private def box30328_31_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram13_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram13_left : Option (Grid 12) := box30328_31_gram13_leftRows.map Grid.ofRows
private theorem box30328_31_gram13_left_eq : splitChild? row30328Orientation.signs box30328_31_gram13_run0 0 0 0 7 (52835198318171) false = box30328_31_gram13_left := by decide +kernel

private def box30328_31_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram13_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram13_right : Option (Grid 12) := box30328_31_gram13_rightRows.map Grid.ofRows
private theorem box30328_31_gram13_right_eq : splitChild? row30328Orientation.signs box30328_31_gram13_run0 0 0 0 7 (52835198318171) true = box30328_31_gram13_right := by decide +kernel

private def box30328_31_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram13_left.bind (run row30328Orientation.signs 14 0xa075a07270525071a05175207120721072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_31_gram14_run0 : Option (Grid 12) := box30328_31_gram14_run0Rows.map Grid.ofRows
private theorem box30328_31_gram14_run0_eq : (box30328_31_gram13_left.bind (run row30328Orientation.signs 14 0xa075a07270525071a05175207120721072b571a5a172b27171207210)) = box30328_31_gram14_run0 := by decide +kernel

private theorem box30328_31_gram14_run : box30328_31_gram13_left.bind (run row30328Orientation.signs 14 0xa075a07270525071a05175207120721072b571a5a172b27171207210) = box30328_31_gram14_run0 :=
  box30328_31_gram14_run0_eq

def box30328_31_gram14 : Tree 12 := .close 14 0xa075a07270525071a05175207120721072b571a5a172b27171207210
private theorem box30328_31_gram14_checked : box30328_31_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram13_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram14_run (by decide +kernel)

private theorem box30328_31_gram15_run : box30328_31_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram13_right

private def box30328_31_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram13_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram15_left : Option (Grid 12) := box30328_31_gram15_leftRows.map Grid.ofRows
private theorem box30328_31_gram15_left_eq : splitChild? row30328Orientation.signs box30328_31_gram13_right 0 0 5 7 (-190008291879914) false = box30328_31_gram15_left := by decide +kernel

private def box30328_31_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram13_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram15_right : Option (Grid 12) := box30328_31_gram15_rightRows.map Grid.ofRows
private theorem box30328_31_gram15_right_eq : splitChild? row30328Orientation.signs box30328_31_gram13_right 0 0 5 7 (-190008291879914) true = box30328_31_gram15_right := by decide +kernel

private def box30328_31_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram15_left.bind (run row30328Orientation.signs 13 0x72b571a5b271a120721071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram16_run0 : Option (Grid 12) := box30328_31_gram16_run0Rows.map Grid.ofRows
private theorem box30328_31_gram16_run0_eq : (box30328_31_gram15_left.bind (run row30328Orientation.signs 13 0x72b571a5b271a120721071a5a072a051712072b5a1b5b2a5ba75)) = box30328_31_gram16_run0 := by decide +kernel

private theorem box30328_31_gram16_run : box30328_31_gram15_left.bind (run row30328Orientation.signs 13 0x72b571a5b271a120721071a5a072a051712072b5a1b5b2a5ba75) = box30328_31_gram16_run0 :=
  box30328_31_gram16_run0_eq

private def box30328_31_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram16_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram16_left : Option (Grid 12) := box30328_31_gram16_leftRows.map Grid.ofRows
private theorem box30328_31_gram16_left_eq : splitChild? row30328Orientation.signs box30328_31_gram16_run0 0 0 0 5 (108857933793623) false = box30328_31_gram16_left := by decide +kernel

private def box30328_31_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram16_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram16_right : Option (Grid 12) := box30328_31_gram16_rightRows.map Grid.ofRows
private theorem box30328_31_gram16_right_eq : splitChild? row30328Orientation.signs box30328_31_gram16_run0 0 0 0 5 (108857933793623) true = box30328_31_gram16_right := by decide +kernel

private def box30328_31_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram16_left.bind (run row30328Orientation.signs 3 0x217072507150))).map Grid.toRows)
private def box30328_31_gram17_run0 : Option (Grid 12) := box30328_31_gram17_run0Rows.map Grid.ofRows
private theorem box30328_31_gram17_run0_eq : (box30328_31_gram16_left.bind (run row30328Orientation.signs 3 0x217072507150)) = box30328_31_gram17_run0 := by decide +kernel

private theorem box30328_31_gram17_run : box30328_31_gram16_left.bind (run row30328Orientation.signs 3 0x217072507150) = box30328_31_gram17_run0 :=
  box30328_31_gram17_run0_eq

def box30328_31_gram17 : Tree 12 := .close 3 0x217072507150
private theorem box30328_31_gram17_checked : box30328_31_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram16_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram17_run (by decide +kernel)

private def box30328_31_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram16_right.bind (run row30328Orientation.signs 4 0x7120b052a0512150))).map Grid.toRows)
private def box30328_31_gram18_run0 : Option (Grid 12) := box30328_31_gram18_run0Rows.map Grid.ofRows
private theorem box30328_31_gram18_run0_eq : (box30328_31_gram16_right.bind (run row30328Orientation.signs 4 0x7120b052a0512150)) = box30328_31_gram18_run0 := by decide +kernel

private theorem box30328_31_gram18_run : box30328_31_gram16_right.bind (run row30328Orientation.signs 4 0x7120b052a0512150) = box30328_31_gram18_run0 :=
  box30328_31_gram18_run0_eq

private def box30328_31_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram18_run0 0 0 0 7 (65022669265995) false).map Grid.toRows)
private def box30328_31_gram18_left : Option (Grid 12) := box30328_31_gram18_leftRows.map Grid.ofRows
private theorem box30328_31_gram18_left_eq : splitChild? row30328Orientation.signs box30328_31_gram18_run0 0 0 0 7 (65022669265995) false = box30328_31_gram18_left := by decide +kernel

private def box30328_31_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram18_run0 0 0 0 7 (65022669265995) true).map Grid.toRows)
private def box30328_31_gram18_right : Option (Grid 12) := box30328_31_gram18_rightRows.map Grid.ofRows
private theorem box30328_31_gram18_right_eq : splitChild? row30328Orientation.signs box30328_31_gram18_run0 0 0 0 7 (65022669265995) true = box30328_31_gram18_right := by decide +kernel

private def box30328_31_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram18_left.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_31_gram19_run0 : Option (Grid 12) := box30328_31_gram19_run0Rows.map Grid.ofRows
private theorem box30328_31_gram19_run0_eq : (box30328_31_gram18_left.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_31_gram19_run0 := by decide +kernel

private theorem box30328_31_gram19_run : box30328_31_gram18_left.bind (run row30328Orientation.signs 2 0x71507120) = box30328_31_gram19_run0 :=
  box30328_31_gram19_run0_eq

def box30328_31_gram19 : Tree 12 := .close 2 0x71507120
private theorem box30328_31_gram19_checked : box30328_31_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram19_run (by decide +kernel)

private theorem box30328_31_gram20_run : box30328_31_gram18_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram18_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram18_right

private def box30328_31_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram18_right 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram20_left : Option (Grid 12) := box30328_31_gram20_leftRows.map Grid.ofRows
private theorem box30328_31_gram20_left_eq : splitChild? row30328Orientation.signs box30328_31_gram18_right 0 0 5 7 (-199853574764677) false = box30328_31_gram20_left := by decide +kernel

private def box30328_31_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram18_right 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram20_right : Option (Grid 12) := box30328_31_gram20_rightRows.map Grid.ofRows
private theorem box30328_31_gram20_right_eq : splitChild? row30328Orientation.signs box30328_31_gram18_right 0 0 5 7 (-199853574764677) true = box30328_31_gram20_right := by decide +kernel

private def box30328_31_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram20_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075))).map Grid.toRows)
private def box30328_31_gram21_run0 : Option (Grid 12) := box30328_31_gram21_run0Rows.map Grid.ofRows
private theorem box30328_31_gram21_run0_eq : (box30328_31_gram20_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075)) = box30328_31_gram21_run0 := by decide +kernel

private theorem box30328_31_gram21_run : box30328_31_gram20_left.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075) = box30328_31_gram21_run0 :=
  box30328_31_gram21_run0_eq

def box30328_31_gram21 : Tree 12 := .close 4 0xb0a7ba75b075a075
private theorem box30328_31_gram21_checked : box30328_31_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram21_run (by decide +kernel)

private def box30328_31_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram20_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram22_run0 : Option (Grid 12) := box30328_31_gram22_run0Rows.map Grid.ofRows
private theorem box30328_31_gram22_run0_eq : (box30328_31_gram20_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram22_run0 := by decide +kernel

private theorem box30328_31_gram22_run : box30328_31_gram20_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram22_run0 :=
  box30328_31_gram22_run0_eq

def box30328_31_gram22 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram22_checked : box30328_31_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram22_run (by decide +kernel)

def box30328_31_gram20 : Tree 12 := .split 0 0x0 5 7 (-199853574764677) box30328_31_gram21 box30328_31_gram22
private theorem box30328_31_gram20_checked : box30328_31_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram20_run box30328_31_gram20_left_eq box30328_31_gram20_right_eq box30328_31_gram21_checked box30328_31_gram22_checked

def box30328_31_gram18 : Tree 12 := .split 4 0x7120b052a0512150 0 7 (65022669265995) box30328_31_gram19 box30328_31_gram20
private theorem box30328_31_gram18_checked : box30328_31_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram18_run box30328_31_gram18_left_eq box30328_31_gram18_right_eq box30328_31_gram19_checked box30328_31_gram20_checked

def box30328_31_gram16 : Tree 12 := .split 13 0x72b571a5b271a120721071a5a072a051712072b5a1b5b2a5ba75 0 5 (108857933793623) box30328_31_gram17 box30328_31_gram18
private theorem box30328_31_gram16_checked : box30328_31_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram16_run box30328_31_gram16_left_eq box30328_31_gram16_right_eq box30328_31_gram17_checked box30328_31_gram18_checked

private def box30328_31_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram15_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_31_gram23_run0 : Option (Grid 12) := box30328_31_gram23_run0Rows.map Grid.ofRows
private theorem box30328_31_gram23_run0_eq : (box30328_31_gram15_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_31_gram23_run0 := by decide +kernel

private theorem box30328_31_gram23_run : box30328_31_gram15_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_31_gram23_run0 :=
  box30328_31_gram23_run0_eq

def box30328_31_gram23 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_31_gram23_checked : box30328_31_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram23_run (by decide +kernel)

def box30328_31_gram15 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram16 box30328_31_gram23
private theorem box30328_31_gram15_checked : box30328_31_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram15_run box30328_31_gram15_left_eq box30328_31_gram15_right_eq box30328_31_gram16_checked box30328_31_gram23_checked

def box30328_31_gram13 : Tree 12 := .split 1 0x2150 0 7 (52835198318171) box30328_31_gram14 box30328_31_gram15
private theorem box30328_31_gram13_checked : box30328_31_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram7_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram13_run box30328_31_gram13_left_eq box30328_31_gram13_right_eq box30328_31_gram14_checked box30328_31_gram15_checked

def box30328_31_gram7 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (97653386698533) box30328_31_gram8 box30328_31_gram13
private theorem box30328_31_gram7_checked : box30328_31_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram7_run box30328_31_gram7_left_eq box30328_31_gram7_right_eq box30328_31_gram8_checked box30328_31_gram13_checked

private def box30328_31_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram6_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram24_run0 : Option (Grid 12) := box30328_31_gram24_run0Rows.map Grid.ofRows
private theorem box30328_31_gram24_run0_eq : (box30328_31_gram6_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram24_run0 := by decide +kernel

private theorem box30328_31_gram24_run : box30328_31_gram6_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram24_run0 :=
  box30328_31_gram24_run0_eq

private def box30328_31_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram24_run0 0 0 0 5 (97653386698533) false).map Grid.toRows)
private def box30328_31_gram24_left : Option (Grid 12) := box30328_31_gram24_leftRows.map Grid.ofRows
private theorem box30328_31_gram24_left_eq : splitChild? row30328Orientation.signs box30328_31_gram24_run0 0 0 0 5 (97653386698533) false = box30328_31_gram24_left := by decide +kernel

private def box30328_31_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram24_run0 0 0 0 5 (97653386698533) true).map Grid.toRows)
private def box30328_31_gram24_right : Option (Grid 12) := box30328_31_gram24_rightRows.map Grid.ofRows
private theorem box30328_31_gram24_right_eq : splitChild? row30328Orientation.signs box30328_31_gram24_run0 0 0 0 5 (97653386698533) true = box30328_31_gram24_right := by decide +kernel

private def box30328_31_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram24_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051))).map Grid.toRows)
private def box30328_31_gram25_run0 : Option (Grid 12) := box30328_31_gram25_run0Rows.map Grid.ofRows
private theorem box30328_31_gram25_run0_eq : (box30328_31_gram24_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051)) = box30328_31_gram25_run0 := by decide +kernel

private theorem box30328_31_gram25_run : box30328_31_gram24_left.bind (run row30328Orientation.signs 6 0xb07575b0b0a7a072a052b051) = box30328_31_gram25_run0 :=
  box30328_31_gram25_run0_eq

def box30328_31_gram25 : Tree 12 := .close 6 0xb07575b0b0a7a072a052b051
private theorem box30328_31_gram25_checked : box30328_31_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram25_run (by decide +kernel)

private def box30328_31_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram24_right.bind (run row30328Orientation.signs 24 0x50a770a5a075a051a120a0b7b0a7a072a05172a0a1b772b5a072b0527120b21072b5b052b210b0a7b052a05172502150))).map Grid.toRows)
private def box30328_31_gram26_run0 : Option (Grid 12) := box30328_31_gram26_run0Rows.map Grid.ofRows
private theorem box30328_31_gram26_run0_eq : (box30328_31_gram24_right.bind (run row30328Orientation.signs 24 0x50a770a5a075a051a120a0b7b0a7a072a05172a0a1b772b5a072b0527120b21072b5b052b210b0a7b052a05172502150)) = box30328_31_gram26_run0 := by decide +kernel

private theorem box30328_31_gram26_run : box30328_31_gram24_right.bind (run row30328Orientation.signs 24 0x50a770a5a075a051a120a0b7b0a7a072a05172a0a1b772b5a072b0527120b21072b5b052b210b0a7b052a05172502150) = box30328_31_gram26_run0 :=
  box30328_31_gram26_run0_eq

def box30328_31_gram26 : Tree 12 := .close 24 0x50a770a5a075a051a120a0b7b0a7a072a05172a0a1b772b5a072b0527120b21072b5b052b210b0a7b052a05172502150
private theorem box30328_31_gram26_checked : box30328_31_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram26_run (by decide +kernel)

def box30328_31_gram24 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (97653386698533) box30328_31_gram25 box30328_31_gram26
private theorem box30328_31_gram24_checked : box30328_31_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram24_run box30328_31_gram24_left_eq box30328_31_gram24_right_eq box30328_31_gram25_checked box30328_31_gram26_checked

def box30328_31_gram6 : Tree 12 := .split 0 0x0 5 7 (-170317726110389) box30328_31_gram7 box30328_31_gram24
theorem box30328_31_gram6_checked : box30328_31_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram6_run box30328_31_gram6_left_eq box30328_31_gram6_right_eq box30328_31_gram7_checked box30328_31_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
