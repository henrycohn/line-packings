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
private theorem box30328_15_gram2_run : box30328_15_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram1_left

private def box30328_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram1_left 0 0 5 7 (-119873094900824) false).map Grid.toRows)
private def box30328_15_gram2_left : Option (Grid 12) := box30328_15_gram2_leftRows.map Grid.ofRows
private theorem box30328_15_gram2_left_eq : splitChild? row30328Orientation.signs box30328_15_gram1_left 0 0 5 7 (-119873094900824) false = box30328_15_gram2_left := by decide +kernel

private def box30328_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram1_left 0 0 5 7 (-119873094900824) true).map Grid.toRows)
private def box30328_15_gram2_right : Option (Grid 12) := box30328_15_gram2_rightRows.map Grid.ofRows
private theorem box30328_15_gram2_right_eq : splitChild? row30328Orientation.signs box30328_15_gram1_left 0 0 5 7 (-119873094900824) true = box30328_15_gram2_right := by decide +kernel

private theorem box30328_15_gram3_run : box30328_15_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram2_left

private def box30328_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram2_left 0 0 0 5 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram3_left : Option (Grid 12) := box30328_15_gram3_leftRows.map Grid.ofRows
private theorem box30328_15_gram3_left_eq : splitChild? row30328Orientation.signs box30328_15_gram2_left 0 0 0 5 (67952274218334) false = box30328_15_gram3_left := by decide +kernel

private def box30328_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram2_left 0 0 0 5 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram3_right : Option (Grid 12) := box30328_15_gram3_rightRows.map Grid.ofRows
private theorem box30328_15_gram3_right_eq : splitChild? row30328Orientation.signs box30328_15_gram2_left 0 0 0 5 (67952274218334) true = box30328_15_gram3_right := by decide +kernel

private def box30328_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram3_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150))).map Grid.toRows)
private def box30328_15_gram4_run0 : Option (Grid 12) := box30328_15_gram4_run0Rows.map Grid.ofRows
private theorem box30328_15_gram4_run0_eq : (box30328_15_gram3_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150)) = box30328_15_gram4_run0 := by decide +kernel

private theorem box30328_15_gram4_run : box30328_15_gram3_left.bind (run row30328Orientation.signs 13 0x2150502121505021215050212150502121505021215050212150) = box30328_15_gram4_run0 :=
  box30328_15_gram4_run0_eq

def box30328_15_gram4 : Tree 12 := .close 13 0x2150502121505021215050212150502121505021215050212150
private theorem box30328_15_gram4_checked : box30328_15_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram4_run (by decide +kernel)

private def box30328_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_15_gram5_run0 : Option (Grid 12) := box30328_15_gram5_run0Rows.map Grid.ofRows
private theorem box30328_15_gram5_run0_eq : (box30328_15_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_15_gram5_run0 := by decide +kernel

private theorem box30328_15_gram5_run : box30328_15_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_15_gram5_run0 :=
  box30328_15_gram5_run0_eq

private def box30328_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram5_run0 0 0 0 7 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram5_left : Option (Grid 12) := box30328_15_gram5_leftRows.map Grid.ofRows
private theorem box30328_15_gram5_left_eq : splitChild? row30328Orientation.signs box30328_15_gram5_run0 0 0 0 7 (67952274218334) false = box30328_15_gram5_left := by decide +kernel

private def box30328_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram5_run0 0 0 0 7 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram5_right : Option (Grid 12) := box30328_15_gram5_rightRows.map Grid.ofRows
private theorem box30328_15_gram5_right_eq : splitChild? row30328Orientation.signs box30328_15_gram5_run0 0 0 0 7 (67952274218334) true = box30328_15_gram5_right := by decide +kernel

private def box30328_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_15_gram6_run0 : Option (Grid 12) := box30328_15_gram6_run0Rows.map Grid.ofRows
private theorem box30328_15_gram6_run0_eq : (box30328_15_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_15_gram6_run0 := by decide +kernel

private theorem box30328_15_gram6_run : box30328_15_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_15_gram6_run0 :=
  box30328_15_gram6_run0_eq

private def box30328_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram6_run0 0 0 5 7 (-163308232647400) false).map Grid.toRows)
private def box30328_15_gram6_left : Option (Grid 12) := box30328_15_gram6_leftRows.map Grid.ofRows
private theorem box30328_15_gram6_left_eq : splitChild? row30328Orientation.signs box30328_15_gram6_run0 0 0 5 7 (-163308232647400) false = box30328_15_gram6_left := by decide +kernel

private def box30328_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram6_run0 0 0 5 7 (-163308232647400) true).map Grid.toRows)
private def box30328_15_gram6_right : Option (Grid 12) := box30328_15_gram6_rightRows.map Grid.ofRows
private theorem box30328_15_gram6_right_eq : splitChild? row30328Orientation.signs box30328_15_gram6_run0 0 0 5 7 (-163308232647400) true = box30328_15_gram6_right := by decide +kernel

private def box30328_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram6_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a021702150a1207120721050a772b5b2a571a570a5a072a051ba70a120721072b5b2a571a5a07272a0ba70a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_15_gram7_run0 : Option (Grid 12) := box30328_15_gram7_run0Rows.map Grid.ofRows
private theorem box30328_15_gram7_run0_eq : (box30328_15_gram6_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a021702150a1207120721050a772b5b2a571a570a5a072a051ba70a120721072b5b2a571a5a07272a0ba70a072b052a05172b5a1b5b2a572a5ba75)) = box30328_15_gram7_run0 := by decide +kernel

private def box30328_15_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram7_run0.bind (run row30328Orientation.signs 9 0x715075207120721050a772b571a570a5a072))).map Grid.toRows)
private def box30328_15_gram7_run32 : Option (Grid 12) := box30328_15_gram7_run32Rows.map Grid.ofRows
private theorem box30328_15_gram7_run32_eq : (box30328_15_gram7_run0.bind (run row30328Orientation.signs 9 0x715075207120721050a772b571a570a5a072)) = box30328_15_gram7_run32 := by decide +kernel

private theorem box30328_15_gram7_run : box30328_15_gram6_left.bind (run row30328Orientation.signs 41 0x715075207120721050a772b571a570a5a072b271a05175a021702150a1207120721050a772b5b2a571a570a5a072a051ba70a120721072b5b2a571a5a07272a0ba70a072b052a05172b5a1b5b2a572a5ba75) = box30328_15_gram7_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x715075207120721050a772b571a570a5a072b271a05175a021702150a1207120721050a772b5b2a571a570a5a072a051ba70a120721072b5b2a571a5a07272a0ba70a072b052a05172b5a1b5b2a572a5ba75 box30328_15_gram7_run0_eq (box30328_15_gram7_run32_eq)

def box30328_15_gram7 : Tree 12 := .close 41 0x715075207120721050a772b571a570a5a072b271a05175a021702150a1207120721050a772b5b2a571a570a5a072a051ba70a120721072b5b2a571a5a07272a0ba70a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_15_gram7_checked : box30328_15_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram7_run (by decide +kernel)

private def box30328_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram6_right.bind (run row30328Orientation.signs 19 0xa075a07275b072a050b7b0a772b5a0b5a072b05272a0b210b0a7a072b05272b5b2a572a5ba75))).map Grid.toRows)
private def box30328_15_gram8_run0 : Option (Grid 12) := box30328_15_gram8_run0Rows.map Grid.ofRows
private theorem box30328_15_gram8_run0_eq : (box30328_15_gram6_right.bind (run row30328Orientation.signs 19 0xa075a07275b072a050b7b0a772b5a0b5a072b05272a0b210b0a7a072b05272b5b2a572a5ba75)) = box30328_15_gram8_run0 := by decide +kernel

private theorem box30328_15_gram8_run : box30328_15_gram6_right.bind (run row30328Orientation.signs 19 0xa075a07275b072a050b7b0a772b5a0b5a072b05272a0b210b0a7a072b05272b5b2a572a5ba75) = box30328_15_gram8_run0 :=
  box30328_15_gram8_run0_eq

def box30328_15_gram8 : Tree 12 := .close 19 0xa075a07275b072a050b7b0a772b5a0b5a072b05272a0b210b0a7a072b05272b5b2a572a5ba75
private theorem box30328_15_gram8_checked : box30328_15_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram8_run (by decide +kernel)

def box30328_15_gram6 : Tree 12 := .split 1 0xb073 5 7 (-163308232647400) box30328_15_gram7 box30328_15_gram8
private theorem box30328_15_gram6_checked : box30328_15_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram6_run box30328_15_gram6_left_eq box30328_15_gram6_right_eq box30328_15_gram7_checked box30328_15_gram8_checked

private theorem box30328_15_gram9_run : box30328_15_gram5_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram5_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram5_right

private def box30328_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram5_right 0 0 5 7 (-163308232647400) false).map Grid.toRows)
private def box30328_15_gram9_left : Option (Grid 12) := box30328_15_gram9_leftRows.map Grid.ofRows
private theorem box30328_15_gram9_left_eq : splitChild? row30328Orientation.signs box30328_15_gram5_right 0 0 5 7 (-163308232647400) false = box30328_15_gram9_left := by decide +kernel

private def box30328_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram5_right 0 0 5 7 (-163308232647400) true).map Grid.toRows)
private def box30328_15_gram9_right : Option (Grid 12) := box30328_15_gram9_rightRows.map Grid.ofRows
private theorem box30328_15_gram9_right_eq : splitChild? row30328Orientation.signs box30328_15_gram5_right 0 0 5 7 (-163308232647400) true = box30328_15_gram9_right := by decide +kernel

private def box30328_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram10_run0 : Option (Grid 12) := box30328_15_gram10_run0Rows.map Grid.ofRows
private theorem box30328_15_gram10_run0_eq : (box30328_15_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_15_gram10_run0 := by decide +kernel

private theorem box30328_15_gram10_run : box30328_15_gram9_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_15_gram10_run0 :=
  box30328_15_gram10_run0_eq

private def box30328_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram10_run0 0 0 0 5 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram10_left : Option (Grid 12) := box30328_15_gram10_leftRows.map Grid.ofRows
private theorem box30328_15_gram10_left_eq : splitChild? row30328Orientation.signs box30328_15_gram10_run0 0 0 0 5 (91084123580941) false = box30328_15_gram10_left := by decide +kernel

private def box30328_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram10_run0 0 0 0 5 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram10_right : Option (Grid 12) := box30328_15_gram10_rightRows.map Grid.ofRows
private theorem box30328_15_gram10_right_eq : splitChild? row30328Orientation.signs box30328_15_gram10_run0 0 0 0 5 (91084123580941) true = box30328_15_gram10_right := by decide +kernel

private def box30328_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_15_gram11_run0 : Option (Grid 12) := box30328_15_gram11_run0Rows.map Grid.ofRows
private theorem box30328_15_gram11_run0_eq : (box30328_15_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_15_gram11_run0 := by decide +kernel

private theorem box30328_15_gram11_run : box30328_15_gram10_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_15_gram11_run0 :=
  box30328_15_gram11_run0_eq

private def box30328_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram11_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram11_left : Option (Grid 12) := box30328_15_gram11_leftRows.map Grid.ofRows
private theorem box30328_15_gram11_left_eq : splitChild? row30328Orientation.signs box30328_15_gram11_run0 0 0 0 7 (91084123580941) false = box30328_15_gram11_left := by decide +kernel

private def box30328_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram11_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram11_right : Option (Grid 12) := box30328_15_gram11_rightRows.map Grid.ofRows
private theorem box30328_15_gram11_right_eq : splitChild? row30328Orientation.signs box30328_15_gram11_run0 0 0 0 7 (91084123580941) true = box30328_15_gram11_right := by decide +kernel

private theorem box30328_15_gram12_run : box30328_15_gram11_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram11_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram11_left

private def box30328_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram11_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram12_left : Option (Grid 12) := box30328_15_gram12_leftRows.map Grid.ofRows
private theorem box30328_15_gram12_left_eq : splitChild? row30328Orientation.signs box30328_15_gram11_left 0 0 5 7 (-185025801520688) false = box30328_15_gram12_left := by decide +kernel

private def box30328_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram11_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram12_right : Option (Grid 12) := box30328_15_gram12_rightRows.map Grid.ofRows
private theorem box30328_15_gram12_right_eq : splitChild? row30328Orientation.signs box30328_15_gram11_left 0 0 5 7 (-185025801520688) true = box30328_15_gram12_right := by decide +kernel

private def box30328_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram12_left.bind (run row30328Orientation.signs 16 0xa075a07250a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram13_run0 : Option (Grid 12) := box30328_15_gram13_run0Rows.map Grid.ofRows
private theorem box30328_15_gram13_run0_eq : (box30328_15_gram12_left.bind (run row30328Orientation.signs 16 0xa075a07250a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75)) = box30328_15_gram13_run0 := by decide +kernel

private theorem box30328_15_gram13_run : box30328_15_gram12_left.bind (run row30328Orientation.signs 16 0xa075a07250a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75) = box30328_15_gram13_run0 :=
  box30328_15_gram13_run0_eq

def box30328_15_gram13 : Tree 12 := .close 16 0xa075a07250a772b5a072b271a051a1207120721071a5a07272b5a1b5b2a5ba75
private theorem box30328_15_gram13_checked : box30328_15_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram13_run (by decide +kernel)

private def box30328_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_15_gram14_run0 : Option (Grid 12) := box30328_15_gram14_run0Rows.map Grid.ofRows
private theorem box30328_15_gram14_run0_eq : (box30328_15_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_15_gram14_run0 := by decide +kernel

private theorem box30328_15_gram14_run : box30328_15_gram12_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_15_gram14_run0 :=
  box30328_15_gram14_run0_eq

def box30328_15_gram14 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_15_gram14_checked : box30328_15_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram14_run (by decide +kernel)

def box30328_15_gram12 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram13 box30328_15_gram14
private theorem box30328_15_gram12_checked : box30328_15_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram12_run box30328_15_gram12_left_eq box30328_15_gram12_right_eq box30328_15_gram13_checked box30328_15_gram14_checked

private def box30328_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_15_gram15_run0 : Option (Grid 12) := box30328_15_gram15_run0Rows.map Grid.ofRows
private theorem box30328_15_gram15_run0_eq : (box30328_15_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_15_gram15_run0 := by decide +kernel

private theorem box30328_15_gram15_run : box30328_15_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_15_gram15_run0 :=
  box30328_15_gram15_run0_eq

private def box30328_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram15_run0 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram15_left : Option (Grid 12) := box30328_15_gram15_leftRows.map Grid.ofRows
private theorem box30328_15_gram15_left_eq : splitChild? row30328Orientation.signs box30328_15_gram15_run0 0 0 5 7 (-185025801520688) false = box30328_15_gram15_left := by decide +kernel

private def box30328_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram15_run0 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram15_right : Option (Grid 12) := box30328_15_gram15_rightRows.map Grid.ofRows
private theorem box30328_15_gram15_right_eq : splitChild? row30328Orientation.signs box30328_15_gram15_run0 0 0 5 7 (-185025801520688) true = box30328_15_gram15_right := by decide +kernel

private def box30328_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram15_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_15_gram16_run0 : Option (Grid 12) := box30328_15_gram16_run0Rows.map Grid.ofRows
private theorem box30328_15_gram16_run0_eq : (box30328_15_gram15_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75)) = box30328_15_gram16_run0 := by decide +kernel

private theorem box30328_15_gram16_run : box30328_15_gram15_left.bind (run row30328Orientation.signs 5 0x71a5a1b5b2a572a5ba75) = box30328_15_gram16_run0 :=
  box30328_15_gram16_run0_eq

private def box30328_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram16_run0 0 0 0 5 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram16_left : Option (Grid 12) := box30328_15_gram16_leftRows.map Grid.ofRows
private theorem box30328_15_gram16_left_eq : splitChild? row30328Orientation.signs box30328_15_gram16_run0 0 0 0 5 (79518198899637) false = box30328_15_gram16_left := by decide +kernel

private def box30328_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram16_run0 0 0 0 5 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram16_right : Option (Grid 12) := box30328_15_gram16_rightRows.map Grid.ofRows
private theorem box30328_15_gram16_right_eq : splitChild? row30328Orientation.signs box30328_15_gram16_run0 0 0 0 5 (79518198899637) true = box30328_15_gram16_right := by decide +kernel

private def box30328_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram16_left.bind (run row30328Orientation.signs 2 0x71202150))).map Grid.toRows)
private def box30328_15_gram17_run0 : Option (Grid 12) := box30328_15_gram17_run0Rows.map Grid.ofRows
private theorem box30328_15_gram17_run0_eq : (box30328_15_gram16_left.bind (run row30328Orientation.signs 2 0x71202150)) = box30328_15_gram17_run0 := by decide +kernel

private theorem box30328_15_gram17_run : box30328_15_gram16_left.bind (run row30328Orientation.signs 2 0x71202150) = box30328_15_gram17_run0 :=
  box30328_15_gram17_run0_eq

private def box30328_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram17_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram17_left : Option (Grid 12) := box30328_15_gram17_leftRows.map Grid.ofRows
private theorem box30328_15_gram17_left_eq : splitChild? row30328Orientation.signs box30328_15_gram17_run0 0 0 0 7 (102650048262244) false = box30328_15_gram17_left := by decide +kernel

private def box30328_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram17_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram17_right : Option (Grid 12) := box30328_15_gram17_rightRows.map Grid.ofRows
private theorem box30328_15_gram17_right_eq : splitChild? row30328Orientation.signs box30328_15_gram17_run0 0 0 0 7 (102650048262244) true = box30328_15_gram17_right := by decide +kernel

private def box30328_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram17_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram18_run0 : Option (Grid 12) := box30328_15_gram18_run0Rows.map Grid.ofRows
private theorem box30328_15_gram18_run0_eq : (box30328_15_gram17_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210)) = box30328_15_gram18_run0 := by decide +kernel

private theorem box30328_15_gram18_run : box30328_15_gram17_left.bind (run row30328Orientation.signs 9 0xb075b073b3a2a372b052b271327071207210) = box30328_15_gram18_run0 :=
  box30328_15_gram18_run0_eq

def box30328_15_gram18 : Tree 12 := .close 9 0xb075b073b3a2a372b052b271327071207210
private theorem box30328_15_gram18_checked : box30328_15_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram18_run (by decide +kernel)

private def box30328_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram17_right.bind (run row30328Orientation.signs 32 0x76507530762065205320321060b853b731b750b780b670b571a5b075b073865380536072b052605265b0b3a0ba5086505320a12071203120b210721053b7b0738073b3a2a3726372a0726072b0523270723071207210))).map Grid.toRows)
private def box30328_15_gram19_run0 : Option (Grid 12) := box30328_15_gram19_run0Rows.map Grid.ofRows
private theorem box30328_15_gram19_run0_eq : (box30328_15_gram17_right.bind (run row30328Orientation.signs 32 0x76507530762065205320321060b853b731b750b780b670b571a5b075b073865380536072b052605265b0b3a0ba5086505320a12071203120b210721053b7b0738073b3a2a3726372a0726072b0523270723071207210)) = box30328_15_gram19_run0 := by decide +kernel

private def box30328_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram19_run0.bind (run row30328Orientation.signs 11 0x76507530762065205320321060b853b731b750b780b6))).map Grid.toRows)
private def box30328_15_gram19_run32 : Option (Grid 12) := box30328_15_gram19_run32Rows.map Grid.ofRows
private theorem box30328_15_gram19_run32_eq : (box30328_15_gram19_run0.bind (run row30328Orientation.signs 11 0x76507530762065205320321060b853b731b750b780b6)) = box30328_15_gram19_run32 := by decide +kernel

private theorem box30328_15_gram19_run : box30328_15_gram17_right.bind (run row30328Orientation.signs 43 0x76507530762065205320321060b853b731b750b780b670b571a5b075b073865380536072b052605265b0b3a0ba5086505320a12071203120b210721053b7b0738073b3a2a3726372a0726072b0523270723071207210) = box30328_15_gram19_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x76507530762065205320321060b853b731b750b780b670b571a5b075b073865380536072b052605265b0b3a0ba5086505320a12071203120b210721053b7b0738073b3a2a3726372a0726072b0523270723071207210 box30328_15_gram19_run0_eq (box30328_15_gram19_run32_eq)

def box30328_15_gram19 : Tree 12 := .close 43 0x76507530762065205320321060b853b731b750b780b670b571a5b075b073865380536072b052605265b0b3a0ba5086505320a12071203120b210721053b7b0738073b3a2a3726372a0726072b0523270723071207210
private theorem box30328_15_gram19_checked : box30328_15_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram19_run (by decide +kernel)

def box30328_15_gram17 : Tree 12 := .split 2 0x71202150 0 7 (102650048262244) box30328_15_gram18 box30328_15_gram19
private theorem box30328_15_gram17_checked : box30328_15_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram17_run box30328_15_gram17_left_eq box30328_15_gram17_right_eq box30328_15_gram18_checked box30328_15_gram19_checked

private def box30328_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram16_right.bind (run row30328Orientation.signs 4 0x71203120a0512150))).map Grid.toRows)
private def box30328_15_gram20_run0 : Option (Grid 12) := box30328_15_gram20_run0Rows.map Grid.ofRows
private theorem box30328_15_gram20_run0_eq : (box30328_15_gram16_right.bind (run row30328Orientation.signs 4 0x71203120a0512150)) = box30328_15_gram20_run0 := by decide +kernel

private theorem box30328_15_gram20_run : box30328_15_gram16_right.bind (run row30328Orientation.signs 4 0x71203120a0512150) = box30328_15_gram20_run0 :=
  box30328_15_gram20_run0_eq

private def box30328_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram20_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram20_left : Option (Grid 12) := box30328_15_gram20_leftRows.map Grid.ofRows
private theorem box30328_15_gram20_left_eq : splitChild? row30328Orientation.signs box30328_15_gram20_run0 0 0 0 7 (102650048262244) false = box30328_15_gram20_left := by decide +kernel

private def box30328_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram20_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram20_right : Option (Grid 12) := box30328_15_gram20_rightRows.map Grid.ofRows
private theorem box30328_15_gram20_right_eq : splitChild? row30328Orientation.signs box30328_15_gram20_run0 0 0 0 7 (102650048262244) true = box30328_15_gram20_right := by decide +kernel

private def box30328_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram20_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b37031703120b31031b771a5b073b3a2a372a172b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram21_run0 : Option (Grid 12) := box30328_15_gram21_run0Rows.map Grid.ofRows
private theorem box30328_15_gram21_run0_eq : (box30328_15_gram20_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b37031703120b31031b771a5b073b3a2a372a172b052b271327071207210)) = box30328_15_gram21_run0 := by decide +kernel

private theorem box30328_15_gram21_run : box30328_15_gram20_left.bind (run row30328Orientation.signs 20 0x705353705320321053b7b37031703120b31031b771a5b073b3a2a372a172b052b271327071207210) = box30328_15_gram21_run0 :=
  box30328_15_gram21_run0_eq

def box30328_15_gram21 : Tree 12 := .close 20 0x705353705320321053b7b37031703120b31031b771a5b073b3a2a372a172b052b271327071207210
private theorem box30328_15_gram21_checked : box30328_15_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram21_run (by decide +kernel)

private def box30328_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram20_right.bind (run row30328Orientation.signs 32 0x876287327632726076308230321063b860b882b680b68653805363726072635265b0315053203120321053b731b772b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072b05232707230))).map Grid.toRows)
private def box30328_15_gram22_run0 : Option (Grid 12) := box30328_15_gram22_run0Rows.map Grid.ofRows
private theorem box30328_15_gram22_run0_eq : (box30328_15_gram20_right.bind (run row30328Orientation.signs 32 0x876287327632726076308230321063b860b882b680b68653805363726072635265b0315053203120321053b731b772b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072b05232707230)) = box30328_15_gram22_run0 := by decide +kernel

private def box30328_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram22_run0.bind (run row30328Orientation.signs 9 0x876287327632726076308230321063b860b8))).map Grid.toRows)
private def box30328_15_gram22_run32 : Option (Grid 12) := box30328_15_gram22_run32Rows.map Grid.ofRows
private theorem box30328_15_gram22_run32_eq : (box30328_15_gram22_run0.bind (run row30328Orientation.signs 9 0x876287327632726076308230321063b860b8)) = box30328_15_gram22_run32 := by decide +kernel

private theorem box30328_15_gram22_run : box30328_15_gram20_right.bind (run row30328Orientation.signs 41 0x876287327632726076308230321063b860b882b680b68653805363726072635265b0315053203120321053b731b772b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072b05232707230) = box30328_15_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x876287327632726076308230321063b860b882b680b68653805363726072635265b0315053203120321053b731b772b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072b05232707230 box30328_15_gram22_run0_eq (box30328_15_gram22_run32_eq)

def box30328_15_gram22 : Tree 12 := .close 41 0x876287327632726076308230321063b860b882b680b68653805363726072635265b0315053203120321053b731b772b571a5b073b052b3a0a12071203120b210b0738073b3a2a372a0726072b05232707230
private theorem box30328_15_gram22_checked : box30328_15_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram22_run (by decide +kernel)

def box30328_15_gram20 : Tree 12 := .split 4 0x71203120a0512150 0 7 (102650048262244) box30328_15_gram21 box30328_15_gram22
private theorem box30328_15_gram20_checked : box30328_15_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram20_run box30328_15_gram20_left_eq box30328_15_gram20_right_eq box30328_15_gram21_checked box30328_15_gram22_checked

def box30328_15_gram16 : Tree 12 := .split 5 0x71a5a1b5b2a572a5ba75 0 5 (79518198899637) box30328_15_gram17 box30328_15_gram20
private theorem box30328_15_gram16_checked : box30328_15_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram16_run box30328_15_gram16_left_eq box30328_15_gram16_right_eq box30328_15_gram17_checked box30328_15_gram20_checked

private def box30328_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram15_right.bind (run row30328Orientation.signs 11 0xa372a07232707120721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram23_run0 : Option (Grid 12) := box30328_15_gram23_run0Rows.map Grid.ofRows
private theorem box30328_15_gram23_run0_eq : (box30328_15_gram15_right.bind (run row30328Orientation.signs 11 0xa372a07232707120721071a5712072b5a1b5b2a5ba75)) = box30328_15_gram23_run0 := by decide +kernel

private theorem box30328_15_gram23_run : box30328_15_gram15_right.bind (run row30328Orientation.signs 11 0xa372a07232707120721071a5712072b5a1b5b2a5ba75) = box30328_15_gram23_run0 :=
  box30328_15_gram23_run0_eq

private def box30328_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram23_run0 0 0 0 5 (79518198899637) false).map Grid.toRows)
private def box30328_15_gram23_left : Option (Grid 12) := box30328_15_gram23_leftRows.map Grid.ofRows
private theorem box30328_15_gram23_left_eq : splitChild? row30328Orientation.signs box30328_15_gram23_run0 0 0 0 5 (79518198899637) false = box30328_15_gram23_left := by decide +kernel

private def box30328_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram23_run0 0 0 0 5 (79518198899637) true).map Grid.toRows)
private def box30328_15_gram23_right : Option (Grid 12) := box30328_15_gram23_rightRows.map Grid.ofRows
private theorem box30328_15_gram23_right_eq : splitChild? row30328Orientation.signs box30328_15_gram23_run0 0 0 0 5 (79518198899637) true = box30328_15_gram23_right := by decide +kernel

private def box30328_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram23_left.bind (run row30328Orientation.signs 3 0x70a5a075a051))).map Grid.toRows)
private def box30328_15_gram24_run0 : Option (Grid 12) := box30328_15_gram24_run0Rows.map Grid.ofRows
private theorem box30328_15_gram24_run0_eq : (box30328_15_gram23_left.bind (run row30328Orientation.signs 3 0x70a5a075a051)) = box30328_15_gram24_run0 := by decide +kernel

private theorem box30328_15_gram24_run : box30328_15_gram23_left.bind (run row30328Orientation.signs 3 0x70a5a075a051) = box30328_15_gram24_run0 :=
  box30328_15_gram24_run0_eq

def box30328_15_gram24 : Tree 12 := .close 3 0x70a5a075a051
private theorem box30328_15_gram24_checked : box30328_15_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram24_run (by decide +kernel)

private def box30328_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram23_right.bind (run row30328Orientation.signs 17 0x70b5b075b073b052b271b3a07120721072b571a5b073b3a2a172b052b271a0512150))).map Grid.toRows)
private def box30328_15_gram25_run0 : Option (Grid 12) := box30328_15_gram25_run0Rows.map Grid.ofRows
private theorem box30328_15_gram25_run0_eq : (box30328_15_gram23_right.bind (run row30328Orientation.signs 17 0x70b5b075b073b052b271b3a07120721072b571a5b073b3a2a172b052b271a0512150)) = box30328_15_gram25_run0 := by decide +kernel

private theorem box30328_15_gram25_run : box30328_15_gram23_right.bind (run row30328Orientation.signs 17 0x70b5b075b073b052b271b3a07120721072b571a5b073b3a2a172b052b271a0512150) = box30328_15_gram25_run0 :=
  box30328_15_gram25_run0_eq

def box30328_15_gram25 : Tree 12 := .close 17 0x70b5b075b073b052b271b3a07120721072b571a5b073b3a2a172b052b271a0512150
private theorem box30328_15_gram25_checked : box30328_15_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram25_run (by decide +kernel)

def box30328_15_gram23 : Tree 12 := .split 11 0xa372a07232707120721071a5712072b5a1b5b2a5ba75 0 5 (79518198899637) box30328_15_gram24 box30328_15_gram25
private theorem box30328_15_gram23_checked : box30328_15_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram23_run box30328_15_gram23_left_eq box30328_15_gram23_right_eq box30328_15_gram24_checked box30328_15_gram25_checked

def box30328_15_gram15 : Tree 12 := .split 1 0x7230 5 7 (-185025801520688) box30328_15_gram16 box30328_15_gram23
private theorem box30328_15_gram15_checked : box30328_15_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram15_run box30328_15_gram15_left_eq box30328_15_gram15_right_eq box30328_15_gram16_checked box30328_15_gram23_checked

def box30328_15_gram11 : Tree 12 := .split 3 0xb052a0512150 0 7 (91084123580941) box30328_15_gram12 box30328_15_gram15
private theorem box30328_15_gram11_checked : box30328_15_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram11_run box30328_15_gram11_left_eq box30328_15_gram11_right_eq box30328_15_gram12_checked box30328_15_gram15_checked

private def box30328_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram10_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_15_gram26_run0 : Option (Grid 12) := box30328_15_gram26_run0Rows.map Grid.ofRows
private theorem box30328_15_gram26_run0_eq : (box30328_15_gram10_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_15_gram26_run0 := by decide +kernel

private theorem box30328_15_gram26_run : box30328_15_gram10_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_15_gram26_run0 :=
  box30328_15_gram26_run0_eq

private def box30328_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram26_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram26_left : Option (Grid 12) := box30328_15_gram26_leftRows.map Grid.ofRows
private theorem box30328_15_gram26_left_eq : splitChild? row30328Orientation.signs box30328_15_gram26_run0 0 0 0 7 (91084123580941) false = box30328_15_gram26_left := by decide +kernel

private def box30328_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram26_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram26_right : Option (Grid 12) := box30328_15_gram26_rightRows.map Grid.ofRows
private theorem box30328_15_gram26_right_eq : splitChild? row30328Orientation.signs box30328_15_gram26_run0 0 0 0 7 (91084123580941) true = box30328_15_gram26_right := by decide +kernel

private theorem box30328_15_gram27_run : box30328_15_gram26_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram26_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram26_left

private def box30328_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram26_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram27_left : Option (Grid 12) := box30328_15_gram27_leftRows.map Grid.ofRows
private theorem box30328_15_gram27_left_eq : splitChild? row30328Orientation.signs box30328_15_gram26_left 0 0 5 7 (-185025801520688) false = box30328_15_gram27_left := by decide +kernel

private def box30328_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram26_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram27_right : Option (Grid 12) := box30328_15_gram27_rightRows.map Grid.ofRows
private theorem box30328_15_gram27_right_eq : splitChild? row30328Orientation.signs box30328_15_gram26_left 0 0 5 7 (-185025801520688) true = box30328_15_gram27_right := by decide +kernel

private def box30328_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram27_left.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071b3a0ba70217072b571a5b073a372a072b052b271a051b3a0a3703270a1207210b3a7b0a771a5a372a072b052a051327071207210a8b572b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram28_run0 : Option (Grid 12) := box30328_15_gram28_run0Rows.map Grid.ofRows
private theorem box30328_15_gram28_run0_eq : (box30328_15_gram27_left.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071b3a0ba70217072b571a5b073a372a072b052b271a051b3a0a3703270a1207210b3a7b0a771a5a372a072b052a051327071207210a8b572b5a1b5b2a571a5ba75)) = box30328_15_gram28_run0 := by decide +kernel

private def box30328_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram28_run0.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071))).map Grid.toRows)
private def box30328_15_gram28_run32 : Option (Grid 12) := box30328_15_gram28_run32Rows.map Grid.ofRows
private theorem box30328_15_gram28_run32_eq : (box30328_15_gram28_run0.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071)) = box30328_15_gram28_run32 := by decide +kernel

private def box30328_15_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram28_run32.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2))).map Grid.toRows)
private def box30328_15_gram28_run64 : Option (Grid 12) := box30328_15_gram28_run64Rows.map Grid.ofRows
private theorem box30328_15_gram28_run64_eq : (box30328_15_gram28_run32.bind (run row30328Orientation.signs 32 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2)) = box30328_15_gram28_run64 := by decide +kernel

private def box30328_15_gram28_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram28_run64.bind (run row30328Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box30328_15_gram28_run96 : Option (Grid 12) := box30328_15_gram28_run96Rows.map Grid.ofRows
private theorem box30328_15_gram28_run96_eq : (box30328_15_gram28_run64.bind (run row30328Orientation.signs 2 0x93629271)) = box30328_15_gram28_run96 := by decide +kernel

private theorem box30328_15_gram28_run : box30328_15_gram27_left.bind (run row30328Orientation.signs 98 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071b3a0ba70217072b571a5b073a372a072b052b271a051b3a0a3703270a1207210b3a7b0a771a5a372a072b052a051327071207210a8b572b5a1b5b2a571a5ba75) = box30328_15_gram28_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071b3a0ba70217072b571a5b073a372a072b052b271a051b3a0a3703270a1207210b3a7b0a771a5a372a072b052a051327071207210a8b572b5a1b5b2a571a5ba75 box30328_15_gram28_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071 box30328_15_gram28_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2 box30328_15_gram28_run64_eq (box30328_15_gram28_run96_eq)))

def box30328_15_gram28 : Tree 12 := .close 98 0x9362927197612170712061a97685638572859184865397a293a2538298729372637261728152873276328532653293a063b8658792a6827687658653a253825397a290a2a3728732a632653263b882b692a68653a253a3726372a6b065b05320b210321086baa853a672a372a0726072b071ba703170532071207210321053b731b7b071b3a0ba70217072b571a5b073a372a072b052b271a051b3a0a3703270a1207210b3a7b0a771a5a372a072b052a051327071207210a8b572b5a1b5b2a571a5ba75
private theorem box30328_15_gram28_checked : box30328_15_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram28_run (by decide +kernel)

private def box30328_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram29_run0 : Option (Grid 12) := box30328_15_gram29_run0Rows.map Grid.ofRows
private theorem box30328_15_gram29_run0_eq : (box30328_15_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_15_gram29_run0 := by decide +kernel

private theorem box30328_15_gram29_run : box30328_15_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_15_gram29_run0 :=
  box30328_15_gram29_run0_eq

def box30328_15_gram29 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_15_gram29_checked : box30328_15_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram29_run (by decide +kernel)

def box30328_15_gram27 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram28 box30328_15_gram29
private theorem box30328_15_gram27_checked : box30328_15_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram27_run box30328_15_gram27_left_eq box30328_15_gram27_right_eq box30328_15_gram28_checked box30328_15_gram29_checked

private def box30328_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram26_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_15_gram30_run0 : Option (Grid 12) := box30328_15_gram30_run0Rows.map Grid.ofRows
private theorem box30328_15_gram30_run0_eq : (box30328_15_gram26_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_15_gram30_run0 := by decide +kernel

private theorem box30328_15_gram30_run : box30328_15_gram26_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_15_gram30_run0 :=
  box30328_15_gram30_run0_eq

private def box30328_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram30_run0 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram30_left : Option (Grid 12) := box30328_15_gram30_leftRows.map Grid.ofRows
private theorem box30328_15_gram30_left_eq : splitChild? row30328Orientation.signs box30328_15_gram30_run0 0 0 5 7 (-185025801520688) false = box30328_15_gram30_left := by decide +kernel

private def box30328_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram30_run0 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram30_right : Option (Grid 12) := box30328_15_gram30_rightRows.map Grid.ofRows
private theorem box30328_15_gram30_right_eq : splitChild? row30328Orientation.signs box30328_15_gram30_run0 0 0 5 7 (-185025801520688) true = box30328_15_gram30_right := by decide +kernel

private def box30328_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram30_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram31_run0 : Option (Grid 12) := box30328_15_gram31_run0Rows.map Grid.ofRows
private theorem box30328_15_gram31_run0_eq : (box30328_15_gram30_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75)) = box30328_15_gram31_run0 := by decide +kernel

private theorem box30328_15_gram31_run : box30328_15_gram30_left.bind (run row30328Orientation.signs 6 0x71a5a8b572b5a1b5b2a5ba75) = box30328_15_gram31_run0 :=
  box30328_15_gram31_run0_eq

private def box30328_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram31_run0 0 0 0 5 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram31_left : Option (Grid 12) := box30328_15_gram31_leftRows.map Grid.ofRows
private theorem box30328_15_gram31_left_eq : splitChild? row30328Orientation.signs box30328_15_gram31_run0 0 0 0 5 (102650048262244) false = box30328_15_gram31_left := by decide +kernel

private def box30328_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram31_run0 0 0 0 5 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram31_right : Option (Grid 12) := box30328_15_gram31_rightRows.map Grid.ofRows
private theorem box30328_15_gram31_right_eq : splitChild? row30328Orientation.signs box30328_15_gram31_run0 0 0 0 5 (102650048262244) true = box30328_15_gram31_right := by decide +kernel

private def box30328_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram31_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150))).map Grid.toRows)
private def box30328_15_gram32_run0 : Option (Grid 12) := box30328_15_gram32_run0Rows.map Grid.ofRows
private theorem box30328_15_gram32_run0_eq : (box30328_15_gram31_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150)) = box30328_15_gram32_run0 := by decide +kernel

private theorem box30328_15_gram32_run : box30328_15_gram31_left.bind (run row30328Orientation.signs 4 0xb0524251a0512150) = box30328_15_gram32_run0 :=
  box30328_15_gram32_run0_eq

private def box30328_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram32_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram32_left : Option (Grid 12) := box30328_15_gram32_leftRows.map Grid.ofRows
private theorem box30328_15_gram32_left_eq : splitChild? row30328Orientation.signs box30328_15_gram32_run0 0 0 0 7 (102650048262244) false = box30328_15_gram32_left := by decide +kernel

private def box30328_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram32_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram32_right : Option (Grid 12) := box30328_15_gram32_rightRows.map Grid.ofRows
private theorem box30328_15_gram32_right_eq : splitChild? row30328Orientation.signs box30328_15_gram32_run0 0 0 0 7 (102650048262244) true = box30328_15_gram32_right := by decide +kernel

private def box30328_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram32_left.bind (run row30328Orientation.signs 32 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a3726372635242714231403165b082307130532031207410321043b853b7b0734031b370317071203120b310721031b771a5b073b3a2a372a1726072b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram33_run0 : Option (Grid 12) := box30328_15_gram33_run0Rows.map Grid.ofRows
private theorem box30328_15_gram33_run0_eq : (box30328_15_gram32_left.bind (run row30328Orientation.signs 32 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a3726372635242714231403165b082307130532031207410321043b853b7b0734031b370317071203120b310721031b771a5b073b3a2a372a1726072b052b271327071207210)) = box30328_15_gram33_run0 := by decide +kernel

private def box30328_15_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram33_run0.bind (run row30328Orientation.signs 22 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a37263726352))).map Grid.toRows)
private def box30328_15_gram33_run32 : Option (Grid 12) := box30328_15_gram33_run32Rows.map Grid.ofRows
private theorem box30328_15_gram33_run32_eq : (box30328_15_gram33_run0.bind (run row30328Orientation.signs 22 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a37263726352)) = box30328_15_gram33_run32 := by decide +kernel

private theorem box30328_15_gram33_run : box30328_15_gram32_left.bind (run row30328Orientation.signs 54 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a3726372635242714231403165b082307130532031207410321043b853b7b0734031b370317071203120b310721031b771a5b073b3a2a372a1726072b052b271327071207210) = box30328_15_gram33_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a3726372635242714231403165b082307130532031207410321043b853b7b0734031b370317071203120b310721031b771a5b073b3a2a372a1726072b052b271327071207210 box30328_15_gram33_run0_eq (box30328_15_gram33_run32_eq)

def box30328_15_gram33 : Tree 12 := .close 54 0x42a342838263865343a24382a37263727632427142317410721063b882b68653a253825343a2a3726372635242714231403165b082307130532031207410321043b853b7b0734031b370317071203120b310721031b771a5b073b3a2a372a1726072b052b271327071207210
private theorem box30328_15_gram33_checked : box30328_15_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram32_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram33_run (by decide +kernel)

private def box30328_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram32_right.bind (run row30328Orientation.signs 30 0x65836372763265325320321063b886536372635265b031505320321053b731b772b5b0736072b052b3a071203120b210b073b3a2a372a07232707230))).map Grid.toRows)
private def box30328_15_gram34_run0 : Option (Grid 12) := box30328_15_gram34_run0Rows.map Grid.ofRows
private theorem box30328_15_gram34_run0_eq : (box30328_15_gram32_right.bind (run row30328Orientation.signs 30 0x65836372763265325320321063b886536372635265b031505320321053b731b772b5b0736072b052b3a071203120b210b073b3a2a372a07232707230)) = box30328_15_gram34_run0 := by decide +kernel

private theorem box30328_15_gram34_run : box30328_15_gram32_right.bind (run row30328Orientation.signs 30 0x65836372763265325320321063b886536372635265b031505320321053b731b772b5b0736072b052b3a071203120b210b073b3a2a372a07232707230) = box30328_15_gram34_run0 :=
  box30328_15_gram34_run0_eq

def box30328_15_gram34 : Tree 12 := .close 30 0x65836372763265325320321063b886536372635265b031505320321053b731b772b5b0736072b052b3a071203120b210b073b3a2a372a07232707230
private theorem box30328_15_gram34_checked : box30328_15_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram32_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram34_run (by decide +kernel)

def box30328_15_gram32 : Tree 12 := .split 4 0xb0524251a0512150 0 7 (102650048262244) box30328_15_gram33 box30328_15_gram34
private theorem box30328_15_gram32_checked : box30328_15_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram31_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram32_run box30328_15_gram32_left_eq box30328_15_gram32_right_eq box30328_15_gram33_checked box30328_15_gram34_checked

private def box30328_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram31_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_15_gram35_run0 : Option (Grid 12) := box30328_15_gram35_run0Rows.map Grid.ofRows
private theorem box30328_15_gram35_run0_eq : (box30328_15_gram31_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_15_gram35_run0 := by decide +kernel

private theorem box30328_15_gram35_run : box30328_15_gram31_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_15_gram35_run0 :=
  box30328_15_gram35_run0_eq

private def box30328_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram35_run0 0 0 0 7 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram35_left : Option (Grid 12) := box30328_15_gram35_leftRows.map Grid.ofRows
private theorem box30328_15_gram35_left_eq : splitChild? row30328Orientation.signs box30328_15_gram35_run0 0 0 0 7 (102650048262244) false = box30328_15_gram35_left := by decide +kernel

private def box30328_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram35_run0 0 0 0 7 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram35_right : Option (Grid 12) := box30328_15_gram35_rightRows.map Grid.ofRows
private theorem box30328_15_gram35_right_eq : splitChild? row30328Orientation.signs box30328_15_gram35_run0 0 0 0 7 (102650048262244) true = box30328_15_gram35_right := by decide +kernel

private def box30328_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram35_left.bind (run row30328Orientation.signs 32 0x856086508520652060b86587827680768073876260528732863263b882b66583865386baa8538253a37263728230632053203210605265b0317053b731b7b0736072b3a0721071a5b073b3a2a372a172a072b052b271327071207210))).map Grid.toRows)
private def box30328_15_gram36_run0 : Option (Grid 12) := box30328_15_gram36_run0Rows.map Grid.ofRows
private theorem box30328_15_gram36_run0_eq : (box30328_15_gram35_left.bind (run row30328Orientation.signs 32 0x856086508520652060b86587827680768073876260528732863263b882b66583865386baa8538253a37263728230632053203210605265b0317053b731b7b0736072b3a0721071a5b073b3a2a372a172a072b052b271327071207210)) = box30328_15_gram36_run0 := by decide +kernel

private def box30328_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram36_run0.bind (run row30328Orientation.signs 14 0x856086508520652060b86587827680768073876260528732863263b8))).map Grid.toRows)
private def box30328_15_gram36_run32 : Option (Grid 12) := box30328_15_gram36_run32Rows.map Grid.ofRows
private theorem box30328_15_gram36_run32_eq : (box30328_15_gram36_run0.bind (run row30328Orientation.signs 14 0x856086508520652060b86587827680768073876260528732863263b8)) = box30328_15_gram36_run32 := by decide +kernel

private theorem box30328_15_gram36_run : box30328_15_gram35_left.bind (run row30328Orientation.signs 46 0x856086508520652060b86587827680768073876260528732863263b882b66583865386baa8538253a37263728230632053203210605265b0317053b731b7b0736072b3a0721071a5b073b3a2a372a172a072b052b271327071207210) = box30328_15_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x856086508520652060b86587827680768073876260528732863263b882b66583865386baa8538253a37263728230632053203210605265b0317053b731b7b0736072b3a0721071a5b073b3a2a372a172a072b052b271327071207210 box30328_15_gram36_run0_eq (box30328_15_gram36_run32_eq)

def box30328_15_gram36 : Tree 12 := .close 46 0x856086508520652060b86587827680768073876260528732863263b882b66583865386baa8538253a37263728230632053203210605265b0317053b731b7b0736072b3a0721071a5b073b3a2a372a172a072b052b271327071207210
private theorem box30328_15_gram36_checked : box30328_15_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram36_run (by decide +kernel)

private def box30328_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram35_right.bind (run row30328Orientation.signs 30 0x7063605263b865838653637286505320321072b565b031505320b210321053b731b771a5b073b3a0a1207120b0738073b3a2a372a072607232707230))).map Grid.toRows)
private def box30328_15_gram37_run0 : Option (Grid 12) := box30328_15_gram37_run0Rows.map Grid.ofRows
private theorem box30328_15_gram37_run0_eq : (box30328_15_gram35_right.bind (run row30328Orientation.signs 30 0x7063605263b865838653637286505320321072b565b031505320b210321053b731b771a5b073b3a0a1207120b0738073b3a2a372a072607232707230)) = box30328_15_gram37_run0 := by decide +kernel

private theorem box30328_15_gram37_run : box30328_15_gram35_right.bind (run row30328Orientation.signs 30 0x7063605263b865838653637286505320321072b565b031505320b210321053b731b771a5b073b3a0a1207120b0738073b3a2a372a072607232707230) = box30328_15_gram37_run0 :=
  box30328_15_gram37_run0_eq

def box30328_15_gram37 : Tree 12 := .close 30 0x7063605263b865838653637286505320321072b565b031505320b210321053b731b771a5b073b3a0a1207120b0738073b3a2a372a072607232707230
private theorem box30328_15_gram37_checked : box30328_15_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram37_run (by decide +kernel)

def box30328_15_gram35 : Tree 12 := .split 3 0xb052a0512150 0 7 (102650048262244) box30328_15_gram36 box30328_15_gram37
private theorem box30328_15_gram35_checked : box30328_15_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram35_run box30328_15_gram35_left_eq box30328_15_gram35_right_eq box30328_15_gram36_checked box30328_15_gram37_checked

def box30328_15_gram31 : Tree 12 := .split 6 0x71a5a8b572b5a1b5b2a5ba75 0 5 (102650048262244) box30328_15_gram32 box30328_15_gram35
private theorem box30328_15_gram31_checked : box30328_15_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram31_run box30328_15_gram31_left_eq box30328_15_gram31_right_eq box30328_15_gram32_checked box30328_15_gram35_checked

private def box30328_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram30_right.bind (run row30328Orientation.signs 7 0x71a57120a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram38_run0 : Option (Grid 12) := box30328_15_gram38_run0Rows.map Grid.ofRows
private theorem box30328_15_gram38_run0_eq : (box30328_15_gram30_right.bind (run row30328Orientation.signs 7 0x71a57120a8b572b5a1b5b2a5ba75)) = box30328_15_gram38_run0 := by decide +kernel

private theorem box30328_15_gram38_run : box30328_15_gram30_right.bind (run row30328Orientation.signs 7 0x71a57120a8b572b5a1b5b2a5ba75) = box30328_15_gram38_run0 :=
  box30328_15_gram38_run0_eq

private def box30328_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram38_run0 0 0 0 5 (102650048262244) false).map Grid.toRows)
private def box30328_15_gram38_left : Option (Grid 12) := box30328_15_gram38_leftRows.map Grid.ofRows
private theorem box30328_15_gram38_left_eq : splitChild? row30328Orientation.signs box30328_15_gram38_run0 0 0 0 5 (102650048262244) false = box30328_15_gram38_left := by decide +kernel

private def box30328_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram38_run0 0 0 0 5 (102650048262244) true).map Grid.toRows)
private def box30328_15_gram38_right : Option (Grid 12) := box30328_15_gram38_rightRows.map Grid.ofRows
private theorem box30328_15_gram38_right_eq : splitChild? row30328Orientation.signs box30328_15_gram38_run0 0 0 0 5 (102650048262244) true = box30328_15_gram38_right := by decide +kernel

private def box30328_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram38_left.bind (run row30328Orientation.signs 27 0x5071715071303170315053203120321053b731b771a5b3a2a372a172b271327071203120721072b571a5a172b2713270712072102150))).map Grid.toRows)
private def box30328_15_gram39_run0 : Option (Grid 12) := box30328_15_gram39_run0Rows.map Grid.ofRows
private theorem box30328_15_gram39_run0_eq : (box30328_15_gram38_left.bind (run row30328Orientation.signs 27 0x5071715071303170315053203120321053b731b771a5b3a2a372a172b271327071203120721072b571a5a172b2713270712072102150)) = box30328_15_gram39_run0 := by decide +kernel

private theorem box30328_15_gram39_run : box30328_15_gram38_left.bind (run row30328Orientation.signs 27 0x5071715071303170315053203120321053b731b771a5b3a2a372a172b271327071203120721072b571a5a172b2713270712072102150) = box30328_15_gram39_run0 :=
  box30328_15_gram39_run0_eq

def box30328_15_gram39 : Tree 12 := .close 27 0x5071715071303170315053203120321053b731b771a5b3a2a372a172b271327071203120721072b571a5a172b2713270712072102150
private theorem box30328_15_gram39_checked : box30328_15_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram39_run (by decide +kernel)

private def box30328_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram38_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853a37231505320b310321053b731b76072b071b3a07120721072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150))).map Grid.toRows)
private def box30328_15_gram40_run0 : Option (Grid 12) := box30328_15_gram40_run0Rows.map Grid.ofRows
private theorem box30328_15_gram40_run0_eq : (box30328_15_gram38_right.bind (run row30328Orientation.signs 32 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853a37231505320b310321053b731b76072b071b3a07120721072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150)) = box30328_15_gram40_run0 := by decide +kernel

private def box30328_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram40_run0.bind (run row30328Orientation.signs 17 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853))).map Grid.toRows)
private def box30328_15_gram40_run32 : Option (Grid 12) := box30328_15_gram40_run32Rows.map Grid.ofRows
private theorem box30328_15_gram40_run32_eq : (box30328_15_gram40_run0.bind (run row30328Orientation.signs 17 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853)) = box30328_15_gram40_run32 := by decide +kernel

private theorem box30328_15_gram40_run : box30328_15_gram38_right.bind (run row30328Orientation.signs 49 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853a37231505320b310321053b731b76072b071b3a07120721072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150) = box30328_15_gram40_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853a37231505320b310321053b731b76072b071b3a07120721072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150 box30328_15_gram40_run0_eq (box30328_15_gram40_run32_eq)

def box30328_15_gram40 : Tree 12 := .close 49 0x327676b572b56385b2656583b27386536372635265b05320321086ba53b7b073a853a37231505320b310321053b731b76072b071b3a07120721072b571a5b073b3a2a372a172a072b052b271a05132707120721072b571a5a172b271712072102150
private theorem box30328_15_gram40_checked : box30328_15_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram40_run (by decide +kernel)

def box30328_15_gram38 : Tree 12 := .split 7 0x71a57120a8b572b5a1b5b2a5ba75 0 5 (102650048262244) box30328_15_gram39 box30328_15_gram40
private theorem box30328_15_gram38_checked : box30328_15_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram38_run box30328_15_gram38_left_eq box30328_15_gram38_right_eq box30328_15_gram39_checked box30328_15_gram40_checked

def box30328_15_gram30 : Tree 12 := .split 2 0x80737230 5 7 (-185025801520688) box30328_15_gram31 box30328_15_gram38
private theorem box30328_15_gram30_checked : box30328_15_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram30_run box30328_15_gram30_left_eq box30328_15_gram30_right_eq box30328_15_gram31_checked box30328_15_gram38_checked

def box30328_15_gram26 : Tree 12 := .split 2 0x31202150 0 7 (91084123580941) box30328_15_gram27 box30328_15_gram30
private theorem box30328_15_gram26_checked : box30328_15_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram26_run box30328_15_gram26_left_eq box30328_15_gram26_right_eq box30328_15_gram27_checked box30328_15_gram30_checked

def box30328_15_gram10 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (91084123580941) box30328_15_gram11 box30328_15_gram26
private theorem box30328_15_gram10_checked : box30328_15_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram10_run box30328_15_gram10_left_eq box30328_15_gram10_right_eq box30328_15_gram11_checked box30328_15_gram26_checked

private def box30328_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_15_gram41_run0 : Option (Grid 12) := box30328_15_gram41_run0Rows.map Grid.ofRows
private theorem box30328_15_gram41_run0_eq : (box30328_15_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_15_gram41_run0 := by decide +kernel

private theorem box30328_15_gram41_run : box30328_15_gram9_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_15_gram41_run0 :=
  box30328_15_gram41_run0_eq

private def box30328_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram41_run0 0 0 0 5 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram41_left : Option (Grid 12) := box30328_15_gram41_leftRows.map Grid.ofRows
private theorem box30328_15_gram41_left_eq : splitChild? row30328Orientation.signs box30328_15_gram41_run0 0 0 0 5 (91084123580941) false = box30328_15_gram41_left := by decide +kernel

private def box30328_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram41_run0 0 0 0 5 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram41_right : Option (Grid 12) := box30328_15_gram41_rightRows.map Grid.ofRows
private theorem box30328_15_gram41_right_eq : splitChild? row30328Orientation.signs box30328_15_gram41_run0 0 0 0 5 (91084123580941) true = box30328_15_gram41_right := by decide +kernel

private def box30328_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_15_gram42_run0 : Option (Grid 12) := box30328_15_gram42_run0Rows.map Grid.ofRows
private theorem box30328_15_gram42_run0_eq : (box30328_15_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_15_gram42_run0 := by decide +kernel

private theorem box30328_15_gram42_run : box30328_15_gram41_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_15_gram42_run0 :=
  box30328_15_gram42_run0_eq

private def box30328_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram42_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram42_left : Option (Grid 12) := box30328_15_gram42_leftRows.map Grid.ofRows
private theorem box30328_15_gram42_left_eq : splitChild? row30328Orientation.signs box30328_15_gram42_run0 0 0 0 7 (91084123580941) false = box30328_15_gram42_left := by decide +kernel

private def box30328_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram42_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram42_right : Option (Grid 12) := box30328_15_gram42_rightRows.map Grid.ofRows
private theorem box30328_15_gram42_right_eq : splitChild? row30328Orientation.signs box30328_15_gram42_run0 0 0 0 7 (91084123580941) true = box30328_15_gram42_right := by decide +kernel

private def box30328_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_15_gram43_run0 : Option (Grid 12) := box30328_15_gram43_run0Rows.map Grid.ofRows
private theorem box30328_15_gram43_run0_eq : (box30328_15_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_15_gram43_run0 := by decide +kernel

private theorem box30328_15_gram43_run : box30328_15_gram42_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_15_gram43_run0 :=
  box30328_15_gram43_run0_eq

def box30328_15_gram43 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_15_gram43_checked : box30328_15_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram43_run (by decide +kernel)

private def box30328_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram42_right.bind (run row30328Orientation.signs 32 0x7152725172507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a0517120a1b771a572a07120a1b7a07272a07120a07272a0a07272a0a07272507230))).map Grid.toRows)
private def box30328_15_gram44_run0 : Option (Grid 12) := box30328_15_gram44_run0Rows.map Grid.ofRows
private theorem box30328_15_gram44_run0_eq : (box30328_15_gram42_right.bind (run row30328Orientation.signs 32 0x7152725172507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a0517120a1b771a572a07120a1b7a07272a07120a07272a0a07272a0a07272507230)) = box30328_15_gram44_run0 := by decide +kernel

private def box30328_15_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram44_run0.bind (run row30328Orientation.signs 1 0x7152))).map Grid.toRows)
private def box30328_15_gram44_run32 : Option (Grid 12) := box30328_15_gram44_run32Rows.map Grid.ofRows
private theorem box30328_15_gram44_run32_eq : (box30328_15_gram44_run0.bind (run row30328Orientation.signs 1 0x7152)) = box30328_15_gram44_run32 := by decide +kernel

private theorem box30328_15_gram44_run : box30328_15_gram42_right.bind (run row30328Orientation.signs 33 0x7152725172507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a0517120a1b771a572a07120a1b7a07272a07120a07272a0a07272a0a07272507230) = box30328_15_gram44_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x7152725172507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a0517120a1b771a572a07120a1b7a07272a07120a07272a0a07272a0a07272507230 box30328_15_gram44_run0_eq (box30328_15_gram44_run32_eq)

def box30328_15_gram44 : Tree 12 := .close 33 0x7152725172507120721072b571a5a1b7b2a77120721071a572a0a1b771a5a072a0517120a1b771a572a07120a1b7a07272a07120a07272a0a07272a0a07272507230
private theorem box30328_15_gram44_checked : box30328_15_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram44_run (by decide +kernel)

def box30328_15_gram42 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (91084123580941) box30328_15_gram43 box30328_15_gram44
private theorem box30328_15_gram42_checked : box30328_15_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram42_run box30328_15_gram42_left_eq box30328_15_gram42_right_eq box30328_15_gram43_checked box30328_15_gram44_checked

private def box30328_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_15_gram45_run0 : Option (Grid 12) := box30328_15_gram45_run0Rows.map Grid.ofRows
private theorem box30328_15_gram45_run0_eq : (box30328_15_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_15_gram45_run0 := by decide +kernel

private theorem box30328_15_gram45_run : box30328_15_gram41_right.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_15_gram45_run0 :=
  box30328_15_gram45_run0_eq

private def box30328_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram45_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
private def box30328_15_gram45_left : Option (Grid 12) := box30328_15_gram45_leftRows.map Grid.ofRows
private theorem box30328_15_gram45_left_eq : splitChild? row30328Orientation.signs box30328_15_gram45_run0 0 0 0 7 (91084123580941) false = box30328_15_gram45_left := by decide +kernel

private def box30328_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram45_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
private def box30328_15_gram45_right : Option (Grid 12) := box30328_15_gram45_rightRows.map Grid.ofRows
private theorem box30328_15_gram45_right_eq : splitChild? row30328Orientation.signs box30328_15_gram45_run0 0 0 0 7 (91084123580941) true = box30328_15_gram45_right := by decide +kernel

private theorem box30328_15_gram46_run : box30328_15_gram45_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram45_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram45_left

private def box30328_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram45_left 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram46_left : Option (Grid 12) := box30328_15_gram46_leftRows.map Grid.ofRows
private theorem box30328_15_gram46_left_eq : splitChild? row30328Orientation.signs box30328_15_gram45_left 0 0 5 7 (-141590663774112) false = box30328_15_gram46_left := by decide +kernel

private def box30328_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram45_left 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram46_right : Option (Grid 12) := box30328_15_gram46_rightRows.map Grid.ofRows
private theorem box30328_15_gram46_right_eq : splitChild? row30328Orientation.signs box30328_15_gram45_left 0 0 5 7 (-141590663774112) true = box30328_15_gram46_right := by decide +kernel

private def box30328_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram47_run0 : Option (Grid 12) := box30328_15_gram47_run0Rows.map Grid.ofRows
private theorem box30328_15_gram47_run0_eq : (box30328_15_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75)) = box30328_15_gram47_run0 := by decide +kernel

private theorem box30328_15_gram47_run : box30328_15_gram46_left.bind (run row30328Orientation.signs 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75) = box30328_15_gram47_run0 :=
  box30328_15_gram47_run0_eq

def box30328_15_gram47 : Tree 12 := .close 10 0xa075a0727251a0517150712072b5a1b5b2a5ba75
private theorem box30328_15_gram47_checked : box30328_15_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram46_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram47_run (by decide +kernel)

private def box30328_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram46_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_15_gram48_run0 : Option (Grid 12) := box30328_15_gram48_run0Rows.map Grid.ofRows
private theorem box30328_15_gram48_run0_eq : (box30328_15_gram46_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75)) = box30328_15_gram48_run0 := by decide +kernel

private theorem box30328_15_gram48_run : box30328_15_gram46_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75) = box30328_15_gram48_run0 :=
  box30328_15_gram48_run0_eq

def box30328_15_gram48 : Tree 12 := .close 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75
private theorem box30328_15_gram48_checked : box30328_15_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram46_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram48_run (by decide +kernel)

def box30328_15_gram46 : Tree 12 := .split 0 0x0 5 7 (-141590663774112) box30328_15_gram47 box30328_15_gram48
private theorem box30328_15_gram46_checked : box30328_15_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram45_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram46_run box30328_15_gram46_left_eq box30328_15_gram46_right_eq box30328_15_gram47_checked box30328_15_gram48_checked

private def box30328_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram45_right.bind (run row30328Orientation.signs 15 0xa05172a0a1b7a072712072a071a5a051a1b771a5a1b77120a07272507230))).map Grid.toRows)
private def box30328_15_gram49_run0 : Option (Grid 12) := box30328_15_gram49_run0Rows.map Grid.ofRows
private theorem box30328_15_gram49_run0_eq : (box30328_15_gram45_right.bind (run row30328Orientation.signs 15 0xa05172a0a1b7a072712072a071a5a051a1b771a5a1b77120a07272507230)) = box30328_15_gram49_run0 := by decide +kernel

private theorem box30328_15_gram49_run : box30328_15_gram45_right.bind (run row30328Orientation.signs 15 0xa05172a0a1b7a072712072a071a5a051a1b771a5a1b77120a07272507230) = box30328_15_gram49_run0 :=
  box30328_15_gram49_run0_eq

private def box30328_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram49_run0 0 0 5 7 (-141590663774112) false).map Grid.toRows)
private def box30328_15_gram49_left : Option (Grid 12) := box30328_15_gram49_leftRows.map Grid.ofRows
private theorem box30328_15_gram49_left_eq : splitChild? row30328Orientation.signs box30328_15_gram49_run0 0 0 5 7 (-141590663774112) false = box30328_15_gram49_left := by decide +kernel

private def box30328_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram49_run0 0 0 5 7 (-141590663774112) true).map Grid.toRows)
private def box30328_15_gram49_right : Option (Grid 12) := box30328_15_gram49_rightRows.map Grid.ofRows
private theorem box30328_15_gram49_right_eq : splitChild? row30328Orientation.signs box30328_15_gram49_run0 0 0 5 7 (-141590663774112) true = box30328_15_gram49_right := by decide +kernel

private def box30328_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram49_left.bind (run row30328Orientation.signs 14 0x70a5a075a072a051a1207210a0b772b571a5b052b210a1b7b0a7ba75))).map Grid.toRows)
private def box30328_15_gram50_run0 : Option (Grid 12) := box30328_15_gram50_run0Rows.map Grid.ofRows
private theorem box30328_15_gram50_run0_eq : (box30328_15_gram49_left.bind (run row30328Orientation.signs 14 0x70a5a075a072a051a1207210a0b772b571a5b052b210a1b7b0a7ba75)) = box30328_15_gram50_run0 := by decide +kernel

private theorem box30328_15_gram50_run : box30328_15_gram49_left.bind (run row30328Orientation.signs 14 0x70a5a075a072a051a1207210a0b772b571a5b052b210a1b7b0a7ba75) = box30328_15_gram50_run0 :=
  box30328_15_gram50_run0_eq

def box30328_15_gram50 : Tree 12 := .close 14 0x70a5a075a072a051a1207210a0b772b571a5b052b210a1b7b0a7ba75
private theorem box30328_15_gram50_checked : box30328_15_gram50.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram49_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram50_run (by decide +kernel)

private def box30328_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram49_right.bind (run row30328Orientation.signs 4 0x50727250721071a5))).map Grid.toRows)
private def box30328_15_gram51_run0 : Option (Grid 12) := box30328_15_gram51_run0Rows.map Grid.ofRows
private theorem box30328_15_gram51_run0_eq : (box30328_15_gram49_right.bind (run row30328Orientation.signs 4 0x50727250721071a5)) = box30328_15_gram51_run0 := by decide +kernel

private theorem box30328_15_gram51_run : box30328_15_gram49_right.bind (run row30328Orientation.signs 4 0x50727250721071a5) = box30328_15_gram51_run0 :=
  box30328_15_gram51_run0_eq

def box30328_15_gram51 : Tree 12 := .close 4 0x50727250721071a5
private theorem box30328_15_gram51_checked : box30328_15_gram51.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram51_run (by decide +kernel)

def box30328_15_gram49 : Tree 12 := .split 15 0xa05172a0a1b7a072712072a071a5a051a1b771a5a1b77120a07272507230 5 7 (-141590663774112) box30328_15_gram50 box30328_15_gram51
private theorem box30328_15_gram49_checked : box30328_15_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram45_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram49_run box30328_15_gram49_left_eq box30328_15_gram49_right_eq box30328_15_gram50_checked box30328_15_gram51_checked

def box30328_15_gram45 : Tree 12 := .split 3 0xb052a0512150 0 7 (91084123580941) box30328_15_gram46 box30328_15_gram49
private theorem box30328_15_gram45_checked : box30328_15_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram41_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram45_run box30328_15_gram45_left_eq box30328_15_gram45_right_eq box30328_15_gram46_checked box30328_15_gram49_checked

def box30328_15_gram41 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (91084123580941) box30328_15_gram42 box30328_15_gram45
private theorem box30328_15_gram41_checked : box30328_15_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram41_run box30328_15_gram41_left_eq box30328_15_gram41_right_eq box30328_15_gram42_checked box30328_15_gram45_checked

def box30328_15_gram9 : Tree 12 := .split 0 0x0 5 7 (-163308232647400) box30328_15_gram10 box30328_15_gram41
private theorem box30328_15_gram9_checked : box30328_15_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram9_run box30328_15_gram9_left_eq box30328_15_gram9_right_eq box30328_15_gram10_checked box30328_15_gram41_checked

def box30328_15_gram5 : Tree 12 := .split 2 0xa0522150 0 7 (67952274218334) box30328_15_gram6 box30328_15_gram9
private theorem box30328_15_gram5_checked : box30328_15_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram5_run box30328_15_gram5_left_eq box30328_15_gram5_right_eq box30328_15_gram6_checked box30328_15_gram9_checked

def box30328_15_gram3 : Tree 12 := .split 0 0x0 0 5 (67952274218334) box30328_15_gram4 box30328_15_gram5
private theorem box30328_15_gram3_checked : box30328_15_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram3_run box30328_15_gram3_left_eq box30328_15_gram3_right_eq box30328_15_gram4_checked box30328_15_gram5_checked

private def box30328_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
private def box30328_15_gram52_run0 : Option (Grid 12) := box30328_15_gram52_run0Rows.map Grid.ofRows
private theorem box30328_15_gram52_run0_eq : (box30328_15_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_15_gram52_run0 := by decide +kernel

private theorem box30328_15_gram52_run : box30328_15_gram2_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_15_gram52_run0 :=
  box30328_15_gram52_run0_eq

private def box30328_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram52_run0 0 0 0 5 (67952274218334) false).map Grid.toRows)
private def box30328_15_gram52_left : Option (Grid 12) := box30328_15_gram52_leftRows.map Grid.ofRows
private theorem box30328_15_gram52_left_eq : splitChild? row30328Orientation.signs box30328_15_gram52_run0 0 0 0 5 (67952274218334) false = box30328_15_gram52_left := by decide +kernel

private def box30328_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram52_run0 0 0 0 5 (67952274218334) true).map Grid.toRows)
private def box30328_15_gram52_right : Option (Grid 12) := box30328_15_gram52_rightRows.map Grid.ofRows
private theorem box30328_15_gram52_right_eq : splitChild? row30328Orientation.signs box30328_15_gram52_run0 0 0 0 5 (67952274218334) true = box30328_15_gram52_right := by decide +kernel

private def box30328_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram52_left.bind (run row30328Orientation.signs 6 0x657065206075605250212150))).map Grid.toRows)
private def box30328_15_gram53_run0 : Option (Grid 12) := box30328_15_gram53_run0Rows.map Grid.ofRows
private theorem box30328_15_gram53_run0_eq : (box30328_15_gram52_left.bind (run row30328Orientation.signs 6 0x657065206075605250212150)) = box30328_15_gram53_run0 := by decide +kernel

private theorem box30328_15_gram53_run : box30328_15_gram52_left.bind (run row30328Orientation.signs 6 0x657065206075605250212150) = box30328_15_gram53_run0 :=
  box30328_15_gram53_run0_eq

def box30328_15_gram53 : Tree 12 := .close 6 0x657065206075605250212150
private theorem box30328_15_gram53_checked : box30328_15_gram53.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram52_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram53_run (by decide +kernel)

private def box30328_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram52_right.bind (run row30328Orientation.signs 4 0x6052657060756052))).map Grid.toRows)
private def box30328_15_gram54_run0 : Option (Grid 12) := box30328_15_gram54_run0Rows.map Grid.ofRows
private theorem box30328_15_gram54_run0_eq : (box30328_15_gram52_right.bind (run row30328Orientation.signs 4 0x6052657060756052)) = box30328_15_gram54_run0 := by decide +kernel

private theorem box30328_15_gram54_run : box30328_15_gram52_right.bind (run row30328Orientation.signs 4 0x6052657060756052) = box30328_15_gram54_run0 :=
  box30328_15_gram54_run0_eq

def box30328_15_gram54 : Tree 12 := .close 4 0x6052657060756052
private theorem box30328_15_gram54_checked : box30328_15_gram54.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram54_run (by decide +kernel)

def box30328_15_gram52 : Tree 12 := .split 3 0x65b775a665a7 0 5 (67952274218334) box30328_15_gram53 box30328_15_gram54
private theorem box30328_15_gram52_checked : box30328_15_gram52.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram52_run box30328_15_gram52_left_eq box30328_15_gram52_right_eq box30328_15_gram53_checked box30328_15_gram54_checked

def box30328_15_gram2 : Tree 12 := .split 0 0x0 5 7 (-119873094900824) box30328_15_gram3 box30328_15_gram52
theorem box30328_15_gram2_checked : box30328_15_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram2_run box30328_15_gram2_left_eq box30328_15_gram2_right_eq box30328_15_gram3_checked box30328_15_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
