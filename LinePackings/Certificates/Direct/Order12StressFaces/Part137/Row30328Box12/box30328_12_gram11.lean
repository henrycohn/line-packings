module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_12_gram11_run0 : Option (Grid 12) := box30328_12_gram11_run0Rows.map Grid.ofRows
private theorem box30328_12_gram11_run0_eq : (box30328_12_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_12_gram11_run0 := by decide +kernel

private theorem box30328_12_gram11_run : box30328_12_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_12_gram11_run0 :=
  box30328_12_gram11_run0_eq

private def box30328_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram11_run0 0 0 0 7 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram11_left : Option (Grid 12) := box30328_12_gram11_leftRows.map Grid.ofRows
private theorem box30328_12_gram11_left_eq : splitChild? row30328Orientation.signs box30328_12_gram11_run0 0 0 0 7 (66595385197877) false = box30328_12_gram11_left := by decide +kernel

private def box30328_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram11_run0 0 0 0 7 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram11_right : Option (Grid 12) := box30328_12_gram11_rightRows.map Grid.ofRows
private theorem box30328_12_gram11_right_eq : splitChild? row30328Orientation.signs box30328_12_gram11_run0 0 0 0 7 (66595385197877) true = box30328_12_gram11_right := by decide +kernel

private def box30328_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram11_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_12_gram12_run0 : Option (Grid 12) := box30328_12_gram12_run0Rows.map Grid.ofRows
private theorem box30328_12_gram12_run0_eq : (box30328_12_gram11_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_12_gram12_run0 := by decide +kernel

private theorem box30328_12_gram12_run : box30328_12_gram11_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_12_gram12_run0 :=
  box30328_12_gram12_run0_eq

private def box30328_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram12_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram12_left : Option (Grid 12) := box30328_12_gram12_leftRows.map Grid.ofRows
private theorem box30328_12_gram12_left_eq : splitChild? row30328Orientation.signs box30328_12_gram12_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram12_left := by decide +kernel

private def box30328_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram12_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram12_right : Option (Grid 12) := box30328_12_gram12_rightRows.map Grid.ofRows
private theorem box30328_12_gram12_right_eq : splitChild? row30328Orientation.signs box30328_12_gram12_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram12_right := by decide +kernel

private def box30328_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram12_left.bind (run row30328Orientation.signs 31 0x72507520721050a772b571a570a5a072b271a05175a0a1207120721050a772b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_12_gram13_run0 : Option (Grid 12) := box30328_12_gram13_run0Rows.map Grid.ofRows
private theorem box30328_12_gram13_run0_eq : (box30328_12_gram12_left.bind (run row30328Orientation.signs 31 0x72507520721050a772b571a570a5a072b271a05175a0a1207120721050a772b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75)) = box30328_12_gram13_run0 := by decide +kernel

private theorem box30328_12_gram13_run : box30328_12_gram12_left.bind (run row30328Orientation.signs 31 0x72507520721050a772b571a570a5a072b271a05175a0a1207120721050a772b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75) = box30328_12_gram13_run0 :=
  box30328_12_gram13_run0_eq

def box30328_12_gram13 : Tree 12 := .close 31 0x72507520721050a772b571a570a5a072b271a05175a0a1207120721050a772b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_12_gram13_checked : box30328_12_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram13_run (by decide +kernel)

private def box30328_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram12_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram14_run0 : Option (Grid 12) := box30328_12_gram14_run0Rows.map Grid.ofRows
private theorem box30328_12_gram14_run0_eq : (box30328_12_gram12_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75)) = box30328_12_gram14_run0 := by decide +kernel

private theorem box30328_12_gram14_run : box30328_12_gram12_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75) = box30328_12_gram14_run0 :=
  box30328_12_gram14_run0_eq

def box30328_12_gram14 : Tree 12 := .close 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75
private theorem box30328_12_gram14_checked : box30328_12_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram14_run (by decide +kernel)

def box30328_12_gram12 : Tree 12 := .split 1 0xb073 5 7 (-162099482761146) box30328_12_gram13 box30328_12_gram14
private theorem box30328_12_gram12_checked : box30328_12_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram12_run box30328_12_gram12_left_eq box30328_12_gram12_right_eq box30328_12_gram13_checked box30328_12_gram14_checked

private theorem box30328_12_gram15_run : box30328_12_gram11_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram11_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram11_right

private def box30328_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram11_right 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram15_left : Option (Grid 12) := box30328_12_gram15_leftRows.map Grid.ofRows
private theorem box30328_12_gram15_left_eq : splitChild? row30328Orientation.signs box30328_12_gram11_right 0 0 5 7 (-162099482761146) false = box30328_12_gram15_left := by decide +kernel

private def box30328_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram11_right 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram15_right : Option (Grid 12) := box30328_12_gram15_rightRows.map Grid.ofRows
private theorem box30328_12_gram15_right_eq : splitChild? row30328Orientation.signs box30328_12_gram11_right 0 0 5 7 (-162099482761146) true = box30328_12_gram15_right := by decide +kernel

private def box30328_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram16_run0 : Option (Grid 12) := box30328_12_gram16_run0Rows.map Grid.ofRows
private theorem box30328_12_gram16_run0_eq : (box30328_12_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_12_gram16_run0 := by decide +kernel

private theorem box30328_12_gram16_run : box30328_12_gram15_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_12_gram16_run0 :=
  box30328_12_gram16_run0_eq

private def box30328_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram16_run0 0 0 0 5 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram16_left : Option (Grid 12) := box30328_12_gram16_leftRows.map Grid.ofRows
private theorem box30328_12_gram16_left_eq : splitChild? row30328Orientation.signs box30328_12_gram16_run0 0 0 0 5 (89861023753827) false = box30328_12_gram16_left := by decide +kernel

private def box30328_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram16_run0 0 0 0 5 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram16_right : Option (Grid 12) := box30328_12_gram16_rightRows.map Grid.ofRows
private theorem box30328_12_gram16_right_eq : splitChild? row30328Orientation.signs box30328_12_gram16_run0 0 0 0 5 (89861023753827) true = box30328_12_gram16_right := by decide +kernel

private def box30328_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_12_gram17_run0 : Option (Grid 12) := box30328_12_gram17_run0Rows.map Grid.ofRows
private theorem box30328_12_gram17_run0_eq : (box30328_12_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_12_gram17_run0 := by decide +kernel

private theorem box30328_12_gram17_run : box30328_12_gram16_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_12_gram17_run0 :=
  box30328_12_gram17_run0_eq

private def box30328_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram17_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram17_left : Option (Grid 12) := box30328_12_gram17_leftRows.map Grid.ofRows
private theorem box30328_12_gram17_left_eq : splitChild? row30328Orientation.signs box30328_12_gram17_run0 0 0 0 7 (89861023753827) false = box30328_12_gram17_left := by decide +kernel

private def box30328_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram17_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram17_right : Option (Grid 12) := box30328_12_gram17_rightRows.map Grid.ofRows
private theorem box30328_12_gram17_right_eq : splitChild? row30328Orientation.signs box30328_12_gram17_run0 0 0 0 7 (89861023753827) true = box30328_12_gram17_right := by decide +kernel

private theorem box30328_12_gram18_run : box30328_12_gram17_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram17_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram17_left

private def box30328_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram17_left 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram18_left : Option (Grid 12) := box30328_12_gram18_leftRows.map Grid.ofRows
private theorem box30328_12_gram18_left_eq : splitChild? row30328Orientation.signs box30328_12_gram17_left 0 0 5 7 (-184144349647361) false = box30328_12_gram18_left := by decide +kernel

private def box30328_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram17_left 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram18_right : Option (Grid 12) := box30328_12_gram18_rightRows.map Grid.ofRows
private theorem box30328_12_gram18_right_eq : splitChild? row30328Orientation.signs box30328_12_gram17_left 0 0 5 7 (-184144349647361) true = box30328_12_gram18_right := by decide +kernel

private def box30328_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram19_run0 : Option (Grid 12) := box30328_12_gram19_run0Rows.map Grid.ofRows
private theorem box30328_12_gram19_run0_eq : (box30328_12_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_12_gram19_run0 := by decide +kernel

private theorem box30328_12_gram19_run : box30328_12_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_12_gram19_run0 :=
  box30328_12_gram19_run0_eq

def box30328_12_gram19 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_12_gram19_checked : box30328_12_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram19_run (by decide +kernel)

private def box30328_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_12_gram20_run0 : Option (Grid 12) := box30328_12_gram20_run0Rows.map Grid.ofRows
private theorem box30328_12_gram20_run0_eq : (box30328_12_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_12_gram20_run0 := by decide +kernel

private theorem box30328_12_gram20_run : box30328_12_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_12_gram20_run0 :=
  box30328_12_gram20_run0_eq

def box30328_12_gram20 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_12_gram20_checked : box30328_12_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram20_run (by decide +kernel)

def box30328_12_gram18 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram19 box30328_12_gram20
private theorem box30328_12_gram18_checked : box30328_12_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram18_run box30328_12_gram18_left_eq box30328_12_gram18_right_eq box30328_12_gram19_checked box30328_12_gram20_checked

private def box30328_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram17_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_12_gram21_run0 : Option (Grid 12) := box30328_12_gram21_run0Rows.map Grid.ofRows
private theorem box30328_12_gram21_run0_eq : (box30328_12_gram17_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_12_gram21_run0 := by decide +kernel

private theorem box30328_12_gram21_run : box30328_12_gram17_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_12_gram21_run0 :=
  box30328_12_gram21_run0_eq

private def box30328_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram21_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram21_left : Option (Grid 12) := box30328_12_gram21_leftRows.map Grid.ofRows
private theorem box30328_12_gram21_left_eq : splitChild? row30328Orientation.signs box30328_12_gram21_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram21_left := by decide +kernel

private def box30328_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram21_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram21_right : Option (Grid 12) := box30328_12_gram21_rightRows.map Grid.ofRows
private theorem box30328_12_gram21_right_eq : splitChild? row30328Orientation.signs box30328_12_gram21_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram21_right := by decide +kernel

private def box30328_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram21_left.bind (run row30328Orientation.signs 24 0xb073b3a0b073b3a0b073b3a0b073b3a0a0727210b073b3a2a37232707120721071a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram22_run0 : Option (Grid 12) := box30328_12_gram22_run0Rows.map Grid.ofRows
private theorem box30328_12_gram22_run0_eq : (box30328_12_gram21_left.bind (run row30328Orientation.signs 24 0xb073b3a0b073b3a0b073b3a0b073b3a0a0727210b073b3a2a37232707120721071a5b052a051712072b5a1b5b2a5ba75)) = box30328_12_gram22_run0 := by decide +kernel

private theorem box30328_12_gram22_run : box30328_12_gram21_left.bind (run row30328Orientation.signs 24 0xb073b3a0b073b3a0b073b3a0b073b3a0a0727210b073b3a2a37232707120721071a5b052a051712072b5a1b5b2a5ba75) = box30328_12_gram22_run0 :=
  box30328_12_gram22_run0_eq

private def box30328_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram22_run0 0 0 0 5 (78228204475852) false).map Grid.toRows)
private def box30328_12_gram22_left : Option (Grid 12) := box30328_12_gram22_leftRows.map Grid.ofRows
private theorem box30328_12_gram22_left_eq : splitChild? row30328Orientation.signs box30328_12_gram22_run0 0 0 0 5 (78228204475852) false = box30328_12_gram22_left := by decide +kernel

private def box30328_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram22_run0 0 0 0 5 (78228204475852) true).map Grid.toRows)
private def box30328_12_gram22_right : Option (Grid 12) := box30328_12_gram22_rightRows.map Grid.ofRows
private theorem box30328_12_gram22_right_eq : splitChild? row30328Orientation.signs box30328_12_gram22_run0 0 0 0 5 (78228204475852) true = box30328_12_gram22_right := by decide +kernel

private def box30328_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram22_left.bind (run row30328Orientation.signs 32 0x31503120321053b731b750b770b5b075b073b35053b7b073b3a2a372b052b25032505320b2107210321053b731b7b073b3a0b073a372a072b052b3a0327071203120b2107210b052a0512150))).map Grid.toRows)
private def box30328_12_gram23_run0 : Option (Grid 12) := box30328_12_gram23_run0Rows.map Grid.ofRows
private theorem box30328_12_gram23_run0_eq : (box30328_12_gram22_left.bind (run row30328Orientation.signs 32 0x31503120321053b731b750b770b5b075b073b35053b7b073b3a2a372b052b25032505320b2107210321053b731b7b073b3a0b073a372a072b052b3a0327071203120b2107210b052a0512150)) = box30328_12_gram23_run0 := by decide +kernel

private def box30328_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram23_run0.bind (run row30328Orientation.signs 6 0x31503120321053b731b750b7))).map Grid.toRows)
private def box30328_12_gram23_run32 : Option (Grid 12) := box30328_12_gram23_run32Rows.map Grid.ofRows
private theorem box30328_12_gram23_run32_eq : (box30328_12_gram23_run0.bind (run row30328Orientation.signs 6 0x31503120321053b731b750b7)) = box30328_12_gram23_run32 := by decide +kernel

private theorem box30328_12_gram23_run : box30328_12_gram22_left.bind (run row30328Orientation.signs 38 0x31503120321053b731b750b770b5b075b073b35053b7b073b3a2a372b052b25032505320b2107210321053b731b7b073b3a0b073a372a072b052b3a0327071203120b2107210b052a0512150) = box30328_12_gram23_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x31503120321053b731b750b770b5b075b073b35053b7b073b3a2a372b052b25032505320b2107210321053b731b7b073b3a0b073a372a072b052b3a0327071203120b2107210b052a0512150 box30328_12_gram23_run0_eq (box30328_12_gram23_run32_eq)

def box30328_12_gram23 : Tree 12 := .close 38 0x31503120321053b731b750b770b5b075b073b35053b7b073b3a2a372b052b25032505320b2107210321053b731b7b073b3a0b073a372a072b052b3a0327071203120b2107210b052a0512150
private theorem box30328_12_gram23_checked : box30328_12_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram23_run (by decide +kernel)

private def box30328_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram22_right.bind (run row30328Orientation.signs 32 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b2503250532071203120321053b731b772b5b073a372a072b052b3a0b25071203120b2107210321031b7b073a372a072b052b3a0327071203120b2107210b0524251a0512150))).map Grid.toRows)
private def box30328_12_gram24_run0 : Option (Grid 12) := box30328_12_gram24_run0Rows.map Grid.ofRows
private theorem box30328_12_gram24_run0_eq : (box30328_12_gram22_right.bind (run row30328Orientation.signs 32 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b2503250532071203120321053b731b772b5b073a372a072b052b3a0b25071203120b2107210321031b7b073a372a072b052b3a0327071203120b2107210b0524251a0512150)) = box30328_12_gram24_run0 := by decide +kernel

private def box30328_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram24_run0.bind (run row30328Orientation.signs 32 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b25032505320))).map Grid.toRows)
private def box30328_12_gram24_run32 : Option (Grid 12) := box30328_12_gram24_run32Rows.map Grid.ofRows
private theorem box30328_12_gram24_run32_eq : (box30328_12_gram24_run0.bind (run row30328Orientation.signs 32 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b25032505320)) = box30328_12_gram24_run32 := by decide +kernel

private def box30328_12_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram24_run32.bind (run row30328Orientation.signs 31 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b2503150))).map Grid.toRows)
private def box30328_12_gram24_run64 : Option (Grid 12) := box30328_12_gram24_run64Rows.map Grid.ofRows
private theorem box30328_12_gram24_run64_eq : (box30328_12_gram24_run32.bind (run row30328Orientation.signs 31 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b2503150)) = box30328_12_gram24_run64 := by decide +kernel

private theorem box30328_12_gram24_run : box30328_12_gram22_right.bind (run row30328Orientation.signs 95 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b2503250532071203120321053b731b772b5b073a372a072b052b3a0b25071203120b2107210321031b7b073a372a072b052b3a0327071203120b2107210b0524251a0512150) = box30328_12_gram24_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b2503250532071203120321053b731b772b5b073a372a072b052b3a0b25071203120b2107210321031b7b073a372a072b052b3a0327071203120b2107210b0524251a0512150 box30328_12_gram24_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b25032505320 box30328_12_gram24_run32_eq (box30328_12_gram24_run64_eq))

def box30328_12_gram24 : Tree 12 := .close 95 0x42a3428382638653a25343a24382a37263727632653242313150213053203120321063b843b853b782b672b586536372635265b0b3708650b350b250315053203120321053b731b772b571a5b073805365b26072a132b3a0b2503250713053203120321053b731b772b571a5b073a372a072a051a1b0b3a0b2503250532071203120321053b731b772b5b073a372a072b052b3a0b25071203120b2107210321031b7b073a372a072b052b3a0327071203120b2107210b0524251a0512150
private theorem box30328_12_gram24_checked : box30328_12_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram24_run (by decide +kernel)

def box30328_12_gram22 : Tree 12 := .split 24 0xb073b3a0b073b3a0b073b3a0b073b3a0a0727210b073b3a2a37232707120721071a5b052a051712072b5a1b5b2a5ba75 0 5 (78228204475852) box30328_12_gram23 box30328_12_gram24
private theorem box30328_12_gram22_checked : box30328_12_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram22_run box30328_12_gram22_left_eq box30328_12_gram22_right_eq box30328_12_gram23_checked box30328_12_gram24_checked

private def box30328_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram21_right.bind (run row30328Orientation.signs 19 0x70b5b075b073b3a0b073b3a2a372a072b052b271a0513270721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram25_run0 : Option (Grid 12) := box30328_12_gram25_run0Rows.map Grid.ofRows
private theorem box30328_12_gram25_run0_eq : (box30328_12_gram21_right.bind (run row30328Orientation.signs 19 0x70b5b075b073b3a0b073b3a2a372a072b052b271a0513270721071a5712072b5a1b5b2a5ba75)) = box30328_12_gram25_run0 := by decide +kernel

private theorem box30328_12_gram25_run : box30328_12_gram21_right.bind (run row30328Orientation.signs 19 0x70b5b075b073b3a0b073b3a2a372a072b052b271a0513270721071a5712072b5a1b5b2a5ba75) = box30328_12_gram25_run0 :=
  box30328_12_gram25_run0_eq

def box30328_12_gram25 : Tree 12 := .close 19 0x70b5b075b073b3a0b073b3a2a372a072b052b271a0513270721071a5712072b5a1b5b2a5ba75
private theorem box30328_12_gram25_checked : box30328_12_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram25_run (by decide +kernel)

def box30328_12_gram21 : Tree 12 := .split 2 0x80737230 5 7 (-184144349647361) box30328_12_gram22 box30328_12_gram25
private theorem box30328_12_gram21_checked : box30328_12_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram21_run box30328_12_gram21_left_eq box30328_12_gram21_right_eq box30328_12_gram22_checked box30328_12_gram25_checked

def box30328_12_gram17 : Tree 12 := .split 3 0xb052a0512150 0 7 (89861023753827) box30328_12_gram18 box30328_12_gram21
private theorem box30328_12_gram17_checked : box30328_12_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram17_run box30328_12_gram17_left_eq box30328_12_gram17_right_eq box30328_12_gram18_checked box30328_12_gram21_checked

private def box30328_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram16_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_12_gram26_run0 : Option (Grid 12) := box30328_12_gram26_run0Rows.map Grid.ofRows
private theorem box30328_12_gram26_run0_eq : (box30328_12_gram16_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_12_gram26_run0 := by decide +kernel

private theorem box30328_12_gram26_run : box30328_12_gram16_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_12_gram26_run0 :=
  box30328_12_gram26_run0_eq

private def box30328_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram26_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram26_left : Option (Grid 12) := box30328_12_gram26_leftRows.map Grid.ofRows
private theorem box30328_12_gram26_left_eq : splitChild? row30328Orientation.signs box30328_12_gram26_run0 0 0 0 7 (89861023753827) false = box30328_12_gram26_left := by decide +kernel

private def box30328_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram26_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram26_right : Option (Grid 12) := box30328_12_gram26_rightRows.map Grid.ofRows
private theorem box30328_12_gram26_right_eq : splitChild? row30328Orientation.signs box30328_12_gram26_run0 0 0 0 7 (89861023753827) true = box30328_12_gram26_right := by decide +kernel

private theorem box30328_12_gram27_run : box30328_12_gram26_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram26_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram26_left

private def box30328_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram26_left 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram27_left : Option (Grid 12) := box30328_12_gram27_leftRows.map Grid.ofRows
private theorem box30328_12_gram27_left_eq : splitChild? row30328Orientation.signs box30328_12_gram26_left 0 0 5 7 (-184144349647361) false = box30328_12_gram27_left := by decide +kernel

private def box30328_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram26_left 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram27_right : Option (Grid 12) := box30328_12_gram27_rightRows.map Grid.ofRows
private theorem box30328_12_gram27_right_eq : splitChild? row30328Orientation.signs box30328_12_gram26_left 0 0 5 7 (-184144349647361) true = box30328_12_gram27_right := by decide +kernel

private def box30328_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram27_left.bind (run row30328Orientation.signs 32 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70317021707120b31031b772b571a56072b052b271b071a051b3a0a370a120721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram28_run0 : Option (Grid 12) := box30328_12_gram28_run0Rows.map Grid.ofRows
private theorem box30328_12_gram28_run0_eq : (box30328_12_gram27_left.bind (run row30328Orientation.signs 32 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70317021707120b31031b772b571a56072b052b271b071a051b3a0a370a120721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75)) = box30328_12_gram28_run0 := by decide +kernel

private def box30328_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram28_run0.bind (run row30328Orientation.signs 32 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70))).map Grid.toRows)
private def box30328_12_gram28_run32 : Option (Grid 12) := box30328_12_gram28_run32Rows.map Grid.ofRows
private theorem box30328_12_gram28_run32_eq : (box30328_12_gram28_run0.bind (run row30328Orientation.signs 32 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70)) = box30328_12_gram28_run32 := by decide +kernel

private def box30328_12_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram28_run32.bind (run row30328Orientation.signs 6 0x719691767685918465838563))).map Grid.toRows)
private def box30328_12_gram28_run64 : Option (Grid 12) := box30328_12_gram28_run64Rows.map Grid.ofRows
private theorem box30328_12_gram28_run64_eq : (box30328_12_gram28_run32.bind (run row30328Orientation.signs 6 0x719691767685918465838563)) = box30328_12_gram28_run64 := by decide +kernel

private theorem box30328_12_gram28_run : box30328_12_gram27_left.bind (run row30328Orientation.signs 70 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70317021707120b31031b772b571a56072b052b271b071a051b3a0a370a120721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75) = box30328_12_gram28_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70317021707120b31031b772b571a56072b052b271b071a051b3a0a370a120721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75 box30328_12_gram28_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70 box30328_12_gram28_run32_eq (box30328_12_gram28_run64_eq))

def box30328_12_gram28 : Tree 12 := .close 70 0x719691767685918465838563865397a2987281728732653297a063b882b692a68653a25390a2a672a37263726172a072a6b065b05320b2107210321053b792a6a672a0726072b071a6b0ba70317021707120b31031b772b571a56072b052b271b071a051b3a0a370a120721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75
private theorem box30328_12_gram28_checked : box30328_12_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram28_run (by decide +kernel)

private def box30328_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram29_run0 : Option (Grid 12) := box30328_12_gram29_run0Rows.map Grid.ofRows
private theorem box30328_12_gram29_run0_eq : (box30328_12_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_12_gram29_run0 := by decide +kernel

private theorem box30328_12_gram29_run : box30328_12_gram27_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_12_gram29_run0 :=
  box30328_12_gram29_run0_eq

def box30328_12_gram29 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_12_gram29_checked : box30328_12_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram29_run (by decide +kernel)

def box30328_12_gram27 : Tree 12 := .split 0 0x0 5 7 (-184144349647361) box30328_12_gram28 box30328_12_gram29
private theorem box30328_12_gram27_checked : box30328_12_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram27_run box30328_12_gram27_left_eq box30328_12_gram27_right_eq box30328_12_gram28_checked box30328_12_gram29_checked

private def box30328_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram26_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_12_gram30_run0 : Option (Grid 12) := box30328_12_gram30_run0Rows.map Grid.ofRows
private theorem box30328_12_gram30_run0_eq : (box30328_12_gram26_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_12_gram30_run0 := by decide +kernel

private theorem box30328_12_gram30_run : box30328_12_gram26_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_12_gram30_run0 :=
  box30328_12_gram30_run0_eq

private def box30328_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram30_run0 0 0 5 7 (-184144349647361) false).map Grid.toRows)
private def box30328_12_gram30_left : Option (Grid 12) := box30328_12_gram30_leftRows.map Grid.ofRows
private theorem box30328_12_gram30_left_eq : splitChild? row30328Orientation.signs box30328_12_gram30_run0 0 0 5 7 (-184144349647361) false = box30328_12_gram30_left := by decide +kernel

private def box30328_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram30_run0 0 0 5 7 (-184144349647361) true).map Grid.toRows)
private def box30328_12_gram30_right : Option (Grid 12) := box30328_12_gram30_rightRows.map Grid.ofRows
private theorem box30328_12_gram30_right_eq : splitChild? row30328Orientation.signs box30328_12_gram30_run0 0 0 5 7 (-184144349647361) true = box30328_12_gram30_right := by decide +kernel

private def box30328_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram30_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram31_run0 : Option (Grid 12) := box30328_12_gram31_run0Rows.map Grid.ofRows
private theorem box30328_12_gram31_run0_eq : (box30328_12_gram30_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75)) = box30328_12_gram31_run0 := by decide +kernel

private theorem box30328_12_gram31_run : box30328_12_gram30_left.bind (run row30328Orientation.signs 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75) = box30328_12_gram31_run0 :=
  box30328_12_gram31_run0_eq

private def box30328_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram31_run0 0 0 0 5 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram31_left : Option (Grid 12) := box30328_12_gram31_leftRows.map Grid.ofRows
private theorem box30328_12_gram31_left_eq : splitChild? row30328Orientation.signs box30328_12_gram31_run0 0 0 0 5 (101493843031802) false = box30328_12_gram31_left := by decide +kernel

private def box30328_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram31_run0 0 0 0 5 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram31_right : Option (Grid 12) := box30328_12_gram31_rightRows.map Grid.ofRows
private theorem box30328_12_gram31_right_eq : splitChild? row30328Orientation.signs box30328_12_gram31_run0 0 0 0 5 (101493843031802) true = box30328_12_gram31_right := by decide +kernel

private def box30328_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram31_left.bind (run row30328Orientation.signs 32 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a0726072a051a1b0321031b772b5b073a072b3a0b250712072b5b073a372a072b052b3a03270b2107210b073a372a072b3a0a3703270712031207210b052a0512150))).map Grid.toRows)
private def box30328_12_gram32_run0 : Option (Grid 12) := box30328_12_gram32_run0Rows.map Grid.ofRows
private theorem box30328_12_gram32_run0_eq : (box30328_12_gram31_left.bind (run row30328Orientation.signs 32 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a0726072a051a1b0321031b772b5b073a072b3a0b250712072b5b073a372a072b052b3a03270b2107210b073a372a072b3a0a3703270712031207210b052a0512150)) = box30328_12_gram32_run0 := by decide +kernel

private def box30328_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram32_run0.bind (run row30328Orientation.signs 32 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a072))).map Grid.toRows)
private def box30328_12_gram32_run32 : Option (Grid 12) := box30328_12_gram32_run32Rows.map Grid.ofRows
private theorem box30328_12_gram32_run32_eq : (box30328_12_gram32_run0.bind (run row30328Orientation.signs 32 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a072)) = box30328_12_gram32_run32 := by decide +kernel

private def box30328_12_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram32_run32.bind (run row30328Orientation.signs 14 0x806386538053605363825382867285626352805260528532321063b8))).map Grid.toRows)
private def box30328_12_gram32_run64 : Option (Grid 12) := box30328_12_gram32_run64Rows.map Grid.ofRows
private theorem box30328_12_gram32_run64_eq : (box30328_12_gram32_run32.bind (run row30328Orientation.signs 14 0x806386538053605363825382867285626352805260528532321063b8)) = box30328_12_gram32_run64 := by decide +kernel

private theorem box30328_12_gram32_run : box30328_12_gram31_left.bind (run row30328Orientation.signs 78 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a0726072a051a1b0321031b772b5b073a072b3a0b250712072b5b073a372a072b052b3a03270b2107210b073a372a072b3a0a3703270712031207210b052a0512150) = box30328_12_gram32_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a0726072a051a1b0321031b772b5b073a072b3a0b250712072b5b073a372a072b052b3a03270b2107210b073a372a072b3a0a3703270712031207210b052a0512150 box30328_12_gram32_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a072 box30328_12_gram32_run32_eq (box30328_12_gram32_run64_eq))

def box30328_12_gram32 : Tree 12 := .close 78 0x806386538053605363825382867285626352805260528532321063b882766583875386538253637287b065b086503150823053203120321053b772b5b073805365b2b250315053203120b310321053b731b771a5b073b3a0a372a0726072a051a1b0321031b772b5b073a072b3a0b250712072b5b073a372a072b052b3a03270b2107210b073a372a072b3a0a3703270712031207210b052a0512150
private theorem box30328_12_gram32_checked : box30328_12_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram32_run (by decide +kernel)

private def box30328_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram31_right.bind (run row30328Orientation.signs 32 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150))).map Grid.toRows)
private def box30328_12_gram33_run0 : Option (Grid 12) := box30328_12_gram33_run0Rows.map Grid.ofRows
private theorem box30328_12_gram33_run0_eq : (box30328_12_gram31_right.bind (run row30328Orientation.signs 32 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150)) = box30328_12_gram33_run0 := by decide +kernel

private def box30328_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram33_run0.bind (run row30328Orientation.signs 32 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0))).map Grid.toRows)
private def box30328_12_gram33_run32 : Option (Grid 12) := box30328_12_gram33_run32Rows.map Grid.ofRows
private theorem box30328_12_gram33_run32_eq : (box30328_12_gram33_run0.bind (run row30328Orientation.signs 32 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0)) = box30328_12_gram33_run32 := by decide +kernel

private def box30328_12_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram33_run32.bind (run row30328Orientation.signs 19 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a6))).map Grid.toRows)
private def box30328_12_gram33_run64 : Option (Grid 12) := box30328_12_gram33_run64Rows.map Grid.ofRows
private theorem box30328_12_gram33_run64_eq : (box30328_12_gram33_run32.bind (run row30328Orientation.signs 19 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a6)) = box30328_12_gram33_run64 := by decide +kernel

private theorem box30328_12_gram33_run : box30328_12_gram31_right.bind (run row30328Orientation.signs 83 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150) = box30328_12_gram33_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150 box30328_12_gram33_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0 box30328_12_gram33_run32_eq (box30328_12_gram33_run64_eq))

private def box30328_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram33_run64 0 0 0 7 (101493843031802) false).map Grid.toRows)
private def box30328_12_gram33_left : Option (Grid 12) := box30328_12_gram33_leftRows.map Grid.ofRows
private theorem box30328_12_gram33_left_eq : splitChild? row30328Orientation.signs box30328_12_gram33_run64 0 0 0 7 (101493843031802) false = box30328_12_gram33_left := by decide +kernel

private def box30328_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram33_run64 0 0 0 7 (101493843031802) true).map Grid.toRows)
private def box30328_12_gram33_right : Option (Grid 12) := box30328_12_gram33_rightRows.map Grid.ofRows
private theorem box30328_12_gram33_right_eq : splitChild? row30328Orientation.signs box30328_12_gram33_run64 0 0 0 7 (101493843031802) true = box30328_12_gram33_right := by decide +kernel

private def box30328_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram33_left.bind (run row30328Orientation.signs 14 0xa296928442a3825343829872a37287628732a6328532423131707210))).map Grid.toRows)
private def box30328_12_gram34_run0 : Option (Grid 12) := box30328_12_gram34_run0Rows.map Grid.ofRows
private theorem box30328_12_gram34_run0_eq : (box30328_12_gram33_left.bind (run row30328Orientation.signs 14 0xa296928442a3825343829872a37287628732a6328532423131707210)) = box30328_12_gram34_run0 := by decide +kernel

private theorem box30328_12_gram34_run : box30328_12_gram33_left.bind (run row30328Orientation.signs 14 0xa296928442a3825343829872a37287628732a6328532423131707210) = box30328_12_gram34_run0 :=
  box30328_12_gram34_run0_eq

def box30328_12_gram34 : Tree 12 := .close 14 0xa296928442a3825343829872a37287628732a6328532423131707210
private theorem box30328_12_gram34_checked : box30328_12_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram34_run (by decide +kernel)

private def box30328_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram33_right.bind (run row30328Orientation.signs 7 0x8763867263728762873276327230))).map Grid.toRows)
private def box30328_12_gram35_run0 : Option (Grid 12) := box30328_12_gram35_run0Rows.map Grid.ofRows
private theorem box30328_12_gram35_run0_eq : (box30328_12_gram33_right.bind (run row30328Orientation.signs 7 0x8763867263728762873276327230)) = box30328_12_gram35_run0 := by decide +kernel

private theorem box30328_12_gram35_run : box30328_12_gram33_right.bind (run row30328Orientation.signs 7 0x8763867263728762873276327230) = box30328_12_gram35_run0 :=
  box30328_12_gram35_run0_eq

def box30328_12_gram35 : Tree 12 := .close 7 0x8763867263728762873276327230
private theorem box30328_12_gram35_checked : box30328_12_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram35_run (by decide +kernel)

def box30328_12_gram33 : Tree 12 := .split 83 0x63b882b6865365b063b8867397a28732603287b3a2538253a3726372b35253204210321092a672b54031b250315082305320321043b853b731b7b073b370b31031b771a5b073a17271b0b3a0b073a672a372a051b3a0321031b772b571a5a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b250b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150 0 7 (101493843031802) box30328_12_gram34 box30328_12_gram35
private theorem box30328_12_gram33_checked : box30328_12_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram33_run box30328_12_gram33_left_eq box30328_12_gram33_right_eq box30328_12_gram34_checked box30328_12_gram35_checked

def box30328_12_gram31 : Tree 12 := .split 10 0xb073b3a771a5a372a072327072b5a1b5b2a5ba75 0 5 (101493843031802) box30328_12_gram32 box30328_12_gram33
private theorem box30328_12_gram31_checked : box30328_12_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram31_run box30328_12_gram31_left_eq box30328_12_gram31_right_eq box30328_12_gram32_checked box30328_12_gram33_checked

private def box30328_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram30_right.bind (run row30328Orientation.signs 32 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0a1207120b21072b5a372a072b052b07132707120b210721072b571a5b073a051b3a0a120b210b073b3a2a372a0723270721071a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram36_run0 : Option (Grid 12) := box30328_12_gram36_run0Rows.map Grid.ofRows
private theorem box30328_12_gram36_run0_eq : (box30328_12_gram30_right.bind (run row30328Orientation.signs 32 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0a1207120b21072b5a372a072b052b07132707120b210721072b571a5b073a051b3a0a120b210b073b3a2a372a0723270721071a5b052a05172b5a1b5b2a5ba75)) = box30328_12_gram36_run0 := by decide +kernel

private def box30328_12_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram36_run0.bind (run row30328Orientation.signs 27 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0))).map Grid.toRows)
private def box30328_12_gram36_run32 : Option (Grid 12) := box30328_12_gram36_run32Rows.map Grid.ofRows
private theorem box30328_12_gram36_run32_eq : (box30328_12_gram36_run0.bind (run row30328Orientation.signs 27 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0)) = box30328_12_gram36_run32 := by decide +kernel

private theorem box30328_12_gram36_run : box30328_12_gram30_right.bind (run row30328Orientation.signs 59 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0a1207120b21072b5a372a072b052b07132707120b210721072b571a5b073a051b3a0a120b210b073b3a2a372a0723270721071a5b052a05172b5a1b5b2a5ba75) = box30328_12_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0a1207120b21072b5a372a072b052b07132707120b210721072b571a5b073a051b3a0a120b210b073b3a2a372a0723270721071a5b052a05172b5a1b5b2a5ba75 box30328_12_gram36_run0_eq (box30328_12_gram36_run32_eq)

def box30328_12_gram36 : Tree 12 := .close 59 0x82656583857382736372876287b086b065b0865053203210b07382538053657260723150823053207210321053b731b772b571a5b3a0a1207120b21072b5a372a072b052b07132707120b210721072b571a5b073a051b3a0a120b210b073b3a2a372a0723270721071a5b052a05172b5a1b5b2a5ba75
private theorem box30328_12_gram36_checked : box30328_12_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram36_run (by decide +kernel)

def box30328_12_gram30 : Tree 12 := .split 2 0x80737230 5 7 (-184144349647361) box30328_12_gram31 box30328_12_gram36
private theorem box30328_12_gram30_checked : box30328_12_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram30_run box30328_12_gram30_left_eq box30328_12_gram30_right_eq box30328_12_gram31_checked box30328_12_gram36_checked

def box30328_12_gram26 : Tree 12 := .split 2 0x31202150 0 7 (89861023753827) box30328_12_gram27 box30328_12_gram30
private theorem box30328_12_gram26_checked : box30328_12_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram26_run box30328_12_gram26_left_eq box30328_12_gram26_right_eq box30328_12_gram27_checked box30328_12_gram30_checked

def box30328_12_gram16 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (89861023753827) box30328_12_gram17 box30328_12_gram26
private theorem box30328_12_gram16_checked : box30328_12_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram16_run box30328_12_gram16_left_eq box30328_12_gram16_right_eq box30328_12_gram17_checked box30328_12_gram26_checked

private def box30328_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_12_gram37_run0 : Option (Grid 12) := box30328_12_gram37_run0Rows.map Grid.ofRows
private theorem box30328_12_gram37_run0_eq : (box30328_12_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_12_gram37_run0 := by decide +kernel

private theorem box30328_12_gram37_run : box30328_12_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_12_gram37_run0 :=
  box30328_12_gram37_run0_eq

private def box30328_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram37_run0 0 0 0 5 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram37_left : Option (Grid 12) := box30328_12_gram37_leftRows.map Grid.ofRows
private theorem box30328_12_gram37_left_eq : splitChild? row30328Orientation.signs box30328_12_gram37_run0 0 0 0 5 (89861023753827) false = box30328_12_gram37_left := by decide +kernel

private def box30328_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram37_run0 0 0 0 5 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram37_right : Option (Grid 12) := box30328_12_gram37_rightRows.map Grid.ofRows
private theorem box30328_12_gram37_right_eq : splitChild? row30328Orientation.signs box30328_12_gram37_run0 0 0 0 5 (89861023753827) true = box30328_12_gram37_right := by decide +kernel

private def box30328_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram37_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_12_gram38_run0 : Option (Grid 12) := box30328_12_gram38_run0Rows.map Grid.ofRows
private theorem box30328_12_gram38_run0_eq : (box30328_12_gram37_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_12_gram38_run0 := by decide +kernel

private theorem box30328_12_gram38_run : box30328_12_gram37_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_12_gram38_run0 :=
  box30328_12_gram38_run0_eq

private def box30328_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram38_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram38_left : Option (Grid 12) := box30328_12_gram38_leftRows.map Grid.ofRows
private theorem box30328_12_gram38_left_eq : splitChild? row30328Orientation.signs box30328_12_gram38_run0 0 0 0 7 (89861023753827) false = box30328_12_gram38_left := by decide +kernel

private def box30328_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram38_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram38_right : Option (Grid 12) := box30328_12_gram38_rightRows.map Grid.ofRows
private theorem box30328_12_gram38_right_eq : splitChild? row30328Orientation.signs box30328_12_gram38_run0 0 0 0 7 (89861023753827) true = box30328_12_gram38_right := by decide +kernel

private def box30328_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram38_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_12_gram39_run0 : Option (Grid 12) := box30328_12_gram39_run0Rows.map Grid.ofRows
private theorem box30328_12_gram39_run0_eq : (box30328_12_gram38_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_12_gram39_run0 := by decide +kernel

private theorem box30328_12_gram39_run : box30328_12_gram38_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_12_gram39_run0 :=
  box30328_12_gram39_run0_eq

def box30328_12_gram39 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_12_gram39_checked : box30328_12_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram39_run (by decide +kernel)

private def box30328_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram38_right.bind (run row30328Orientation.signs 31 0x7652725165707120721071a5607271207210a1b771a572a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230))).map Grid.toRows)
private def box30328_12_gram40_run0 : Option (Grid 12) := box30328_12_gram40_run0Rows.map Grid.ofRows
private theorem box30328_12_gram40_run0_eq : (box30328_12_gram38_right.bind (run row30328Orientation.signs 31 0x7652725165707120721071a5607271207210a1b771a572a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230)) = box30328_12_gram40_run0 := by decide +kernel

private theorem box30328_12_gram40_run : box30328_12_gram38_right.bind (run row30328Orientation.signs 31 0x7652725165707120721071a5607271207210a1b771a572a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230) = box30328_12_gram40_run0 :=
  box30328_12_gram40_run0_eq

def box30328_12_gram40 : Tree 12 := .close 31 0x7652725165707120721071a5607271207210a1b771a572a07120a1b771a5a072a05172a07120a1b771a5a07272a07120a1b7a07272a07120a07272507230
private theorem box30328_12_gram40_checked : box30328_12_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram40_run (by decide +kernel)

def box30328_12_gram38 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (89861023753827) box30328_12_gram39 box30328_12_gram40
private theorem box30328_12_gram38_checked : box30328_12_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram38_run box30328_12_gram38_left_eq box30328_12_gram38_right_eq box30328_12_gram39_checked box30328_12_gram40_checked

private def box30328_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram37_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_12_gram41_run0 : Option (Grid 12) := box30328_12_gram41_run0Rows.map Grid.ofRows
private theorem box30328_12_gram41_run0_eq : (box30328_12_gram37_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_12_gram41_run0 := by decide +kernel

private theorem box30328_12_gram41_run : box30328_12_gram37_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_12_gram41_run0 :=
  box30328_12_gram41_run0_eq

private def box30328_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram41_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram41_left : Option (Grid 12) := box30328_12_gram41_leftRows.map Grid.ofRows
private theorem box30328_12_gram41_left_eq : splitChild? row30328Orientation.signs box30328_12_gram41_run0 0 0 0 7 (89861023753827) false = box30328_12_gram41_left := by decide +kernel

private def box30328_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram41_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram41_right : Option (Grid 12) := box30328_12_gram41_rightRows.map Grid.ofRows
private theorem box30328_12_gram41_right_eq : splitChild? row30328Orientation.signs box30328_12_gram41_run0 0 0 0 7 (89861023753827) true = box30328_12_gram41_right := by decide +kernel

private theorem box30328_12_gram42_run : box30328_12_gram41_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram41_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram41_left

private def box30328_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram41_left 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram42_left : Option (Grid 12) := box30328_12_gram42_leftRows.map Grid.ofRows
private theorem box30328_12_gram42_left_eq : splitChild? row30328Orientation.signs box30328_12_gram41_left 0 0 5 7 (-140054615874931) false = box30328_12_gram42_left := by decide +kernel

private def box30328_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram41_left 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram42_right : Option (Grid 12) := box30328_12_gram42_rightRows.map Grid.ofRows
private theorem box30328_12_gram42_right_eq : splitChild? row30328Orientation.signs box30328_12_gram41_left 0 0 5 7 (-140054615874931) true = box30328_12_gram42_right := by decide +kernel

private def box30328_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram42_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram43_run0 : Option (Grid 12) := box30328_12_gram43_run0Rows.map Grid.ofRows
private theorem box30328_12_gram43_run0_eq : (box30328_12_gram42_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_12_gram43_run0 := by decide +kernel

private theorem box30328_12_gram43_run : box30328_12_gram42_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_12_gram43_run0 :=
  box30328_12_gram43_run0_eq

def box30328_12_gram43 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_12_gram43_checked : box30328_12_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram43_run (by decide +kernel)

private def box30328_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram42_right.bind (run row30328Orientation.signs 14 0x6075657260727251705172a07150712065a772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram44_run0 : Option (Grid 12) := box30328_12_gram44_run0Rows.map Grid.ofRows
private theorem box30328_12_gram44_run0_eq : (box30328_12_gram42_right.bind (run row30328Orientation.signs 14 0x6075657260727251705172a07150712065a772b5a0b5b2a571a5ba75)) = box30328_12_gram44_run0 := by decide +kernel

private theorem box30328_12_gram44_run : box30328_12_gram42_right.bind (run row30328Orientation.signs 14 0x6075657260727251705172a07150712065a772b5a0b5b2a571a5ba75) = box30328_12_gram44_run0 :=
  box30328_12_gram44_run0_eq

def box30328_12_gram44 : Tree 12 := .close 14 0x6075657260727251705172a07150712065a772b5a0b5b2a571a5ba75
private theorem box30328_12_gram44_checked : box30328_12_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram44_run (by decide +kernel)

def box30328_12_gram42 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram43 box30328_12_gram44
private theorem box30328_12_gram42_checked : box30328_12_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram42_run box30328_12_gram42_left_eq box30328_12_gram42_right_eq box30328_12_gram43_checked box30328_12_gram44_checked

private def box30328_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram41_right.bind (run row30328Orientation.signs 32 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a072b052a051b210a1b7b0a7b052a0517120b210a1b7b0a771a572a07120a05172a0a1b771a5a051a1b77120a07272507230))).map Grid.toRows)
private def box30328_12_gram45_run0 : Option (Grid 12) := box30328_12_gram45_run0Rows.map Grid.ofRows
private theorem box30328_12_gram45_run0_eq : (box30328_12_gram41_right.bind (run row30328Orientation.signs 32 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a072b052a051b210a1b7b0a7b052a0517120b210a1b7b0a771a572a07120a05172a0a1b771a5a051a1b77120a07272507230)) = box30328_12_gram45_run0 := by decide +kernel

private def box30328_12_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram45_run0.bind (run row30328Orientation.signs 25 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7))).map Grid.toRows)
private def box30328_12_gram45_run32 : Option (Grid 12) := box30328_12_gram45_run32Rows.map Grid.ofRows
private theorem box30328_12_gram45_run32_eq : (box30328_12_gram45_run0.bind (run row30328Orientation.signs 25 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7)) = box30328_12_gram45_run32 := by decide +kernel

private theorem box30328_12_gram45_run : box30328_12_gram41_right.bind (run row30328Orientation.signs 57 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a072b052a051b210a1b7b0a7b052a0517120b210a1b7b0a771a572a07120a05172a0a1b771a5a051a1b77120a07272507230) = box30328_12_gram45_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a072b052a051b210a1b7b0a7b052a0517120b210a1b7b0a771a572a07120a05172a0a1b771a5a051a1b77120a07272507230 box30328_12_gram45_run0_eq (box30328_12_gram45_run32_eq)

def box30328_12_gram45 : Tree 12 := .close 57 0x70a5a075a0725072a05175b07210a1b7b0a772b571a5ba75a05175a0a1207120b210a0b7b0a772b5b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a072b052a051b210a1b7b0a7b052a0517120b210a1b7b0a771a572a07120a05172a0a1b771a5a051a1b77120a07272507230
private theorem box30328_12_gram45_checked : box30328_12_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram41_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram45_run (by decide +kernel)

def box30328_12_gram41 : Tree 12 := .split 1 0x2150 0 7 (89861023753827) box30328_12_gram42 box30328_12_gram45
private theorem box30328_12_gram41_checked : box30328_12_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram41_run box30328_12_gram41_left_eq box30328_12_gram41_right_eq box30328_12_gram42_checked box30328_12_gram45_checked

def box30328_12_gram37 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (89861023753827) box30328_12_gram38 box30328_12_gram41
private theorem box30328_12_gram37_checked : box30328_12_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram37_run box30328_12_gram37_left_eq box30328_12_gram37_right_eq box30328_12_gram38_checked box30328_12_gram41_checked

def box30328_12_gram15 : Tree 12 := .split 0 0x0 5 7 (-162099482761146) box30328_12_gram16 box30328_12_gram37
private theorem box30328_12_gram15_checked : box30328_12_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram15_run box30328_12_gram15_left_eq box30328_12_gram15_right_eq box30328_12_gram16_checked box30328_12_gram37_checked

def box30328_12_gram11 : Tree 12 := .split 2 0xa0522150 0 7 (66595385197877) box30328_12_gram12 box30328_12_gram15
theorem box30328_12_gram11_checked : box30328_12_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram11_run box30328_12_gram11_left_eq box30328_12_gram11_right_eq box30328_12_gram12_checked box30328_12_gram15_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
