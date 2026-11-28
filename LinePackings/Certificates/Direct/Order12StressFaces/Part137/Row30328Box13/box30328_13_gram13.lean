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
private def box30328_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_13_gram13_run0 : Option (Grid 12) := box30328_13_gram13_run0Rows.map Grid.ofRows
private theorem box30328_13_gram13_run0_eq : (box30328_13_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_13_gram13_run0 := by decide +kernel

private theorem box30328_13_gram13_run : box30328_13_gram3_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_13_gram13_run0 :=
  box30328_13_gram13_run0_eq

private def box30328_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram13_run0 0 0 0 7 (67047317874557) false).map Grid.toRows)
private def box30328_13_gram13_left : Option (Grid 12) := box30328_13_gram13_leftRows.map Grid.ofRows
private theorem box30328_13_gram13_left_eq : splitChild? row30328Orientation.signs box30328_13_gram13_run0 0 0 0 7 (67047317874557) false = box30328_13_gram13_left := by decide +kernel

private def box30328_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram13_run0 0 0 0 7 (67047317874557) true).map Grid.toRows)
private def box30328_13_gram13_right : Option (Grid 12) := box30328_13_gram13_rightRows.map Grid.ofRows
private theorem box30328_13_gram13_right_eq : splitChild? row30328Orientation.signs box30328_13_gram13_run0 0 0 0 7 (67047317874557) true = box30328_13_gram13_right := by decide +kernel

private def box30328_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_13_gram14_run0 : Option (Grid 12) := box30328_13_gram14_run0Rows.map Grid.ofRows
private theorem box30328_13_gram14_run0_eq : (box30328_13_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_13_gram14_run0 := by decide +kernel

private theorem box30328_13_gram14_run : box30328_13_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_13_gram14_run0 :=
  box30328_13_gram14_run0_eq

private def box30328_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram14_run0 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram14_left : Option (Grid 12) := box30328_13_gram14_leftRows.map Grid.ofRows
private theorem box30328_13_gram14_left_eq : splitChild? row30328Orientation.signs box30328_13_gram14_run0 0 0 5 7 (-162498837854569) false = box30328_13_gram14_left := by decide +kernel

private def box30328_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram14_run0 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram14_right : Option (Grid 12) := box30328_13_gram14_rightRows.map Grid.ofRows
private theorem box30328_13_gram14_right_eq : splitChild? row30328Orientation.signs box30328_13_gram14_run0 0 0 5 7 (-162498837854569) true = box30328_13_gram14_right := by decide +kernel

private def box30328_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram14_left.bind (run row30328Orientation.signs 24 0x70a5a075a072a05175a0721050a772b5b2a571a570a5a051ba70a120a07272a0a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_13_gram15_run0 : Option (Grid 12) := box30328_13_gram15_run0Rows.map Grid.ofRows
private theorem box30328_13_gram15_run0_eq : (box30328_13_gram14_left.bind (run row30328Orientation.signs 24 0x70a5a075a072a05175a0721050a772b5b2a571a570a5a051ba70a120a07272a0a072b052a05172b5a1b5b2a572a5ba75)) = box30328_13_gram15_run0 := by decide +kernel

private theorem box30328_13_gram15_run : box30328_13_gram14_left.bind (run row30328Orientation.signs 24 0x70a5a075a072a05175a0721050a772b5b2a571a570a5a051ba70a120a07272a0a072b052a05172b5a1b5b2a572a5ba75) = box30328_13_gram15_run0 :=
  box30328_13_gram15_run0_eq

def box30328_13_gram15 : Tree 12 := .close 24 0x70a5a075a072a05175a0721050a772b5b2a571a570a5a051ba70a120a07272a0a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_13_gram15_checked : box30328_13_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram15_run (by decide +kernel)

private def box30328_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram14_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram16_run0 : Option (Grid 12) := box30328_13_gram16_run0Rows.map Grid.ofRows
private theorem box30328_13_gram16_run0_eq : (box30328_13_gram14_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75)) = box30328_13_gram16_run0 := by decide +kernel

private theorem box30328_13_gram16_run : box30328_13_gram14_right.bind (run row30328Orientation.signs 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75) = box30328_13_gram16_run0 :=
  box30328_13_gram16_run0_eq

def box30328_13_gram16 : Tree 12 := .close 14 0x70b5b075b052b210b0a7a072b05272a0b210b0a772b5a0b5b2a5ba75
private theorem box30328_13_gram16_checked : box30328_13_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram16_run (by decide +kernel)

def box30328_13_gram14 : Tree 12 := .split 1 0xb073 5 7 (-162498837854569) box30328_13_gram15 box30328_13_gram16
private theorem box30328_13_gram14_checked : box30328_13_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram14_run box30328_13_gram14_left_eq box30328_13_gram14_right_eq box30328_13_gram15_checked box30328_13_gram16_checked

private theorem box30328_13_gram17_run : box30328_13_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram13_right

private def box30328_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram13_right 0 0 5 7 (-162498837854569) false).map Grid.toRows)
private def box30328_13_gram17_left : Option (Grid 12) := box30328_13_gram17_leftRows.map Grid.ofRows
private theorem box30328_13_gram17_left_eq : splitChild? row30328Orientation.signs box30328_13_gram13_right 0 0 5 7 (-162498837854569) false = box30328_13_gram17_left := by decide +kernel

private def box30328_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram13_right 0 0 5 7 (-162498837854569) true).map Grid.toRows)
private def box30328_13_gram17_right : Option (Grid 12) := box30328_13_gram17_rightRows.map Grid.ofRows
private theorem box30328_13_gram17_right_eq : splitChild? row30328Orientation.signs box30328_13_gram13_right 0 0 5 7 (-162498837854569) true = box30328_13_gram17_right := by decide +kernel

private def box30328_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram18_run0 : Option (Grid 12) := box30328_13_gram18_run0Rows.map Grid.ofRows
private theorem box30328_13_gram18_run0_eq : (box30328_13_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_13_gram18_run0 := by decide +kernel

private theorem box30328_13_gram18_run : box30328_13_gram17_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_13_gram18_run0 :=
  box30328_13_gram18_run0_eq

private def box30328_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram18_run0 0 0 0 5 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram18_left : Option (Grid 12) := box30328_13_gram18_leftRows.map Grid.ofRows
private theorem box30328_13_gram18_left_eq : splitChild? row30328Orientation.signs box30328_13_gram18_run0 0 0 0 5 (90268420643304) false = box30328_13_gram18_left := by decide +kernel

private def box30328_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram18_run0 0 0 0 5 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram18_right : Option (Grid 12) := box30328_13_gram18_rightRows.map Grid.ofRows
private theorem box30328_13_gram18_right_eq : splitChild? row30328Orientation.signs box30328_13_gram18_run0 0 0 0 5 (90268420643304) true = box30328_13_gram18_right := by decide +kernel

private def box30328_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150))).map Grid.toRows)
private def box30328_13_gram19_run0 : Option (Grid 12) := box30328_13_gram19_run0Rows.map Grid.ofRows
private theorem box30328_13_gram19_run0_eq : (box30328_13_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150)) = box30328_13_gram19_run0 := by decide +kernel

private theorem box30328_13_gram19_run : box30328_13_gram18_left.bind (run row30328Orientation.signs 3 0xb052a0512150) = box30328_13_gram19_run0 :=
  box30328_13_gram19_run0_eq

private def box30328_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram19_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram19_left : Option (Grid 12) := box30328_13_gram19_leftRows.map Grid.ofRows
private theorem box30328_13_gram19_left_eq : splitChild? row30328Orientation.signs box30328_13_gram19_run0 0 0 0 7 (90268420643304) false = box30328_13_gram19_left := by decide +kernel

private def box30328_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram19_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram19_right : Option (Grid 12) := box30328_13_gram19_rightRows.map Grid.ofRows
private theorem box30328_13_gram19_right_eq : splitChild? row30328Orientation.signs box30328_13_gram19_run0 0 0 0 7 (90268420643304) true = box30328_13_gram19_right := by decide +kernel

private theorem box30328_13_gram20_run : box30328_13_gram19_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram19_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram19_left

private def box30328_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram19_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram20_left : Option (Grid 12) := box30328_13_gram20_leftRows.map Grid.ofRows
private theorem box30328_13_gram20_left_eq : splitChild? row30328Orientation.signs box30328_13_gram19_left 0 0 5 7 (-184436386170806) false = box30328_13_gram20_left := by decide +kernel

private def box30328_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram19_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram20_right : Option (Grid 12) := box30328_13_gram20_rightRows.map Grid.ofRows
private theorem box30328_13_gram20_right_eq : splitChild? row30328Orientation.signs box30328_13_gram19_left 0 0 5 7 (-184436386170806) true = box30328_13_gram20_right := by decide +kernel

private def box30328_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram20_left.bind (run row30328Orientation.signs 11 0xa075a072a051a120721071a5a07272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram21_run0 : Option (Grid 12) := box30328_13_gram21_run0Rows.map Grid.ofRows
private theorem box30328_13_gram21_run0_eq : (box30328_13_gram20_left.bind (run row30328Orientation.signs 11 0xa075a072a051a120721071a5a07272b5a1b5b2a5ba75)) = box30328_13_gram21_run0 := by decide +kernel

private theorem box30328_13_gram21_run : box30328_13_gram20_left.bind (run row30328Orientation.signs 11 0xa075a072a051a120721071a5a07272b5a1b5b2a5ba75) = box30328_13_gram21_run0 :=
  box30328_13_gram21_run0_eq

def box30328_13_gram21 : Tree 12 := .close 11 0xa075a072a051a120721071a5a07272b5a1b5b2a5ba75
private theorem box30328_13_gram21_checked : box30328_13_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram21_run (by decide +kernel)

private def box30328_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_13_gram22_run0 : Option (Grid 12) := box30328_13_gram22_run0Rows.map Grid.ofRows
private theorem box30328_13_gram22_run0_eq : (box30328_13_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_13_gram22_run0 := by decide +kernel

private theorem box30328_13_gram22_run : box30328_13_gram20_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_13_gram22_run0 :=
  box30328_13_gram22_run0_eq

def box30328_13_gram22 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_13_gram22_checked : box30328_13_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram22_run (by decide +kernel)

def box30328_13_gram20 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram21 box30328_13_gram22
private theorem box30328_13_gram20_checked : box30328_13_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram20_run box30328_13_gram20_left_eq box30328_13_gram20_right_eq box30328_13_gram21_checked box30328_13_gram22_checked

private def box30328_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram19_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_13_gram23_run0 : Option (Grid 12) := box30328_13_gram23_run0Rows.map Grid.ofRows
private theorem box30328_13_gram23_run0_eq : (box30328_13_gram19_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_13_gram23_run0 := by decide +kernel

private theorem box30328_13_gram23_run : box30328_13_gram19_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_13_gram23_run0 :=
  box30328_13_gram23_run0_eq

private def box30328_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram23_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram23_left : Option (Grid 12) := box30328_13_gram23_leftRows.map Grid.ofRows
private theorem box30328_13_gram23_left_eq : splitChild? row30328Orientation.signs box30328_13_gram23_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram23_left := by decide +kernel

private def box30328_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram23_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram23_right : Option (Grid 12) := box30328_13_gram23_rightRows.map Grid.ofRows
private theorem box30328_13_gram23_right_eq : splitChild? row30328Orientation.signs box30328_13_gram23_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram23_right := by decide +kernel

private def box30328_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram23_left.bind (run row30328Orientation.signs 10 0x7120312071a5b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram24_run0 : Option (Grid 12) := box30328_13_gram24_run0Rows.map Grid.ofRows
private theorem box30328_13_gram24_run0_eq : (box30328_13_gram23_left.bind (run row30328Orientation.signs 10 0x7120312071a5b052a051327072b5a1b5b2a5ba75)) = box30328_13_gram24_run0 := by decide +kernel

private theorem box30328_13_gram24_run : box30328_13_gram23_left.bind (run row30328Orientation.signs 10 0x7120312071a5b052a051327072b5a1b5b2a5ba75) = box30328_13_gram24_run0 :=
  box30328_13_gram24_run0_eq

private def box30328_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram24_run0 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram24_left : Option (Grid 12) := box30328_13_gram24_leftRows.map Grid.ofRows
private theorem box30328_13_gram24_left_eq : splitChild? row30328Orientation.signs box30328_13_gram24_run0 0 0 0 7 (101878972027678) false = box30328_13_gram24_left := by decide +kernel

private def box30328_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram24_run0 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram24_right : Option (Grid 12) := box30328_13_gram24_rightRows.map Grid.ofRows
private theorem box30328_13_gram24_right_eq : splitChild? row30328Orientation.signs box30328_13_gram24_run0 0 0 0 7 (101878972027678) true = box30328_13_gram24_right := by decide +kernel

private def box30328_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram24_left.bind (run row30328Orientation.signs 32 0x50a7a075a0535071713053203120321053b750b771a5b073a372b052b37031702170a1203120b310b2107210321031b771a5b073b3a2a372a172a072327071207210))).map Grid.toRows)
private def box30328_13_gram25_run0 : Option (Grid 12) := box30328_13_gram25_run0Rows.map Grid.ofRows
private theorem box30328_13_gram25_run0_eq : (box30328_13_gram24_left.bind (run row30328Orientation.signs 32 0x50a7a075a0535071713053203120321053b750b771a5b073a372b052b37031702170a1203120b310b2107210321031b771a5b073b3a2a372a172a072327071207210)) = box30328_13_gram25_run0 := by decide +kernel

private def box30328_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram25_run0.bind (run row30328Orientation.signs 1 0x50a7))).map Grid.toRows)
private def box30328_13_gram25_run32 : Option (Grid 12) := box30328_13_gram25_run32Rows.map Grid.ofRows
private theorem box30328_13_gram25_run32_eq : (box30328_13_gram25_run0.bind (run row30328Orientation.signs 1 0x50a7)) = box30328_13_gram25_run32 := by decide +kernel

private theorem box30328_13_gram25_run : box30328_13_gram24_left.bind (run row30328Orientation.signs 33 0x50a7a075a0535071713053203120321053b750b771a5b073a372b052b37031702170a1203120b310b2107210321031b771a5b073b3a2a372a172a072327071207210) = box30328_13_gram25_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x50a7a075a0535071713053203120321053b750b771a5b073a372b052b37031702170a1203120b310b2107210321031b771a5b073b3a2a372a172a072327071207210 box30328_13_gram25_run0_eq (box30328_13_gram25_run32_eq)

def box30328_13_gram25 : Tree 12 := .close 33 0x50a7a075a0535071713053203120321053b750b771a5b073a372b052b37031702170a1203120b310b2107210321031b771a5b073b3a2a372a172a072327071207210
private theorem box30328_13_gram25_checked : box30328_13_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram25_run (by decide +kernel)

private def box30328_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram24_right.bind (run row30328Orientation.signs 32 0x876287327632768086707260873076308230321063b860b882b680b687656583805363726072605286b065b086503150532031207210321053b731b771a5b0738053b05265b0b3a05320a1207120b21053b7b0738073b3a2a372a0726072327072307210))).map Grid.toRows)
private def box30328_13_gram26_run0 : Option (Grid 12) := box30328_13_gram26_run0Rows.map Grid.ofRows
private theorem box30328_13_gram26_run0_eq : (box30328_13_gram24_right.bind (run row30328Orientation.signs 32 0x876287327632768086707260873076308230321063b860b882b680b687656583805363726072605286b065b086503150532031207210321053b731b771a5b0738053b05265b0b3a05320a1207120b21053b7b0738073b3a2a372a0726072327072307210)) = box30328_13_gram26_run0 := by decide +kernel

private def box30328_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram26_run0.bind (run row30328Orientation.signs 18 0x876287327632768086707260873076308230321063b860b882b680b68765658380536372))).map Grid.toRows)
private def box30328_13_gram26_run32 : Option (Grid 12) := box30328_13_gram26_run32Rows.map Grid.ofRows
private theorem box30328_13_gram26_run32_eq : (box30328_13_gram26_run0.bind (run row30328Orientation.signs 18 0x876287327632768086707260873076308230321063b860b882b680b68765658380536372)) = box30328_13_gram26_run32 := by decide +kernel

private theorem box30328_13_gram26_run : box30328_13_gram24_right.bind (run row30328Orientation.signs 50 0x876287327632768086707260873076308230321063b860b882b680b687656583805363726072605286b065b086503150532031207210321053b731b771a5b0738053b05265b0b3a05320a1207120b21053b7b0738073b3a2a372a0726072327072307210) = box30328_13_gram26_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x876287327632768086707260873076308230321063b860b882b680b687656583805363726072605286b065b086503150532031207210321053b731b771a5b0738053b05265b0b3a05320a1207120b21053b7b0738073b3a2a372a0726072327072307210 box30328_13_gram26_run0_eq (box30328_13_gram26_run32_eq)

def box30328_13_gram26 : Tree 12 := .close 50 0x876287327632768086707260873076308230321063b860b882b680b687656583805363726072605286b065b086503150532031207210321053b731b771a5b0738053b05265b0b3a05320a1207120b21053b7b0738073b3a2a372a0726072327072307210
private theorem box30328_13_gram26_checked : box30328_13_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram26_run (by decide +kernel)

def box30328_13_gram24 : Tree 12 := .split 10 0x7120312071a5b052a051327072b5a1b5b2a5ba75 0 7 (101878972027678) box30328_13_gram25 box30328_13_gram26
private theorem box30328_13_gram24_checked : box30328_13_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram24_run box30328_13_gram24_left_eq box30328_13_gram24_right_eq box30328_13_gram25_checked box30328_13_gram26_checked

private def box30328_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram23_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a05172b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram27_run0 : Option (Grid 12) := box30328_13_gram27_run0Rows.map Grid.ofRows
private theorem box30328_13_gram27_run0_eq : (box30328_13_gram23_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a05172b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75)) = box30328_13_gram27_run0 := by decide +kernel

private theorem box30328_13_gram27_run : box30328_13_gram23_right.bind (run row30328Orientation.signs 20 0x70a5a075a072a05172b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75) = box30328_13_gram27_run0 :=
  box30328_13_gram27_run0_eq

def box30328_13_gram27 : Tree 12 := .close 20 0x70a5a075a072a05172b5b210a1b7b073b3a2a37232707120721071a5b052712072b5a1b5b2a5ba75
private theorem box30328_13_gram27_checked : box30328_13_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram27_run (by decide +kernel)

def box30328_13_gram23 : Tree 12 := .split 1 0x7230 5 7 (-184436386170806) box30328_13_gram24 box30328_13_gram27
private theorem box30328_13_gram23_checked : box30328_13_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram23_run box30328_13_gram23_left_eq box30328_13_gram23_right_eq box30328_13_gram24_checked box30328_13_gram27_checked

def box30328_13_gram19 : Tree 12 := .split 3 0xb052a0512150 0 7 (90268420643304) box30328_13_gram20 box30328_13_gram23
private theorem box30328_13_gram19_checked : box30328_13_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram19_run box30328_13_gram19_left_eq box30328_13_gram19_right_eq box30328_13_gram20_checked box30328_13_gram23_checked

private def box30328_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram18_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box30328_13_gram28_run0 : Option (Grid 12) := box30328_13_gram28_run0Rows.map Grid.ofRows
private theorem box30328_13_gram28_run0_eq : (box30328_13_gram18_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_13_gram28_run0 := by decide +kernel

private theorem box30328_13_gram28_run : box30328_13_gram18_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_13_gram28_run0 :=
  box30328_13_gram28_run0_eq

private def box30328_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram28_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram28_left : Option (Grid 12) := box30328_13_gram28_leftRows.map Grid.ofRows
private theorem box30328_13_gram28_left_eq : splitChild? row30328Orientation.signs box30328_13_gram28_run0 0 0 0 7 (90268420643304) false = box30328_13_gram28_left := by decide +kernel

private def box30328_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram28_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram28_right : Option (Grid 12) := box30328_13_gram28_rightRows.map Grid.ofRows
private theorem box30328_13_gram28_right_eq : splitChild? row30328Orientation.signs box30328_13_gram28_run0 0 0 0 7 (90268420643304) true = box30328_13_gram28_right := by decide +kernel

private theorem box30328_13_gram29_run : box30328_13_gram28_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram28_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram28_left

private def box30328_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram28_left 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram29_left : Option (Grid 12) := box30328_13_gram29_leftRows.map Grid.ofRows
private theorem box30328_13_gram29_left_eq : splitChild? row30328Orientation.signs box30328_13_gram28_left 0 0 5 7 (-184436386170806) false = box30328_13_gram29_left := by decide +kernel

private def box30328_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram28_left 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram29_right : Option (Grid 12) := box30328_13_gram29_rightRows.map Grid.ofRows
private theorem box30328_13_gram29_right_eq : splitChild? row30328Orientation.signs box30328_13_gram28_left 0 0 5 7 (-184436386170806) true = box30328_13_gram29_right := by decide +kernel

private def box30328_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram29_left.bind (run row30328Orientation.signs 32 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba70317053207210321053b731b7a0726072b071b3a02170712072b571a5b073a372b052b271a0513270a1207210b3a771a5a372a172a07232707120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram30_run0 : Option (Grid 12) := box30328_13_gram30_run0Rows.map Grid.ofRows
private theorem box30328_13_gram30_run0_eq : (box30328_13_gram29_left.bind (run row30328Orientation.signs 32 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba70317053207210321053b731b7a0726072b071b3a02170712072b571a5b073a372b052b271a0513270a1207210b3a771a5a372a172a07232707120721072b5b2a571a5ba75)) = box30328_13_gram30_run0 := by decide +kernel

private def box30328_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram30_run0.bind (run row30328Orientation.signs 32 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba7031705320))).map Grid.toRows)
private def box30328_13_gram30_run32 : Option (Grid 12) := box30328_13_gram30_run32Rows.map Grid.ofRows
private theorem box30328_13_gram30_run32_eq : (box30328_13_gram30_run0.bind (run row30328Orientation.signs 32 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba7031705320)) = box30328_13_gram30_run32 := by decide +kernel

private def box30328_13_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram30_run32.bind (run row30328Orientation.signs 5 0x91767685918497a29872))).map Grid.toRows)
private def box30328_13_gram30_run64 : Option (Grid 12) := box30328_13_gram30_run64Rows.map Grid.ofRows
private theorem box30328_13_gram30_run64_eq : (box30328_13_gram30_run32.bind (run row30328Orientation.signs 5 0x91767685918497a29872)) = box30328_13_gram30_run64 := by decide +kernel

private theorem box30328_13_gram30_run : box30328_13_gram29_left.bind (run row30328Orientation.signs 69 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba70317053207210321053b731b7a0726072b071b3a02170712072b571a5b073a372b052b271a0513270a1207210b3a771a5a372a172a07232707120721072b5b2a571a5ba75) = box30328_13_gram30_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba70317053207210321053b731b7a0726072b071b3a02170712072b571a5b073a372b052b271a0513270a1207210b3a771a5a372a172a07232707120721072b5b2a571a5ba75 box30328_13_gram30_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba7031705320 box30328_13_gram30_run32_eq (box30328_13_gram30_run64_eq))

def box30328_13_gram30 : Tree 12 := .close 69 0x91767685918497a2987286729172815287328576827665838653a253825397a2a37263728732763265325320321063b882b692a68653a253a672a37263726172a6b065b0ba70317053207210321053b731b7a0726072b071b3a02170712072b571a5b073a372b052b271a0513270a1207210b3a771a5a372a172a07232707120721072b5b2a571a5ba75
private theorem box30328_13_gram30_checked : box30328_13_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram30_run (by decide +kernel)

private def box30328_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram29_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram31_run0 : Option (Grid 12) := box30328_13_gram31_run0Rows.map Grid.ofRows
private theorem box30328_13_gram31_run0_eq : (box30328_13_gram29_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_13_gram31_run0 := by decide +kernel

private theorem box30328_13_gram31_run : box30328_13_gram29_right.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_13_gram31_run0 :=
  box30328_13_gram31_run0_eq

def box30328_13_gram31 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_13_gram31_checked : box30328_13_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram31_run (by decide +kernel)

def box30328_13_gram29 : Tree 12 := .split 0 0x0 5 7 (-184436386170806) box30328_13_gram30 box30328_13_gram31
private theorem box30328_13_gram29_checked : box30328_13_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram29_run box30328_13_gram29_left_eq box30328_13_gram29_right_eq box30328_13_gram30_checked box30328_13_gram31_checked

private def box30328_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram28_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_13_gram32_run0 : Option (Grid 12) := box30328_13_gram32_run0Rows.map Grid.ofRows
private theorem box30328_13_gram32_run0_eq : (box30328_13_gram28_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_13_gram32_run0 := by decide +kernel

private theorem box30328_13_gram32_run : box30328_13_gram28_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_13_gram32_run0 :=
  box30328_13_gram32_run0_eq

private def box30328_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram32_run0 0 0 5 7 (-184436386170806) false).map Grid.toRows)
private def box30328_13_gram32_left : Option (Grid 12) := box30328_13_gram32_leftRows.map Grid.ofRows
private theorem box30328_13_gram32_left_eq : splitChild? row30328Orientation.signs box30328_13_gram32_run0 0 0 5 7 (-184436386170806) false = box30328_13_gram32_left := by decide +kernel

private def box30328_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram32_run0 0 0 5 7 (-184436386170806) true).map Grid.toRows)
private def box30328_13_gram32_right : Option (Grid 12) := box30328_13_gram32_rightRows.map Grid.ofRows
private theorem box30328_13_gram32_right_eq : splitChild? row30328Orientation.signs box30328_13_gram32_run0 0 0 5 7 (-184436386170806) true = box30328_13_gram32_right := by decide +kernel

private def box30328_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram32_left.bind (run row30328Orientation.signs 11 0xb073b3a771a5a372a0723270a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram33_run0 : Option (Grid 12) := box30328_13_gram33_run0Rows.map Grid.ofRows
private theorem box30328_13_gram33_run0_eq : (box30328_13_gram32_left.bind (run row30328Orientation.signs 11 0xb073b3a771a5a372a0723270a8b572b5a1b5b2a5ba75)) = box30328_13_gram33_run0 := by decide +kernel

private theorem box30328_13_gram33_run : box30328_13_gram32_left.bind (run row30328Orientation.signs 11 0xb073b3a771a5a372a0723270a8b572b5a1b5b2a5ba75) = box30328_13_gram33_run0 :=
  box30328_13_gram33_run0_eq

private def box30328_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram33_run0 0 0 0 5 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram33_left : Option (Grid 12) := box30328_13_gram33_leftRows.map Grid.ofRows
private theorem box30328_13_gram33_left_eq : splitChild? row30328Orientation.signs box30328_13_gram33_run0 0 0 0 5 (101878972027678) false = box30328_13_gram33_left := by decide +kernel

private def box30328_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram33_run0 0 0 0 5 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram33_right : Option (Grid 12) := box30328_13_gram33_rightRows.map Grid.ofRows
private theorem box30328_13_gram33_right_eq : splitChild? row30328Orientation.signs box30328_13_gram33_run0 0 0 0 5 (101878972027678) true = box30328_13_gram33_right := by decide +kernel

private def box30328_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram33_left.bind (run row30328Orientation.signs 32 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b772b5b073b3a0b2507120b073a372a0726072b3a0327072b5b073a372a072b052b3a03270b2107210b073b3a0a372a0723270712031207210b0524251a0512150))).map Grid.toRows)
private def box30328_13_gram34_run0 : Option (Grid 12) := box30328_13_gram34_run0Rows.map Grid.ofRows
private theorem box30328_13_gram34_run0_eq : (box30328_13_gram33_left.bind (run row30328Orientation.signs 32 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b772b5b073b3a0b2507120b073a372a0726072b3a0327072b5b073a372a072b052b3a03270b2107210b073b3a0a372a0723270712031207210b0524251a0512150)) = box30328_13_gram34_run0 := by decide +kernel

private def box30328_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram34_run0.bind (run row30328Orientation.signs 32 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b7))).map Grid.toRows)
private def box30328_13_gram34_run32 : Option (Grid 12) := box30328_13_gram34_run32Rows.map Grid.ofRows
private theorem box30328_13_gram34_run32_eq : (box30328_13_gram34_run0.bind (run row30328Orientation.signs 32 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b7)) = box30328_13_gram34_run32 := by decide +kernel

private def box30328_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram34_run32.bind (run row30328Orientation.signs 15 0x42a34283826343a2638243828672a37263b8728682768753a25382538672))).map Grid.toRows)
private def box30328_13_gram34_run64 : Option (Grid 12) := box30328_13_gram34_run64Rows.map Grid.ofRows
private theorem box30328_13_gram34_run64_eq : (box30328_13_gram34_run32.bind (run row30328Orientation.signs 15 0x42a34283826343a2638243828672a37263b8728682768753a25382538672)) = box30328_13_gram34_run64 := by decide +kernel

private theorem box30328_13_gram34_run : box30328_13_gram33_left.bind (run row30328Orientation.signs 79 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b772b5b073b3a0b2507120b073a372a0726072b3a0327072b5b073a372a072b052b3a03270b2107210b073b3a0a372a0723270712031207210b0524251a0512150) = box30328_13_gram34_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b772b5b073b3a0b2507120b073a372a0726072b3a0327072b5b073a372a072b052b3a03270b2107210b073b3a0a372a0723270712031207210b0524251a0512150 box30328_13_gram34_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b7 box30328_13_gram34_run32_eq (box30328_13_gram34_run64_eq))

def box30328_13_gram34 : Tree 12 := .close 79 0x42a34283826343a2638243828672a37263b8728682768753a25382538672a3726372423187b08650823053203120321072b582538053b25031505320321043b853b731b7b073b370b31031b771a5b073b3a0a1207120a372a072321031b772b5b073b3a0b2507120b073a372a0726072b3a0327072b5b073a372a072b052b3a03270b2107210b073b3a0a372a0723270712031207210b0524251a0512150
private theorem box30328_13_gram34_checked : box30328_13_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram34_run (by decide +kernel)

private def box30328_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram33_right.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150))).map Grid.toRows)
private def box30328_13_gram35_run0 : Option (Grid 12) := box30328_13_gram35_run0Rows.map Grid.ofRows
private theorem box30328_13_gram35_run0_eq : (box30328_13_gram33_right.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150)) = box30328_13_gram35_run0 := by decide +kernel

private def box30328_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram35_run0.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073))).map Grid.toRows)
private def box30328_13_gram35_run32 : Option (Grid 12) := box30328_13_gram35_run32Rows.map Grid.ofRows
private theorem box30328_13_gram35_run32_eq : (box30328_13_gram35_run0.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073)) = box30328_13_gram35_run32 := by decide +kernel

private def box30328_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram35_run32.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372))).map Grid.toRows)
private def box30328_13_gram35_run64 : Option (Grid 12) := box30328_13_gram35_run64Rows.map Grid.ofRows
private theorem box30328_13_gram35_run64_eq : (box30328_13_gram35_run32.bind (run row30328Orientation.signs 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372)) = box30328_13_gram35_run64 := by decide +kernel

private theorem box30328_13_gram35_run : box30328_13_gram33_right.bind (run row30328Orientation.signs 96 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150) = box30328_13_gram35_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150 box30328_13_gram35_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073 box30328_13_gram35_run32_eq (box30328_13_gram35_run64_eq))

private def box30328_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram35_run64 0 0 0 7 (101878972027678) false).map Grid.toRows)
private def box30328_13_gram35_left : Option (Grid 12) := box30328_13_gram35_leftRows.map Grid.ofRows
private theorem box30328_13_gram35_left_eq : splitChild? row30328Orientation.signs box30328_13_gram35_run64 0 0 0 7 (101878972027678) false = box30328_13_gram35_left := by decide +kernel

private def box30328_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram35_run64 0 0 0 7 (101878972027678) true).map Grid.toRows)
private def box30328_13_gram35_right : Option (Grid 12) := box30328_13_gram35_rightRows.map Grid.ofRows
private theorem box30328_13_gram35_right_eq : splitChild? row30328Orientation.signs box30328_13_gram35_run64 0 0 0 7 (101878972027678) true = box30328_13_gram35_right := by decide +kernel

private def box30328_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram35_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2a3726372a0726352a4324271a6b065b0ba7071305320b4107410321086bab073a853a253a672a3726172a0726072423140313170823071305320721042103210))).map Grid.toRows)
private def box30328_13_gram36_run0 : Option (Grid 12) := box30328_13_gram36_run0Rows.map Grid.ofRows
private theorem box30328_13_gram36_run0_eq : (box30328_13_gram35_left.bind (run row30328Orientation.signs 32 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2a3726372a0726352a4324271a6b065b0ba7071305320b4107410321086bab073a853a253a672a3726172a0726072423140313170823071305320721042103210)) = box30328_13_gram36_run0 := by decide +kernel

private def box30328_13_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram36_run0.bind (run row30328Orientation.signs 24 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2))).map Grid.toRows)
private def box30328_13_gram36_run32 : Option (Grid 12) := box30328_13_gram36_run32Rows.map Grid.ofRows
private theorem box30328_13_gram36_run32_eq : (box30328_13_gram36_run0.bind (run row30328Orientation.signs 24 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2)) = box30328_13_gram36_run32 := by decide +kernel

private theorem box30328_13_gram36_run : box30328_13_gram35_left.bind (run row30328Orientation.signs 56 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2a3726372a0726352a4324271a6b065b0ba7071305320b4107410321086bab073a853a253a672a3726172a0726072423140313170823071305320721042103210) = box30328_13_gram36_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2a3726372a0726352a4324271a6b065b0ba7071305320b4107410321086bab073a853a253a672a3726172a0726072423140313170823071305320721042103210 box30328_13_gram36_run0_eq (box30328_13_gram36_run32_eq)

def box30328_13_gram36 : Tree 12 := .close 56 0x42a34263a25343a2638253824382a3726372863276326431423172a064a942a963b843b882b692a68653a253825343a2a3726372a0726352a4324271a6b065b0ba7071305320b4107410321086bab073a853a253a672a3726172a0726072423140313170823071305320721042103210
private theorem box30328_13_gram36_checked : box30328_13_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram36_run (by decide +kernel)

private def box30328_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram35_right.bind (run row30328Orientation.signs 21 0x87628732763263b882b6b26565838653635265b086bab073a8538253a372637260728230723053203210))).map Grid.toRows)
private def box30328_13_gram37_run0 : Option (Grid 12) := box30328_13_gram37_run0Rows.map Grid.ofRows
private theorem box30328_13_gram37_run0_eq : (box30328_13_gram35_right.bind (run row30328Orientation.signs 21 0x87628732763263b882b6b26565838653635265b086bab073a8538253a372637260728230723053203210)) = box30328_13_gram37_run0 := by decide +kernel

private theorem box30328_13_gram37_run : box30328_13_gram35_right.bind (run row30328Orientation.signs 21 0x87628732763263b882b6b26565838653635265b086bab073a8538253a372637260728230723053203210) = box30328_13_gram37_run0 :=
  box30328_13_gram37_run0_eq

def box30328_13_gram37 : Tree 12 := .close 21 0x87628732763263b882b6b26565838653635265b086bab073a8538253a372637260728230723053203210
private theorem box30328_13_gram37_checked : box30328_13_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram37_run (by decide +kernel)

def box30328_13_gram35 : Tree 12 := .split 96 0x72b5a0514031b25031505320321043b853b731b771a5b073a132b3707130b310321031b7b31031b771a5b073a372a17271b0b3a0321031b772b571a5b073a372a172a072a05171b0b3a0b250321031b772b571a5b073a372a172a072a05171b0b3a03270b25072b571a5b073a372a172a07271b0b3a03270b25072b5a0b5b073a372b052b3a03270b21072b5a0b5b073a372b052b3a0b21072b5b073a372a072b052b3a072a0a3703270b210b073a072b3a072a0a3703120b0a5b052a0512150 0 7 (101878972027678) box30328_13_gram36 box30328_13_gram37
private theorem box30328_13_gram35_checked : box30328_13_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram35_run box30328_13_gram35_left_eq box30328_13_gram35_right_eq box30328_13_gram36_checked box30328_13_gram37_checked

def box30328_13_gram33 : Tree 12 := .split 11 0xb073b3a771a5a372a0723270a8b572b5a1b5b2a5ba75 0 5 (101878972027678) box30328_13_gram34 box30328_13_gram35
private theorem box30328_13_gram33_checked : box30328_13_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram32_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram33_run box30328_13_gram33_left_eq box30328_13_gram33_right_eq box30328_13_gram34_checked box30328_13_gram35_checked

private def box30328_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram32_right.bind (run row30328Orientation.signs 32 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073a072b3a0a120b21072b5b073a372a072b052b3a03270b210721071a5b073a051b3a0a120b073b3a2a372a0723270721071a5b052a051a8b572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram38_run0 : Option (Grid 12) := box30328_13_gram38_run0Rows.map Grid.ofRows
private theorem box30328_13_gram38_run0_eq : (box30328_13_gram32_right.bind (run row30328Orientation.signs 32 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073a072b3a0a120b21072b5b073a372a072b052b3a03270b210721071a5b073a051b3a0a120b073b3a2a372a0723270721071a5b052a051a8b572b5a1b5b2a5ba75)) = box30328_13_gram38_run0 := by decide +kernel

private def box30328_13_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram38_run0.bind (run row30328Orientation.signs 32 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073))).map Grid.toRows)
private def box30328_13_gram38_run32 : Option (Grid 12) := box30328_13_gram38_run32Rows.map Grid.ofRows
private theorem box30328_13_gram38_run32_eq : (box30328_13_gram38_run0.bind (run row30328Orientation.signs 32 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073)) = box30328_13_gram38_run32 := by decide +kernel

private def box30328_13_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram38_run32.bind (run row30328Orientation.signs 21 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073))).map Grid.toRows)
private def box30328_13_gram38_run64 : Option (Grid 12) := box30328_13_gram38_run64Rows.map Grid.ofRows
private theorem box30328_13_gram38_run64_eq : (box30328_13_gram38_run32.bind (run row30328Orientation.signs 21 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073)) = box30328_13_gram38_run64 := by decide +kernel

private theorem box30328_13_gram38_run : box30328_13_gram32_right.bind (run row30328Orientation.signs 85 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073a072b3a0a120b21072b5b073a372a072b052b3a03270b210721071a5b073a051b3a0a120b073b3a2a372a0723270721071a5b052a051a8b572b5a1b5b2a5ba75) = box30328_13_gram38_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073a072b3a0a120b21072b5b073a372a072b052b3a03270b210721071a5b073a051b3a0a120b073b3a2a372a0723270721071a5b052a051a8b572b5a1b5b2a5ba75 box30328_13_gram38_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073 box30328_13_gram38_run32_eq (box30328_13_gram38_run64_eq))

def box30328_13_gram38 : Tree 12 := .close 85 0x6583867385738762653286ba63b882b6867587a3a8538253a3726372653265b082305320321053b7b073a253a3726372607231705320b3107210321053b731b772b571a5b073b3a0a1207120b21072b5b073a372a072b052a051b3a03270a120b210721072b571a5b073a072b3a0a120b21072b5b073a372a072b052b3a03270b210721071a5b073a051b3a0a120b073b3a2a372a0723270721071a5b052a051a8b572b5a1b5b2a5ba75
private theorem box30328_13_gram38_checked : box30328_13_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram38_run (by decide +kernel)

def box30328_13_gram32 : Tree 12 := .split 2 0x80737230 5 7 (-184436386170806) box30328_13_gram33 box30328_13_gram38
private theorem box30328_13_gram32_checked : box30328_13_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram32_run box30328_13_gram32_left_eq box30328_13_gram32_right_eq box30328_13_gram33_checked box30328_13_gram38_checked

def box30328_13_gram28 : Tree 12 := .split 2 0x31202150 0 7 (90268420643304) box30328_13_gram29 box30328_13_gram32
private theorem box30328_13_gram28_checked : box30328_13_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram28_run box30328_13_gram28_left_eq box30328_13_gram28_right_eq box30328_13_gram29_checked box30328_13_gram32_checked

def box30328_13_gram18 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (90268420643304) box30328_13_gram19 box30328_13_gram28
private theorem box30328_13_gram18_checked : box30328_13_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram18_run box30328_13_gram18_left_eq box30328_13_gram18_right_eq box30328_13_gram19_checked box30328_13_gram28_checked

private def box30328_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_13_gram39_run0 : Option (Grid 12) := box30328_13_gram39_run0Rows.map Grid.ofRows
private theorem box30328_13_gram39_run0_eq : (box30328_13_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_13_gram39_run0 := by decide +kernel

private theorem box30328_13_gram39_run : box30328_13_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_13_gram39_run0 :=
  box30328_13_gram39_run0_eq

private def box30328_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram39_run0 0 0 0 5 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram39_left : Option (Grid 12) := box30328_13_gram39_leftRows.map Grid.ofRows
private theorem box30328_13_gram39_left_eq : splitChild? row30328Orientation.signs box30328_13_gram39_run0 0 0 0 5 (90268420643304) false = box30328_13_gram39_left := by decide +kernel

private def box30328_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram39_run0 0 0 0 5 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram39_right : Option (Grid 12) := box30328_13_gram39_rightRows.map Grid.ofRows
private theorem box30328_13_gram39_right_eq : splitChild? row30328Orientation.signs box30328_13_gram39_run0 0 0 0 5 (90268420643304) true = box30328_13_gram39_right := by decide +kernel

private def box30328_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150))).map Grid.toRows)
private def box30328_13_gram40_run0 : Option (Grid 12) := box30328_13_gram40_run0Rows.map Grid.ofRows
private theorem box30328_13_gram40_run0_eq : (box30328_13_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150)) = box30328_13_gram40_run0 := by decide +kernel

private theorem box30328_13_gram40_run : box30328_13_gram39_left.bind (run row30328Orientation.signs 4 0xa0b5a052b0512150) = box30328_13_gram40_run0 :=
  box30328_13_gram40_run0_eq

private def box30328_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram40_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram40_left : Option (Grid 12) := box30328_13_gram40_leftRows.map Grid.ofRows
private theorem box30328_13_gram40_left_eq : splitChild? row30328Orientation.signs box30328_13_gram40_run0 0 0 0 7 (90268420643304) false = box30328_13_gram40_left := by decide +kernel

private def box30328_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram40_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram40_right : Option (Grid 12) := box30328_13_gram40_rightRows.map Grid.ofRows
private theorem box30328_13_gram40_right_eq : splitChild? row30328Orientation.signs box30328_13_gram40_run0 0 0 0 7 (90268420643304) true = box30328_13_gram40_right := by decide +kernel

private def box30328_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7))).map Grid.toRows)
private def box30328_13_gram41_run0 : Option (Grid 12) := box30328_13_gram41_run0Rows.map Grid.ofRows
private theorem box30328_13_gram41_run0_eq : (box30328_13_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7)) = box30328_13_gram41_run0 := by decide +kernel

private theorem box30328_13_gram41_run : box30328_13_gram40_left.bind (run row30328Orientation.signs 3 0xb07575b0b0a7) = box30328_13_gram41_run0 :=
  box30328_13_gram41_run0_eq

def box30328_13_gram41 : Tree 12 := .close 3 0xb07575b0b0a7
private theorem box30328_13_gram41_checked : box30328_13_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram41_run (by decide +kernel)

private def box30328_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram40_right.bind (run row30328Orientation.signs 31 0x7652725165707120721072b571a56072b27171207210a1b771a57120a1b771a572a07120a1b771a5a07272a0a1b7a07272a07120a07272a0a07272507230))).map Grid.toRows)
private def box30328_13_gram42_run0 : Option (Grid 12) := box30328_13_gram42_run0Rows.map Grid.ofRows
private theorem box30328_13_gram42_run0_eq : (box30328_13_gram40_right.bind (run row30328Orientation.signs 31 0x7652725165707120721072b571a56072b27171207210a1b771a57120a1b771a572a07120a1b771a5a07272a0a1b7a07272a07120a07272a0a07272507230)) = box30328_13_gram42_run0 := by decide +kernel

private theorem box30328_13_gram42_run : box30328_13_gram40_right.bind (run row30328Orientation.signs 31 0x7652725165707120721072b571a56072b27171207210a1b771a57120a1b771a572a07120a1b771a5a07272a0a1b7a07272a07120a07272a0a07272507230) = box30328_13_gram42_run0 :=
  box30328_13_gram42_run0_eq

def box30328_13_gram42 : Tree 12 := .close 31 0x7652725165707120721072b571a56072b27171207210a1b771a57120a1b771a572a07120a1b771a5a07272a0a1b7a07272a07120a07272a0a07272507230
private theorem box30328_13_gram42_checked : box30328_13_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram42_run (by decide +kernel)

def box30328_13_gram40 : Tree 12 := .split 4 0xa0b5a052b0512150 0 7 (90268420643304) box30328_13_gram41 box30328_13_gram42
private theorem box30328_13_gram40_checked : box30328_13_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram40_run box30328_13_gram40_left_eq box30328_13_gram40_right_eq box30328_13_gram41_checked box30328_13_gram42_checked

private def box30328_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram39_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_13_gram43_run0 : Option (Grid 12) := box30328_13_gram43_run0Rows.map Grid.ofRows
private theorem box30328_13_gram43_run0_eq : (box30328_13_gram39_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_13_gram43_run0 := by decide +kernel

private theorem box30328_13_gram43_run : box30328_13_gram39_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_13_gram43_run0 :=
  box30328_13_gram43_run0_eq

private def box30328_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram43_run0 0 0 0 7 (90268420643304) false).map Grid.toRows)
private def box30328_13_gram43_left : Option (Grid 12) := box30328_13_gram43_leftRows.map Grid.ofRows
private theorem box30328_13_gram43_left_eq : splitChild? row30328Orientation.signs box30328_13_gram43_run0 0 0 0 7 (90268420643304) false = box30328_13_gram43_left := by decide +kernel

private def box30328_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram43_run0 0 0 0 7 (90268420643304) true).map Grid.toRows)
private def box30328_13_gram43_right : Option (Grid 12) := box30328_13_gram43_rightRows.map Grid.ofRows
private theorem box30328_13_gram43_right_eq : splitChild? row30328Orientation.signs box30328_13_gram43_run0 0 0 0 7 (90268420643304) true = box30328_13_gram43_right := by decide +kernel

private theorem box30328_13_gram44_run : box30328_13_gram43_left.bind (run row30328Orientation.signs 0 0x0) = box30328_13_gram43_left :=
  run_from_zero row30328Orientation.signs 0 box30328_13_gram43_left

private def box30328_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram43_left 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram44_left : Option (Grid 12) := box30328_13_gram44_leftRows.map Grid.ofRows
private theorem box30328_13_gram44_left_eq : splitChild? row30328Orientation.signs box30328_13_gram43_left 0 0 5 7 (-140561289538332) false = box30328_13_gram44_left := by decide +kernel

private def box30328_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram43_left 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram44_right : Option (Grid 12) := box30328_13_gram44_rightRows.map Grid.ofRows
private theorem box30328_13_gram44_right_eq : splitChild? row30328Orientation.signs box30328_13_gram43_left 0 0 5 7 (-140561289538332) true = box30328_13_gram44_right := by decide +kernel

private def box30328_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram44_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_13_gram45_run0 : Option (Grid 12) := box30328_13_gram45_run0Rows.map Grid.ofRows
private theorem box30328_13_gram45_run0_eq : (box30328_13_gram44_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_13_gram45_run0 := by decide +kernel

private theorem box30328_13_gram45_run : box30328_13_gram44_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_13_gram45_run0 :=
  box30328_13_gram45_run0_eq

def box30328_13_gram45 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_13_gram45_checked : box30328_13_gram45.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram45_run (by decide +kernel)

private def box30328_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram44_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_13_gram46_run0 : Option (Grid 12) := box30328_13_gram46_run0Rows.map Grid.ofRows
private theorem box30328_13_gram46_run0_eq : (box30328_13_gram44_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75)) = box30328_13_gram46_run0 := by decide +kernel

private theorem box30328_13_gram46_run : box30328_13_gram44_right.bind (run row30328Orientation.signs 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75) = box30328_13_gram46_run0 :=
  box30328_13_gram46_run0_eq

def box30328_13_gram46 : Tree 12 := .close 14 0x60756572607272b1725171507120b21065a7b0a772b5b2a571a5ba75
private theorem box30328_13_gram46_checked : box30328_13_gram46.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram46_run (by decide +kernel)

def box30328_13_gram44 : Tree 12 := .split 0 0x0 5 7 (-140561289538332) box30328_13_gram45 box30328_13_gram46
private theorem box30328_13_gram44_checked : box30328_13_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box30328_13_gram44_run box30328_13_gram44_left_eq box30328_13_gram44_right_eq box30328_13_gram45_checked box30328_13_gram46_checked

private def box30328_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram43_right.bind (run row30328Orientation.signs 29 0xa072b052b2107210b0a771a5a051a120a072721071a5a120a072721071a5a1b772a07120a07272a071a5a072a051a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_13_gram47_run0 : Option (Grid 12) := box30328_13_gram47_run0Rows.map Grid.ofRows
private theorem box30328_13_gram47_run0_eq : (box30328_13_gram43_right.bind (run row30328Orientation.signs 29 0xa072b052b2107210b0a771a5a051a120a072721071a5a120a072721071a5a1b772a07120a07272a071a5a072a051a1b771a5a1b7712072507230)) = box30328_13_gram47_run0 := by decide +kernel

private theorem box30328_13_gram47_run : box30328_13_gram43_right.bind (run row30328Orientation.signs 29 0xa072b052b2107210b0a771a5a051a120a072721071a5a120a072721071a5a1b772a07120a07272a071a5a072a051a1b771a5a1b7712072507230) = box30328_13_gram47_run0 :=
  box30328_13_gram47_run0_eq

private def box30328_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram47_run0 0 0 5 7 (-140561289538332) false).map Grid.toRows)
private def box30328_13_gram47_left : Option (Grid 12) := box30328_13_gram47_leftRows.map Grid.ofRows
private theorem box30328_13_gram47_left_eq : splitChild? row30328Orientation.signs box30328_13_gram47_run0 0 0 5 7 (-140561289538332) false = box30328_13_gram47_left := by decide +kernel

private def box30328_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_13_gram47_run0 0 0 5 7 (-140561289538332) true).map Grid.toRows)
private def box30328_13_gram47_right : Option (Grid 12) := box30328_13_gram47_rightRows.map Grid.ofRows
private theorem box30328_13_gram47_right_eq : splitChild? row30328Orientation.signs box30328_13_gram47_run0 0 0 5 7 (-140561289538332) true = box30328_13_gram47_right := by decide +kernel

private def box30328_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram47_left.bind (run row30328Orientation.signs 13 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5ba75))).map Grid.toRows)
private def box30328_13_gram48_run0 : Option (Grid 12) := box30328_13_gram48_run0Rows.map Grid.ofRows
private theorem box30328_13_gram48_run0_eq : (box30328_13_gram47_left.bind (run row30328Orientation.signs 13 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5ba75)) = box30328_13_gram48_run0 := by decide +kernel

private theorem box30328_13_gram48_run : box30328_13_gram47_left.bind (run row30328Orientation.signs 13 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5ba75) = box30328_13_gram48_run0 :=
  box30328_13_gram48_run0_eq

def box30328_13_gram48 : Tree 12 := .close 13 0x20a7a2b572b5b275a075a051a120b2107210a0b7b0a771a5ba75
private theorem box30328_13_gram48_checked : box30328_13_gram48.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box30328_13_gram48_run (by decide +kernel)

private def box30328_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_13_gram47_right.bind (run row30328Orientation.signs 5 0xb0a7ba75a075a051a120))).map Grid.toRows)
private def box30328_13_gram49_run0 : Option (Grid 12) := box30328_13_gram49_run0Rows.map Grid.ofRows
private theorem box30328_13_gram49_run0_eq : (box30328_13_gram47_right.bind (run row30328Orientation.signs 5 0xb0a7ba75a075a051a120)) = box30328_13_gram49_run0 := by decide +kernel

private theorem box30328_13_gram49_run : box30328_13_gram47_right.bind (run row30328Orientation.signs 5 0xb0a7ba75a075a051a120) = box30328_13_gram49_run0 :=
  box30328_13_gram49_run0_eq

def box30328_13_gram49 : Tree 12 := .close 5 0xb0a7ba75a075a051a120
private theorem box30328_13_gram49_checked : box30328_13_gram49.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box30328_13_gram49_run (by decide +kernel)

def box30328_13_gram47 : Tree 12 := .split 29 0xa072b052b2107210b0a771a5a051a120a072721071a5a120a072721071a5a1b772a07120a07272a071a5a072a051a1b771a5a1b7712072507230 5 7 (-140561289538332) box30328_13_gram48 box30328_13_gram49
private theorem box30328_13_gram47_checked : box30328_13_gram47.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram47_run box30328_13_gram47_left_eq box30328_13_gram47_right_eq box30328_13_gram48_checked box30328_13_gram49_checked

def box30328_13_gram43 : Tree 12 := .split 1 0x2150 0 7 (90268420643304) box30328_13_gram44 box30328_13_gram47
private theorem box30328_13_gram43_checked : box30328_13_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram43_run box30328_13_gram43_left_eq box30328_13_gram43_right_eq box30328_13_gram44_checked box30328_13_gram47_checked

def box30328_13_gram39 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (90268420643304) box30328_13_gram40 box30328_13_gram43
private theorem box30328_13_gram39_checked : box30328_13_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram39_run box30328_13_gram39_left_eq box30328_13_gram39_right_eq box30328_13_gram40_checked box30328_13_gram43_checked

def box30328_13_gram17 : Tree 12 := .split 0 0x0 5 7 (-162498837854569) box30328_13_gram18 box30328_13_gram39
private theorem box30328_13_gram17_checked : box30328_13_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram17_run box30328_13_gram17_left_eq box30328_13_gram17_right_eq box30328_13_gram18_checked box30328_13_gram39_checked

def box30328_13_gram13 : Tree 12 := .split 2 0xa0522150 0 7 (67047317874557) box30328_13_gram14 box30328_13_gram17
theorem box30328_13_gram13_checked : box30328_13_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_13_gram13_run box30328_13_gram13_left_eq box30328_13_gram13_right_eq box30328_13_gram14_checked box30328_13_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
