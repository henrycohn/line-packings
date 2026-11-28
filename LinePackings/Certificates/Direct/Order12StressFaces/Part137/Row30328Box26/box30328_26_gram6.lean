module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_26_gram6_run0 : Option (Grid 12) := box30328_26_gram6_run0Rows.map Grid.ofRows
private theorem box30328_26_gram6_run0_eq : (box30328_26_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_26_gram6_run0 := by decide +kernel

private theorem box30328_26_gram6_run : box30328_26_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_26_gram6_run0 :=
  box30328_26_gram6_run0_eq

private def box30328_26_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram6_run0 0 0 5 7 (-168022305513772) false).map Grid.toRows)
private def box30328_26_gram6_left : Option (Grid 12) := box30328_26_gram6_leftRows.map Grid.ofRows
private theorem box30328_26_gram6_left_eq : splitChild? row30328Orientation.signs box30328_26_gram6_run0 0 0 5 7 (-168022305513772) false = box30328_26_gram6_left := by decide +kernel

private def box30328_26_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram6_run0 0 0 5 7 (-168022305513772) true).map Grid.toRows)
private def box30328_26_gram6_right : Option (Grid 12) := box30328_26_gram6_rightRows.map Grid.ofRows
private theorem box30328_26_gram6_right_eq : splitChild? row30328Orientation.signs box30328_26_gram6_run0 0 0 5 7 (-168022305513772) true = box30328_26_gram6_right := by decide +kernel

private def box30328_26_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram6_left.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram7_run0 : Option (Grid 12) := box30328_26_gram7_run0Rows.map Grid.ofRows
private theorem box30328_26_gram7_run0_eq : (box30328_26_gram6_left.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75)) = box30328_26_gram7_run0 := by decide +kernel

private theorem box30328_26_gram7_run : box30328_26_gram6_left.bind (run row30328Orientation.signs 13 0x72a0a07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75) = box30328_26_gram7_run0 :=
  box30328_26_gram7_run0_eq

private def box30328_26_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram7_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram7_left : Option (Grid 12) := box30328_26_gram7_leftRows.map Grid.ofRows
private theorem box30328_26_gram7_left_eq : splitChild? row30328Orientation.signs box30328_26_gram7_run0 0 0 0 5 (95592158019744) false = box30328_26_gram7_left := by decide +kernel

private def box30328_26_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram7_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram7_right : Option (Grid 12) := box30328_26_gram7_rightRows.map Grid.ofRows
private theorem box30328_26_gram7_right_eq : splitChild? row30328Orientation.signs box30328_26_gram7_run0 0 0 0 5 (95592158019744) true = box30328_26_gram7_right := by decide +kernel

private def box30328_26_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram7_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a1207120721071a570a5a072a051a120721071a5a072a051a1207120721071a5a072a051a1207210a07271207210b052a0512150))).map Grid.toRows)
private def box30328_26_gram8_run0 : Option (Grid 12) := box30328_26_gram8_run0Rows.map Grid.ofRows
private theorem box30328_26_gram8_run0_eq : (box30328_26_gram7_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a1207120721071a570a5a072a051a120721071a5a072a051a1207120721071a5a072a051a1207210a07271207210b052a0512150)) = box30328_26_gram8_run0 := by decide +kernel

private def box30328_26_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram8_run0.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5))).map Grid.toRows)
private def box30328_26_gram8_run32 : Option (Grid 12) := box30328_26_gram8_run32Rows.map Grid.ofRows
private theorem box30328_26_gram8_run32_eq : (box30328_26_gram8_run0.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5)) = box30328_26_gram8_run32 := by decide +kernel

private def box30328_26_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram8_run32.bind (run row30328Orientation.signs 20 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271))).map Grid.toRows)
private def box30328_26_gram8_run64 : Option (Grid 12) := box30328_26_gram8_run64Rows.map Grid.ofRows
private theorem box30328_26_gram8_run64_eq : (box30328_26_gram8_run32.bind (run row30328Orientation.signs 20 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271)) = box30328_26_gram8_run64 := by decide +kernel

private theorem box30328_26_gram8_run : box30328_26_gram7_left.bind (run row30328Orientation.signs 84 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a1207120721071a570a5a072a051a120721071a5a072a051a1207120721071a5a072a051a1207210a07271207210b052a0512150) = box30328_26_gram8_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a1207120721071a570a5a072a051a120721071a5a072a051a1207120721071a5a072a051a1207210a07271207210b052a0512150 box30328_26_gram8_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5 box30328_26_gram8_run32_eq (box30328_26_gram8_run64_eq))

def box30328_26_gram8 : Tree 12 := .close 84 0x715075207120721050a772b571a570a5a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a1207120721071a570a5a072a051a120721071a5a072a051a1207120721071a5a072a051a1207210a07271207210b052a0512150
private theorem box30328_26_gram8_checked : box30328_26_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram8_run (by decide +kernel)

private def box30328_26_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5b0a5a072b052a051ba70a12072b5b2a5b0a5a072b052ba70721072b5b2a571a5b0a5a051ba70a120a0727210b0a5b052a0512150))).map Grid.toRows)
private def box30328_26_gram9_run0 : Option (Grid 12) := box30328_26_gram9_run0Rows.map Grid.ofRows
private theorem box30328_26_gram9_run0_eq : (box30328_26_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5b0a5a072b052a051ba70a12072b5b2a5b0a5a072b052ba70721072b5b2a571a5b0a5a051ba70a120a0727210b0a5b052a0512150)) = box30328_26_gram9_run0 := by decide +kernel

private def box30328_26_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram9_run0.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072))).map Grid.toRows)
private def box30328_26_gram9_run32 : Option (Grid 12) := box30328_26_gram9_run32Rows.map Grid.ofRows
private theorem box30328_26_gram9_run32_eq : (box30328_26_gram9_run0.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072)) = box30328_26_gram9_run32 := by decide +kernel

private def box30328_26_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram9_run32.bind (run row30328Orientation.signs 10 0x70a5a075a072a05175a0a270721050a772b571a5))).map Grid.toRows)
private def box30328_26_gram9_run64 : Option (Grid 12) := box30328_26_gram9_run64Rows.map Grid.ofRows
private theorem box30328_26_gram9_run64_eq : (box30328_26_gram9_run32.bind (run row30328Orientation.signs 10 0x70a5a075a072a05175a0a270721050a772b571a5)) = box30328_26_gram9_run64 := by decide +kernel

private theorem box30328_26_gram9_run : box30328_26_gram7_right.bind (run row30328Orientation.signs 74 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5b0a5a072b052a051ba70a12072b5b2a5b0a5a072b052ba70721072b5b2a571a5b0a5a051ba70a120a0727210b0a5b052a0512150) = box30328_26_gram9_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5b0a5a072b052a051ba70a12072b5b2a5b0a5a072b052ba70721072b5b2a571a5b0a5a051ba70a120a0727210b0a5b052a0512150 box30328_26_gram9_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072 box30328_26_gram9_run32_eq (box30328_26_gram9_run64_eq))

def box30328_26_gram9 : Tree 12 := .close 74 0x70a5a075a072a05175a0a270721050a772b571a570a5a07275a0721072b571a5a072b271a05175a02170a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5b0a5a072b052a051ba70a12072b5b2a5b0a5a072b052ba70721072b5b2a571a5b0a5a051ba70a120a0727210b0a5b052a0512150
private theorem box30328_26_gram9_checked : box30328_26_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram9_run (by decide +kernel)

def box30328_26_gram7 : Tree 12 := .split 13 0x72a0a07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75 0 5 (95592158019744) box30328_26_gram8 box30328_26_gram9
private theorem box30328_26_gram7_checked : box30328_26_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram7_run box30328_26_gram7_left_eq box30328_26_gram7_right_eq box30328_26_gram8_checked box30328_26_gram9_checked

private def box30328_26_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram10_run0 : Option (Grid 12) := box30328_26_gram10_run0Rows.map Grid.ofRows
private theorem box30328_26_gram10_run0_eq : (box30328_26_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_26_gram10_run0 := by decide +kernel

private theorem box30328_26_gram10_run : box30328_26_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_26_gram10_run0 :=
  box30328_26_gram10_run0_eq

private def box30328_26_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram10_run0 0 0 0 5 (95592158019744) false).map Grid.toRows)
private def box30328_26_gram10_left : Option (Grid 12) := box30328_26_gram10_leftRows.map Grid.ofRows
private theorem box30328_26_gram10_left_eq : splitChild? row30328Orientation.signs box30328_26_gram10_run0 0 0 0 5 (95592158019744) false = box30328_26_gram10_left := by decide +kernel

private def box30328_26_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram10_run0 0 0 0 5 (95592158019744) true).map Grid.toRows)
private def box30328_26_gram10_right : Option (Grid 12) := box30328_26_gram10_rightRows.map Grid.ofRows
private theorem box30328_26_gram10_right_eq : splitChild? row30328Orientation.signs box30328_26_gram10_run0 0 0 0 5 (95592158019744) true = box30328_26_gram10_right := by decide +kernel

private def box30328_26_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250))).map Grid.toRows)
private def box30328_26_gram11_run0 : Option (Grid 12) := box30328_26_gram11_run0Rows.map Grid.ofRows
private theorem box30328_26_gram11_run0_eq : (box30328_26_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250)) = box30328_26_gram11_run0 := by decide +kernel

private theorem box30328_26_gram11_run : box30328_26_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250) = box30328_26_gram11_run0 :=
  box30328_26_gram11_run0_eq

def box30328_26_gram11 : Tree 12 := .close 6 0x75b0b0a7a072a052b0517250
private theorem box30328_26_gram11_checked : box30328_26_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram11_run (by decide +kernel)

private def box30328_26_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram10_right.bind (run row30328Orientation.signs 15 0xa051a120a0b7b075a072b052b21072b5b052b210b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_26_gram12_run0 : Option (Grid 12) := box30328_26_gram12_run0Rows.map Grid.ofRows
private theorem box30328_26_gram12_run0_eq : (box30328_26_gram10_right.bind (run row30328Orientation.signs 15 0xa051a120a0b7b075a072b052b21072b5b052b210b0a7a0b5b052a0512150)) = box30328_26_gram12_run0 := by decide +kernel

private theorem box30328_26_gram12_run : box30328_26_gram10_right.bind (run row30328Orientation.signs 15 0xa051a120a0b7b075a072b052b21072b5b052b210b0a7a0b5b052a0512150) = box30328_26_gram12_run0 :=
  box30328_26_gram12_run0_eq

def box30328_26_gram12 : Tree 12 := .close 15 0xa051a120a0b7b075a072b052b21072b5b052b210b0a7a0b5b052a0512150
private theorem box30328_26_gram12_checked : box30328_26_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram12_run (by decide +kernel)

def box30328_26_gram10 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (95592158019744) box30328_26_gram11 box30328_26_gram12
private theorem box30328_26_gram10_checked : box30328_26_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram10_run box30328_26_gram10_left_eq box30328_26_gram10_right_eq box30328_26_gram11_checked box30328_26_gram12_checked

def box30328_26_gram6 : Tree 12 := .split 1 0xb073 5 7 (-168022305513772) box30328_26_gram7 box30328_26_gram10
theorem box30328_26_gram6_checked : box30328_26_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram6_run box30328_26_gram6_left_eq box30328_26_gram6_right_eq box30328_26_gram7_checked box30328_26_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
