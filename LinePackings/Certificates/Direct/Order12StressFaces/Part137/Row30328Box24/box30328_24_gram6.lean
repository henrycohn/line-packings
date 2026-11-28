module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_24_gram6_run0 : Option (Grid 12) := box30328_24_gram6_run0Rows.map Grid.ofRows
private theorem box30328_24_gram6_run0_eq : (box30328_24_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_24_gram6_run0 := by decide +kernel

private theorem box30328_24_gram6_run : box30328_24_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_24_gram6_run0 :=
  box30328_24_gram6_run0_eq

private def box30328_24_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram6_run0 0 0 5 7 (-167131380693633) false).map Grid.toRows)
private def box30328_24_gram6_left : Option (Grid 12) := box30328_24_gram6_leftRows.map Grid.ofRows
private theorem box30328_24_gram6_left_eq : splitChild? row30328Orientation.signs box30328_24_gram6_run0 0 0 5 7 (-167131380693633) false = box30328_24_gram6_left := by decide +kernel

private def box30328_24_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram6_run0 0 0 5 7 (-167131380693633) true).map Grid.toRows)
private def box30328_24_gram6_right : Option (Grid 12) := box30328_24_gram6_rightRows.map Grid.ofRows
private theorem box30328_24_gram6_right_eq : splitChild? row30328Orientation.signs box30328_24_gram6_run0 0 0 5 7 (-167131380693633) true = box30328_24_gram6_right := by decide +kernel

private def box30328_24_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram6_left.bind (run row30328Orientation.signs 13 0xa072721072a0a07272a071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram7_run0 : Option (Grid 12) := box30328_24_gram7_run0Rows.map Grid.ofRows
private theorem box30328_24_gram7_run0_eq : (box30328_24_gram6_left.bind (run row30328Orientation.signs 13 0xa072721072a0a07272a071a5a072a051712072b5a1b5b2a5ba75)) = box30328_24_gram7_run0 := by decide +kernel

private theorem box30328_24_gram7_run : box30328_24_gram6_left.bind (run row30328Orientation.signs 13 0xa072721072a0a07272a071a5a072a051712072b5a1b5b2a5ba75) = box30328_24_gram7_run0 :=
  box30328_24_gram7_run0_eq

private def box30328_24_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram7_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram7_left : Option (Grid 12) := box30328_24_gram7_leftRows.map Grid.ofRows
private theorem box30328_24_gram7_left_eq : splitChild? row30328Orientation.signs box30328_24_gram7_run0 0 0 0 5 (94769787918475) false = box30328_24_gram7_left := by decide +kernel

private def box30328_24_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram7_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram7_right : Option (Grid 12) := box30328_24_gram7_rightRows.map Grid.ofRows
private theorem box30328_24_gram7_right_eq : splitChild? row30328Orientation.signs box30328_24_gram7_run0 0 0 0 5 (94769787918475) true = box30328_24_gram7_right := by decide +kernel

private def box30328_24_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram7_left.bind (run row30328Orientation.signs 32 0x72512170715021507120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a12071207210b052a0512150))).map Grid.toRows)
private def box30328_24_gram8_run0 : Option (Grid 12) := box30328_24_gram8_run0Rows.map Grid.ofRows
private theorem box30328_24_gram8_run0_eq : (box30328_24_gram7_left.bind (run row30328Orientation.signs 32 0x72512170715021507120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a12071207210b052a0512150)) = box30328_24_gram8_run0 := by decide +kernel

private def box30328_24_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram8_run0.bind (run row30328Orientation.signs 8 0x72512170715021507120721050a772b5))).map Grid.toRows)
private def box30328_24_gram8_run32 : Option (Grid 12) := box30328_24_gram8_run32Rows.map Grid.ofRows
private theorem box30328_24_gram8_run32_eq : (box30328_24_gram8_run0.bind (run row30328Orientation.signs 8 0x72512170715021507120721050a772b5)) = box30328_24_gram8_run32 := by decide +kernel

private theorem box30328_24_gram8_run : box30328_24_gram7_left.bind (run row30328Orientation.signs 40 0x72512170715021507120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a12071207210b052a0512150) = box30328_24_gram8_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x72512170715021507120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a12071207210b052a0512150 box30328_24_gram8_run0_eq (box30328_24_gram8_run32_eq)

def box30328_24_gram8 : Tree 12 := .close 40 0x72512170715021507120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a570a5a072b271a051a1207120721072b5b2a571a570a5a072a051ba70a12071207210b052a0512150
private theorem box30328_24_gram8_checked : box30328_24_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram8_run (by decide +kernel)

private def box30328_24_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a07275a0721050a772b571a570a5a072b271a05175a0a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150))).map Grid.toRows)
private def box30328_24_gram9_run0 : Option (Grid 12) := box30328_24_gram9_run0Rows.map Grid.ofRows
private theorem box30328_24_gram9_run0_eq : (box30328_24_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a07275a0721050a772b571a570a5a072b271a05175a0a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150)) = box30328_24_gram9_run0 := by decide +kernel

private def box30328_24_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram9_run0.bind (run row30328Orientation.signs 9 0x70a5a075a07275a0721050a772b571a570a5))).map Grid.toRows)
private def box30328_24_gram9_run32 : Option (Grid 12) := box30328_24_gram9_run32Rows.map Grid.ofRows
private theorem box30328_24_gram9_run32_eq : (box30328_24_gram9_run0.bind (run row30328Orientation.signs 9 0x70a5a075a07275a0721050a772b571a570a5)) = box30328_24_gram9_run32 := by decide +kernel

private theorem box30328_24_gram9_run : box30328_24_gram7_right.bind (run row30328Orientation.signs 41 0x70a5a075a07275a0721050a772b571a570a5a072b271a05175a0a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150) = box30328_24_gram9_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x70a5a075a07275a0721050a772b571a570a5a072b271a05175a0a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150 box30328_24_gram9_run0_eq (box30328_24_gram9_run32_eq)

def box30328_24_gram9 : Tree 12 := .close 41 0x70a5a075a07275a0721050a772b571a570a5a072b271a05175a0a120721072b571a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150
private theorem box30328_24_gram9_checked : box30328_24_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram9_run (by decide +kernel)

def box30328_24_gram7 : Tree 12 := .split 13 0xa072721072a0a07272a071a5a072a051712072b5a1b5b2a5ba75 0 5 (94769787918475) box30328_24_gram8 box30328_24_gram9
private theorem box30328_24_gram7_checked : box30328_24_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram7_run box30328_24_gram7_left_eq box30328_24_gram7_right_eq box30328_24_gram8_checked box30328_24_gram9_checked

private def box30328_24_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram10_run0 : Option (Grid 12) := box30328_24_gram10_run0Rows.map Grid.ofRows
private theorem box30328_24_gram10_run0_eq : (box30328_24_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_24_gram10_run0 := by decide +kernel

private theorem box30328_24_gram10_run : box30328_24_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_24_gram10_run0 :=
  box30328_24_gram10_run0_eq

private def box30328_24_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram10_run0 0 0 0 5 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram10_left : Option (Grid 12) := box30328_24_gram10_leftRows.map Grid.ofRows
private theorem box30328_24_gram10_left_eq : splitChild? row30328Orientation.signs box30328_24_gram10_run0 0 0 0 5 (94769787918475) false = box30328_24_gram10_left := by decide +kernel

private def box30328_24_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram10_run0 0 0 0 5 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram10_right : Option (Grid 12) := box30328_24_gram10_rightRows.map Grid.ofRows
private theorem box30328_24_gram10_right_eq : splitChild? row30328Orientation.signs box30328_24_gram10_run0 0 0 0 5 (94769787918475) true = box30328_24_gram10_right := by decide +kernel

private def box30328_24_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250))).map Grid.toRows)
private def box30328_24_gram11_run0 : Option (Grid 12) := box30328_24_gram11_run0Rows.map Grid.ofRows
private theorem box30328_24_gram11_run0_eq : (box30328_24_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250)) = box30328_24_gram11_run0 := by decide +kernel

private theorem box30328_24_gram11_run : box30328_24_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250) = box30328_24_gram11_run0 :=
  box30328_24_gram11_run0_eq

def box30328_24_gram11 : Tree 12 := .close 6 0x75b0b0a7a072a052b0517250
private theorem box30328_24_gram11_checked : box30328_24_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram11_run (by decide +kernel)

private def box30328_24_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram10_right.bind (run row30328Orientation.signs 17 0xa02121a0a2502150a120a210a0b750b770b5b075b052b210b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_24_gram12_run0 : Option (Grid 12) := box30328_24_gram12_run0Rows.map Grid.ofRows
private theorem box30328_24_gram12_run0_eq : (box30328_24_gram10_right.bind (run row30328Orientation.signs 17 0xa02121a0a2502150a120a210a0b750b770b5b075b052b210b0a7a0b5b052a0512150)) = box30328_24_gram12_run0 := by decide +kernel

private theorem box30328_24_gram12_run : box30328_24_gram10_right.bind (run row30328Orientation.signs 17 0xa02121a0a2502150a120a210a0b750b770b5b075b052b210b0a7a0b5b052a0512150) = box30328_24_gram12_run0 :=
  box30328_24_gram12_run0_eq

def box30328_24_gram12 : Tree 12 := .close 17 0xa02121a0a2502150a120a210a0b750b770b5b075b052b210b0a7a0b5b052a0512150
private theorem box30328_24_gram12_checked : box30328_24_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram12_run (by decide +kernel)

def box30328_24_gram10 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (94769787918475) box30328_24_gram11 box30328_24_gram12
private theorem box30328_24_gram10_checked : box30328_24_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram10_run box30328_24_gram10_left_eq box30328_24_gram10_right_eq box30328_24_gram11_checked box30328_24_gram12_checked

def box30328_24_gram6 : Tree 12 := .split 1 0xb073 5 7 (-167131380693633) box30328_24_gram7 box30328_24_gram10
theorem box30328_24_gram6_checked : box30328_24_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram6_run box30328_24_gram6_left_eq box30328_24_gram6_right_eq box30328_24_gram7_checked box30328_24_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
