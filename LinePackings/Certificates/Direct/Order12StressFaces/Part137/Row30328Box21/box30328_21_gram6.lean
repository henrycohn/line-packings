module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_21_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_21_gram6_run0 : Option (Grid 12) := box30328_21_gram6_run0Rows.map Grid.ofRows
private theorem box30328_21_gram6_run0_eq : (box30328_21_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_21_gram6_run0 := by decide +kernel

private theorem box30328_21_gram6_run : box30328_21_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_21_gram6_run0 :=
  box30328_21_gram6_run0_eq

private def box30328_21_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram6_run0 0 0 5 7 (-165823544513198) false).map Grid.toRows)
private def box30328_21_gram6_left : Option (Grid 12) := box30328_21_gram6_leftRows.map Grid.ofRows
private theorem box30328_21_gram6_left_eq : splitChild? row30328Orientation.signs box30328_21_gram6_run0 0 0 5 7 (-165823544513198) false = box30328_21_gram6_left := by decide +kernel

private def box30328_21_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram6_run0 0 0 5 7 (-165823544513198) true).map Grid.toRows)
private def box30328_21_gram6_right : Option (Grid 12) := box30328_21_gram6_rightRows.map Grid.ofRows
private theorem box30328_21_gram6_right_eq : splitChild? row30328Orientation.signs box30328_21_gram6_run0 0 0 5 7 (-165823544513198) true = box30328_21_gram6_right := by decide +kernel

private def box30328_21_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram6_left.bind (run row30328Orientation.signs 32 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052a051ba70a120721072b5b2a571a5a072a051ba70a120721071a5a072a051a120721071a5a072a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_21_gram7_run0 : Option (Grid 12) := box30328_21_gram7_run0Rows.map Grid.ofRows
private theorem box30328_21_gram7_run0_eq : (box30328_21_gram6_left.bind (run row30328Orientation.signs 32 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052a051ba70a120721072b5b2a571a5a072a051ba70a120721071a5a072a051a120721071a5a072a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_21_gram7_run0 := by decide +kernel

private def box30328_21_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram7_run0.bind (run row30328Orientation.signs 32 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052))).map Grid.toRows)
private def box30328_21_gram7_run32 : Option (Grid 12) := box30328_21_gram7_run32Rows.map Grid.ofRows
private theorem box30328_21_gram7_run32_eq : (box30328_21_gram7_run0.bind (run row30328Orientation.signs 32 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052)) = box30328_21_gram7_run32 := by decide +kernel

private def box30328_21_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram7_run32.bind (run row30328Orientation.signs 19 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150))).map Grid.toRows)
private def box30328_21_gram7_run64 : Option (Grid 12) := box30328_21_gram7_run64Rows.map Grid.ofRows
private theorem box30328_21_gram7_run64_eq : (box30328_21_gram7_run32.bind (run row30328Orientation.signs 19 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150)) = box30328_21_gram7_run64 := by decide +kernel

private theorem box30328_21_gram7_run : box30328_21_gram6_left.bind (run row30328Orientation.signs 83 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052a051ba70a120721072b5b2a571a5a072a051ba70a120721071a5a072a051a120721071a5a072a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_21_gram7_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052a051ba70a120721072b5b2a571a5a072a051ba70a120721071a5a072a051a120721071a5a072a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75 box30328_21_gram7_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052 box30328_21_gram7_run32_eq (box30328_21_gram7_run64_eq))

private def box30328_21_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram7_run64 0 0 5 7 (-192301995916845) false).map Grid.toRows)
private def box30328_21_gram7_left : Option (Grid 12) := box30328_21_gram7_leftRows.map Grid.ofRows
private theorem box30328_21_gram7_left_eq : splitChild? row30328Orientation.signs box30328_21_gram7_run64 0 0 5 7 (-192301995916845) false = box30328_21_gram7_left := by decide +kernel

private def box30328_21_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram7_run64 0 0 5 7 (-192301995916845) true).map Grid.toRows)
private def box30328_21_gram7_right : Option (Grid 12) := box30328_21_gram7_rightRows.map Grid.ofRows
private theorem box30328_21_gram7_right_eq : splitChild? row30328Orientation.signs box30328_21_gram7_run64 0 0 5 7 (-192301995916845) true = box30328_21_gram7_right := by decide +kernel

private def box30328_21_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram7_left.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_21_gram8_run0 : Option (Grid 12) := box30328_21_gram8_run0Rows.map Grid.ofRows
private theorem box30328_21_gram8_run0_eq : (box30328_21_gram7_left.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_21_gram8_run0 := by decide +kernel

private theorem box30328_21_gram8_run : box30328_21_gram7_left.bind (run row30328Orientation.signs 2 0x71507120) = box30328_21_gram8_run0 :=
  box30328_21_gram8_run0_eq

def box30328_21_gram8 : Tree 12 := .close 2 0x71507120
private theorem box30328_21_gram8_checked : box30328_21_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram8_run (by decide +kernel)

private def box30328_21_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram7_right.bind (run row30328Orientation.signs 2 0x71507120))).map Grid.toRows)
private def box30328_21_gram9_run0 : Option (Grid 12) := box30328_21_gram9_run0Rows.map Grid.ofRows
private theorem box30328_21_gram9_run0_eq : (box30328_21_gram7_right.bind (run row30328Orientation.signs 2 0x71507120)) = box30328_21_gram9_run0 := by decide +kernel

private theorem box30328_21_gram9_run : box30328_21_gram7_right.bind (run row30328Orientation.signs 2 0x71507120) = box30328_21_gram9_run0 :=
  box30328_21_gram9_run0_eq

def box30328_21_gram9 : Tree 12 := .close 2 0x71507120
private theorem box30328_21_gram9_checked : box30328_21_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram9_run (by decide +kernel)

def box30328_21_gram7 : Tree 12 := .split 83 0x50a772b570a5a072b271a05175a021702150721050a772b571a570a5a072b271a05175a02150a1207120721050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a120721072b5b2a571a5a072b052a051ba70a120721072b5b2a571a5a072a051ba70a120721071a5a072a051a120721071a5a072a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75 5 7 (-192301995916845) box30328_21_gram8 box30328_21_gram9
private theorem box30328_21_gram7_checked : box30328_21_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram7_run box30328_21_gram7_left_eq box30328_21_gram7_right_eq box30328_21_gram8_checked box30328_21_gram9_checked

private def box30328_21_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram6_right.bind (run row30328Orientation.signs 17 0x76526570721071a5607272a0a1b7a072712072b571a572a0b210b0a7a1b5a0b5ba75))).map Grid.toRows)
private def box30328_21_gram10_run0 : Option (Grid 12) := box30328_21_gram10_run0Rows.map Grid.ofRows
private theorem box30328_21_gram10_run0_eq : (box30328_21_gram6_right.bind (run row30328Orientation.signs 17 0x76526570721071a5607272a0a1b7a072712072b571a572a0b210b0a7a1b5a0b5ba75)) = box30328_21_gram10_run0 := by decide +kernel

private theorem box30328_21_gram10_run : box30328_21_gram6_right.bind (run row30328Orientation.signs 17 0x76526570721071a5607272a0a1b7a072712072b571a572a0b210b0a7a1b5a0b5ba75) = box30328_21_gram10_run0 :=
  box30328_21_gram10_run0_eq

def box30328_21_gram10 : Tree 12 := .close 17 0x76526570721071a5607272a0a1b7a072712072b571a572a0b210b0a7a1b5a0b5ba75
private theorem box30328_21_gram10_checked : box30328_21_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram10_run (by decide +kernel)

def box30328_21_gram6 : Tree 12 := .split 1 0xb073 5 7 (-165823544513198) box30328_21_gram7 box30328_21_gram10
theorem box30328_21_gram6_checked : box30328_21_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram6_run box30328_21_gram6_left_eq box30328_21_gram6_right_eq box30328_21_gram7_checked box30328_21_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
