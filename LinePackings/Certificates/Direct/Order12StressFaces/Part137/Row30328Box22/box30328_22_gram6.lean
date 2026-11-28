module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_22_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_22_gram6_run0 : Option (Grid 12) := box30328_22_gram6_run0Rows.map Grid.ofRows
private theorem box30328_22_gram6_run0_eq : (box30328_22_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_22_gram6_run0 := by decide +kernel

private theorem box30328_22_gram6_run : box30328_22_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_22_gram6_run0 :=
  box30328_22_gram6_run0_eq

private def box30328_22_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram6_run0 0 0 5 7 (-166255716338878) false).map Grid.toRows)
private def box30328_22_gram6_left : Option (Grid 12) := box30328_22_gram6_leftRows.map Grid.ofRows
private theorem box30328_22_gram6_left_eq : splitChild? row30328Orientation.signs box30328_22_gram6_run0 0 0 5 7 (-166255716338878) false = box30328_22_gram6_left := by decide +kernel

private def box30328_22_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram6_run0 0 0 5 7 (-166255716338878) true).map Grid.toRows)
private def box30328_22_gram6_right : Option (Grid 12) := box30328_22_gram6_rightRows.map Grid.ofRows
private theorem box30328_22_gram6_right_eq : splitChild? row30328Orientation.signs box30328_22_gram6_run0 0 0 5 7 (-166255716338878) true = box30328_22_gram6_right := by decide +kernel

private def box30328_22_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram6_left.bind (run row30328Orientation.signs 19 0x71a5a120a072721071a5a120a072721071a5a120a07272a0a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_22_gram7_run0 : Option (Grid 12) := box30328_22_gram7_run0Rows.map Grid.ofRows
private theorem box30328_22_gram7_run0_eq : (box30328_22_gram6_left.bind (run row30328Orientation.signs 19 0x71a5a120a072721071a5a120a072721071a5a120a07272a0a072a05172b5a1b5b2a572a5ba75)) = box30328_22_gram7_run0 := by decide +kernel

private theorem box30328_22_gram7_run : box30328_22_gram6_left.bind (run row30328Orientation.signs 19 0x71a5a120a072721071a5a120a072721071a5a120a07272a0a072a05172b5a1b5b2a572a5ba75) = box30328_22_gram7_run0 :=
  box30328_22_gram7_run0_eq

private def box30328_22_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram7_run0 0 0 0 5 (93948630028776) false).map Grid.toRows)
private def box30328_22_gram7_left : Option (Grid 12) := box30328_22_gram7_leftRows.map Grid.ofRows
private theorem box30328_22_gram7_left_eq : splitChild? row30328Orientation.signs box30328_22_gram7_run0 0 0 0 5 (93948630028776) false = box30328_22_gram7_left := by decide +kernel

private def box30328_22_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram7_run0 0 0 0 5 (93948630028776) true).map Grid.toRows)
private def box30328_22_gram7_right : Option (Grid 12) := box30328_22_gram7_rightRows.map Grid.ofRows
private theorem box30328_22_gram7_right_eq : splitChild? row30328Orientation.signs box30328_22_gram7_run0 0 0 0 5 (93948630028776) true = box30328_22_gram7_right := by decide +kernel

private def box30328_22_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram7_left.bind (run row30328Orientation.signs 7 0x70a5a075a05175a0a120a0512150))).map Grid.toRows)
private def box30328_22_gram8_run0 : Option (Grid 12) := box30328_22_gram8_run0Rows.map Grid.ofRows
private theorem box30328_22_gram8_run0_eq : (box30328_22_gram7_left.bind (run row30328Orientation.signs 7 0x70a5a075a05175a0a120a0512150)) = box30328_22_gram8_run0 := by decide +kernel

private theorem box30328_22_gram8_run : box30328_22_gram7_left.bind (run row30328Orientation.signs 7 0x70a5a075a05175a0a120a0512150) = box30328_22_gram8_run0 :=
  box30328_22_gram8_run0_eq

def box30328_22_gram8 : Tree 12 := .close 7 0x70a5a075a05175a0a120a0512150
private theorem box30328_22_gram8_checked : box30328_22_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram8_run (by decide +kernel)

private def box30328_22_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram7_right.bind (run row30328Orientation.signs 26 0x70a5a075a072a05175a0a12050a772b570a5a072b271a051a120721072b571a5a072b271a1207120721072b5b271215071207210))).map Grid.toRows)
private def box30328_22_gram9_run0 : Option (Grid 12) := box30328_22_gram9_run0Rows.map Grid.ofRows
private theorem box30328_22_gram9_run0_eq : (box30328_22_gram7_right.bind (run row30328Orientation.signs 26 0x70a5a075a072a05175a0a12050a772b570a5a072b271a051a120721072b571a5a072b271a1207120721072b5b271215071207210)) = box30328_22_gram9_run0 := by decide +kernel

private theorem box30328_22_gram9_run : box30328_22_gram7_right.bind (run row30328Orientation.signs 26 0x70a5a075a072a05175a0a12050a772b570a5a072b271a051a120721072b571a5a072b271a1207120721072b5b271215071207210) = box30328_22_gram9_run0 :=
  box30328_22_gram9_run0_eq

def box30328_22_gram9 : Tree 12 := .close 26 0x70a5a075a072a05175a0a12050a772b570a5a072b271a051a120721072b571a5a072b271a1207120721072b5b271215071207210
private theorem box30328_22_gram9_checked : box30328_22_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram9_run (by decide +kernel)

def box30328_22_gram7 : Tree 12 := .split 19 0x71a5a120a072721071a5a120a072721071a5a120a07272a0a072a05172b5a1b5b2a572a5ba75 0 5 (93948630028776) box30328_22_gram8 box30328_22_gram9
private theorem box30328_22_gram7_checked : box30328_22_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram7_run box30328_22_gram7_left_eq box30328_22_gram7_right_eq box30328_22_gram8_checked box30328_22_gram9_checked

private def box30328_22_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram6_right.bind (run row30328Orientation.signs 27 0x50a7a076a6b570a560756052a0516570a120a0b7a0726072b05272a072b5a072b210b0a772b5b052a05172a0b210b0a7a1b5a0b5ba75))).map Grid.toRows)
private def box30328_22_gram10_run0 : Option (Grid 12) := box30328_22_gram10_run0Rows.map Grid.ofRows
private theorem box30328_22_gram10_run0_eq : (box30328_22_gram6_right.bind (run row30328Orientation.signs 27 0x50a7a076a6b570a560756052a0516570a120a0b7a0726072b05272a072b5a072b210b0a772b5b052a05172a0b210b0a7a1b5a0b5ba75)) = box30328_22_gram10_run0 := by decide +kernel

private theorem box30328_22_gram10_run : box30328_22_gram6_right.bind (run row30328Orientation.signs 27 0x50a7a076a6b570a560756052a0516570a120a0b7a0726072b05272a072b5a072b210b0a772b5b052a05172a0b210b0a7a1b5a0b5ba75) = box30328_22_gram10_run0 :=
  box30328_22_gram10_run0_eq

def box30328_22_gram10 : Tree 12 := .close 27 0x50a7a076a6b570a560756052a0516570a120a0b7a0726072b05272a072b5a072b210b0a772b5b052a05172a0b210b0a7a1b5a0b5ba75
private theorem box30328_22_gram10_checked : box30328_22_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram10_run (by decide +kernel)

def box30328_22_gram6 : Tree 12 := .split 1 0xb073 5 7 (-166255716338878) box30328_22_gram7 box30328_22_gram10
theorem box30328_22_gram6_checked : box30328_22_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram6_run box30328_22_gram6_left_eq box30328_22_gram6_right_eq box30328_22_gram7_checked box30328_22_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
