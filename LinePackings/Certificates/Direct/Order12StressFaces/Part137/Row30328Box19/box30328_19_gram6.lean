module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_19_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_19_gram6_run0 : Option (Grid 12) := box30328_19_gram6_run0Rows.map Grid.ofRows
private theorem box30328_19_gram6_run0_eq : (box30328_19_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_19_gram6_run0 := by decide +kernel

private theorem box30328_19_gram6_run : box30328_19_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_19_gram6_run0 :=
  box30328_19_gram6_run0_eq

private def box30328_19_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram6_run0 0 0 5 7 (-164970399199245) false).map Grid.toRows)
private def box30328_19_gram6_left : Option (Grid 12) := box30328_19_gram6_leftRows.map Grid.ofRows
private theorem box30328_19_gram6_left_eq : splitChild? row30328Orientation.signs box30328_19_gram6_run0 0 0 5 7 (-164970399199245) false = box30328_19_gram6_left := by decide +kernel

private def box30328_19_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram6_run0 0 0 5 7 (-164970399199245) true).map Grid.toRows)
private def box30328_19_gram6_right : Option (Grid 12) := box30328_19_gram6_rightRows.map Grid.ofRows
private theorem box30328_19_gram6_right_eq : splitChild? row30328Orientation.signs box30328_19_gram6_run0 0 0 5 7 (-164970399199245) true = box30328_19_gram6_right := by decide +kernel

private def box30328_19_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram6_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a072a05175a050a772b570a5a072b271a051a12050a772b5a072b271a051a1207120721072b5b2a571a5a072ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_19_gram7_run0 : Option (Grid 12) := box30328_19_gram7_run0Rows.map Grid.ofRows
private theorem box30328_19_gram7_run0_eq : (box30328_19_gram6_left.bind (run row30328Orientation.signs 32 0x50a770a5a075a072a05175a050a772b570a5a072b271a051a12050a772b5a072b271a051a1207120721072b5b2a571a5a072ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_19_gram7_run0 := by decide +kernel

private def box30328_19_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram7_run0.bind (run row30328Orientation.signs 12 0x50a770a5a075a072a05175a050a772b570a5a072b271a051))).map Grid.toRows)
private def box30328_19_gram7_run32 : Option (Grid 12) := box30328_19_gram7_run32Rows.map Grid.ofRows
private theorem box30328_19_gram7_run32_eq : (box30328_19_gram7_run0.bind (run row30328Orientation.signs 12 0x50a770a5a075a072a05175a050a772b570a5a072b271a051)) = box30328_19_gram7_run32 := by decide +kernel

private theorem box30328_19_gram7_run : box30328_19_gram6_left.bind (run row30328Orientation.signs 44 0x50a770a5a075a072a05175a050a772b570a5a072b271a051a12050a772b5a072b271a051a1207120721072b5b2a571a5a072ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_19_gram7_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x50a770a5a075a072a05175a050a772b570a5a072b271a051a12050a772b5a072b271a051a1207120721072b5b2a571a5a072ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75 box30328_19_gram7_run0_eq (box30328_19_gram7_run32_eq)

def box30328_19_gram7 : Tree 12 := .close 44 0x50a770a5a075a072a05175a050a772b570a5a072b271a051a12050a772b5a072b271a051a1207120721072b5b2a571a5a072ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_19_gram7_checked : box30328_19_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram6_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram7_run (by decide +kernel)

private def box30328_19_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram6_right.bind (run row30328Orientation.signs 15 0x50a770a5a051a120a0b7a072b05272a0b21072b5b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_19_gram8_run0 : Option (Grid 12) := box30328_19_gram8_run0Rows.map Grid.ofRows
private theorem box30328_19_gram8_run0_eq : (box30328_19_gram6_right.bind (run row30328Orientation.signs 15 0x50a770a5a051a120a0b7a072b05272a0b21072b5b052b210b0a7a0b5ba75)) = box30328_19_gram8_run0 := by decide +kernel

private theorem box30328_19_gram8_run : box30328_19_gram6_right.bind (run row30328Orientation.signs 15 0x50a770a5a051a120a0b7a072b05272a0b21072b5b052b210b0a7a0b5ba75) = box30328_19_gram8_run0 :=
  box30328_19_gram8_run0_eq

def box30328_19_gram8 : Tree 12 := .close 15 0x50a770a5a051a120a0b7a072b05272a0b21072b5b052b210b0a7a0b5ba75
private theorem box30328_19_gram8_checked : box30328_19_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram8_run (by decide +kernel)

def box30328_19_gram6 : Tree 12 := .split 1 0xb073 5 7 (-164970399199245) box30328_19_gram7 box30328_19_gram8
theorem box30328_19_gram6_checked : box30328_19_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram6_run box30328_19_gram6_left_eq box30328_19_gram6_right_eq box30328_19_gram7_checked box30328_19_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
