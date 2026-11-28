module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box14.Bounds

/-! # Gram checks for row 30328 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_14_gram14_run0 : Option (Grid 12) := box30328_14_gram14_run0Rows.map Grid.ofRows
private theorem box30328_14_gram14_run0_eq : (box30328_14_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_14_gram14_run0 := by decide +kernel

private theorem box30328_14_gram14_run : box30328_14_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_14_gram14_run0 :=
  box30328_14_gram14_run0_eq

private def box30328_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram14_run0 0 0 5 7 (-162901746980322) false).map Grid.toRows)
private def box30328_14_gram14_left : Option (Grid 12) := box30328_14_gram14_leftRows.map Grid.ofRows
private theorem box30328_14_gram14_left_eq : splitChild? row30328Orientation.signs box30328_14_gram14_run0 0 0 5 7 (-162901746980322) false = box30328_14_gram14_left := by decide +kernel

private def box30328_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram14_run0 0 0 5 7 (-162901746980322) true).map Grid.toRows)
private def box30328_14_gram14_right : Option (Grid 12) := box30328_14_gram14_rightRows.map Grid.ofRows
private theorem box30328_14_gram14_right_eq : splitChild? row30328Orientation.signs box30328_14_gram14_run0 0 0 5 7 (-162901746980322) true = box30328_14_gram14_right := by decide +kernel

private def box30328_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram14_left.bind (run row30328Orientation.signs 30 0x70a5a075a072a05175a050a772b5b2a570a5a072a051ba70a120721072b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_14_gram15_run0 : Option (Grid 12) := box30328_14_gram15_run0Rows.map Grid.ofRows
private theorem box30328_14_gram15_run0_eq : (box30328_14_gram14_left.bind (run row30328Orientation.signs 30 0x70a5a075a072a05175a050a772b5b2a570a5a072a051ba70a120721072b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75)) = box30328_14_gram15_run0 := by decide +kernel

private theorem box30328_14_gram15_run : box30328_14_gram14_left.bind (run row30328Orientation.signs 30 0x70a5a075a072a05175a050a772b5b2a570a5a072a051ba70a120721072b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75) = box30328_14_gram15_run0 :=
  box30328_14_gram15_run0_eq

def box30328_14_gram15 : Tree 12 := .close 30 0x70a5a075a072a05175a050a772b5b2a570a5a072a051ba70a120721072b5b2a571a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_14_gram15_checked : box30328_14_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram15_run (by decide +kernel)

private def box30328_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram14_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5b052b210b0a7a072b05272b5b2a572a5ba75))).map Grid.toRows)
private def box30328_14_gram16_run0 : Option (Grid 12) := box30328_14_gram16_run0Rows.map Grid.ofRows
private theorem box30328_14_gram16_run0_eq : (box30328_14_gram14_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5b052b210b0a7a072b05272b5b2a572a5ba75)) = box30328_14_gram16_run0 := by decide +kernel

private theorem box30328_14_gram16_run : box30328_14_gram14_right.bind (run row30328Orientation.signs 12 0x75b0b0a7a0b5b052b210b0a7a072b05272b5b2a572a5ba75) = box30328_14_gram16_run0 :=
  box30328_14_gram16_run0_eq

def box30328_14_gram16 : Tree 12 := .close 12 0x75b0b0a7a0b5b052b210b0a7a072b05272b5b2a572a5ba75
private theorem box30328_14_gram16_checked : box30328_14_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram16_run (by decide +kernel)

def box30328_14_gram14 : Tree 12 := .split 1 0xb073 5 7 (-162901746980322) box30328_14_gram15 box30328_14_gram16
theorem box30328_14_gram14_checked : box30328_14_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram14_run box30328_14_gram14_left_eq box30328_14_gram14_right_eq box30328_14_gram15_checked box30328_14_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
