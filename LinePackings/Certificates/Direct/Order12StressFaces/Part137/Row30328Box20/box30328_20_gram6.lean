module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram5_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_20_gram6_run0 : Option (Grid 12) := box30328_20_gram6_run0Rows.map Grid.ofRows
private theorem box30328_20_gram6_run0_eq : (box30328_20_gram5_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_20_gram6_run0 := by decide +kernel

private theorem box30328_20_gram6_run : box30328_20_gram5_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_20_gram6_run0 :=
  box30328_20_gram6_run0_eq

private def box30328_20_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram6_run0 0 0 5 7 (-165395113538820) false).map Grid.toRows)
private def box30328_20_gram6_left : Option (Grid 12) := box30328_20_gram6_leftRows.map Grid.ofRows
private theorem box30328_20_gram6_left_eq : splitChild? row30328Orientation.signs box30328_20_gram6_run0 0 0 5 7 (-165395113538820) false = box30328_20_gram6_left := by decide +kernel

private def box30328_20_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram6_run0 0 0 5 7 (-165395113538820) true).map Grid.toRows)
private def box30328_20_gram6_right : Option (Grid 12) := box30328_20_gram6_rightRows.map Grid.ofRows
private theorem box30328_20_gram6_right_eq : splitChild? row30328Orientation.signs box30328_20_gram6_run0 0 0 5 7 (-165395113538820) true = box30328_20_gram6_right := by decide +kernel

private def box30328_20_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram6_left.bind (run row30328Orientation.signs 32 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram7_run0 : Option (Grid 12) := box30328_20_gram7_run0Rows.map Grid.ofRows
private theorem box30328_20_gram7_run0_eq : (box30328_20_gram6_left.bind (run row30328Orientation.signs 32 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a5ba75)) = box30328_20_gram7_run0 := by decide +kernel

private def box30328_20_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram7_run0.bind (run row30328Orientation.signs 29 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072))).map Grid.toRows)
private def box30328_20_gram7_run32 : Option (Grid 12) := box30328_20_gram7_run32Rows.map Grid.ofRows
private theorem box30328_20_gram7_run32_eq : (box30328_20_gram7_run0.bind (run row30328Orientation.signs 29 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072)) = box30328_20_gram7_run32 := by decide +kernel

private theorem box30328_20_gram7_run : box30328_20_gram6_left.bind (run row30328Orientation.signs 61 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a5ba75) = box30328_20_gram7_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a5ba75 box30328_20_gram7_run0_eq (box30328_20_gram7_run32_eq)

def box30328_20_gram7 : Tree 12 := .close 61 0xa075a07270525071705175a07120721050a772b5a072b271a05175a02170215050a772b571a570a5a072b271a051a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a120721071a5a072a051a1207210a07272a071a5a072b052a05172b5a1b5b2a5ba75
private theorem box30328_20_gram7_checked : box30328_20_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram6_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram7_run (by decide +kernel)

private def box30328_20_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram6_right.bind (run row30328Orientation.signs 19 0x50a770a5a051a120a0b7a072b05272a0b21072b5a072b05272a0b210b0a772b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram8_run0 : Option (Grid 12) := box30328_20_gram8_run0Rows.map Grid.ofRows
private theorem box30328_20_gram8_run0_eq : (box30328_20_gram6_right.bind (run row30328Orientation.signs 19 0x50a770a5a051a120a0b7a072b05272a0b21072b5a072b05272a0b210b0a772b5a0b5b2a5ba75)) = box30328_20_gram8_run0 := by decide +kernel

private theorem box30328_20_gram8_run : box30328_20_gram6_right.bind (run row30328Orientation.signs 19 0x50a770a5a051a120a0b7a072b05272a0b21072b5a072b05272a0b210b0a772b5a0b5b2a5ba75) = box30328_20_gram8_run0 :=
  box30328_20_gram8_run0_eq

def box30328_20_gram8 : Tree 12 := .close 19 0x50a770a5a051a120a0b7a072b05272a0b21072b5a072b05272a0b210b0a772b5a0b5b2a5ba75
private theorem box30328_20_gram8_checked : box30328_20_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram8_run (by decide +kernel)

def box30328_20_gram6 : Tree 12 := .split 1 0xb073 5 7 (-165395113538820) box30328_20_gram7 box30328_20_gram8
theorem box30328_20_gram6_checked : box30328_20_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram6_run box30328_20_gram6_left_eq box30328_20_gram6_right_eq box30328_20_gram7_checked box30328_20_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
