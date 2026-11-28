module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram6_run : box30328_23_gram5_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram5_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram5_left

private def box30328_23_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram5_left 0 0 5 7 (-166691653488424) false).map Grid.toRows)
private def box30328_23_gram6_left : Option (Grid 12) := box30328_23_gram6_leftRows.map Grid.ofRows
private theorem box30328_23_gram6_left_eq : splitChild? row30328Orientation.signs box30328_23_gram5_left 0 0 5 7 (-166691653488424) false = box30328_23_gram6_left := by decide +kernel

private def box30328_23_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram5_left 0 0 5 7 (-166691653488424) true).map Grid.toRows)
private def box30328_23_gram6_right : Option (Grid 12) := box30328_23_gram6_rightRows.map Grid.ofRows
private theorem box30328_23_gram6_right_eq : splitChild? row30328Orientation.signs box30328_23_gram5_left 0 0 5 7 (-166691653488424) true = box30328_23_gram6_right := by decide +kernel

private def box30328_23_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram6_left.bind (run row30328Orientation.signs 23 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721071a572a0a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram7_run0 : Option (Grid 12) := box30328_23_gram7_run0Rows.map Grid.ofRows
private theorem box30328_23_gram7_run0_eq : (box30328_23_gram6_left.bind (run row30328Orientation.signs 23 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721071a572a0a072a051712072b5a1b5b2a5ba75)) = box30328_23_gram7_run0 := by decide +kernel

private theorem box30328_23_gram7_run : box30328_23_gram6_left.bind (run row30328Orientation.signs 23 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721071a572a0a072a051712072b5a1b5b2a5ba75) = box30328_23_gram7_run0 :=
  box30328_23_gram7_run0_eq

private def box30328_23_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram7_run0 0 0 0 5 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram7_left : Option (Grid 12) := box30328_23_gram7_leftRows.map Grid.ofRows
private theorem box30328_23_gram7_left_eq : splitChild? row30328Orientation.signs box30328_23_gram7_run0 0 0 0 5 (94359057447178) false = box30328_23_gram7_left := by decide +kernel

private def box30328_23_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram7_run0 0 0 0 5 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram7_right : Option (Grid 12) := box30328_23_gram7_rightRows.map Grid.ofRows
private theorem box30328_23_gram7_right_eq : splitChild? row30328Orientation.signs box30328_23_gram7_run0 0 0 0 5 (94359057447178) true = box30328_23_gram7_right := by decide +kernel

private def box30328_23_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram7_left.bind (run row30328Orientation.signs 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721071a570a5a0512150a120))).map Grid.toRows)
private def box30328_23_gram8_run0 : Option (Grid 12) := box30328_23_gram8_run0Rows.map Grid.ofRows
private theorem box30328_23_gram8_run0_eq : (box30328_23_gram7_left.bind (run row30328Orientation.signs 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721071a570a5a0512150a120)) = box30328_23_gram8_run0 := by decide +kernel

private theorem box30328_23_gram8_run : box30328_23_gram7_left.bind (run row30328Orientation.signs 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721071a570a5a0512150a120) = box30328_23_gram8_run0 :=
  box30328_23_gram8_run0_eq

def box30328_23_gram8 : Tree 12 := .close 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721071a570a5a0512150a120
private theorem box30328_23_gram8_checked : box30328_23_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram8_run (by decide +kernel)

private def box30328_23_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0721050a772b571a570a5a172a072b27172b571a5b271a051a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150a120))).map Grid.toRows)
private def box30328_23_gram9_run0 : Option (Grid 12) := box30328_23_gram9_run0Rows.map Grid.ofRows
private theorem box30328_23_gram9_run0_eq : (box30328_23_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0721050a772b571a570a5a172a072b27172b571a5b271a051a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150a120)) = box30328_23_gram9_run0 := by decide +kernel

private theorem box30328_23_gram9_run : box30328_23_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a072a05175a0721050a772b571a570a5a172a072b27172b571a5b271a051a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150a120) = box30328_23_gram9_run0 :=
  box30328_23_gram9_run0_eq

def box30328_23_gram9 : Tree 12 := .close 32 0x70a5a075a072a05175a0721050a772b571a570a5a172a072b27172b571a5b271a051a1207120721072b5b2a571a5a072ba70a1207210b0a5b052a0512150a120
private theorem box30328_23_gram9_checked : box30328_23_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram9_run (by decide +kernel)

def box30328_23_gram7 : Tree 12 := .split 23 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721071a572a0a072a051712072b5a1b5b2a5ba75 0 5 (94359057447178) box30328_23_gram8 box30328_23_gram9
private theorem box30328_23_gram7_checked : box30328_23_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram7_run box30328_23_gram7_left_eq box30328_23_gram7_right_eq box30328_23_gram8_checked box30328_23_gram9_checked

private def box30328_23_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram6_right.bind (run row30328Orientation.signs 32 0x761071a56075615260526570a120a0b7b0a7a0726072a05172a0a1b772b5a072b05272a07120b21072b5a072b05272a0b21072b5b052b210b0a771a5a072b052a05165a772b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_23_gram10_run0 : Option (Grid 12) := box30328_23_gram10_run0Rows.map Grid.ofRows
private theorem box30328_23_gram10_run0_eq : (box30328_23_gram6_right.bind (run row30328Orientation.signs 32 0x761071a56075615260526570a120a0b7b0a7a0726072a05172a0a1b772b5a072b05272a07120b21072b5a072b05272a0b21072b5b052b210b0a771a5a072b052a05165a772b5a1b5b2a572a5ba75)) = box30328_23_gram10_run0 := by decide +kernel

private def box30328_23_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram10_run0.bind (run row30328Orientation.signs 7 0x761071a56075615260526570a120))).map Grid.toRows)
private def box30328_23_gram10_run32 : Option (Grid 12) := box30328_23_gram10_run32Rows.map Grid.ofRows
private theorem box30328_23_gram10_run32_eq : (box30328_23_gram10_run0.bind (run row30328Orientation.signs 7 0x761071a56075615260526570a120)) = box30328_23_gram10_run32 := by decide +kernel

private theorem box30328_23_gram10_run : box30328_23_gram6_right.bind (run row30328Orientation.signs 39 0x761071a56075615260526570a120a0b7b0a7a0726072a05172a0a1b772b5a072b05272a07120b21072b5a072b05272a0b21072b5b052b210b0a771a5a072b052a05165a772b5a1b5b2a572a5ba75) = box30328_23_gram10_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x761071a56075615260526570a120a0b7b0a7a0726072a05172a0a1b772b5a072b05272a07120b21072b5a072b05272a0b21072b5b052b210b0a771a5a072b052a05165a772b5a1b5b2a572a5ba75 box30328_23_gram10_run0_eq (box30328_23_gram10_run32_eq)

def box30328_23_gram10 : Tree 12 := .close 39 0x761071a56075615260526570a120a0b7b0a7a0726072a05172a0a1b772b5a072b05272a07120b21072b5a072b05272a0b21072b5b052b210b0a771a5a072b052a05165a772b5a1b5b2a572a5ba75
private theorem box30328_23_gram10_checked : box30328_23_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram10_run (by decide +kernel)

def box30328_23_gram6 : Tree 12 := .split 0 0x0 5 7 (-166691653488424) box30328_23_gram7 box30328_23_gram10
theorem box30328_23_gram6_checked : box30328_23_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram6_run box30328_23_gram6_left_eq box30328_23_gram6_right_eq box30328_23_gram7_checked box30328_23_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
