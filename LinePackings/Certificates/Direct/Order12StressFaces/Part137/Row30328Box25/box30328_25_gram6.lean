module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram6_run : box30328_25_gram5_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram5_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram5_left

private def box30328_25_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram5_left 0 0 5 7 (-167574922948755) false).map Grid.toRows)
private def box30328_25_gram6_left : Option (Grid 12) := box30328_25_gram6_leftRows.map Grid.ofRows
private theorem box30328_25_gram6_left_eq : splitChild? row30328Orientation.signs box30328_25_gram5_left 0 0 5 7 (-167574922948755) false = box30328_25_gram6_left := by decide +kernel

private def box30328_25_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram5_left 0 0 5 7 (-167574922948755) true).map Grid.toRows)
private def box30328_25_gram6_right : Option (Grid 12) := box30328_25_gram6_rightRows.map Grid.ofRows
private theorem box30328_25_gram6_right_eq : splitChild? row30328Orientation.signs box30328_25_gram5_left 0 0 5 7 (-167574922948755) true = box30328_25_gram6_right := by decide +kernel

private def box30328_25_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram6_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram7_run0 : Option (Grid 12) := box30328_25_gram7_run0Rows.map Grid.ofRows
private theorem box30328_25_gram7_run0_eq : (box30328_25_gram6_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75)) = box30328_25_gram7_run0 := by decide +kernel

private theorem box30328_25_gram7_run : box30328_25_gram6_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75) = box30328_25_gram7_run0 :=
  box30328_25_gram7_run0_eq

private def box30328_25_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram7_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram7_left : Option (Grid 12) := box30328_25_gram7_leftRows.map Grid.ofRows
private theorem box30328_25_gram7_left_eq : splitChild? row30328Orientation.signs box30328_25_gram7_run0 0 0 0 5 (95180821442663) false = box30328_25_gram7_left := by decide +kernel

private def box30328_25_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram7_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram7_right : Option (Grid 12) := box30328_25_gram7_rightRows.map Grid.ofRows
private theorem box30328_25_gram7_right_eq : splitChild? row30328Orientation.signs box30328_25_gram7_run0 0 0 0 5 (95180821442663) true = box30328_25_gram7_right := by decide +kernel

private def box30328_25_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram7_left.bind (run row30328Orientation.signs 20 0x70a5a075a05175a0a120a072a051a12072b5a072b271a051721071a5a120a07271207210a0512150))).map Grid.toRows)
private def box30328_25_gram8_run0 : Option (Grid 12) := box30328_25_gram8_run0Rows.map Grid.ofRows
private theorem box30328_25_gram8_run0_eq : (box30328_25_gram7_left.bind (run row30328Orientation.signs 20 0x70a5a075a05175a0a120a072a051a12072b5a072b271a051721071a5a120a07271207210a0512150)) = box30328_25_gram8_run0 := by decide +kernel

private theorem box30328_25_gram8_run : box30328_25_gram7_left.bind (run row30328Orientation.signs 20 0x70a5a075a05175a0a120a072a051a12072b5a072b271a051721071a5a120a07271207210a0512150) = box30328_25_gram8_run0 :=
  box30328_25_gram8_run0_eq

def box30328_25_gram8 : Tree 12 := .close 20 0x70a5a075a05175a0a120a072a051a12072b5a072b271a051721071a5a120a07271207210a0512150
private theorem box30328_25_gram8_checked : box30328_25_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram8_run (by decide +kernel)

private def box30328_25_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120721072b571a5a072b271a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a1207210b0a5b052a0512150))).map Grid.toRows)
private def box30328_25_gram9_run0 : Option (Grid 12) := box30328_25_gram9_run0Rows.map Grid.ofRows
private theorem box30328_25_gram9_run0_eq : (box30328_25_gram7_right.bind (run row30328Orientation.signs 32 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120721072b571a5a072b271a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a1207210b0a5b052a0512150)) = box30328_25_gram9_run0 := by decide +kernel

private def box30328_25_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram9_run0.bind (run row30328Orientation.signs 17 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120))).map Grid.toRows)
private def box30328_25_gram9_run32 : Option (Grid 12) := box30328_25_gram9_run32Rows.map Grid.ofRows
private theorem box30328_25_gram9_run32_eq : (box30328_25_gram9_run0.bind (run row30328Orientation.signs 17 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120)) = box30328_25_gram9_run32 := by decide +kernel

private theorem box30328_25_gram9_run : box30328_25_gram7_right.bind (run row30328Orientation.signs 49 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120721072b571a5a072b271a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a1207210b0a5b052a0512150) = box30328_25_gram9_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120721072b571a5a072b271a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a1207210b0a5b052a0512150 box30328_25_gram9_run0_eq (box30328_25_gram9_run32_eq)

def box30328_25_gram9 : Tree 12 := .close 49 0x70a5a075a07275a0721050a772b571a570a5a07275a072b5a072b271a051a1207120721072b571a5a072b271a1207120721072b571a5a072b271a1207120721072b5b2a571a5a072ba70a12072b5b2a5a072a051ba70a1207210b0a5b052a0512150
private theorem box30328_25_gram9_checked : box30328_25_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram9_run (by decide +kernel)

def box30328_25_gram7 : Tree 12 := .split 12 0xa07272a0a07272a071a5a072a051712072b5a1b5b2a5ba75 0 5 (95180821442663) box30328_25_gram8 box30328_25_gram9
private theorem box30328_25_gram7_checked : box30328_25_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram7_run box30328_25_gram7_left_eq box30328_25_gram7_right_eq box30328_25_gram8_checked box30328_25_gram9_checked

private def box30328_25_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram10_run0 : Option (Grid 12) := box30328_25_gram10_run0Rows.map Grid.ofRows
private theorem box30328_25_gram10_run0_eq : (box30328_25_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_25_gram10_run0 := by decide +kernel

private theorem box30328_25_gram10_run : box30328_25_gram6_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_25_gram10_run0 :=
  box30328_25_gram10_run0_eq

private def box30328_25_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram10_run0 0 0 0 5 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram10_left : Option (Grid 12) := box30328_25_gram10_leftRows.map Grid.ofRows
private theorem box30328_25_gram10_left_eq : splitChild? row30328Orientation.signs box30328_25_gram10_run0 0 0 0 5 (95180821442663) false = box30328_25_gram10_left := by decide +kernel

private def box30328_25_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram10_run0 0 0 0 5 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram10_right : Option (Grid 12) := box30328_25_gram10_rightRows.map Grid.ofRows
private theorem box30328_25_gram10_right_eq : splitChild? row30328Orientation.signs box30328_25_gram10_run0 0 0 0 5 (95180821442663) true = box30328_25_gram10_right := by decide +kernel

private def box30328_25_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250))).map Grid.toRows)
private def box30328_25_gram11_run0 : Option (Grid 12) := box30328_25_gram11_run0Rows.map Grid.ofRows
private theorem box30328_25_gram11_run0_eq : (box30328_25_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250)) = box30328_25_gram11_run0 := by decide +kernel

private theorem box30328_25_gram11_run : box30328_25_gram10_left.bind (run row30328Orientation.signs 6 0x75b0b0a7a072a052b0517250) = box30328_25_gram11_run0 :=
  box30328_25_gram11_run0_eq

def box30328_25_gram11 : Tree 12 := .close 6 0x75b0b0a7a072a052b0517250
private theorem box30328_25_gram11_checked : box30328_25_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram11_run (by decide +kernel)

private def box30328_25_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram10_right.bind (run row30328Orientation.signs 12 0xa051a120a0b7a0b5b075b052b210b0a7a0b5b052a0512150))).map Grid.toRows)
private def box30328_25_gram12_run0 : Option (Grid 12) := box30328_25_gram12_run0Rows.map Grid.ofRows
private theorem box30328_25_gram12_run0_eq : (box30328_25_gram10_right.bind (run row30328Orientation.signs 12 0xa051a120a0b7a0b5b075b052b210b0a7a0b5b052a0512150)) = box30328_25_gram12_run0 := by decide +kernel

private theorem box30328_25_gram12_run : box30328_25_gram10_right.bind (run row30328Orientation.signs 12 0xa051a120a0b7a0b5b075b052b210b0a7a0b5b052a0512150) = box30328_25_gram12_run0 :=
  box30328_25_gram12_run0_eq

def box30328_25_gram12 : Tree 12 := .close 12 0xa051a120a0b7a0b5b075b052b210b0a7a0b5b052a0512150
private theorem box30328_25_gram12_checked : box30328_25_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram12_run (by decide +kernel)

def box30328_25_gram10 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (95180821442663) box30328_25_gram11 box30328_25_gram12
private theorem box30328_25_gram10_checked : box30328_25_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram6_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram10_run box30328_25_gram10_left_eq box30328_25_gram10_right_eq box30328_25_gram11_checked box30328_25_gram12_checked

def box30328_25_gram6 : Tree 12 := .split 0 0x0 5 7 (-167574922948755) box30328_25_gram7 box30328_25_gram10
theorem box30328_25_gram6_checked : box30328_25_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram5_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram6_run box30328_25_gram6_left_eq box30328_25_gram6_right_eq box30328_25_gram7_checked box30328_25_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
