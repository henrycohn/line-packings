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
private def box30328_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram3_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150))).map Grid.toRows)
private def box30328_14_gram4_run0 : Option (Grid 12) := box30328_14_gram4_run0Rows.map Grid.ofRows
private theorem box30328_14_gram4_run0_eq : (box30328_14_gram3_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150)) = box30328_14_gram4_run0 := by decide +kernel

private theorem box30328_14_gram4_run : box30328_14_gram3_left.bind (run row30328Orientation.signs 5 0x50212150b05150212150) = box30328_14_gram4_run0 :=
  box30328_14_gram4_run0_eq

private def box30328_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram4_run0 0 0 0 7 (67499614214712) false).map Grid.toRows)
private def box30328_14_gram4_left : Option (Grid 12) := box30328_14_gram4_leftRows.map Grid.ofRows
private theorem box30328_14_gram4_left_eq : splitChild? row30328Orientation.signs box30328_14_gram4_run0 0 0 0 7 (67499614214712) false = box30328_14_gram4_left := by decide +kernel

private def box30328_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram4_run0 0 0 0 7 (67499614214712) true).map Grid.toRows)
private def box30328_14_gram4_right : Option (Grid 12) := box30328_14_gram4_rightRows.map Grid.ofRows
private theorem box30328_14_gram4_right_eq : splitChild? row30328Orientation.signs box30328_14_gram4_run0 0 0 0 7 (67499614214712) true = box30328_14_gram4_right := by decide +kernel

private def box30328_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram4_left.bind (run row30328Orientation.signs 12 0x70a5a075a07275b072a07230b0a770b5b0a7a05250212150))).map Grid.toRows)
private def box30328_14_gram5_run0 : Option (Grid 12) := box30328_14_gram5_run0Rows.map Grid.ofRows
private theorem box30328_14_gram5_run0_eq : (box30328_14_gram4_left.bind (run row30328Orientation.signs 12 0x70a5a075a07275b072a07230b0a770b5b0a7a05250212150)) = box30328_14_gram5_run0 := by decide +kernel

private theorem box30328_14_gram5_run : box30328_14_gram4_left.bind (run row30328Orientation.signs 12 0x70a5a075a07275b072a07230b0a770b5b0a7a05250212150) = box30328_14_gram5_run0 :=
  box30328_14_gram5_run0_eq

def box30328_14_gram5 : Tree 12 := .close 12 0x70a5a075a07275b072a07230b0a770b5b0a7a05250212150
private theorem box30328_14_gram5_checked : box30328_14_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram5_run (by decide +kernel)

private def box30328_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram4_right.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052))).map Grid.toRows)
private def box30328_14_gram6_run0 : Option (Grid 12) := box30328_14_gram6_run0Rows.map Grid.ofRows
private theorem box30328_14_gram6_run0_eq : (box30328_14_gram4_right.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052)) = box30328_14_gram6_run0 := by decide +kernel

private theorem box30328_14_gram6_run : box30328_14_gram4_right.bind (run row30328Orientation.signs 9 0x50212150502121505021215050212150a052) = box30328_14_gram6_run0 :=
  box30328_14_gram6_run0_eq

private def box30328_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram6_run0 0 0 5 7 (-162901746980322) false).map Grid.toRows)
private def box30328_14_gram6_left : Option (Grid 12) := box30328_14_gram6_leftRows.map Grid.ofRows
private theorem box30328_14_gram6_left_eq : splitChild? row30328Orientation.signs box30328_14_gram6_run0 0 0 5 7 (-162901746980322) false = box30328_14_gram6_left := by decide +kernel

private def box30328_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram6_run0 0 0 5 7 (-162901746980322) true).map Grid.toRows)
private def box30328_14_gram6_right : Option (Grid 12) := box30328_14_gram6_rightRows.map Grid.ofRows
private theorem box30328_14_gram6_right_eq : splitChild? row30328Orientation.signs box30328_14_gram6_run0 0 0 5 7 (-162901746980322) true = box30328_14_gram6_right := by decide +kernel

private def box30328_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram6_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_14_gram7_run0 : Option (Grid 12) := box30328_14_gram7_run0Rows.map Grid.ofRows
private theorem box30328_14_gram7_run0_eq : (box30328_14_gram6_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_14_gram7_run0 := by decide +kernel

private theorem box30328_14_gram7_run : box30328_14_gram6_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_14_gram7_run0 :=
  box30328_14_gram7_run0_eq

private def box30328_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram7_run0 0 0 0 7 (90676120585678) false).map Grid.toRows)
private def box30328_14_gram7_left : Option (Grid 12) := box30328_14_gram7_leftRows.map Grid.ofRows
private theorem box30328_14_gram7_left_eq : splitChild? row30328Orientation.signs box30328_14_gram7_run0 0 0 0 7 (90676120585678) false = box30328_14_gram7_left := by decide +kernel

private def box30328_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram7_run0 0 0 0 7 (90676120585678) true).map Grid.toRows)
private def box30328_14_gram7_right : Option (Grid 12) := box30328_14_gram7_rightRows.map Grid.ofRows
private theorem box30328_14_gram7_right_eq : splitChild? row30328Orientation.signs box30328_14_gram7_run0 0 0 0 7 (90676120585678) true = box30328_14_gram7_right := by decide +kernel

private def box30328_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram7_left.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5a075))).map Grid.toRows)
private def box30328_14_gram8_run0 : Option (Grid 12) := box30328_14_gram8_run0Rows.map Grid.ofRows
private theorem box30328_14_gram8_run0_eq : (box30328_14_gram7_left.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5a075)) = box30328_14_gram8_run0 := by decide +kernel

private theorem box30328_14_gram8_run : box30328_14_gram7_left.bind (run row30328Orientation.signs 4 0x50b7b0a7a0b5a075) = box30328_14_gram8_run0 :=
  box30328_14_gram8_run0_eq

def box30328_14_gram8 : Tree 12 := .close 4 0x50b7b0a7a0b5a075
private theorem box30328_14_gram8_checked : box30328_14_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram8_run (by decide +kernel)

private def box30328_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram7_right.bind (run row30328Orientation.signs 3 0xa07272507230))).map Grid.toRows)
private def box30328_14_gram9_run0 : Option (Grid 12) := box30328_14_gram9_run0Rows.map Grid.ofRows
private theorem box30328_14_gram9_run0_eq : (box30328_14_gram7_right.bind (run row30328Orientation.signs 3 0xa07272507230)) = box30328_14_gram9_run0 := by decide +kernel

private theorem box30328_14_gram9_run : box30328_14_gram7_right.bind (run row30328Orientation.signs 3 0xa07272507230) = box30328_14_gram9_run0 :=
  box30328_14_gram9_run0_eq

private def box30328_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram9_run0 0 0 5 7 (-184730199710416) false).map Grid.toRows)
private def box30328_14_gram9_left : Option (Grid 12) := box30328_14_gram9_leftRows.map Grid.ofRows
private theorem box30328_14_gram9_left_eq : splitChild? row30328Orientation.signs box30328_14_gram9_run0 0 0 5 7 (-184730199710416) false = box30328_14_gram9_left := by decide +kernel

private def box30328_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_14_gram9_run0 0 0 5 7 (-184730199710416) true).map Grid.toRows)
private def box30328_14_gram9_right : Option (Grid 12) := box30328_14_gram9_rightRows.map Grid.ofRows
private theorem box30328_14_gram9_right_eq : splitChild? row30328Orientation.signs box30328_14_gram9_run0 0 0 5 7 (-184730199710416) true = box30328_14_gram9_right := by decide +kernel

private def box30328_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram9_left.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_14_gram10_run0 : Option (Grid 12) := box30328_14_gram10_run0Rows.map Grid.ofRows
private theorem box30328_14_gram10_run0_eq : (box30328_14_gram9_left.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_14_gram10_run0 := by decide +kernel

private theorem box30328_14_gram10_run : box30328_14_gram9_left.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_14_gram10_run0 :=
  box30328_14_gram10_run0_eq

def box30328_14_gram10 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_14_gram10_checked : box30328_14_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30328_14_gram10_run (by decide +kernel)

private def box30328_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram9_right.bind (run row30328Orientation.signs 2 0xa2707250))).map Grid.toRows)
private def box30328_14_gram11_run0 : Option (Grid 12) := box30328_14_gram11_run0Rows.map Grid.ofRows
private theorem box30328_14_gram11_run0_eq : (box30328_14_gram9_right.bind (run row30328Orientation.signs 2 0xa2707250)) = box30328_14_gram11_run0 := by decide +kernel

private theorem box30328_14_gram11_run : box30328_14_gram9_right.bind (run row30328Orientation.signs 2 0xa2707250) = box30328_14_gram11_run0 :=
  box30328_14_gram11_run0_eq

def box30328_14_gram11 : Tree 12 := .close 2 0xa2707250
private theorem box30328_14_gram11_checked : box30328_14_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram11_run (by decide +kernel)

def box30328_14_gram9 : Tree 12 := .split 3 0xa07272507230 5 7 (-184730199710416) box30328_14_gram10 box30328_14_gram11
private theorem box30328_14_gram9_checked : box30328_14_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram9_run box30328_14_gram9_left_eq box30328_14_gram9_right_eq box30328_14_gram10_checked box30328_14_gram11_checked

def box30328_14_gram7 : Tree 12 := .split 1 0xba75 0 7 (90676120585678) box30328_14_gram8 box30328_14_gram9
private theorem box30328_14_gram7_checked : box30328_14_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram7_run box30328_14_gram7_left_eq box30328_14_gram7_right_eq box30328_14_gram8_checked box30328_14_gram9_checked

private def box30328_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_14_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_14_gram12_run0 : Option (Grid 12) := box30328_14_gram12_run0Rows.map Grid.ofRows
private theorem box30328_14_gram12_run0_eq : (box30328_14_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_14_gram12_run0 := by decide +kernel

private theorem box30328_14_gram12_run : box30328_14_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_14_gram12_run0 :=
  box30328_14_gram12_run0_eq

def box30328_14_gram12 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_14_gram12_checked : box30328_14_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_14_gram12_run (by decide +kernel)

def box30328_14_gram6 : Tree 12 := .split 9 0x50212150502121505021215050212150a052 5 7 (-162901746980322) box30328_14_gram7 box30328_14_gram12
private theorem box30328_14_gram6_checked : box30328_14_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_14_gram6_run box30328_14_gram6_left_eq box30328_14_gram6_right_eq box30328_14_gram7_checked box30328_14_gram12_checked

def box30328_14_gram4 : Tree 12 := .split 5 0x50212150b05150212150 0 7 (67499614214712) box30328_14_gram5 box30328_14_gram6
theorem box30328_14_gram4_checked : box30328_14_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_14_gram4_run box30328_14_gram4_left_eq box30328_14_gram4_right_eq box30328_14_gram5_checked box30328_14_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
