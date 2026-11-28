module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box00.Bounds

/-! # Gram checks for row 30328 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram1_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_0_gram2_run0 : Option (Grid 12) := box30328_0_gram2_run0Rows.map Grid.ofRows
private theorem box30328_0_gram2_run0_eq : (box30328_0_gram1_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_0_gram2_run0 := by decide +kernel

private theorem box30328_0_gram2_run : box30328_0_gram1_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_0_gram2_run0 :=
  box30328_0_gram2_run0_eq

private def box30328_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram2_run0 0 0 5 7 (-111228342855733) false).map Grid.toRows)
private def box30328_0_gram2_left : Option (Grid 12) := box30328_0_gram2_leftRows.map Grid.ofRows
private theorem box30328_0_gram2_left_eq : splitChild? row30328Orientation.signs box30328_0_gram2_run0 0 0 5 7 (-111228342855733) false = box30328_0_gram2_left := by decide +kernel

private def box30328_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram2_run0 0 0 5 7 (-111228342855733) true).map Grid.toRows)
private def box30328_0_gram2_right : Option (Grid 12) := box30328_0_gram2_rightRows.map Grid.ofRows
private theorem box30328_0_gram2_right_eq : splitChild? row30328Orientation.signs box30328_0_gram2_run0 0 0 5 7 (-111228342855733) true = box30328_0_gram2_right := by decide +kernel

private theorem box30328_0_gram3_run : box30328_0_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram2_left

private def box30328_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram2_left 0 0 0 5 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram3_left : Option (Grid 12) := box30328_0_gram3_leftRows.map Grid.ofRows
private theorem box30328_0_gram3_left_eq : splitChild? row30328Orientation.signs box30328_0_gram2_left 0 0 0 5 (61200558828427) false = box30328_0_gram3_left := by decide +kernel

private def box30328_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram2_left 0 0 0 5 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram3_right : Option (Grid 12) := box30328_0_gram3_rightRows.map Grid.ofRows
private theorem box30328_0_gram3_right_eq : splitChild? row30328Orientation.signs box30328_0_gram2_left 0 0 0 5 (61200558828427) true = box30328_0_gram3_right := by decide +kernel

private def box30328_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram3_left.bind (run row30328Orientation.signs 5 0x5021215050212150b051))).map Grid.toRows)
private def box30328_0_gram4_run0 : Option (Grid 12) := box30328_0_gram4_run0Rows.map Grid.ofRows
private theorem box30328_0_gram4_run0_eq : (box30328_0_gram3_left.bind (run row30328Orientation.signs 5 0x5021215050212150b051)) = box30328_0_gram4_run0 := by decide +kernel

private theorem box30328_0_gram4_run : box30328_0_gram3_left.bind (run row30328Orientation.signs 5 0x5021215050212150b051) = box30328_0_gram4_run0 :=
  box30328_0_gram4_run0_eq

private def box30328_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram4_run0 0 0 0 7 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram4_left : Option (Grid 12) := box30328_0_gram4_leftRows.map Grid.ofRows
private theorem box30328_0_gram4_left_eq : splitChild? row30328Orientation.signs box30328_0_gram4_run0 0 0 0 7 (61200558828427) false = box30328_0_gram4_left := by decide +kernel

private def box30328_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram4_run0 0 0 0 7 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram4_right : Option (Grid 12) := box30328_0_gram4_rightRows.map Grid.ofRows
private theorem box30328_0_gram4_right_eq : splitChild? row30328Orientation.signs box30328_0_gram4_run0 0 0 0 7 (61200558828427) true = box30328_0_gram4_right := by decide +kernel

private def box30328_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram4_left.bind (run row30328Orientation.signs 7 0x50b7b0a770b5b073a05250212150))).map Grid.toRows)
private def box30328_0_gram5_run0 : Option (Grid 12) := box30328_0_gram5_run0Rows.map Grid.ofRows
private theorem box30328_0_gram5_run0_eq : (box30328_0_gram4_left.bind (run row30328Orientation.signs 7 0x50b7b0a770b5b073a05250212150)) = box30328_0_gram5_run0 := by decide +kernel

private theorem box30328_0_gram5_run : box30328_0_gram4_left.bind (run row30328Orientation.signs 7 0x50b7b0a770b5b073a05250212150) = box30328_0_gram5_run0 :=
  box30328_0_gram5_run0_eq

def box30328_0_gram5 : Tree 12 := .close 7 0x50b7b0a770b5b073a05250212150
private theorem box30328_0_gram5_checked : box30328_0_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram5_run (by decide +kernel)

private def box30328_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram4_right.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150a05250212150))).map Grid.toRows)
private def box30328_0_gram6_run0 : Option (Grid 12) := box30328_0_gram6_run0Rows.map Grid.ofRows
private theorem box30328_0_gram6_run0_eq : (box30328_0_gram4_right.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150a05250212150)) = box30328_0_gram6_run0 := by decide +kernel

private theorem box30328_0_gram6_run : box30328_0_gram4_right.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150a05250212150) = box30328_0_gram6_run0 :=
  box30328_0_gram6_run0_eq

private def box30328_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram6_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram6_left : Option (Grid 12) := box30328_0_gram6_leftRows.map Grid.ofRows
private theorem box30328_0_gram6_left_eq : splitChild? row30328Orientation.signs box30328_0_gram6_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram6_left := by decide +kernel

private def box30328_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram6_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram6_right : Option (Grid 12) := box30328_0_gram6_rightRows.map Grid.ofRows
private theorem box30328_0_gram6_right_eq : splitChild? row30328Orientation.signs box30328_0_gram6_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram6_right := by decide +kernel

private def box30328_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram6_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b570b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_0_gram7_run0 : Option (Grid 12) := box30328_0_gram7_run0Rows.map Grid.ofRows
private theorem box30328_0_gram7_run0_eq : (box30328_0_gram6_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b570b5b0a5ba75b075a075)) = box30328_0_gram7_run0 := by decide +kernel

private theorem box30328_0_gram7_run : box30328_0_gram6_left.bind (run row30328Orientation.signs 8 0x50b7b0a7a0b570b5b0a5ba75b075a075) = box30328_0_gram7_run0 :=
  box30328_0_gram7_run0_eq

def box30328_0_gram7 : Tree 12 := .close 8 0x50b7b0a7a0b570b5b0a5ba75b075a075
private theorem box30328_0_gram7_checked : box30328_0_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram7_run (by decide +kernel)

private def box30328_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_0_gram8_run0 : Option (Grid 12) := box30328_0_gram8_run0Rows.map Grid.ofRows
private theorem box30328_0_gram8_run0_eq : (box30328_0_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_0_gram8_run0 := by decide +kernel

private theorem box30328_0_gram8_run : box30328_0_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_0_gram8_run0 :=
  box30328_0_gram8_run0_eq

def box30328_0_gram8 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_0_gram8_checked : box30328_0_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram8_run (by decide +kernel)

def box30328_0_gram6 : Tree 12 := .split 11 0x50212150502121505021215050212150a05250212150 5 7 (-157600471973857) box30328_0_gram7 box30328_0_gram8
private theorem box30328_0_gram6_checked : box30328_0_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram6_run box30328_0_gram6_left_eq box30328_0_gram6_right_eq box30328_0_gram7_checked box30328_0_gram8_checked

def box30328_0_gram4 : Tree 12 := .split 5 0x5021215050212150b051 0 7 (61200558828427) box30328_0_gram5 box30328_0_gram6
private theorem box30328_0_gram4_checked : box30328_0_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram4_run box30328_0_gram4_left_eq box30328_0_gram4_right_eq box30328_0_gram5_checked box30328_0_gram6_checked

private theorem box30328_0_gram9_run : box30328_0_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram3_right

private def box30328_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram3_right 0 0 0 7 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram9_left : Option (Grid 12) := box30328_0_gram9_leftRows.map Grid.ofRows
private theorem box30328_0_gram9_left_eq : splitChild? row30328Orientation.signs box30328_0_gram3_right 0 0 0 7 (61200558828427) false = box30328_0_gram9_left := by decide +kernel

private def box30328_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram3_right 0 0 0 7 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram9_right : Option (Grid 12) := box30328_0_gram9_rightRows.map Grid.ofRows
private theorem box30328_0_gram9_right_eq : splitChild? row30328Orientation.signs box30328_0_gram3_right 0 0 0 7 (61200558828427) true = box30328_0_gram9_right := by decide +kernel

private def box30328_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram9_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_0_gram10_run0 : Option (Grid 12) := box30328_0_gram10_run0Rows.map Grid.ofRows
private theorem box30328_0_gram10_run0_eq : (box30328_0_gram9_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_0_gram10_run0 := by decide +kernel

private theorem box30328_0_gram10_run : box30328_0_gram9_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_0_gram10_run0 :=
  box30328_0_gram10_run0_eq

private def box30328_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram10_run0 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram10_left : Option (Grid 12) := box30328_0_gram10_leftRows.map Grid.ofRows
private theorem box30328_0_gram10_left_eq : splitChild? row30328Orientation.signs box30328_0_gram10_run0 0 0 5 7 (-157600471973857) false = box30328_0_gram10_left := by decide +kernel

private def box30328_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram10_run0 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram10_right : Option (Grid 12) := box30328_0_gram10_rightRows.map Grid.ofRows
private theorem box30328_0_gram10_right_eq : splitChild? row30328Orientation.signs box30328_0_gram10_run0 0 0 5 7 (-157600471973857) true = box30328_0_gram10_right := by decide +kernel

private def box30328_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram10_left.bind (run row30328Orientation.signs 13 0x70a5a075a072a05175a072a0a120a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram11_run0 : Option (Grid 12) := box30328_0_gram11_run0Rows.map Grid.ofRows
private theorem box30328_0_gram11_run0_eq : (box30328_0_gram10_left.bind (run row30328Orientation.signs 13 0x70a5a075a072a05175a072a0a120a072a05172b5a1b5b2a5ba75)) = box30328_0_gram11_run0 := by decide +kernel

private theorem box30328_0_gram11_run : box30328_0_gram10_left.bind (run row30328Orientation.signs 13 0x70a5a075a072a05175a072a0a120a072a05172b5a1b5b2a5ba75) = box30328_0_gram11_run0 :=
  box30328_0_gram11_run0_eq

def box30328_0_gram11 : Tree 12 := .close 13 0x70a5a075a072a05175a072a0a120a072a05172b5a1b5b2a5ba75
private theorem box30328_0_gram11_checked : box30328_0_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram11_run (by decide +kernel)

private def box30328_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram10_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_0_gram12_run0 : Option (Grid 12) := box30328_0_gram12_run0Rows.map Grid.ofRows
private theorem box30328_0_gram12_run0_eq : (box30328_0_gram10_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75)) = box30328_0_gram12_run0 := by decide +kernel

private theorem box30328_0_gram12_run : box30328_0_gram10_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75) = box30328_0_gram12_run0 :=
  box30328_0_gram12_run0_eq

def box30328_0_gram12 : Tree 12 := .close 7 0x70b5b075b052b210b0a7a0b5ba75
private theorem box30328_0_gram12_checked : box30328_0_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram12_run (by decide +kernel)

def box30328_0_gram10 : Tree 12 := .split 1 0xb073 5 7 (-157600471973857) box30328_0_gram11 box30328_0_gram12
private theorem box30328_0_gram10_checked : box30328_0_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram10_run box30328_0_gram10_left_eq box30328_0_gram10_right_eq box30328_0_gram11_checked box30328_0_gram12_checked

private theorem box30328_0_gram13_run : box30328_0_gram9_right.bind (run row30328Orientation.signs 0 0x0) = box30328_0_gram9_right :=
  run_from_zero row30328Orientation.signs 0 box30328_0_gram9_right

private def box30328_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram9_right 0 0 5 7 (-157600471973857) false).map Grid.toRows)
private def box30328_0_gram13_left : Option (Grid 12) := box30328_0_gram13_leftRows.map Grid.ofRows
private theorem box30328_0_gram13_left_eq : splitChild? row30328Orientation.signs box30328_0_gram9_right 0 0 5 7 (-157600471973857) false = box30328_0_gram13_left := by decide +kernel

private def box30328_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram9_right 0 0 5 7 (-157600471973857) true).map Grid.toRows)
private def box30328_0_gram13_right : Option (Grid 12) := box30328_0_gram13_rightRows.map Grid.ofRows
private theorem box30328_0_gram13_right_eq : splitChild? row30328Orientation.signs box30328_0_gram9_right 0 0 5 7 (-157600471973857) true = box30328_0_gram13_right := by decide +kernel

private def box30328_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram13_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_0_gram14_run0 : Option (Grid 12) := box30328_0_gram14_run0Rows.map Grid.ofRows
private theorem box30328_0_gram14_run0_eq : (box30328_0_gram13_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_0_gram14_run0 := by decide +kernel

private theorem box30328_0_gram14_run : box30328_0_gram13_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_0_gram14_run0 :=
  box30328_0_gram14_run0_eq

private def box30328_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram14_run0 0 0 0 5 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram14_left : Option (Grid 12) := box30328_0_gram14_leftRows.map Grid.ofRows
private theorem box30328_0_gram14_left_eq : splitChild? row30328Orientation.signs box30328_0_gram14_run0 0 0 0 5 (84995899205686) false = box30328_0_gram14_left := by decide +kernel

private def box30328_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram14_run0 0 0 0 5 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram14_right : Option (Grid 12) := box30328_0_gram14_rightRows.map Grid.ofRows
private theorem box30328_0_gram14_right_eq : splitChild? row30328Orientation.signs box30328_0_gram14_run0 0 0 0 5 (84995899205686) true = box30328_0_gram14_right := by decide +kernel

private def box30328_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram14_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_0_gram15_run0 : Option (Grid 12) := box30328_0_gram15_run0Rows.map Grid.ofRows
private theorem box30328_0_gram15_run0_eq : (box30328_0_gram14_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_0_gram15_run0 := by decide +kernel

private theorem box30328_0_gram15_run : box30328_0_gram14_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_0_gram15_run0 :=
  box30328_0_gram15_run0_eq

private def box30328_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram15_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram15_left : Option (Grid 12) := box30328_0_gram15_leftRows.map Grid.ofRows
private theorem box30328_0_gram15_left_eq : splitChild? row30328Orientation.signs box30328_0_gram15_run0 0 0 0 7 (84995899205686) false = box30328_0_gram15_left := by decide +kernel

private def box30328_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram15_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram15_right : Option (Grid 12) := box30328_0_gram15_rightRows.map Grid.ofRows
private theorem box30328_0_gram15_right_eq : splitChild? row30328Orientation.signs box30328_0_gram15_run0 0 0 0 7 (84995899205686) true = box30328_0_gram15_right := by decide +kernel

private def box30328_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram15_left.bind (run row30328Orientation.signs 8 0x70a5a075a05175a0a120a07272a0a072))).map Grid.toRows)
private def box30328_0_gram16_run0 : Option (Grid 12) := box30328_0_gram16_run0Rows.map Grid.ofRows
private theorem box30328_0_gram16_run0_eq : (box30328_0_gram15_left.bind (run row30328Orientation.signs 8 0x70a5a075a05175a0a120a07272a0a072)) = box30328_0_gram16_run0 := by decide +kernel

private theorem box30328_0_gram16_run : box30328_0_gram15_left.bind (run row30328Orientation.signs 8 0x70a5a075a05175a0a120a07272a0a072) = box30328_0_gram16_run0 :=
  box30328_0_gram16_run0_eq

def box30328_0_gram16 : Tree 12 := .close 8 0x70a5a075a05175a0a120a07272a0a072
private theorem box30328_0_gram16_checked : box30328_0_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram16_run (by decide +kernel)

private def box30328_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram15_right.bind (run row30328Orientation.signs 32 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210721071a5b073b3a2a372a072b052a0513270a1207120721071a5a072a051a120721071a5a072a05172a0a120a072a05172a0a1207120a07272a0a07272507230))).map Grid.toRows)
private def box30328_0_gram17_run0 : Option (Grid 12) := box30328_0_gram17_run0Rows.map Grid.ofRows
private theorem box30328_0_gram17_run0_eq : (box30328_0_gram15_right.bind (run row30328Orientation.signs 32 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210721071a5b073b3a2a372a072b052a0513270a1207120721071a5a072a051a120721071a5a072a05172a0a120a072a05172a0a1207120a07272a0a07272507230)) = box30328_0_gram17_run0 := by decide +kernel

private def box30328_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram17_run0.bind (run row30328Orientation.signs 30 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210))).map Grid.toRows)
private def box30328_0_gram17_run32 : Option (Grid 12) := box30328_0_gram17_run32Rows.map Grid.ofRows
private theorem box30328_0_gram17_run32_eq : (box30328_0_gram17_run0.bind (run row30328Orientation.signs 30 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210)) = box30328_0_gram17_run32 := by decide +kernel

private theorem box30328_0_gram17_run : box30328_0_gram15_right.bind (run row30328Orientation.signs 62 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210721071a5b073b3a2a372a072b052a0513270a1207120721071a5a072a051a120721071a5a072a05172a0a120a072a05172a0a1207120a07272a0a07272507230) = box30328_0_gram17_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210721071a5b073b3a2a372a072b052a0513270a1207120721071a5a072a051a120721071a5a072a05172a0a120a072a05172a0a1207120a07272a0a07272507230 box30328_0_gram17_run0_eq (box30328_0_gram17_run32_eq)

def box30328_0_gram17 : Tree 12 := .close 62 0x50b770b5b075b07375b0b31031b7b073b052b3a0ba50b210b073a372a072b052b3a03120b210721071a5b073b3a2a372a072b052a0513270a120b210721071a5b073b3a2a372a072b052a0513270a1207120721071a5a072a051a120721071a5a072a05172a0a120a072a05172a0a1207120a07272a0a07272507230
private theorem box30328_0_gram17_checked : box30328_0_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram15_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram17_run (by decide +kernel)

def box30328_0_gram15 : Tree 12 := .split 2 0xa0512150 0 7 (84995899205686) box30328_0_gram16 box30328_0_gram17
private theorem box30328_0_gram15_checked : box30328_0_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram15_run box30328_0_gram15_left_eq box30328_0_gram15_right_eq box30328_0_gram16_checked box30328_0_gram17_checked

private def box30328_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram14_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150))).map Grid.toRows)
private def box30328_0_gram18_run0 : Option (Grid 12) := box30328_0_gram18_run0Rows.map Grid.ofRows
private theorem box30328_0_gram18_run0_eq : (box30328_0_gram14_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150)) = box30328_0_gram18_run0 := by decide +kernel

private theorem box30328_0_gram18_run : box30328_0_gram14_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150) = box30328_0_gram18_run0 :=
  box30328_0_gram18_run0_eq

private def box30328_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram18_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram18_left : Option (Grid 12) := box30328_0_gram18_leftRows.map Grid.ofRows
private theorem box30328_0_gram18_left_eq : splitChild? row30328Orientation.signs box30328_0_gram18_run0 0 0 0 7 (84995899205686) false = box30328_0_gram18_left := by decide +kernel

private def box30328_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram18_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram18_right : Option (Grid 12) := box30328_0_gram18_rightRows.map Grid.ofRows
private theorem box30328_0_gram18_right_eq : splitChild? row30328Orientation.signs box30328_0_gram18_run0 0 0 0 7 (84995899205686) true = box30328_0_gram18_right := by decide +kernel

private def box30328_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram18_left.bind (run row30328Orientation.signs 17 0x70a5a075a07275a072b5a072b271a051a120721072b571a5a172a072b27171207210))).map Grid.toRows)
private def box30328_0_gram19_run0 : Option (Grid 12) := box30328_0_gram19_run0Rows.map Grid.ofRows
private theorem box30328_0_gram19_run0_eq : (box30328_0_gram18_left.bind (run row30328Orientation.signs 17 0x70a5a075a07275a072b5a072b271a051a120721072b571a5a172a072b27171207210)) = box30328_0_gram19_run0 := by decide +kernel

private theorem box30328_0_gram19_run : box30328_0_gram18_left.bind (run row30328Orientation.signs 17 0x70a5a075a07275a072b5a072b271a051a120721072b571a5a172a072b27171207210) = box30328_0_gram19_run0 :=
  box30328_0_gram19_run0_eq

def box30328_0_gram19 : Tree 12 := .close 17 0x70a5a075a07275a072b5a072b271a051a120721072b571a5a172a072b27171207210
private theorem box30328_0_gram19_checked : box30328_0_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram19_run (by decide +kernel)

private def box30328_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram18_right.bind (run row30328Orientation.signs 32 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a12071208073a0727230))).map Grid.toRows)
private def box30328_0_gram20_run0 : Option (Grid 12) := box30328_0_gram20_run0Rows.map Grid.ofRows
private theorem box30328_0_gram20_run0_eq : (box30328_0_gram18_right.bind (run row30328Orientation.signs 32 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a12071208073a0727230)) = box30328_0_gram20_run0 := by decide +kernel

private def box30328_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram20_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a051))).map Grid.toRows)
private def box30328_0_gram20_run32 : Option (Grid 12) := box30328_0_gram20_run32Rows.map Grid.ofRows
private theorem box30328_0_gram20_run32_eq : (box30328_0_gram20_run0.bind (run row30328Orientation.signs 32 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a051)) = box30328_0_gram20_run32 := by decide +kernel

private def box30328_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram20_run32.bind (run row30328Orientation.signs 4 0x53b731b771a5b073))).map Grid.toRows)
private def box30328_0_gram20_run64 : Option (Grid 12) := box30328_0_gram20_run64Rows.map Grid.ofRows
private theorem box30328_0_gram20_run64_eq : (box30328_0_gram20_run32.bind (run row30328Orientation.signs 4 0x53b731b771a5b073)) = box30328_0_gram20_run64 := by decide +kernel

private theorem box30328_0_gram20_run : box30328_0_gram18_right.bind (run row30328Orientation.signs 68 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a12071208073a0727230) = box30328_0_gram20_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a12071208073a0727230 box30328_0_gram20_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a051 box30328_0_gram20_run32_eq (box30328_0_gram20_run64_eq))

private def box30328_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram20_run64 0 0 5 7 (-180786536532919) false).map Grid.toRows)
private def box30328_0_gram20_left : Option (Grid 12) := box30328_0_gram20_leftRows.map Grid.ofRows
private theorem box30328_0_gram20_left_eq : splitChild? row30328Orientation.signs box30328_0_gram20_run64 0 0 5 7 (-180786536532919) false = box30328_0_gram20_left := by decide +kernel

private def box30328_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram20_run64 0 0 5 7 (-180786536532919) true).map Grid.toRows)
private def box30328_0_gram20_right : Option (Grid 12) := box30328_0_gram20_rightRows.map Grid.ofRows
private theorem box30328_0_gram20_right_eq : splitChild? row30328Orientation.signs box30328_0_gram20_run64 0 0 5 7 (-180786536532919) true = box30328_0_gram20_right := by decide +kernel

private def box30328_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram20_left.bind (run row30328Orientation.signs 32 0x76836372876287b086b072a08650321063b88673a25382538053a3726372a07260723150823053207210321053b772b571a587b3b073a051b3703170315053203210))).map Grid.toRows)
private def box30328_0_gram21_run0 : Option (Grid 12) := box30328_0_gram21_run0Rows.map Grid.ofRows
private theorem box30328_0_gram21_run0_eq : (box30328_0_gram20_left.bind (run row30328Orientation.signs 32 0x76836372876287b086b072a08650321063b88673a25382538053a3726372a07260723150823053207210321053b772b571a587b3b073a051b3703170315053203210)) = box30328_0_gram21_run0 := by decide +kernel

private def box30328_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram21_run0.bind (run row30328Orientation.signs 1 0x7683))).map Grid.toRows)
private def box30328_0_gram21_run32 : Option (Grid 12) := box30328_0_gram21_run32Rows.map Grid.ofRows
private theorem box30328_0_gram21_run32_eq : (box30328_0_gram21_run0.bind (run row30328Orientation.signs 1 0x7683)) = box30328_0_gram21_run32 := by decide +kernel

private theorem box30328_0_gram21_run : box30328_0_gram20_left.bind (run row30328Orientation.signs 33 0x76836372876287b086b072a08650321063b88673a25382538053a3726372a07260723150823053207210321053b772b571a587b3b073a051b3703170315053203210) = box30328_0_gram21_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x76836372876287b086b072a08650321063b88673a25382538053a3726372a07260723150823053207210321053b772b571a587b3b073a051b3703170315053203210 box30328_0_gram21_run0_eq (box30328_0_gram21_run32_eq)

def box30328_0_gram21 : Tree 12 := .close 33 0x76836372876287b086b072a08650321063b88673a25382538053a3726372a07260723150823053207210321053b772b571a587b3b073a051b3703170315053203210
private theorem box30328_0_gram21_checked : box30328_0_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram21_run (by decide +kernel)

private def box30328_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram20_right.bind (run row30328Orientation.signs 2 0xb07575b0))).map Grid.toRows)
private def box30328_0_gram22_run0 : Option (Grid 12) := box30328_0_gram22_run0Rows.map Grid.ofRows
private theorem box30328_0_gram22_run0_eq : (box30328_0_gram20_right.bind (run row30328Orientation.signs 2 0xb07575b0)) = box30328_0_gram22_run0 := by decide +kernel

private theorem box30328_0_gram22_run : box30328_0_gram20_right.bind (run row30328Orientation.signs 2 0xb07575b0) = box30328_0_gram22_run0 :=
  box30328_0_gram22_run0_eq

def box30328_0_gram22 : Tree 12 := .close 2 0xb07575b0
private theorem box30328_0_gram22_checked : box30328_0_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram22_run (by decide +kernel)

def box30328_0_gram20 : Tree 12 := .split 68 0x53b731b771a5b073a1b071b0ba70b31031b771a5b073b05271b0b3a0ba70b210b073b052a051b3a0ba70a120b210b073b3a2a37272a0ba703270b073b3a2a372a072b052b271a05172a03270a12071a5a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a12071208073a0727230 5 7 (-180786536532919) box30328_0_gram21 box30328_0_gram22
private theorem box30328_0_gram20_checked : box30328_0_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram20_run box30328_0_gram20_left_eq box30328_0_gram20_right_eq box30328_0_gram21_checked box30328_0_gram22_checked

def box30328_0_gram18 : Tree 12 := .split 7 0x72a031203210a0b5b052a0512150 0 7 (84995899205686) box30328_0_gram19 box30328_0_gram20
private theorem box30328_0_gram18_checked : box30328_0_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram18_run box30328_0_gram18_left_eq box30328_0_gram18_right_eq box30328_0_gram19_checked box30328_0_gram20_checked

def box30328_0_gram14 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (84995899205686) box30328_0_gram15 box30328_0_gram18
private theorem box30328_0_gram14_checked : box30328_0_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram14_run box30328_0_gram14_left_eq box30328_0_gram14_right_eq box30328_0_gram15_checked box30328_0_gram18_checked

private def box30328_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram13_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_0_gram23_run0 : Option (Grid 12) := box30328_0_gram23_run0Rows.map Grid.ofRows
private theorem box30328_0_gram23_run0_eq : (box30328_0_gram13_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_0_gram23_run0 := by decide +kernel

private theorem box30328_0_gram23_run : box30328_0_gram13_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_0_gram23_run0 :=
  box30328_0_gram23_run0_eq

private def box30328_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram23_run0 0 0 0 5 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram23_left : Option (Grid 12) := box30328_0_gram23_leftRows.map Grid.ofRows
private theorem box30328_0_gram23_left_eq : splitChild? row30328Orientation.signs box30328_0_gram23_run0 0 0 0 5 (84995899205686) false = box30328_0_gram23_left := by decide +kernel

private def box30328_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram23_run0 0 0 0 5 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram23_right : Option (Grid 12) := box30328_0_gram23_rightRows.map Grid.ofRows
private theorem box30328_0_gram23_right_eq : splitChild? row30328Orientation.signs box30328_0_gram23_run0 0 0 0 5 (84995899205686) true = box30328_0_gram23_right := by decide +kernel

private def box30328_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram23_left.bind (run row30328Orientation.signs 15 0xa075a07275b072a0b0a772b5a0b570b5b052b210b0a7a0b5a052b0512150))).map Grid.toRows)
private def box30328_0_gram24_run0 : Option (Grid 12) := box30328_0_gram24_run0Rows.map Grid.ofRows
private theorem box30328_0_gram24_run0_eq : (box30328_0_gram23_left.bind (run row30328Orientation.signs 15 0xa075a07275b072a0b0a772b5a0b570b5b052b210b0a7a0b5a052b0512150)) = box30328_0_gram24_run0 := by decide +kernel

private theorem box30328_0_gram24_run : box30328_0_gram23_left.bind (run row30328Orientation.signs 15 0xa075a07275b072a0b0a772b5a0b570b5b052b210b0a7a0b5a052b0512150) = box30328_0_gram24_run0 :=
  box30328_0_gram24_run0_eq

def box30328_0_gram24 : Tree 12 := .close 15 0xa075a07275b072a0b0a772b5a0b570b5b052b210b0a7a0b5a052b0512150
private theorem box30328_0_gram24_checked : box30328_0_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram24_run (by decide +kernel)

private def box30328_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram23_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_0_gram25_run0 : Option (Grid 12) := box30328_0_gram25_run0Rows.map Grid.ofRows
private theorem box30328_0_gram25_run0_eq : (box30328_0_gram23_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_0_gram25_run0 := by decide +kernel

private theorem box30328_0_gram25_run : box30328_0_gram23_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_0_gram25_run0 :=
  box30328_0_gram25_run0_eq

private def box30328_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram25_run0 0 0 0 7 (84995899205686) false).map Grid.toRows)
private def box30328_0_gram25_left : Option (Grid 12) := box30328_0_gram25_leftRows.map Grid.ofRows
private theorem box30328_0_gram25_left_eq : splitChild? row30328Orientation.signs box30328_0_gram25_run0 0 0 0 7 (84995899205686) false = box30328_0_gram25_left := by decide +kernel

private def box30328_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram25_run0 0 0 0 7 (84995899205686) true).map Grid.toRows)
private def box30328_0_gram25_right : Option (Grid 12) := box30328_0_gram25_rightRows.map Grid.ofRows
private theorem box30328_0_gram25_right_eq : splitChild? row30328Orientation.signs box30328_0_gram25_run0 0 0 0 7 (84995899205686) true = box30328_0_gram25_right := by decide +kernel

private def box30328_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram25_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7a0b5b075b052b210b0a7))).map Grid.toRows)
private def box30328_0_gram26_run0 : Option (Grid 12) := box30328_0_gram26_run0Rows.map Grid.ofRows
private theorem box30328_0_gram26_run0_eq : (box30328_0_gram25_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7a0b5b075b052b210b0a7)) = box30328_0_gram26_run0 := by decide +kernel

private theorem box30328_0_gram26_run : box30328_0_gram25_left.bind (run row30328Orientation.signs 8 0xa520a210a0b7a0b5b075b052b210b0a7) = box30328_0_gram26_run0 :=
  box30328_0_gram26_run0_eq

def box30328_0_gram26 : Tree 12 := .close 8 0xa520a210a0b7a0b5b075b052b210b0a7
private theorem box30328_0_gram26_checked : box30328_0_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram26_run (by decide +kernel)

private def box30328_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram25_right.bind (run row30328Orientation.signs 15 0x715075207120721072b571a5b210a1b7b0a771a5a051a1b7712072507230))).map Grid.toRows)
private def box30328_0_gram27_run0 : Option (Grid 12) := box30328_0_gram27_run0Rows.map Grid.ofRows
private theorem box30328_0_gram27_run0_eq : (box30328_0_gram25_right.bind (run row30328Orientation.signs 15 0x715075207120721072b571a5b210a1b7b0a771a5a051a1b7712072507230)) = box30328_0_gram27_run0 := by decide +kernel

private theorem box30328_0_gram27_run : box30328_0_gram25_right.bind (run row30328Orientation.signs 15 0x715075207120721072b571a5b210a1b7b0a771a5a051a1b7712072507230) = box30328_0_gram27_run0 :=
  box30328_0_gram27_run0_eq

def box30328_0_gram27 : Tree 12 := .close 15 0x715075207120721072b571a5b210a1b7b0a771a5a051a1b7712072507230
private theorem box30328_0_gram27_checked : box30328_0_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram27_run (by decide +kernel)

def box30328_0_gram25 : Tree 12 := .split 1 0x2150 0 7 (84995899205686) box30328_0_gram26 box30328_0_gram27
private theorem box30328_0_gram25_checked : box30328_0_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram23_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram25_run box30328_0_gram25_left_eq box30328_0_gram25_right_eq box30328_0_gram26_checked box30328_0_gram27_checked

def box30328_0_gram23 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (84995899205686) box30328_0_gram24 box30328_0_gram25
private theorem box30328_0_gram23_checked : box30328_0_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram23_run box30328_0_gram23_left_eq box30328_0_gram23_right_eq box30328_0_gram24_checked box30328_0_gram25_checked

def box30328_0_gram13 : Tree 12 := .split 0 0x0 5 7 (-157600471973857) box30328_0_gram14 box30328_0_gram23
private theorem box30328_0_gram13_checked : box30328_0_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram13_run box30328_0_gram13_left_eq box30328_0_gram13_right_eq box30328_0_gram14_checked box30328_0_gram23_checked

def box30328_0_gram9 : Tree 12 := .split 0 0x0 0 7 (61200558828427) box30328_0_gram10 box30328_0_gram13
private theorem box30328_0_gram9_checked : box30328_0_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram9_run box30328_0_gram9_left_eq box30328_0_gram9_right_eq box30328_0_gram10_checked box30328_0_gram13_checked

def box30328_0_gram3 : Tree 12 := .split 0 0x0 0 5 (61200558828427) box30328_0_gram4 box30328_0_gram9
private theorem box30328_0_gram3_checked : box30328_0_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram3_run box30328_0_gram3_left_eq box30328_0_gram3_right_eq box30328_0_gram4_checked box30328_0_gram9_checked

private def box30328_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram2_right.bind (run row30328Orientation.signs 11 0x75a672a680756075a6b765b765a787b571b572a5ba75))).map Grid.toRows)
private def box30328_0_gram28_run0 : Option (Grid 12) := box30328_0_gram28_run0Rows.map Grid.ofRows
private theorem box30328_0_gram28_run0_eq : (box30328_0_gram2_right.bind (run row30328Orientation.signs 11 0x75a672a680756075a6b765b765a787b571b572a5ba75)) = box30328_0_gram28_run0 := by decide +kernel

private theorem box30328_0_gram28_run : box30328_0_gram2_right.bind (run row30328Orientation.signs 11 0x75a672a680756075a6b765b765a787b571b572a5ba75) = box30328_0_gram28_run0 :=
  box30328_0_gram28_run0_eq

private def box30328_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram28_run0 0 0 0 7 (61200558828427) false).map Grid.toRows)
private def box30328_0_gram28_left : Option (Grid 12) := box30328_0_gram28_leftRows.map Grid.ofRows
private theorem box30328_0_gram28_left_eq : splitChild? row30328Orientation.signs box30328_0_gram28_run0 0 0 0 7 (61200558828427) false = box30328_0_gram28_left := by decide +kernel

private def box30328_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_0_gram28_run0 0 0 0 7 (61200558828427) true).map Grid.toRows)
private def box30328_0_gram28_right : Option (Grid 12) := box30328_0_gram28_rightRows.map Grid.ofRows
private theorem box30328_0_gram28_right_eq : splitChild? row30328Orientation.signs box30328_0_gram28_run0 0 0 0 7 (61200558828427) true = box30328_0_gram28_right := by decide +kernel

private def box30328_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram28_left.bind (run row30328Orientation.signs 6 0x706260527251657076207120))).map Grid.toRows)
private def box30328_0_gram29_run0 : Option (Grid 12) := box30328_0_gram29_run0Rows.map Grid.ofRows
private theorem box30328_0_gram29_run0_eq : (box30328_0_gram28_left.bind (run row30328Orientation.signs 6 0x706260527251657076207120)) = box30328_0_gram29_run0 := by decide +kernel

private theorem box30328_0_gram29_run : box30328_0_gram28_left.bind (run row30328Orientation.signs 6 0x706260527251657076207120) = box30328_0_gram29_run0 :=
  box30328_0_gram29_run0_eq

def box30328_0_gram29 : Tree 12 := .close 6 0x706260527251657076207120
private theorem box30328_0_gram29_checked : box30328_0_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box30328_0_gram29_run (by decide +kernel)

private def box30328_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_0_gram28_right.bind (run row30328Orientation.signs 5 0x87307085807580738730))).map Grid.toRows)
private def box30328_0_gram30_run0 : Option (Grid 12) := box30328_0_gram30_run0Rows.map Grid.ofRows
private theorem box30328_0_gram30_run0_eq : (box30328_0_gram28_right.bind (run row30328Orientation.signs 5 0x87307085807580738730)) = box30328_0_gram30_run0 := by decide +kernel

private theorem box30328_0_gram30_run : box30328_0_gram28_right.bind (run row30328Orientation.signs 5 0x87307085807580738730) = box30328_0_gram30_run0 :=
  box30328_0_gram30_run0_eq

def box30328_0_gram30 : Tree 12 := .close 5 0x87307085807580738730
private theorem box30328_0_gram30_checked : box30328_0_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_0_gram30_run (by decide +kernel)

def box30328_0_gram28 : Tree 12 := .split 11 0x75a672a680756075a6b765b765a787b571b572a5ba75 0 7 (61200558828427) box30328_0_gram29 box30328_0_gram30
private theorem box30328_0_gram28_checked : box30328_0_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_0_gram28_run box30328_0_gram28_left_eq box30328_0_gram28_right_eq box30328_0_gram29_checked box30328_0_gram30_checked

def box30328_0_gram2 : Tree 12 := .split 1 0xb073 5 7 (-111228342855733) box30328_0_gram3 box30328_0_gram28
theorem box30328_0_gram2_checked : box30328_0_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_0_gram2_run box30328_0_gram2_left_eq box30328_0_gram2_right_eq box30328_0_gram3_checked box30328_0_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
