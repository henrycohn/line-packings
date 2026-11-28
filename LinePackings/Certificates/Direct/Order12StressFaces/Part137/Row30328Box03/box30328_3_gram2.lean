module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram1_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_3_gram2_run0 : Option (Grid 12) := box30328_3_gram2_run0Rows.map Grid.ofRows
private theorem box30328_3_gram2_run0_eq : (box30328_3_gram1_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_3_gram2_run0 := by decide +kernel

private theorem box30328_3_gram2_run : box30328_3_gram1_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_3_gram2_run0 :=
  box30328_3_gram2_run0_eq

private def box30328_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram2_run0 0 0 5 7 (-112796479525265) false).map Grid.toRows)
private def box30328_3_gram2_left : Option (Grid 12) := box30328_3_gram2_leftRows.map Grid.ofRows
private theorem box30328_3_gram2_left_eq : splitChild? row30328Orientation.signs box30328_3_gram2_run0 0 0 5 7 (-112796479525265) false = box30328_3_gram2_left := by decide +kernel

private def box30328_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram2_run0 0 0 5 7 (-112796479525265) true).map Grid.toRows)
private def box30328_3_gram2_right : Option (Grid 12) := box30328_3_gram2_rightRows.map Grid.ofRows
private theorem box30328_3_gram2_right_eq : splitChild? row30328Orientation.signs box30328_3_gram2_run0 0 0 5 7 (-112796479525265) true = box30328_3_gram2_right := by decide +kernel

private theorem box30328_3_gram3_run : box30328_3_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram2_left

private def box30328_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram2_left 0 0 0 5 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram3_left : Option (Grid 12) := box30328_3_gram3_leftRows.map Grid.ofRows
private theorem box30328_3_gram3_left_eq : splitChild? row30328Orientation.signs box30328_3_gram2_left 0 0 0 5 (62544355963930) false = box30328_3_gram3_left := by decide +kernel

private def box30328_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram2_left 0 0 0 5 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram3_right : Option (Grid 12) := box30328_3_gram3_rightRows.map Grid.ofRows
private theorem box30328_3_gram3_right_eq : splitChild? row30328Orientation.signs box30328_3_gram2_left 0 0 0 5 (62544355963930) true = box30328_3_gram3_right := by decide +kernel

private def box30328_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram3_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_3_gram4_run0 : Option (Grid 12) := box30328_3_gram4_run0Rows.map Grid.ofRows
private theorem box30328_3_gram4_run0_eq : (box30328_3_gram3_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_3_gram4_run0 := by decide +kernel

private theorem box30328_3_gram4_run : box30328_3_gram3_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_3_gram4_run0 :=
  box30328_3_gram4_run0_eq

private def box30328_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram4_run0 0 0 0 7 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram4_left : Option (Grid 12) := box30328_3_gram4_leftRows.map Grid.ofRows
private theorem box30328_3_gram4_left_eq : splitChild? row30328Orientation.signs box30328_3_gram4_run0 0 0 0 7 (62544355963930) false = box30328_3_gram4_left := by decide +kernel

private def box30328_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram4_run0 0 0 0 7 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram4_right : Option (Grid 12) := box30328_3_gram4_rightRows.map Grid.ofRows
private theorem box30328_3_gram4_right_eq : splitChild? row30328Orientation.signs box30328_3_gram4_run0 0 0 0 7 (62544355963930) true = box30328_3_gram4_right := by decide +kernel

private def box30328_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150))).map Grid.toRows)
private def box30328_3_gram5_run0 : Option (Grid 12) := box30328_3_gram5_run0Rows.map Grid.ofRows
private theorem box30328_3_gram5_run0_eq : (box30328_3_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150)) = box30328_3_gram5_run0 := by decide +kernel

private theorem box30328_3_gram5_run : box30328_3_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150) = box30328_3_gram5_run0 :=
  box30328_3_gram5_run0_eq

private def box30328_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram5_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram5_left : Option (Grid 12) := box30328_3_gram5_leftRows.map Grid.ofRows
private theorem box30328_3_gram5_left_eq : splitChild? row30328Orientation.signs box30328_3_gram5_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram5_left := by decide +kernel

private def box30328_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram5_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram5_right : Option (Grid 12) := box30328_3_gram5_rightRows.map Grid.ofRows
private theorem box30328_3_gram5_right_eq : splitChild? row30328Orientation.signs box30328_3_gram5_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram5_right := by decide +kernel

private def box30328_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box30328_3_gram6_run0 : Option (Grid 12) := box30328_3_gram6_run0Rows.map Grid.ofRows
private theorem box30328_3_gram6_run0_eq : (box30328_3_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075)) = box30328_3_gram6_run0 := by decide +kernel

private theorem box30328_3_gram6_run : box30328_3_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075) = box30328_3_gram6_run0 :=
  box30328_3_gram6_run0_eq

def box30328_3_gram6 : Tree 12 := .close 2 0x70b5b075
private theorem box30328_3_gram6_checked : box30328_3_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram6_run (by decide +kernel)

private def box30328_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570))).map Grid.toRows)
private def box30328_3_gram7_run0 : Option (Grid 12) := box30328_3_gram7_run0Rows.map Grid.ofRows
private theorem box30328_3_gram7_run0_eq : (box30328_3_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570)) = box30328_3_gram7_run0 := by decide +kernel

private theorem box30328_3_gram7_run : box30328_3_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570) = box30328_3_gram7_run0 :=
  box30328_3_gram7_run0_eq

def box30328_3_gram7 : Tree 12 := .close 4 0x7065605275b06570
private theorem box30328_3_gram7_checked : box30328_3_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram7_run (by decide +kernel)

def box30328_3_gram5 : Tree 12 := .split 6 0xb0a7a0525021215050212150 5 7 (-158661617238822) box30328_3_gram6 box30328_3_gram7
private theorem box30328_3_gram5_checked : box30328_3_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram5_run box30328_3_gram5_left_eq box30328_3_gram5_right_eq box30328_3_gram6_checked box30328_3_gram7_checked

private def box30328_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram4_right.bind (run row30328Orientation.signs 5 0x50212150a05250212150))).map Grid.toRows)
private def box30328_3_gram8_run0 : Option (Grid 12) := box30328_3_gram8_run0Rows.map Grid.ofRows
private theorem box30328_3_gram8_run0_eq : (box30328_3_gram4_right.bind (run row30328Orientation.signs 5 0x50212150a05250212150)) = box30328_3_gram8_run0 := by decide +kernel

private theorem box30328_3_gram8_run : box30328_3_gram4_right.bind (run row30328Orientation.signs 5 0x50212150a05250212150) = box30328_3_gram8_run0 :=
  box30328_3_gram8_run0_eq

private def box30328_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram8_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram8_left : Option (Grid 12) := box30328_3_gram8_leftRows.map Grid.ofRows
private theorem box30328_3_gram8_left_eq : splitChild? row30328Orientation.signs box30328_3_gram8_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram8_left := by decide +kernel

private def box30328_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram8_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram8_right : Option (Grid 12) := box30328_3_gram8_rightRows.map Grid.ofRows
private theorem box30328_3_gram8_right_eq : splitChild? row30328Orientation.signs box30328_3_gram8_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram8_right := by decide +kernel

private def box30328_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram9_run0 : Option (Grid 12) := box30328_3_gram9_run0Rows.map Grid.ofRows
private theorem box30328_3_gram9_run0_eq : (box30328_3_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_3_gram9_run0 := by decide +kernel

private theorem box30328_3_gram9_run : box30328_3_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_3_gram9_run0 :=
  box30328_3_gram9_run0_eq

private def box30328_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram9_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram9_left : Option (Grid 12) := box30328_3_gram9_leftRows.map Grid.ofRows
private theorem box30328_3_gram9_left_eq : splitChild? row30328Orientation.signs box30328_3_gram9_run0 0 0 0 7 (86208089128671) false = box30328_3_gram9_left := by decide +kernel

private def box30328_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram9_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram9_right : Option (Grid 12) := box30328_3_gram9_rightRows.map Grid.ofRows
private theorem box30328_3_gram9_right_eq : splitChild? row30328Orientation.signs box30328_3_gram9_run0 0 0 0 7 (86208089128671) true = box30328_3_gram9_right := by decide +kernel

private def box30328_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_3_gram10_run0 : Option (Grid 12) := box30328_3_gram10_run0Rows.map Grid.ofRows
private theorem box30328_3_gram10_run0_eq : (box30328_3_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_3_gram10_run0 := by decide +kernel

private theorem box30328_3_gram10_run : box30328_3_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_3_gram10_run0 :=
  box30328_3_gram10_run0_eq

def box30328_3_gram10 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_3_gram10_checked : box30328_3_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram10_run (by decide +kernel)

private def box30328_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230))).map Grid.toRows)
private def box30328_3_gram11_run0 : Option (Grid 12) := box30328_3_gram11_run0Rows.map Grid.ofRows
private theorem box30328_3_gram11_run0_eq : (box30328_3_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230)) = box30328_3_gram11_run0 := by decide +kernel

private theorem box30328_3_gram11_run : box30328_3_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230) = box30328_3_gram11_run0 :=
  box30328_3_gram11_run0_eq

def box30328_3_gram11 : Tree 12 := .close 6 0x70a5a07575a0a07272507230
private theorem box30328_3_gram11_checked : box30328_3_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram11_run (by decide +kernel)

def box30328_3_gram9 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (86208089128671) box30328_3_gram10 box30328_3_gram11
private theorem box30328_3_gram9_checked : box30328_3_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram9_run box30328_3_gram9_left_eq box30328_3_gram9_right_eq box30328_3_gram10_checked box30328_3_gram11_checked

private def box30328_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_3_gram12_run0 : Option (Grid 12) := box30328_3_gram12_run0Rows.map Grid.ofRows
private theorem box30328_3_gram12_run0_eq : (box30328_3_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_3_gram12_run0 := by decide +kernel

private theorem box30328_3_gram12_run : box30328_3_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_3_gram12_run0 :=
  box30328_3_gram12_run0_eq

def box30328_3_gram12 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_3_gram12_checked : box30328_3_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram12_run (by decide +kernel)

def box30328_3_gram8 : Tree 12 := .split 5 0x50212150a05250212150 5 7 (-158661617238822) box30328_3_gram9 box30328_3_gram12
private theorem box30328_3_gram8_checked : box30328_3_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram8_run box30328_3_gram8_left_eq box30328_3_gram8_right_eq box30328_3_gram9_checked box30328_3_gram12_checked

def box30328_3_gram4 : Tree 12 := .split 1 0xb051 0 7 (62544355963930) box30328_3_gram5 box30328_3_gram8
private theorem box30328_3_gram4_checked : box30328_3_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram4_run box30328_3_gram4_left_eq box30328_3_gram4_right_eq box30328_3_gram5_checked box30328_3_gram8_checked

private theorem box30328_3_gram13_run : box30328_3_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram3_right

private def box30328_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram3_right 0 0 0 7 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram13_left : Option (Grid 12) := box30328_3_gram13_leftRows.map Grid.ofRows
private theorem box30328_3_gram13_left_eq : splitChild? row30328Orientation.signs box30328_3_gram3_right 0 0 0 7 (62544355963930) false = box30328_3_gram13_left := by decide +kernel

private def box30328_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram3_right 0 0 0 7 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram13_right : Option (Grid 12) := box30328_3_gram13_rightRows.map Grid.ofRows
private theorem box30328_3_gram13_right_eq : splitChild? row30328Orientation.signs box30328_3_gram3_right 0 0 0 7 (62544355963930) true = box30328_3_gram13_right := by decide +kernel

private def box30328_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_3_gram14_run0 : Option (Grid 12) := box30328_3_gram14_run0Rows.map Grid.ofRows
private theorem box30328_3_gram14_run0_eq : (box30328_3_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_3_gram14_run0 := by decide +kernel

private theorem box30328_3_gram14_run : box30328_3_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_3_gram14_run0 :=
  box30328_3_gram14_run0_eq

private def box30328_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram14_run0 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram14_left : Option (Grid 12) := box30328_3_gram14_leftRows.map Grid.ofRows
private theorem box30328_3_gram14_left_eq : splitChild? row30328Orientation.signs box30328_3_gram14_run0 0 0 5 7 (-158661617238822) false = box30328_3_gram14_left := by decide +kernel

private def box30328_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram14_run0 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram14_right : Option (Grid 12) := box30328_3_gram14_rightRows.map Grid.ofRows
private theorem box30328_3_gram14_right_eq : splitChild? row30328Orientation.signs box30328_3_gram14_run0 0 0 5 7 (-158661617238822) true = box30328_3_gram14_right := by decide +kernel

private def box30328_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram14_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a05175a072a0a12050a770a5a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_3_gram15_run0 : Option (Grid 12) := box30328_3_gram15_run0Rows.map Grid.ofRows
private theorem box30328_3_gram15_run0_eq : (box30328_3_gram14_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a05175a072a0a12050a770a5a072a05172b5a1b5b2a572a5ba75)) = box30328_3_gram15_run0 := by decide +kernel

private theorem box30328_3_gram15_run : box30328_3_gram14_left.bind (run row30328Orientation.signs 16 0x70a5a075a072a05175a072a0a12050a770a5a072a05172b5a1b5b2a572a5ba75) = box30328_3_gram15_run0 :=
  box30328_3_gram15_run0_eq

def box30328_3_gram15 : Tree 12 := .close 16 0x70a5a075a072a05175a072a0a12050a770a5a072a05172b5a1b5b2a572a5ba75
private theorem box30328_3_gram15_checked : box30328_3_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram15_run (by decide +kernel)

private def box30328_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_3_gram16_run0 : Option (Grid 12) := box30328_3_gram16_run0Rows.map Grid.ofRows
private theorem box30328_3_gram16_run0_eq : (box30328_3_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75)) = box30328_3_gram16_run0 := by decide +kernel

private theorem box30328_3_gram16_run : box30328_3_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75) = box30328_3_gram16_run0 :=
  box30328_3_gram16_run0_eq

def box30328_3_gram16 : Tree 12 := .close 7 0x70b5b075b052b210b0a7a0b5ba75
private theorem box30328_3_gram16_checked : box30328_3_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram16_run (by decide +kernel)

def box30328_3_gram14 : Tree 12 := .split 1 0xb073 5 7 (-158661617238822) box30328_3_gram15 box30328_3_gram16
private theorem box30328_3_gram14_checked : box30328_3_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram14_run box30328_3_gram14_left_eq box30328_3_gram14_right_eq box30328_3_gram15_checked box30328_3_gram16_checked

private theorem box30328_3_gram17_run : box30328_3_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram13_right

private def box30328_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram13_right 0 0 5 7 (-158661617238822) false).map Grid.toRows)
private def box30328_3_gram17_left : Option (Grid 12) := box30328_3_gram17_leftRows.map Grid.ofRows
private theorem box30328_3_gram17_left_eq : splitChild? row30328Orientation.signs box30328_3_gram13_right 0 0 5 7 (-158661617238822) false = box30328_3_gram17_left := by decide +kernel

private def box30328_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram13_right 0 0 5 7 (-158661617238822) true).map Grid.toRows)
private def box30328_3_gram17_right : Option (Grid 12) := box30328_3_gram17_rightRows.map Grid.ofRows
private theorem box30328_3_gram17_right_eq : splitChild? row30328Orientation.signs box30328_3_gram13_right 0 0 5 7 (-158661617238822) true = box30328_3_gram17_right := by decide +kernel

private def box30328_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram18_run0 : Option (Grid 12) := box30328_3_gram18_run0Rows.map Grid.ofRows
private theorem box30328_3_gram18_run0_eq : (box30328_3_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_3_gram18_run0 := by decide +kernel

private theorem box30328_3_gram18_run : box30328_3_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_3_gram18_run0 :=
  box30328_3_gram18_run0_eq

private def box30328_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram18_run0 0 0 0 5 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram18_left : Option (Grid 12) := box30328_3_gram18_leftRows.map Grid.ofRows
private theorem box30328_3_gram18_left_eq : splitChild? row30328Orientation.signs box30328_3_gram18_run0 0 0 0 5 (86208089128671) false = box30328_3_gram18_left := by decide +kernel

private def box30328_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram18_run0 0 0 0 5 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram18_right : Option (Grid 12) := box30328_3_gram18_rightRows.map Grid.ofRows
private theorem box30328_3_gram18_right_eq : splitChild? row30328Orientation.signs box30328_3_gram18_run0 0 0 0 5 (86208089128671) true = box30328_3_gram18_right := by decide +kernel

private def box30328_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_3_gram19_run0 : Option (Grid 12) := box30328_3_gram19_run0Rows.map Grid.ofRows
private theorem box30328_3_gram19_run0_eq : (box30328_3_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_3_gram19_run0 := by decide +kernel

private theorem box30328_3_gram19_run : box30328_3_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_3_gram19_run0 :=
  box30328_3_gram19_run0_eq

private def box30328_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram19_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram19_left : Option (Grid 12) := box30328_3_gram19_leftRows.map Grid.ofRows
private theorem box30328_3_gram19_left_eq : splitChild? row30328Orientation.signs box30328_3_gram19_run0 0 0 0 7 (86208089128671) false = box30328_3_gram19_left := by decide +kernel

private def box30328_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram19_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram19_right : Option (Grid 12) := box30328_3_gram19_rightRows.map Grid.ofRows
private theorem box30328_3_gram19_right_eq : splitChild? row30328Orientation.signs box30328_3_gram19_run0 0 0 0 7 (86208089128671) true = box30328_3_gram19_right := by decide +kernel

private def box30328_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram19_left.bind (run row30328Orientation.signs 32 0x72507520721050b772b570b571a5b073b3a2a372b052b27175a0ba703270a1207120721072b571a5a072b052b271a051a12071207210a07272a07120b073a0727250))).map Grid.toRows)
private def box30328_3_gram20_run0 : Option (Grid 12) := box30328_3_gram20_run0Rows.map Grid.ofRows
private theorem box30328_3_gram20_run0_eq : (box30328_3_gram19_left.bind (run row30328Orientation.signs 32 0x72507520721050b772b570b571a5b073b3a2a372b052b27175a0ba703270a1207120721072b571a5a072b052b271a051a12071207210a07272a07120b073a0727250)) = box30328_3_gram20_run0 := by decide +kernel

private def box30328_3_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram20_run0.bind (run row30328Orientation.signs 1 0x7250))).map Grid.toRows)
private def box30328_3_gram20_run32 : Option (Grid 12) := box30328_3_gram20_run32Rows.map Grid.ofRows
private theorem box30328_3_gram20_run32_eq : (box30328_3_gram20_run0.bind (run row30328Orientation.signs 1 0x7250)) = box30328_3_gram20_run32 := by decide +kernel

private theorem box30328_3_gram20_run : box30328_3_gram19_left.bind (run row30328Orientation.signs 33 0x72507520721050b772b570b571a5b073b3a2a372b052b27175a0ba703270a1207120721072b571a5a072b052b271a051a12071207210a07272a07120b073a0727250) = box30328_3_gram20_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x72507520721050b772b570b571a5b073b3a2a372b052b27175a0ba703270a1207120721072b571a5a072b052b271a051a12071207210a07272a07120b073a0727250 box30328_3_gram20_run0_eq (box30328_3_gram20_run32_eq)

def box30328_3_gram20 : Tree 12 := .close 33 0x72507520721050b772b570b571a5b073b3a2a372b052b27175a0ba703270a1207120721072b571a5a072b052b271a051a12071207210a07272a07120b073a0727250
private theorem box30328_3_gram20_checked : box30328_3_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram20_run (by decide +kernel)

private def box30328_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram19_right.bind (run row30328Orientation.signs 32 0x71a5a072a051a120721071a5a072a051a1207120721071a5a072a05172a0a120a072a05172a0a1207120a072a05172a0a120a072a05172a0a120a051a120a07272a0a07272507230))).map Grid.toRows)
private def box30328_3_gram21_run0 : Option (Grid 12) := box30328_3_gram21_run0Rows.map Grid.ofRows
private theorem box30328_3_gram21_run0_eq : (box30328_3_gram19_right.bind (run row30328Orientation.signs 32 0x71a5a072a051a120721071a5a072a051a1207120721071a5a072a05172a0a120a072a05172a0a1207120a072a05172a0a120a072a05172a0a120a051a120a07272a0a07272507230)) = box30328_3_gram21_run0 := by decide +kernel

private def box30328_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram21_run0.bind (run row30328Orientation.signs 4 0x71a5a072a051a120))).map Grid.toRows)
private def box30328_3_gram21_run32 : Option (Grid 12) := box30328_3_gram21_run32Rows.map Grid.ofRows
private theorem box30328_3_gram21_run32_eq : (box30328_3_gram21_run0.bind (run row30328Orientation.signs 4 0x71a5a072a051a120)) = box30328_3_gram21_run32 := by decide +kernel

private theorem box30328_3_gram21_run : box30328_3_gram19_right.bind (run row30328Orientation.signs 36 0x71a5a072a051a120721071a5a072a051a1207120721071a5a072a05172a0a120a072a05172a0a1207120a072a05172a0a120a072a05172a0a120a051a120a07272a0a07272507230) = box30328_3_gram21_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x71a5a072a051a120721071a5a072a051a1207120721071a5a072a05172a0a120a072a05172a0a1207120a072a05172a0a120a072a05172a0a120a051a120a07272a0a07272507230 box30328_3_gram21_run0_eq (box30328_3_gram21_run32_eq)

private def box30328_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram21_run32 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram21_left : Option (Grid 12) := box30328_3_gram21_leftRows.map Grid.ofRows
private theorem box30328_3_gram21_left_eq : splitChild? row30328Orientation.signs box30328_3_gram21_run32 0 0 5 7 (-181594186095601) false = box30328_3_gram21_left := by decide +kernel

private def box30328_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram21_run32 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram21_right : Option (Grid 12) := box30328_3_gram21_rightRows.map Grid.ofRows
private theorem box30328_3_gram21_right_eq : splitChild? row30328Orientation.signs box30328_3_gram21_run32 0 0 5 7 (-181594186095601) true = box30328_3_gram21_right := by decide +kernel

private def box30328_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram21_left.bind (run row30328Orientation.signs 32 0x60b5b07565835073865370536372607265b053207210321053b731b772b571a5b073b352a1b0713053203120b210321053b731b771a5b073b3a2a372a0726072b052327071203120721072b5a1b5b2a571a5ba753270a12071207210))).map Grid.toRows)
private def box30328_3_gram22_run0 : Option (Grid 12) := box30328_3_gram22_run0Rows.map Grid.ofRows
private theorem box30328_3_gram22_run0_eq : (box30328_3_gram21_left.bind (run row30328Orientation.signs 32 0x60b5b07565835073865370536372607265b053207210321053b731b772b571a5b073b352a1b0713053203120b210321053b731b771a5b073b3a2a372a0726072b052327071203120721072b5a1b5b2a571a5ba753270a12071207210)) = box30328_3_gram22_run0 := by decide +kernel

private def box30328_3_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram22_run0.bind (run row30328Orientation.signs 14 0x60b5b07565835073865370536372607265b053207210321053b731b7))).map Grid.toRows)
private def box30328_3_gram22_run32 : Option (Grid 12) := box30328_3_gram22_run32Rows.map Grid.ofRows
private theorem box30328_3_gram22_run32_eq : (box30328_3_gram22_run0.bind (run row30328Orientation.signs 14 0x60b5b07565835073865370536372607265b053207210321053b731b7)) = box30328_3_gram22_run32 := by decide +kernel

private theorem box30328_3_gram22_run : box30328_3_gram21_left.bind (run row30328Orientation.signs 46 0x60b5b07565835073865370536372607265b053207210321053b731b772b571a5b073b352a1b0713053203120b210321053b731b771a5b073b3a2a372a0726072b052327071203120721072b5a1b5b2a571a5ba753270a12071207210) = box30328_3_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x60b5b07565835073865370536372607265b053207210321053b731b772b571a5b073b352a1b0713053203120b210321053b731b771a5b073b3a2a372a0726072b052327071203120721072b5a1b5b2a571a5ba753270a12071207210 box30328_3_gram22_run0_eq (box30328_3_gram22_run32_eq)

def box30328_3_gram22 : Tree 12 := .close 46 0x60b5b07565835073865370536372607265b053207210321053b731b772b571a5b073b352a1b0713053203120b210321053b731b771a5b073b3a2a372a0726072b052327071203120721072b5a1b5b2a571a5ba753270a12071207210
private theorem box30328_3_gram22_checked : box30328_3_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram22_run (by decide +kernel)

private def box30328_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram21_right.bind (run row30328Orientation.signs 4 0x70a5a075a051a120))).map Grid.toRows)
private def box30328_3_gram23_run0 : Option (Grid 12) := box30328_3_gram23_run0Rows.map Grid.ofRows
private theorem box30328_3_gram23_run0_eq : (box30328_3_gram21_right.bind (run row30328Orientation.signs 4 0x70a5a075a051a120)) = box30328_3_gram23_run0 := by decide +kernel

private theorem box30328_3_gram23_run : box30328_3_gram21_right.bind (run row30328Orientation.signs 4 0x70a5a075a051a120) = box30328_3_gram23_run0 :=
  box30328_3_gram23_run0_eq

def box30328_3_gram23 : Tree 12 := .close 4 0x70a5a075a051a120
private theorem box30328_3_gram23_checked : box30328_3_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram23_run (by decide +kernel)

def box30328_3_gram21 : Tree 12 := .split 36 0x71a5a072a051a120721071a5a072a051a1207120721071a5a072a05172a0a120a072a05172a0a1207120a072a05172a0a120a072a05172a0a120a051a120a07272a0a07272507230 5 7 (-181594186095601) box30328_3_gram22 box30328_3_gram23
private theorem box30328_3_gram21_checked : box30328_3_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram21_run box30328_3_gram21_left_eq box30328_3_gram21_right_eq box30328_3_gram22_checked box30328_3_gram23_checked

def box30328_3_gram19 : Tree 12 := .split 2 0xa0512150 0 7 (86208089128671) box30328_3_gram20 box30328_3_gram21
private theorem box30328_3_gram19_checked : box30328_3_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram19_run box30328_3_gram19_left_eq box30328_3_gram19_right_eq box30328_3_gram20_checked box30328_3_gram21_checked

private def box30328_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram18_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b052a0512150))).map Grid.toRows)
private def box30328_3_gram24_run0 : Option (Grid 12) := box30328_3_gram24_run0Rows.map Grid.ofRows
private theorem box30328_3_gram24_run0_eq : (box30328_3_gram18_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b052a0512150)) = box30328_3_gram24_run0 := by decide +kernel

private theorem box30328_3_gram24_run : box30328_3_gram18_right.bind (run row30328Orientation.signs 6 0x72a03120a0b5b052a0512150) = box30328_3_gram24_run0 :=
  box30328_3_gram24_run0_eq

private def box30328_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram24_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram24_left : Option (Grid 12) := box30328_3_gram24_leftRows.map Grid.ofRows
private theorem box30328_3_gram24_left_eq : splitChild? row30328Orientation.signs box30328_3_gram24_run0 0 0 0 7 (86208089128671) false = box30328_3_gram24_left := by decide +kernel

private def box30328_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram24_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram24_right : Option (Grid 12) := box30328_3_gram24_rightRows.map Grid.ofRows
private theorem box30328_3_gram24_right_eq : splitChild? row30328Orientation.signs box30328_3_gram24_run0 0 0 0 7 (86208089128671) true = box30328_3_gram24_right := by decide +kernel

private def box30328_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram24_left.bind (run row30328Orientation.signs 27 0xa075a07275a050a772b570a5a072a05175a0a12072b5a072b271721072b571a5b271a051a120721072b571a5a172a072b27171207210))).map Grid.toRows)
private def box30328_3_gram25_run0 : Option (Grid 12) := box30328_3_gram25_run0Rows.map Grid.ofRows
private theorem box30328_3_gram25_run0_eq : (box30328_3_gram24_left.bind (run row30328Orientation.signs 27 0xa075a07275a050a772b570a5a072a05175a0a12072b5a072b271721072b571a5b271a051a120721072b571a5a172a072b27171207210)) = box30328_3_gram25_run0 := by decide +kernel

private theorem box30328_3_gram25_run : box30328_3_gram24_left.bind (run row30328Orientation.signs 27 0xa075a07275a050a772b570a5a072a05175a0a12072b5a072b271721072b571a5b271a051a120721072b571a5a172a072b27171207210) = box30328_3_gram25_run0 :=
  box30328_3_gram25_run0_eq

def box30328_3_gram25 : Tree 12 := .close 27 0xa075a07275a050a772b570a5a072a05175a0a12072b5a072b271721072b571a5b271a051a120721072b571a5a172a072b27171207210
private theorem box30328_3_gram25_checked : box30328_3_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram25_run (by decide +kernel)

private def box30328_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230))).map Grid.toRows)
private def box30328_3_gram26_run0 : Option (Grid 12) := box30328_3_gram26_run0Rows.map Grid.ofRows
private theorem box30328_3_gram26_run0_eq : (box30328_3_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230)) = box30328_3_gram26_run0 := by decide +kernel

private theorem box30328_3_gram26_run : box30328_3_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230) = box30328_3_gram26_run0 :=
  box30328_3_gram26_run0_eq

private def box30328_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram26_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram26_left : Option (Grid 12) := box30328_3_gram26_leftRows.map Grid.ofRows
private theorem box30328_3_gram26_left_eq : splitChild? row30328Orientation.signs box30328_3_gram26_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram26_left := by decide +kernel

private def box30328_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram26_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram26_right : Option (Grid 12) := box30328_3_gram26_rightRows.map Grid.ofRows
private theorem box30328_3_gram26_right_eq : splitChild? row30328Orientation.signs box30328_3_gram26_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram26_right := by decide +kernel

private def box30328_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram26_left.bind (run row30328Orientation.signs 32 0x653263b86583637286b0865053203210805365b0315053207210321053b731b771a5b0736072a1b0b310721031b772b571a5b073b3a0a120b210b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_3_gram27_run0 : Option (Grid 12) := box30328_3_gram27_run0Rows.map Grid.ofRows
private theorem box30328_3_gram27_run0_eq : (box30328_3_gram26_left.bind (run row30328Orientation.signs 32 0x653263b86583637286b0865053203210805365b0315053207210321053b731b771a5b0736072a1b0b310721031b772b571a5b073b3a0a120b210b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75a120)) = box30328_3_gram27_run0 := by decide +kernel

private def box30328_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram27_run0.bind (run row30328Orientation.signs 12 0x653263b86583637286b0865053203210805365b031505320))).map Grid.toRows)
private def box30328_3_gram27_run32 : Option (Grid 12) := box30328_3_gram27_run32Rows.map Grid.ofRows
private theorem box30328_3_gram27_run32_eq : (box30328_3_gram27_run0.bind (run row30328Orientation.signs 12 0x653263b86583637286b0865053203210805365b031505320)) = box30328_3_gram27_run32 := by decide +kernel

private theorem box30328_3_gram27_run : box30328_3_gram26_left.bind (run row30328Orientation.signs 44 0x653263b86583637286b0865053203210805365b0315053207210321053b731b771a5b0736072a1b0b310721031b772b571a5b073b3a0a120b210b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75a120) = box30328_3_gram27_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x653263b86583637286b0865053203210805365b0315053207210321053b731b771a5b0736072a1b0b310721031b772b571a5b073b3a0a120b210b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75a120 box30328_3_gram27_run0_eq (box30328_3_gram27_run32_eq)

def box30328_3_gram27 : Tree 12 := .close 44 0x653263b86583637286b0865053203210805365b0315053207210321053b731b771a5b0736072a1b0b310721031b772b571a5b073b3a0a120b210b073b3a2a372a072b052a05132707120721072b5a1b5b2a571a5ba75a120
private theorem box30328_3_gram27_checked : box30328_3_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram27_run (by decide +kernel)

private def box30328_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram26_right.bind (run row30328Orientation.signs 27 0x658386536572637265b053207210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_3_gram28_run0 : Option (Grid 12) := box30328_3_gram28_run0Rows.map Grid.ofRows
private theorem box30328_3_gram28_run0_eq : (box30328_3_gram26_right.bind (run row30328Orientation.signs 27 0x658386536572637265b053207210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75a120)) = box30328_3_gram28_run0 := by decide +kernel

private theorem box30328_3_gram28_run : box30328_3_gram26_right.bind (run row30328Orientation.signs 27 0x658386536572637265b053207210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75a120) = box30328_3_gram28_run0 :=
  box30328_3_gram28_run0_eq

def box30328_3_gram28 : Tree 12 := .close 27 0x658386536572637265b053207210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75a120
private theorem box30328_3_gram28_checked : box30328_3_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram28_run (by decide +kernel)

def box30328_3_gram26 : Tree 12 := .split 9 0xa07272a0a051a120a07272a08073a0727230 5 7 (-181594186095601) box30328_3_gram27 box30328_3_gram28
private theorem box30328_3_gram26_checked : box30328_3_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram26_run box30328_3_gram26_left_eq box30328_3_gram26_right_eq box30328_3_gram27_checked box30328_3_gram28_checked

def box30328_3_gram24 : Tree 12 := .split 6 0x72a03120a0b5b052a0512150 0 7 (86208089128671) box30328_3_gram25 box30328_3_gram26
private theorem box30328_3_gram24_checked : box30328_3_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram24_run box30328_3_gram24_left_eq box30328_3_gram24_right_eq box30328_3_gram25_checked box30328_3_gram26_checked

def box30328_3_gram18 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (86208089128671) box30328_3_gram19 box30328_3_gram24
private theorem box30328_3_gram18_checked : box30328_3_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram18_run box30328_3_gram18_left_eq box30328_3_gram18_right_eq box30328_3_gram19_checked box30328_3_gram24_checked

private def box30328_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_3_gram29_run0 : Option (Grid 12) := box30328_3_gram29_run0Rows.map Grid.ofRows
private theorem box30328_3_gram29_run0_eq : (box30328_3_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_3_gram29_run0 := by decide +kernel

private theorem box30328_3_gram29_run : box30328_3_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_3_gram29_run0 :=
  box30328_3_gram29_run0_eq

private def box30328_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram29_run0 0 0 0 5 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram29_left : Option (Grid 12) := box30328_3_gram29_leftRows.map Grid.ofRows
private theorem box30328_3_gram29_left_eq : splitChild? row30328Orientation.signs box30328_3_gram29_run0 0 0 0 5 (86208089128671) false = box30328_3_gram29_left := by decide +kernel

private def box30328_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram29_run0 0 0 0 5 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram29_right : Option (Grid 12) := box30328_3_gram29_rightRows.map Grid.ofRows
private theorem box30328_3_gram29_right_eq : splitChild? row30328Orientation.signs box30328_3_gram29_run0 0 0 0 5 (86208089128671) true = box30328_3_gram29_right := by decide +kernel

private def box30328_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram29_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b570b5a072b05272a0b0a772b5a0b5b210b0a7a0b5b052b210b0a7a0b5a0522150))).map Grid.toRows)
private def box30328_3_gram30_run0 : Option (Grid 12) := box30328_3_gram30_run0Rows.map Grid.ofRows
private theorem box30328_3_gram30_run0_eq : (box30328_3_gram29_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b570b5a072b05272a0b0a772b5a0b5b210b0a7a0b5b052b210b0a7a0b5a0522150)) = box30328_3_gram30_run0 := by decide +kernel

private theorem box30328_3_gram30_run : box30328_3_gram29_left.bind (run row30328Orientation.signs 20 0xa07575a0a0b7a0b570b5a072b05272a0b0a772b5a0b5b210b0a7a0b5b052b210b0a7a0b5a0522150) = box30328_3_gram30_run0 :=
  box30328_3_gram30_run0_eq

def box30328_3_gram30 : Tree 12 := .close 20 0xa07575a0a0b7a0b570b5a072b05272a0b0a772b5a0b5b210b0a7a0b5b052b210b0a7a0b5a0522150
private theorem box30328_3_gram30_checked : box30328_3_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram30_run (by decide +kernel)

private def box30328_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram29_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_3_gram31_run0 : Option (Grid 12) := box30328_3_gram31_run0Rows.map Grid.ofRows
private theorem box30328_3_gram31_run0_eq : (box30328_3_gram29_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_3_gram31_run0 := by decide +kernel

private theorem box30328_3_gram31_run : box30328_3_gram29_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_3_gram31_run0 :=
  box30328_3_gram31_run0_eq

private def box30328_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram31_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram31_left : Option (Grid 12) := box30328_3_gram31_leftRows.map Grid.ofRows
private theorem box30328_3_gram31_left_eq : splitChild? row30328Orientation.signs box30328_3_gram31_run0 0 0 0 7 (86208089128671) false = box30328_3_gram31_left := by decide +kernel

private def box30328_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram31_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram31_right : Option (Grid 12) := box30328_3_gram31_rightRows.map Grid.ofRows
private theorem box30328_3_gram31_right_eq : splitChild? row30328Orientation.signs box30328_3_gram31_run0 0 0 0 7 (86208089128671) true = box30328_3_gram31_right := by decide +kernel

private def box30328_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7))).map Grid.toRows)
private def box30328_3_gram32_run0 : Option (Grid 12) := box30328_3_gram32_run0Rows.map Grid.ofRows
private theorem box30328_3_gram32_run0_eq : (box30328_3_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7)) = box30328_3_gram32_run0 := by decide +kernel

private theorem box30328_3_gram32_run : box30328_3_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7) = box30328_3_gram32_run0 :=
  box30328_3_gram32_run0_eq

def box30328_3_gram32 : Tree 12 := .close 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7
private theorem box30328_3_gram32_checked : box30328_3_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram32_run (by decide +kernel)

private def box30328_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram31_right.bind (run row30328Orientation.signs 20 0x705175a07150752071207210a0b772b571a5a072b052b210a1b7b0a771a5a051a1b7712072507230))).map Grid.toRows)
private def box30328_3_gram33_run0 : Option (Grid 12) := box30328_3_gram33_run0Rows.map Grid.ofRows
private theorem box30328_3_gram33_run0_eq : (box30328_3_gram31_right.bind (run row30328Orientation.signs 20 0x705175a07150752071207210a0b772b571a5a072b052b210a1b7b0a771a5a051a1b7712072507230)) = box30328_3_gram33_run0 := by decide +kernel

private theorem box30328_3_gram33_run : box30328_3_gram31_right.bind (run row30328Orientation.signs 20 0x705175a07150752071207210a0b772b571a5a072b052b210a1b7b0a771a5a051a1b7712072507230) = box30328_3_gram33_run0 :=
  box30328_3_gram33_run0_eq

def box30328_3_gram33 : Tree 12 := .close 20 0x705175a07150752071207210a0b772b571a5a072b052b210a1b7b0a771a5a051a1b7712072507230
private theorem box30328_3_gram33_checked : box30328_3_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram33_run (by decide +kernel)

def box30328_3_gram31 : Tree 12 := .split 1 0x2150 0 7 (86208089128671) box30328_3_gram32 box30328_3_gram33
private theorem box30328_3_gram31_checked : box30328_3_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram31_run box30328_3_gram31_left_eq box30328_3_gram31_right_eq box30328_3_gram32_checked box30328_3_gram33_checked

def box30328_3_gram29 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (86208089128671) box30328_3_gram30 box30328_3_gram31
private theorem box30328_3_gram29_checked : box30328_3_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram29_run box30328_3_gram29_left_eq box30328_3_gram29_right_eq box30328_3_gram30_checked box30328_3_gram31_checked

def box30328_3_gram17 : Tree 12 := .split 0 0x0 5 7 (-158661617238822) box30328_3_gram18 box30328_3_gram29
private theorem box30328_3_gram17_checked : box30328_3_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram17_run box30328_3_gram17_left_eq box30328_3_gram17_right_eq box30328_3_gram18_checked box30328_3_gram29_checked

def box30328_3_gram13 : Tree 12 := .split 0 0x0 0 7 (62544355963930) box30328_3_gram14 box30328_3_gram17
private theorem box30328_3_gram13_checked : box30328_3_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram13_run box30328_3_gram13_left_eq box30328_3_gram13_right_eq box30328_3_gram14_checked box30328_3_gram17_checked

def box30328_3_gram3 : Tree 12 := .split 0 0x0 0 5 (62544355963930) box30328_3_gram4 box30328_3_gram13
private theorem box30328_3_gram3_checked : box30328_3_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram3_run box30328_3_gram3_left_eq box30328_3_gram3_right_eq box30328_3_gram4_checked box30328_3_gram13_checked

private def box30328_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram2_right.bind (run row30328Orientation.signs 3 0x8075607565b7))).map Grid.toRows)
private def box30328_3_gram34_run0 : Option (Grid 12) := box30328_3_gram34_run0Rows.map Grid.ofRows
private theorem box30328_3_gram34_run0_eq : (box30328_3_gram2_right.bind (run row30328Orientation.signs 3 0x8075607565b7)) = box30328_3_gram34_run0 := by decide +kernel

private theorem box30328_3_gram34_run : box30328_3_gram2_right.bind (run row30328Orientation.signs 3 0x8075607565b7) = box30328_3_gram34_run0 :=
  box30328_3_gram34_run0_eq

private def box30328_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram34_run0 0 0 0 5 (62544355963930) false).map Grid.toRows)
private def box30328_3_gram34_left : Option (Grid 12) := box30328_3_gram34_leftRows.map Grid.ofRows
private theorem box30328_3_gram34_left_eq : splitChild? row30328Orientation.signs box30328_3_gram34_run0 0 0 0 5 (62544355963930) false = box30328_3_gram34_left := by decide +kernel

private def box30328_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram34_run0 0 0 0 5 (62544355963930) true).map Grid.toRows)
private def box30328_3_gram34_right : Option (Grid 12) := box30328_3_gram34_rightRows.map Grid.ofRows
private theorem box30328_3_gram34_right_eq : splitChild? row30328Orientation.signs box30328_3_gram34_run0 0 0 0 5 (62544355963930) true = box30328_3_gram34_right := by decide +kernel

private def box30328_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150))).map Grid.toRows)
private def box30328_3_gram35_run0 : Option (Grid 12) := box30328_3_gram35_run0Rows.map Grid.ofRows
private theorem box30328_3_gram35_run0_eq : (box30328_3_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150)) = box30328_3_gram35_run0 := by decide +kernel

private theorem box30328_3_gram35_run : box30328_3_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150) = box30328_3_gram35_run0 :=
  box30328_3_gram35_run0_eq

def box30328_3_gram35 : Tree 12 := .close 8 0x70657083807360525021657087502150
private theorem box30328_3_gram35_checked : box30328_3_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram35_run (by decide +kernel)

private def box30328_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520))).map Grid.toRows)
private def box30328_3_gram36_run0 : Option (Grid 12) := box30328_3_gram36_run0Rows.map Grid.ofRows
private theorem box30328_3_gram36_run0_eq : (box30328_3_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520)) = box30328_3_gram36_run0 := by decide +kernel

private theorem box30328_3_gram36_run : box30328_3_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520) = box30328_3_gram36_run0 :=
  box30328_3_gram36_run0_eq

def box30328_3_gram36 : Tree 12 := .close 5 0x76506520507660526520
private theorem box30328_3_gram36_checked : box30328_3_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram36_run (by decide +kernel)

def box30328_3_gram34 : Tree 12 := .split 3 0x8075607565b7 0 5 (62544355963930) box30328_3_gram35 box30328_3_gram36
private theorem box30328_3_gram34_checked : box30328_3_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram34_run box30328_3_gram34_left_eq box30328_3_gram34_right_eq box30328_3_gram35_checked box30328_3_gram36_checked

def box30328_3_gram2 : Tree 12 := .split 1 0xb073 5 7 (-112796479525265) box30328_3_gram3 box30328_3_gram34
theorem box30328_3_gram2_checked : box30328_3_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram2_run box30328_3_gram2_left_eq box30328_3_gram2_right_eq box30328_3_gram3_checked box30328_3_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
