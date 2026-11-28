module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box06.Bounds

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_6_gram2_run : box30328_6_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram1_left

private def box30328_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram1_left 0 0 5 7 (-114472601795383) false).map Grid.toRows)
private def box30328_6_gram2_left : Option (Grid 12) := box30328_6_gram2_leftRows.map Grid.ofRows
private theorem box30328_6_gram2_left_eq : splitChild? row30328Orientation.signs box30328_6_gram1_left 0 0 5 7 (-114472601795383) false = box30328_6_gram2_left := by decide +kernel

private def box30328_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram1_left 0 0 5 7 (-114472601795383) true).map Grid.toRows)
private def box30328_6_gram2_right : Option (Grid 12) := box30328_6_gram2_rightRows.map Grid.ofRows
private theorem box30328_6_gram2_right_eq : splitChild? row30328Orientation.signs box30328_6_gram1_left 0 0 5 7 (-114472601795383) true = box30328_6_gram2_right := by decide +kernel

private theorem box30328_6_gram3_run : box30328_6_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram2_left

private def box30328_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram2_left 0 0 0 5 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram3_left : Option (Grid 12) := box30328_6_gram3_leftRows.map Grid.ofRows
private theorem box30328_6_gram3_left_eq : splitChild? row30328Orientation.signs box30328_6_gram2_left 0 0 0 5 (63891426070676) false = box30328_6_gram3_left := by decide +kernel

private def box30328_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram2_left 0 0 0 5 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram3_right : Option (Grid 12) := box30328_6_gram3_rightRows.map Grid.ofRows
private theorem box30328_6_gram3_right_eq : splitChild? row30328Orientation.signs box30328_6_gram2_left 0 0 0 5 (63891426070676) true = box30328_6_gram3_right := by decide +kernel

private def box30328_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram3_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_6_gram4_run0 : Option (Grid 12) := box30328_6_gram4_run0Rows.map Grid.ofRows
private theorem box30328_6_gram4_run0_eq : (box30328_6_gram3_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_6_gram4_run0 := by decide +kernel

private theorem box30328_6_gram4_run : box30328_6_gram3_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_6_gram4_run0 :=
  box30328_6_gram4_run0_eq

private def box30328_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram4_run0 0 0 0 7 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram4_left : Option (Grid 12) := box30328_6_gram4_leftRows.map Grid.ofRows
private theorem box30328_6_gram4_left_eq : splitChild? row30328Orientation.signs box30328_6_gram4_run0 0 0 0 7 (63891426070676) false = box30328_6_gram4_left := by decide +kernel

private def box30328_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram4_run0 0 0 0 7 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram4_right : Option (Grid 12) := box30328_6_gram4_rightRows.map Grid.ofRows
private theorem box30328_6_gram4_right_eq : splitChild? row30328Orientation.signs box30328_6_gram4_run0 0 0 0 7 (63891426070676) true = box30328_6_gram4_right := by decide +kernel

private def box30328_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150))).map Grid.toRows)
private def box30328_6_gram5_run0 : Option (Grid 12) := box30328_6_gram5_run0Rows.map Grid.ofRows
private theorem box30328_6_gram5_run0_eq : (box30328_6_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150)) = box30328_6_gram5_run0 := by decide +kernel

private theorem box30328_6_gram5_run : box30328_6_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150) = box30328_6_gram5_run0 :=
  box30328_6_gram5_run0_eq

private def box30328_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram5_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram5_left : Option (Grid 12) := box30328_6_gram5_leftRows.map Grid.ofRows
private theorem box30328_6_gram5_left_eq : splitChild? row30328Orientation.signs box30328_6_gram5_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram5_left := by decide +kernel

private def box30328_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram5_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram5_right : Option (Grid 12) := box30328_6_gram5_rightRows.map Grid.ofRows
private theorem box30328_6_gram5_right_eq : splitChild? row30328Orientation.signs box30328_6_gram5_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram5_right := by decide +kernel

private def box30328_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box30328_6_gram6_run0 : Option (Grid 12) := box30328_6_gram6_run0Rows.map Grid.ofRows
private theorem box30328_6_gram6_run0_eq : (box30328_6_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075)) = box30328_6_gram6_run0 := by decide +kernel

private theorem box30328_6_gram6_run : box30328_6_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075) = box30328_6_gram6_run0 :=
  box30328_6_gram6_run0_eq

def box30328_6_gram6 : Tree 12 := .close 2 0x70b5b075
private theorem box30328_6_gram6_checked : box30328_6_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram6_run (by decide +kernel)

private def box30328_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570))).map Grid.toRows)
private def box30328_6_gram7_run0 : Option (Grid 12) := box30328_6_gram7_run0Rows.map Grid.ofRows
private theorem box30328_6_gram7_run0_eq : (box30328_6_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570)) = box30328_6_gram7_run0 := by decide +kernel

private theorem box30328_6_gram7_run : box30328_6_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570) = box30328_6_gram7_run0 :=
  box30328_6_gram7_run0_eq

def box30328_6_gram7 : Tree 12 := .close 4 0x7065605275b06570
private theorem box30328_6_gram7_checked : box30328_6_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram7_run (by decide +kernel)

def box30328_6_gram5 : Tree 12 := .split 6 0xb0a7a0525021215050212150 5 7 (-159776755304081) box30328_6_gram6 box30328_6_gram7
private theorem box30328_6_gram5_checked : box30328_6_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram5_run box30328_6_gram5_left_eq box30328_6_gram5_right_eq box30328_6_gram6_checked box30328_6_gram7_checked

private def box30328_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052))).map Grid.toRows)
private def box30328_6_gram8_run0 : Option (Grid 12) := box30328_6_gram8_run0Rows.map Grid.ofRows
private theorem box30328_6_gram8_run0_eq : (box30328_6_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052)) = box30328_6_gram8_run0 := by decide +kernel

private theorem box30328_6_gram8_run : box30328_6_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052) = box30328_6_gram8_run0 :=
  box30328_6_gram8_run0_eq

private def box30328_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram8_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram8_left : Option (Grid 12) := box30328_6_gram8_leftRows.map Grid.ofRows
private theorem box30328_6_gram8_left_eq : splitChild? row30328Orientation.signs box30328_6_gram8_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram8_left := by decide +kernel

private def box30328_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram8_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram8_right : Option (Grid 12) := box30328_6_gram8_rightRows.map Grid.ofRows
private theorem box30328_6_gram8_right_eq : splitChild? row30328Orientation.signs box30328_6_gram8_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram8_right := by decide +kernel

private def box30328_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram9_run0 : Option (Grid 12) := box30328_6_gram9_run0Rows.map Grid.ofRows
private theorem box30328_6_gram9_run0_eq : (box30328_6_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_6_gram9_run0 := by decide +kernel

private theorem box30328_6_gram9_run : box30328_6_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_6_gram9_run0 :=
  box30328_6_gram9_run0_eq

private def box30328_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram9_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram9_left : Option (Grid 12) := box30328_6_gram9_leftRows.map Grid.ofRows
private theorem box30328_6_gram9_left_eq : splitChild? row30328Orientation.signs box30328_6_gram9_run0 0 0 0 7 (87423006527693) false = box30328_6_gram9_left := by decide +kernel

private def box30328_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram9_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram9_right : Option (Grid 12) := box30328_6_gram9_rightRows.map Grid.ofRows
private theorem box30328_6_gram9_right_eq : splitChild? row30328Orientation.signs box30328_6_gram9_run0 0 0 0 7 (87423006527693) true = box30328_6_gram9_right := by decide +kernel

private def box30328_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_6_gram10_run0 : Option (Grid 12) := box30328_6_gram10_run0Rows.map Grid.ofRows
private theorem box30328_6_gram10_run0_eq : (box30328_6_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_6_gram10_run0 := by decide +kernel

private theorem box30328_6_gram10_run : box30328_6_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_6_gram10_run0 :=
  box30328_6_gram10_run0_eq

def box30328_6_gram10 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_6_gram10_checked : box30328_6_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram10_run (by decide +kernel)

private def box30328_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram9_right.bind (run row30328Orientation.signs 11 0xa075a07275a072a0723070a5a07272a0a07272507230))).map Grid.toRows)
private def box30328_6_gram11_run0 : Option (Grid 12) := box30328_6_gram11_run0Rows.map Grid.ofRows
private theorem box30328_6_gram11_run0_eq : (box30328_6_gram9_right.bind (run row30328Orientation.signs 11 0xa075a07275a072a0723070a5a07272a0a07272507230)) = box30328_6_gram11_run0 := by decide +kernel

private theorem box30328_6_gram11_run : box30328_6_gram9_right.bind (run row30328Orientation.signs 11 0xa075a07275a072a0723070a5a07272a0a07272507230) = box30328_6_gram11_run0 :=
  box30328_6_gram11_run0_eq

def box30328_6_gram11 : Tree 12 := .close 11 0xa075a07275a072a0723070a5a07272a0a07272507230
private theorem box30328_6_gram11_checked : box30328_6_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram11_run (by decide +kernel)

def box30328_6_gram9 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (87423006527693) box30328_6_gram10 box30328_6_gram11
private theorem box30328_6_gram9_checked : box30328_6_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram9_run box30328_6_gram9_left_eq box30328_6_gram9_right_eq box30328_6_gram10_checked box30328_6_gram11_checked

private def box30328_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_6_gram12_run0 : Option (Grid 12) := box30328_6_gram12_run0Rows.map Grid.ofRows
private theorem box30328_6_gram12_run0_eq : (box30328_6_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_6_gram12_run0 := by decide +kernel

private theorem box30328_6_gram12_run : box30328_6_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_6_gram12_run0 :=
  box30328_6_gram12_run0_eq

def box30328_6_gram12 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_6_gram12_checked : box30328_6_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram12_run (by decide +kernel)

def box30328_6_gram8 : Tree 12 := .split 7 0x502121505021215050212150a052 5 7 (-159776755304081) box30328_6_gram9 box30328_6_gram12
private theorem box30328_6_gram8_checked : box30328_6_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram8_run box30328_6_gram8_left_eq box30328_6_gram8_right_eq box30328_6_gram9_checked box30328_6_gram12_checked

def box30328_6_gram4 : Tree 12 := .split 1 0xb051 0 7 (63891426070676) box30328_6_gram5 box30328_6_gram8
private theorem box30328_6_gram4_checked : box30328_6_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram4_run box30328_6_gram4_left_eq box30328_6_gram4_right_eq box30328_6_gram5_checked box30328_6_gram8_checked

private def box30328_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_6_gram13_run0 : Option (Grid 12) := box30328_6_gram13_run0Rows.map Grid.ofRows
private theorem box30328_6_gram13_run0_eq : (box30328_6_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_6_gram13_run0 := by decide +kernel

private theorem box30328_6_gram13_run : box30328_6_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_6_gram13_run0 :=
  box30328_6_gram13_run0_eq

private def box30328_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram13_run0 0 0 0 7 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram13_left : Option (Grid 12) := box30328_6_gram13_leftRows.map Grid.ofRows
private theorem box30328_6_gram13_left_eq : splitChild? row30328Orientation.signs box30328_6_gram13_run0 0 0 0 7 (63891426070676) false = box30328_6_gram13_left := by decide +kernel

private def box30328_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram13_run0 0 0 0 7 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram13_right : Option (Grid 12) := box30328_6_gram13_rightRows.map Grid.ofRows
private theorem box30328_6_gram13_right_eq : splitChild? row30328Orientation.signs box30328_6_gram13_run0 0 0 0 7 (63891426070676) true = box30328_6_gram13_right := by decide +kernel

private def box30328_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_6_gram14_run0 : Option (Grid 12) := box30328_6_gram14_run0Rows.map Grid.ofRows
private theorem box30328_6_gram14_run0_eq : (box30328_6_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_6_gram14_run0 := by decide +kernel

private theorem box30328_6_gram14_run : box30328_6_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_6_gram14_run0 :=
  box30328_6_gram14_run0_eq

private def box30328_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram14_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram14_left : Option (Grid 12) := box30328_6_gram14_leftRows.map Grid.ofRows
private theorem box30328_6_gram14_left_eq : splitChild? row30328Orientation.signs box30328_6_gram14_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram14_left := by decide +kernel

private def box30328_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram14_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram14_right : Option (Grid 12) := box30328_6_gram14_rightRows.map Grid.ofRows
private theorem box30328_6_gram14_right_eq : splitChild? row30328Orientation.signs box30328_6_gram14_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram14_right := by decide +kernel

private def box30328_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram14_left.bind (run row30328Orientation.signs 19 0x7150712050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram15_run0 : Option (Grid 12) := box30328_6_gram15_run0Rows.map Grid.ofRows
private theorem box30328_6_gram15_run0_eq : (box30328_6_gram14_left.bind (run row30328Orientation.signs 19 0x7150712050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75)) = box30328_6_gram15_run0 := by decide +kernel

private theorem box30328_6_gram15_run : box30328_6_gram14_left.bind (run row30328Orientation.signs 19 0x7150712050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75) = box30328_6_gram15_run0 :=
  box30328_6_gram15_run0_eq

def box30328_6_gram15 : Tree 12 := .close 19 0x7150712050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75
private theorem box30328_6_gram15_checked : box30328_6_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram15_run (by decide +kernel)

private def box30328_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram14_right.bind (run row30328Orientation.signs 15 0xa270725050b7b0a772b5a0b570b5a072b05272a0b210b0a772b5a0b5ba75))).map Grid.toRows)
private def box30328_6_gram16_run0 : Option (Grid 12) := box30328_6_gram16_run0Rows.map Grid.ofRows
private theorem box30328_6_gram16_run0_eq : (box30328_6_gram14_right.bind (run row30328Orientation.signs 15 0xa270725050b7b0a772b5a0b570b5a072b05272a0b210b0a772b5a0b5ba75)) = box30328_6_gram16_run0 := by decide +kernel

private theorem box30328_6_gram16_run : box30328_6_gram14_right.bind (run row30328Orientation.signs 15 0xa270725050b7b0a772b5a0b570b5a072b05272a0b210b0a772b5a0b5ba75) = box30328_6_gram16_run0 :=
  box30328_6_gram16_run0_eq

def box30328_6_gram16 : Tree 12 := .close 15 0xa270725050b7b0a772b5a0b570b5a072b05272a0b210b0a772b5a0b5ba75
private theorem box30328_6_gram16_checked : box30328_6_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram16_run (by decide +kernel)

def box30328_6_gram14 : Tree 12 := .split 1 0xb073 5 7 (-159776755304081) box30328_6_gram15 box30328_6_gram16
private theorem box30328_6_gram14_checked : box30328_6_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram14_run box30328_6_gram14_left_eq box30328_6_gram14_right_eq box30328_6_gram15_checked box30328_6_gram16_checked

private theorem box30328_6_gram17_run : box30328_6_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram13_right

private def box30328_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram13_right 0 0 5 7 (-159776755304081) false).map Grid.toRows)
private def box30328_6_gram17_left : Option (Grid 12) := box30328_6_gram17_leftRows.map Grid.ofRows
private theorem box30328_6_gram17_left_eq : splitChild? row30328Orientation.signs box30328_6_gram13_right 0 0 5 7 (-159776755304081) false = box30328_6_gram17_left := by decide +kernel

private def box30328_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram13_right 0 0 5 7 (-159776755304081) true).map Grid.toRows)
private def box30328_6_gram17_right : Option (Grid 12) := box30328_6_gram17_rightRows.map Grid.ofRows
private theorem box30328_6_gram17_right_eq : splitChild? row30328Orientation.signs box30328_6_gram13_right 0 0 5 7 (-159776755304081) true = box30328_6_gram17_right := by decide +kernel

private def box30328_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram18_run0 : Option (Grid 12) := box30328_6_gram18_run0Rows.map Grid.ofRows
private theorem box30328_6_gram18_run0_eq : (box30328_6_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_6_gram18_run0 := by decide +kernel

private theorem box30328_6_gram18_run : box30328_6_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_6_gram18_run0 :=
  box30328_6_gram18_run0_eq

private def box30328_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram18_run0 0 0 0 5 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram18_left : Option (Grid 12) := box30328_6_gram18_leftRows.map Grid.ofRows
private theorem box30328_6_gram18_left_eq : splitChild? row30328Orientation.signs box30328_6_gram18_run0 0 0 0 5 (87423006527693) false = box30328_6_gram18_left := by decide +kernel

private def box30328_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram18_run0 0 0 0 5 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram18_right : Option (Grid 12) := box30328_6_gram18_rightRows.map Grid.ofRows
private theorem box30328_6_gram18_right_eq : splitChild? row30328Orientation.signs box30328_6_gram18_run0 0 0 0 5 (87423006527693) true = box30328_6_gram18_right := by decide +kernel

private def box30328_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_6_gram19_run0 : Option (Grid 12) := box30328_6_gram19_run0Rows.map Grid.ofRows
private theorem box30328_6_gram19_run0_eq : (box30328_6_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_6_gram19_run0 := by decide +kernel

private theorem box30328_6_gram19_run : box30328_6_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_6_gram19_run0 :=
  box30328_6_gram19_run0_eq

private def box30328_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram19_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram19_left : Option (Grid 12) := box30328_6_gram19_leftRows.map Grid.ofRows
private theorem box30328_6_gram19_left_eq : splitChild? row30328Orientation.signs box30328_6_gram19_run0 0 0 0 7 (87423006527693) false = box30328_6_gram19_left := by decide +kernel

private def box30328_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram19_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram19_right : Option (Grid 12) := box30328_6_gram19_rightRows.map Grid.ofRows
private theorem box30328_6_gram19_right_eq : splitChild? row30328Orientation.signs box30328_6_gram19_run0 0 0 0 7 (87423006527693) true = box30328_6_gram19_right := by decide +kernel

private def box30328_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram19_left.bind (run row30328Orientation.signs 32 0xb075b052b07175a07120721050a772b571a570a5b073b3a2a372a172a072b271a0513270a1207120721072b571a5a072b271a051a1207120721071a5a072a051a1207210a0727120721072a07120a072))).map Grid.toRows)
private def box30328_6_gram20_run0 : Option (Grid 12) := box30328_6_gram20_run0Rows.map Grid.ofRows
private theorem box30328_6_gram20_run0_eq : (box30328_6_gram19_left.bind (run row30328Orientation.signs 32 0xb075b052b07175a07120721050a772b571a570a5b073b3a2a372a172a072b271a0513270a1207120721072b571a5a072b271a051a1207120721071a5a072a051a1207210a0727120721072a07120a072)) = box30328_6_gram20_run0 := by decide +kernel

private def box30328_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram20_run0.bind (run row30328Orientation.signs 8 0xb075b052b07175a07120721050a772b5))).map Grid.toRows)
private def box30328_6_gram20_run32 : Option (Grid 12) := box30328_6_gram20_run32Rows.map Grid.ofRows
private theorem box30328_6_gram20_run32_eq : (box30328_6_gram20_run0.bind (run row30328Orientation.signs 8 0xb075b052b07175a07120721050a772b5)) = box30328_6_gram20_run32 := by decide +kernel

private theorem box30328_6_gram20_run : box30328_6_gram19_left.bind (run row30328Orientation.signs 40 0xb075b052b07175a07120721050a772b571a570a5b073b3a2a372a172a072b271a0513270a1207120721072b571a5a072b271a051a1207120721071a5a072a051a1207210a0727120721072a07120a072) = box30328_6_gram20_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xb075b052b07175a07120721050a772b571a570a5b073b3a2a372a172a072b271a0513270a1207120721072b571a5a072b271a051a1207120721071a5a072a051a1207210a0727120721072a07120a072 box30328_6_gram20_run0_eq (box30328_6_gram20_run32_eq)

def box30328_6_gram20 : Tree 12 := .close 40 0xb075b052b07175a07120721050a772b571a570a5b073b3a2a372a172a072b271a0513270a1207120721072b571a5a072b271a051a1207120721071a5a072a051a1207210a0727120721072a07120a072
private theorem box30328_6_gram20_checked : box30328_6_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram20_run (by decide +kernel)

private def box30328_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram19_right.bind (run row30328Orientation.signs 24 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a07272a08073a07272507230))).map Grid.toRows)
private def box30328_6_gram21_run0 : Option (Grid 12) := box30328_6_gram21_run0Rows.map Grid.ofRows
private theorem box30328_6_gram21_run0_eq : (box30328_6_gram19_right.bind (run row30328Orientation.signs 24 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a07272a08073a07272507230)) = box30328_6_gram21_run0 := by decide +kernel

private theorem box30328_6_gram21_run : box30328_6_gram19_right.bind (run row30328Orientation.signs 24 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a07272a08073a07272507230) = box30328_6_gram21_run0 :=
  box30328_6_gram21_run0_eq

private def box30328_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram21_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram21_left : Option (Grid 12) := box30328_6_gram21_leftRows.map Grid.ofRows
private theorem box30328_6_gram21_left_eq : splitChild? row30328Orientation.signs box30328_6_gram21_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram21_left := by decide +kernel

private def box30328_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram21_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram21_right : Option (Grid 12) := box30328_6_gram21_rightRows.map Grid.ofRows
private theorem box30328_6_gram21_right_eq : splitChild? row30328Orientation.signs box30328_6_gram21_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram21_right := by decide +kernel

private def box30328_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram21_left.bind (run row30328Orientation.signs 32 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a0b210b073b3a2a372a072327071203120721071a5b052a0513270712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram22_run0 : Option (Grid 12) := box30328_6_gram22_run0Rows.map Grid.ofRows
private theorem box30328_6_gram22_run0_eq : (box30328_6_gram21_left.bind (run row30328Orientation.signs 32 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a0b210b073b3a2a372a072327071203120721071a5b052a0513270712072b5a1b5b2a5ba75)) = box30328_6_gram22_run0 := by decide +kernel

private def box30328_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram22_run0.bind (run row30328Orientation.signs 32 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072))).map Grid.toRows)
private def box30328_6_gram22_run32 : Option (Grid 12) := box30328_6_gram22_run32Rows.map Grid.ofRows
private theorem box30328_6_gram22_run32_eq : (box30328_6_gram22_run0.bind (run row30328Orientation.signs 32 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072)) = box30328_6_gram22_run32 := by decide +kernel

private def box30328_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram22_run32.bind (run row30328Orientation.signs 5 0x65326580867085708760))).map Grid.toRows)
private def box30328_6_gram22_run64 : Option (Grid 12) := box30328_6_gram22_run64Rows.map Grid.ofRows
private theorem box30328_6_gram22_run64_eq : (box30328_6_gram22_run32.bind (run row30328Orientation.signs 5 0x65326580867085708760)) = box30328_6_gram22_run64 := by decide +kernel

private theorem box30328_6_gram22_run : box30328_6_gram21_left.bind (run row30328Orientation.signs 69 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a0b210b073b3a2a372a072327071203120721071a5b052a0513270712072b5a1b5b2a5ba75) = box30328_6_gram22_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a0b210b073b3a2a372a072327071203120721071a5b052a0513270712072b5a1b5b2a5ba75 box30328_6_gram22_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072 box30328_6_gram22_run32_eq (box30328_6_gram22_run64_eq))

def box30328_6_gram22 : Tree 12 := .close 69 0x6532658086708570876086507650872076206520632060b880b68276608587656583b073875386538253805370536372607287b065b0823053207210321053b731b771a5b07380536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a0b210b073b3a2a372a072327071203120721071a5b052a0513270712072b5a1b5b2a5ba75
private theorem box30328_6_gram22_checked : box30328_6_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram22_run (by decide +kernel)

private def box30328_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721072b5b2a571a5ba75a1207120))).map Grid.toRows)
private def box30328_6_gram23_run0 : Option (Grid 12) := box30328_6_gram23_run0Rows.map Grid.ofRows
private theorem box30328_6_gram23_run0_eq : (box30328_6_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721072b5b2a571a5ba75a1207120)) = box30328_6_gram23_run0 := by decide +kernel

private theorem box30328_6_gram23_run : box30328_6_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721072b5b2a571a5ba75a1207120) = box30328_6_gram23_run0 :=
  box30328_6_gram23_run0_eq

def box30328_6_gram23 : Tree 12 := .close 15 0xb075b073b3a2a372b052b27132707120721072b5b2a571a5ba75a1207120
private theorem box30328_6_gram23_checked : box30328_6_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram23_run (by decide +kernel)

def box30328_6_gram21 : Tree 12 := .split 24 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a07272a0a051a120a07272a0a07272a08073a07272507230 5 7 (-182428832058430) box30328_6_gram22 box30328_6_gram23
private theorem box30328_6_gram21_checked : box30328_6_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram21_run box30328_6_gram21_left_eq box30328_6_gram21_right_eq box30328_6_gram22_checked box30328_6_gram23_checked

def box30328_6_gram19 : Tree 12 := .split 2 0xa0512150 0 7 (87423006527693) box30328_6_gram20 box30328_6_gram21
private theorem box30328_6_gram19_checked : box30328_6_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram19_run box30328_6_gram19_left_eq box30328_6_gram19_right_eq box30328_6_gram20_checked box30328_6_gram21_checked

private def box30328_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150))).map Grid.toRows)
private def box30328_6_gram24_run0 : Option (Grid 12) := box30328_6_gram24_run0Rows.map Grid.ofRows
private theorem box30328_6_gram24_run0_eq : (box30328_6_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150)) = box30328_6_gram24_run0 := by decide +kernel

private theorem box30328_6_gram24_run : box30328_6_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150) = box30328_6_gram24_run0 :=
  box30328_6_gram24_run0_eq

private def box30328_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram24_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram24_left : Option (Grid 12) := box30328_6_gram24_leftRows.map Grid.ofRows
private theorem box30328_6_gram24_left_eq : splitChild? row30328Orientation.signs box30328_6_gram24_run0 0 0 0 7 (87423006527693) false = box30328_6_gram24_left := by decide +kernel

private def box30328_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram24_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram24_right : Option (Grid 12) := box30328_6_gram24_rightRows.map Grid.ofRows
private theorem box30328_6_gram24_right_eq : splitChild? row30328Orientation.signs box30328_6_gram24_run0 0 0 0 7 (87423006527693) true = box30328_6_gram24_right := by decide +kernel

private def box30328_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram24_left.bind (run row30328Orientation.signs 32 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a120712072b571a5b073b3a2a072b052b271a051ba70a3703270a1207120721072b571a5a072b052b271a051a120712072b5a072b271721071a5a120a072721072a07120))).map Grid.toRows)
private def box30328_6_gram25_run0 : Option (Grid 12) := box30328_6_gram25_run0Rows.map Grid.ofRows
private theorem box30328_6_gram25_run0_eq : (box30328_6_gram24_left.bind (run row30328Orientation.signs 32 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a120712072b571a5b073b3a2a072b052b271a051ba70a3703270a1207120721072b571a5a072b052b271a051a120712072b5a072b271721071a5a120a072721072a07120)) = box30328_6_gram25_run0 := by decide +kernel

private def box30328_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram25_run0.bind (run row30328Orientation.signs 32 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a1207120))).map Grid.toRows)
private def box30328_6_gram25_run32 : Option (Grid 12) := box30328_6_gram25_run32Rows.map Grid.ofRows
private theorem box30328_6_gram25_run32_eq : (box30328_6_gram25_run0.bind (run row30328Orientation.signs 32 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a1207120)) = box30328_6_gram25_run32 := by decide +kernel

private def box30328_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram25_run32.bind (run row30328Orientation.signs 5 0x65835382637285326532))).map Grid.toRows)
private def box30328_6_gram25_run64 : Option (Grid 12) := box30328_6_gram25_run64Rows.map Grid.ofRows
private theorem box30328_6_gram25_run64_eq : (box30328_6_gram25_run32.bind (run row30328Orientation.signs 5 0x65835382637285326532)) = box30328_6_gram25_run64 := by decide +kernel

private theorem box30328_6_gram25_run : box30328_6_gram24_left.bind (run row30328Orientation.signs 69 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a120712072b571a5b073b3a2a072b052b271a051ba70a3703270a1207120721072b571a5a072b052b271a051a120712072b5a072b271721071a5a120a072721072a07120) = box30328_6_gram25_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a120712072b571a5b073b3a2a072b052b271a051ba70a3703270a1207120721072b571a5a072b052b271a051a120712072b5a072b271721071a5a120a072721072a07120 box30328_6_gram25_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a1207120 box30328_6_gram25_run32_eq (box30328_6_gram25_run64_eq))

def box30328_6_gram25 : Tree 12 := .close 69 0x658353826372853265327210321063b853b782b672b571a58653637275b065b0317021705320b310b2107210321053b731b772b571a56072b052b271b07175a0b3a0ba70a370a120712072b571a5b073b3a2a072b052b271a051ba70a3703270a1207120721072b571a5a072b052b271a051a120712072b5a072b271721071a5a120a072721072a07120
private theorem box30328_6_gram25_checked : box30328_6_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram25_run (by decide +kernel)

private def box30328_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230))).map Grid.toRows)
private def box30328_6_gram26_run0 : Option (Grid 12) := box30328_6_gram26_run0Rows.map Grid.ofRows
private theorem box30328_6_gram26_run0_eq : (box30328_6_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230)) = box30328_6_gram26_run0 := by decide +kernel

private theorem box30328_6_gram26_run : box30328_6_gram24_right.bind (run row30328Orientation.signs 9 0xa07272a0a051a120a07272a08073a0727230) = box30328_6_gram26_run0 :=
  box30328_6_gram26_run0_eq

private def box30328_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram26_run0 0 0 5 7 (-182428832058430) false).map Grid.toRows)
private def box30328_6_gram26_left : Option (Grid 12) := box30328_6_gram26_leftRows.map Grid.ofRows
private theorem box30328_6_gram26_left_eq : splitChild? row30328Orientation.signs box30328_6_gram26_run0 0 0 5 7 (-182428832058430) false = box30328_6_gram26_left := by decide +kernel

private def box30328_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram26_run0 0 0 5 7 (-182428832058430) true).map Grid.toRows)
private def box30328_6_gram26_right : Option (Grid 12) := box30328_6_gram26_rightRows.map Grid.ofRows
private theorem box30328_6_gram26_right_eq : splitChild? row30328Orientation.signs box30328_6_gram26_run0 0 0 5 7 (-182428832058430) true = box30328_6_gram26_right := by decide +kernel

private def box30328_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram26_left.bind (run row30328Orientation.signs 32 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372a0726072a051a1b0b3a0321031b772b5b073b05271b0b3a0b210b073a372a072b3a0a3703270721071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_6_gram27_run0 : Option (Grid 12) := box30328_6_gram27_run0Rows.map Grid.ofRows
private theorem box30328_6_gram27_run0_eq : (box30328_6_gram26_left.bind (run row30328Orientation.signs 32 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372a0726072a051a1b0b3a0321031b772b5b073b05271b0b3a0b210b073a372a072b3a0a3703270721071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_6_gram27_run0 := by decide +kernel

private def box30328_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram27_run0.bind (run row30328Orientation.signs 32 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372))).map Grid.toRows)
private def box30328_6_gram27_run32 : Option (Grid 12) := box30328_6_gram27_run32Rows.map Grid.ofRows
private theorem box30328_6_gram27_run32_eq : (box30328_6_gram27_run0.bind (run row30328Orientation.signs 32 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372)) = box30328_6_gram27_run32 := by decide +kernel

private def box30328_6_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram27_run32.bind (run row30328Orientation.signs 8 0x80738063867263728762805260528732))).map Grid.toRows)
private def box30328_6_gram27_run64 : Option (Grid 12) := box30328_6_gram27_run64Rows.map Grid.ofRows
private theorem box30328_6_gram27_run64_eq : (box30328_6_gram27_run32.bind (run row30328Orientation.signs 8 0x80738063867263728762805260528732)) = box30328_6_gram27_run64 := by decide +kernel

private theorem box30328_6_gram27_run : box30328_6_gram26_left.bind (run row30328Orientation.signs 72 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372a0726072a051a1b0b3a0321031b772b5b073b05271b0b3a0b210b073a372a072b3a0a3703270721071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75) = box30328_6_gram27_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372a0726072a051a1b0b3a0321031b772b5b073b05271b0b3a0b210b073a372a072b3a0a3703270721071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75 box30328_6_gram27_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372 box30328_6_gram27_run32_eq (box30328_6_gram27_run64_eq))

def box30328_6_gram27 : Tree 12 := .close 72 0x807380638672637287628052605287327632653263b882b672868276658387b086b086508053805282536372607265b082305320321072b531505320b210321053b731b771a5b07371b0b3a0b073a372a0726072a051a1b0b3a0321031b772b5b073b05271b0b3a0b210b073a372a072b3a0a3703270721071a5b073b3a2a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_6_gram27_checked : box30328_6_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram27_run (by decide +kernel)

private def box30328_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram26_right.bind (run row30328Orientation.signs 32 0x65838653637265b053207210321053b772b56072b271b071317021707120b31031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_6_gram28_run0 : Option (Grid 12) := box30328_6_gram28_run0Rows.map Grid.ofRows
private theorem box30328_6_gram28_run0_eq : (box30328_6_gram26_right.bind (run row30328Orientation.signs 32 0x65838653637265b053207210321053b772b56072b271b071317021707120b31031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120)) = box30328_6_gram28_run0 := by decide +kernel

private def box30328_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram28_run0.bind (run row30328Orientation.signs 1 0x6583))).map Grid.toRows)
private def box30328_6_gram28_run32 : Option (Grid 12) := box30328_6_gram28_run32Rows.map Grid.ofRows
private theorem box30328_6_gram28_run32_eq : (box30328_6_gram28_run0.bind (run row30328Orientation.signs 1 0x6583)) = box30328_6_gram28_run32 := by decide +kernel

private theorem box30328_6_gram28_run : box30328_6_gram26_right.bind (run row30328Orientation.signs 33 0x65838653637265b053207210321053b772b56072b271b071317021707120b31031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120) = box30328_6_gram28_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x65838653637265b053207210321053b772b56072b271b071317021707120b31031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120 box30328_6_gram28_run0_eq (box30328_6_gram28_run32_eq)

def box30328_6_gram28 : Tree 12 := .close 33 0x65838653637265b053207210321053b772b56072b271b071317021707120b31031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120
private theorem box30328_6_gram28_checked : box30328_6_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram28_run (by decide +kernel)

def box30328_6_gram26 : Tree 12 := .split 9 0xa07272a0a051a120a07272a08073a0727230 5 7 (-182428832058430) box30328_6_gram27 box30328_6_gram28
private theorem box30328_6_gram26_checked : box30328_6_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram26_run box30328_6_gram26_left_eq box30328_6_gram26_right_eq box30328_6_gram27_checked box30328_6_gram28_checked

def box30328_6_gram24 : Tree 12 := .split 5 0x3120a0b5b052a0512150 0 7 (87423006527693) box30328_6_gram25 box30328_6_gram26
private theorem box30328_6_gram24_checked : box30328_6_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram24_run box30328_6_gram24_left_eq box30328_6_gram24_right_eq box30328_6_gram25_checked box30328_6_gram26_checked

def box30328_6_gram18 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (87423006527693) box30328_6_gram19 box30328_6_gram24
private theorem box30328_6_gram18_checked : box30328_6_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram18_run box30328_6_gram18_left_eq box30328_6_gram18_right_eq box30328_6_gram19_checked box30328_6_gram24_checked

private def box30328_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_6_gram29_run0 : Option (Grid 12) := box30328_6_gram29_run0Rows.map Grid.ofRows
private theorem box30328_6_gram29_run0_eq : (box30328_6_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_6_gram29_run0 := by decide +kernel

private theorem box30328_6_gram29_run : box30328_6_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_6_gram29_run0 :=
  box30328_6_gram29_run0_eq

private def box30328_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram29_run0 0 0 0 5 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram29_left : Option (Grid 12) := box30328_6_gram29_leftRows.map Grid.ofRows
private theorem box30328_6_gram29_left_eq : splitChild? row30328Orientation.signs box30328_6_gram29_run0 0 0 0 5 (87423006527693) false = box30328_6_gram29_left := by decide +kernel

private def box30328_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram29_run0 0 0 0 5 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram29_right : Option (Grid 12) := box30328_6_gram29_rightRows.map Grid.ofRows
private theorem box30328_6_gram29_right_eq : splitChild? row30328Orientation.signs box30328_6_gram29_run0 0 0 0 5 (87423006527693) true = box30328_6_gram29_right := by decide +kernel

private def box30328_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram29_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150))).map Grid.toRows)
private def box30328_6_gram30_run0 : Option (Grid 12) := box30328_6_gram30_run0Rows.map Grid.ofRows
private theorem box30328_6_gram30_run0_eq : (box30328_6_gram29_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150)) = box30328_6_gram30_run0 := by decide +kernel

private theorem box30328_6_gram30_run : box30328_6_gram29_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150) = box30328_6_gram30_run0 :=
  box30328_6_gram30_run0_eq

private def box30328_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram30_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram30_left : Option (Grid 12) := box30328_6_gram30_leftRows.map Grid.ofRows
private theorem box30328_6_gram30_left_eq : splitChild? row30328Orientation.signs box30328_6_gram30_run0 0 0 0 7 (87423006527693) false = box30328_6_gram30_left := by decide +kernel

private def box30328_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram30_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram30_right : Option (Grid 12) := box30328_6_gram30_rightRows.map Grid.ofRows
private theorem box30328_6_gram30_right_eq : splitChild? row30328Orientation.signs box30328_6_gram30_run0 0 0 0 7 (87423006527693) true = box30328_6_gram30_right := by decide +kernel

private def box30328_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram30_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0))).map Grid.toRows)
private def box30328_6_gram31_run0 : Option (Grid 12) := box30328_6_gram31_run0Rows.map Grid.ofRows
private theorem box30328_6_gram31_run0_eq : (box30328_6_gram30_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0)) = box30328_6_gram31_run0 := by decide +kernel

private theorem box30328_6_gram31_run : box30328_6_gram30_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0) = box30328_6_gram31_run0 :=
  box30328_6_gram31_run0_eq

def box30328_6_gram31 : Tree 12 := .close 4 0x75a0a0b7a07272a0
private theorem box30328_6_gram31_checked : box30328_6_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram31_run (by decide +kernel)

private def box30328_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram30_right.bind (run row30328Orientation.signs 22 0x50a7a076a6b570b5b0756075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230))).map Grid.toRows)
private def box30328_6_gram32_run0 : Option (Grid 12) := box30328_6_gram32_run0Rows.map Grid.ofRows
private theorem box30328_6_gram32_run0_eq : (box30328_6_gram30_right.bind (run row30328Orientation.signs 22 0x50a7a076a6b570b5b0756075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230)) = box30328_6_gram32_run0 := by decide +kernel

private theorem box30328_6_gram32_run : box30328_6_gram30_right.bind (run row30328Orientation.signs 22 0x50a7a076a6b570b5b0756075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230) = box30328_6_gram32_run0 :=
  box30328_6_gram32_run0_eq

def box30328_6_gram32 : Tree 12 := .close 22 0x50a7a076a6b570b5b0756075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230
private theorem box30328_6_gram32_checked : box30328_6_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram32_run (by decide +kernel)

def box30328_6_gram30 : Tree 12 := .split 7 0x72b5b210b0a7a0b5a052b0512150 0 7 (87423006527693) box30328_6_gram31 box30328_6_gram32
private theorem box30328_6_gram30_checked : box30328_6_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram29_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram30_run box30328_6_gram30_left_eq box30328_6_gram30_right_eq box30328_6_gram31_checked box30328_6_gram32_checked

private def box30328_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram29_right.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_6_gram33_run0 : Option (Grid 12) := box30328_6_gram33_run0Rows.map Grid.ofRows
private theorem box30328_6_gram33_run0_eq : (box30328_6_gram29_right.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_6_gram33_run0 := by decide +kernel

private theorem box30328_6_gram33_run : box30328_6_gram29_right.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_6_gram33_run0 :=
  box30328_6_gram33_run0_eq

private def box30328_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram33_run0 0 0 0 7 (87423006527693) false).map Grid.toRows)
private def box30328_6_gram33_left : Option (Grid 12) := box30328_6_gram33_leftRows.map Grid.ofRows
private theorem box30328_6_gram33_left_eq : splitChild? row30328Orientation.signs box30328_6_gram33_run0 0 0 0 7 (87423006527693) false = box30328_6_gram33_left := by decide +kernel

private def box30328_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram33_run0 0 0 0 7 (87423006527693) true).map Grid.toRows)
private def box30328_6_gram33_right : Option (Grid 12) := box30328_6_gram33_rightRows.map Grid.ofRows
private theorem box30328_6_gram33_right_eq : splitChild? row30328Orientation.signs box30328_6_gram33_run0 0 0 0 7 (87423006527693) true = box30328_6_gram33_right := by decide +kernel

private def box30328_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram33_left.bind (run row30328Orientation.signs 11 0x50b7b0a7a075a051a1b7b052712072b5b210b0a77250))).map Grid.toRows)
private def box30328_6_gram34_run0 : Option (Grid 12) := box30328_6_gram34_run0Rows.map Grid.ofRows
private theorem box30328_6_gram34_run0_eq : (box30328_6_gram33_left.bind (run row30328Orientation.signs 11 0x50b7b0a7a075a051a1b7b052712072b5b210b0a77250)) = box30328_6_gram34_run0 := by decide +kernel

private theorem box30328_6_gram34_run : box30328_6_gram33_left.bind (run row30328Orientation.signs 11 0x50b7b0a7a075a051a1b7b052712072b5b210b0a77250) = box30328_6_gram34_run0 :=
  box30328_6_gram34_run0_eq

def box30328_6_gram34 : Tree 12 := .close 11 0x50b7b0a7a075a051a1b7b052712072b5b210b0a77250
private theorem box30328_6_gram34_checked : box30328_6_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram34_run (by decide +kernel)

private def box30328_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram33_right.bind (run row30328Orientation.signs 19 0x70a5a075a05175a0a120a0b7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230))).map Grid.toRows)
private def box30328_6_gram35_run0 : Option (Grid 12) := box30328_6_gram35_run0Rows.map Grid.ofRows
private theorem box30328_6_gram35_run0_eq : (box30328_6_gram33_right.bind (run row30328Orientation.signs 19 0x70a5a075a05175a0a120a0b7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230)) = box30328_6_gram35_run0 := by decide +kernel

private theorem box30328_6_gram35_run : box30328_6_gram33_right.bind (run row30328Orientation.signs 19 0x70a5a075a05175a0a120a0b7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230) = box30328_6_gram35_run0 :=
  box30328_6_gram35_run0_eq

def box30328_6_gram35 : Tree 12 := .close 19 0x70a5a075a05175a0a120a0b7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230
private theorem box30328_6_gram35_checked : box30328_6_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram35_run (by decide +kernel)

def box30328_6_gram33 : Tree 12 := .split 2 0xa0512150 0 7 (87423006527693) box30328_6_gram34 box30328_6_gram35
private theorem box30328_6_gram33_checked : box30328_6_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram33_run box30328_6_gram33_left_eq box30328_6_gram33_right_eq box30328_6_gram34_checked box30328_6_gram35_checked

def box30328_6_gram29 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (87423006527693) box30328_6_gram30 box30328_6_gram33
private theorem box30328_6_gram29_checked : box30328_6_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram29_run box30328_6_gram29_left_eq box30328_6_gram29_right_eq box30328_6_gram30_checked box30328_6_gram33_checked

def box30328_6_gram17 : Tree 12 := .split 0 0x0 5 7 (-159776755304081) box30328_6_gram18 box30328_6_gram29
private theorem box30328_6_gram17_checked : box30328_6_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram17_run box30328_6_gram17_left_eq box30328_6_gram17_right_eq box30328_6_gram18_checked box30328_6_gram29_checked

def box30328_6_gram13 : Tree 12 := .split 1 0x2150 0 7 (63891426070676) box30328_6_gram14 box30328_6_gram17
private theorem box30328_6_gram13_checked : box30328_6_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram13_run box30328_6_gram13_left_eq box30328_6_gram13_right_eq box30328_6_gram14_checked box30328_6_gram17_checked

def box30328_6_gram3 : Tree 12 := .split 0 0x0 0 5 (63891426070676) box30328_6_gram4 box30328_6_gram13
private theorem box30328_6_gram3_checked : box30328_6_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram3_run box30328_6_gram3_left_eq box30328_6_gram3_right_eq box30328_6_gram4_checked box30328_6_gram13_checked

private def box30328_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram2_right.bind (run row30328Orientation.signs 4 0x807565b765a787b5))).map Grid.toRows)
private def box30328_6_gram36_run0 : Option (Grid 12) := box30328_6_gram36_run0Rows.map Grid.ofRows
private theorem box30328_6_gram36_run0_eq : (box30328_6_gram2_right.bind (run row30328Orientation.signs 4 0x807565b765a787b5)) = box30328_6_gram36_run0 := by decide +kernel

private theorem box30328_6_gram36_run : box30328_6_gram2_right.bind (run row30328Orientation.signs 4 0x807565b765a787b5) = box30328_6_gram36_run0 :=
  box30328_6_gram36_run0_eq

private def box30328_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram36_run0 0 0 0 5 (63891426070676) false).map Grid.toRows)
private def box30328_6_gram36_left : Option (Grid 12) := box30328_6_gram36_leftRows.map Grid.ofRows
private theorem box30328_6_gram36_left_eq : splitChild? row30328Orientation.signs box30328_6_gram36_run0 0 0 0 5 (63891426070676) false = box30328_6_gram36_left := by decide +kernel

private def box30328_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram36_run0 0 0 0 5 (63891426070676) true).map Grid.toRows)
private def box30328_6_gram36_right : Option (Grid 12) := box30328_6_gram36_rightRows.map Grid.ofRows
private theorem box30328_6_gram36_right_eq : splitChild? row30328Orientation.signs box30328_6_gram36_run0 0 0 0 5 (63891426070676) true = box30328_6_gram36_right := by decide +kernel

private def box30328_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram36_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150))).map Grid.toRows)
private def box30328_6_gram37_run0 : Option (Grid 12) := box30328_6_gram37_run0Rows.map Grid.ofRows
private theorem box30328_6_gram37_run0_eq : (box30328_6_gram36_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150)) = box30328_6_gram37_run0 := by decide +kernel

private theorem box30328_6_gram37_run : box30328_6_gram36_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150) = box30328_6_gram37_run0 :=
  box30328_6_gram37_run0_eq

def box30328_6_gram37 : Tree 12 := .close 7 0x7065708360525021657087502150
private theorem box30328_6_gram37_checked : box30328_6_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box30328_6_gram37_run (by decide +kernel)

private def box30328_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram36_right.bind (run row30328Orientation.signs 5 0x76506520507660756052))).map Grid.toRows)
private def box30328_6_gram38_run0 : Option (Grid 12) := box30328_6_gram38_run0Rows.map Grid.ofRows
private theorem box30328_6_gram38_run0_eq : (box30328_6_gram36_right.bind (run row30328Orientation.signs 5 0x76506520507660756052)) = box30328_6_gram38_run0 := by decide +kernel

private theorem box30328_6_gram38_run : box30328_6_gram36_right.bind (run row30328Orientation.signs 5 0x76506520507660756052) = box30328_6_gram38_run0 :=
  box30328_6_gram38_run0_eq

def box30328_6_gram38 : Tree 12 := .close 5 0x76506520507660756052
private theorem box30328_6_gram38_checked : box30328_6_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box30328_6_gram38_run (by decide +kernel)

def box30328_6_gram36 : Tree 12 := .split 4 0x807565b765a787b5 0 5 (63891426070676) box30328_6_gram37 box30328_6_gram38
private theorem box30328_6_gram36_checked : box30328_6_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_6_gram36_run box30328_6_gram36_left_eq box30328_6_gram36_right_eq box30328_6_gram37_checked box30328_6_gram38_checked

def box30328_6_gram2 : Tree 12 := .split 0 0x0 5 7 (-114472601795383) box30328_6_gram3 box30328_6_gram36
theorem box30328_6_gram2_checked : box30328_6_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_6_gram2_run box30328_6_gram2_left_eq box30328_6_gram2_right_eq box30328_6_gram3_checked box30328_6_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
