module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram1_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_4_gram2_run0 : Option (Grid 12) := box30328_4_gram2_run0Rows.map Grid.ofRows
private theorem box30328_4_gram2_run0_eq : (box30328_4_gram1_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_4_gram2_run0 := by decide +kernel

private theorem box30328_4_gram2_run : box30328_4_gram1_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_4_gram2_run0 :=
  box30328_4_gram2_run0_eq

private def box30328_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram2_run0 0 0 5 7 (-113348450107744) false).map Grid.toRows)
private def box30328_4_gram2_left : Option (Grid 12) := box30328_4_gram2_leftRows.map Grid.ofRows
private theorem box30328_4_gram2_left_eq : splitChild? row30328Orientation.signs box30328_4_gram2_run0 0 0 5 7 (-113348450107744) false = box30328_4_gram2_left := by decide +kernel

private def box30328_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram2_run0 0 0 5 7 (-113348450107744) true).map Grid.toRows)
private def box30328_4_gram2_right : Option (Grid 12) := box30328_4_gram2_rightRows.map Grid.ofRows
private theorem box30328_4_gram2_right_eq : splitChild? row30328Orientation.signs box30328_4_gram2_run0 0 0 5 7 (-113348450107744) true = box30328_4_gram2_right := by decide +kernel

private theorem box30328_4_gram3_run : box30328_4_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram2_left

private def box30328_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram2_left 0 0 0 5 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram3_left : Option (Grid 12) := box30328_4_gram3_leftRows.map Grid.ofRows
private theorem box30328_4_gram3_left_eq : splitChild? row30328Orientation.signs box30328_4_gram2_left 0 0 0 5 (62993015669375) false = box30328_4_gram3_left := by decide +kernel

private def box30328_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram2_left 0 0 0 5 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram3_right : Option (Grid 12) := box30328_4_gram3_rightRows.map Grid.ofRows
private theorem box30328_4_gram3_right_eq : splitChild? row30328Orientation.signs box30328_4_gram2_left 0 0 0 5 (62993015669375) true = box30328_4_gram3_right := by decide +kernel

private def box30328_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram3_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_4_gram4_run0 : Option (Grid 12) := box30328_4_gram4_run0Rows.map Grid.ofRows
private theorem box30328_4_gram4_run0_eq : (box30328_4_gram3_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_4_gram4_run0 := by decide +kernel

private theorem box30328_4_gram4_run : box30328_4_gram3_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_4_gram4_run0 :=
  box30328_4_gram4_run0_eq

private def box30328_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram4_run0 0 0 0 7 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram4_left : Option (Grid 12) := box30328_4_gram4_leftRows.map Grid.ofRows
private theorem box30328_4_gram4_left_eq : splitChild? row30328Orientation.signs box30328_4_gram4_run0 0 0 0 7 (62993015669375) false = box30328_4_gram4_left := by decide +kernel

private def box30328_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram4_run0 0 0 0 7 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram4_right : Option (Grid 12) := box30328_4_gram4_rightRows.map Grid.ofRows
private theorem box30328_4_gram4_right_eq : splitChild? row30328Orientation.signs box30328_4_gram4_run0 0 0 0 7 (62993015669375) true = box30328_4_gram4_right := by decide +kernel

private def box30328_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150))).map Grid.toRows)
private def box30328_4_gram5_run0 : Option (Grid 12) := box30328_4_gram5_run0Rows.map Grid.ofRows
private theorem box30328_4_gram5_run0_eq : (box30328_4_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150)) = box30328_4_gram5_run0 := by decide +kernel

private theorem box30328_4_gram5_run : box30328_4_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150) = box30328_4_gram5_run0 :=
  box30328_4_gram5_run0_eq

private def box30328_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram5_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram5_left : Option (Grid 12) := box30328_4_gram5_leftRows.map Grid.ofRows
private theorem box30328_4_gram5_left_eq : splitChild? row30328Orientation.signs box30328_4_gram5_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram5_left := by decide +kernel

private def box30328_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram5_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram5_right : Option (Grid 12) := box30328_4_gram5_rightRows.map Grid.ofRows
private theorem box30328_4_gram5_right_eq : splitChild? row30328Orientation.signs box30328_4_gram5_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram5_right := by decide +kernel

private def box30328_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box30328_4_gram6_run0 : Option (Grid 12) := box30328_4_gram6_run0Rows.map Grid.ofRows
private theorem box30328_4_gram6_run0_eq : (box30328_4_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075)) = box30328_4_gram6_run0 := by decide +kernel

private theorem box30328_4_gram6_run : box30328_4_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075) = box30328_4_gram6_run0 :=
  box30328_4_gram6_run0_eq

def box30328_4_gram6 : Tree 12 := .close 2 0x70b5b075
private theorem box30328_4_gram6_checked : box30328_4_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram6_run (by decide +kernel)

private def box30328_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570))).map Grid.toRows)
private def box30328_4_gram7_run0 : Option (Grid 12) := box30328_4_gram7_run0Rows.map Grid.ofRows
private theorem box30328_4_gram7_run0_eq : (box30328_4_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570)) = box30328_4_gram7_run0 := by decide +kernel

private theorem box30328_4_gram7_run : box30328_4_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570) = box30328_4_gram7_run0 :=
  box30328_4_gram7_run0_eq

def box30328_4_gram7 : Tree 12 := .close 4 0x7065605275b06570
private theorem box30328_4_gram7_checked : box30328_4_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram7_run (by decide +kernel)

def box30328_4_gram5 : Tree 12 := .split 6 0xb0a7a0525021215050212150 5 7 (-159029961506795) box30328_4_gram6 box30328_4_gram7
private theorem box30328_4_gram5_checked : box30328_4_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram5_run box30328_4_gram5_left_eq box30328_4_gram5_right_eq box30328_4_gram6_checked box30328_4_gram7_checked

private def box30328_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052))).map Grid.toRows)
private def box30328_4_gram8_run0 : Option (Grid 12) := box30328_4_gram8_run0Rows.map Grid.ofRows
private theorem box30328_4_gram8_run0_eq : (box30328_4_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052)) = box30328_4_gram8_run0 := by decide +kernel

private theorem box30328_4_gram8_run : box30328_4_gram4_right.bind (run row30328Orientation.signs 7 0x502121505021215050212150a052) = box30328_4_gram8_run0 :=
  box30328_4_gram8_run0_eq

private def box30328_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram8_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram8_left : Option (Grid 12) := box30328_4_gram8_leftRows.map Grid.ofRows
private theorem box30328_4_gram8_left_eq : splitChild? row30328Orientation.signs box30328_4_gram8_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram8_left := by decide +kernel

private def box30328_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram8_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram8_right : Option (Grid 12) := box30328_4_gram8_rightRows.map Grid.ofRows
private theorem box30328_4_gram8_right_eq : splitChild? row30328Orientation.signs box30328_4_gram8_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram8_right := by decide +kernel

private def box30328_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram9_run0 : Option (Grid 12) := box30328_4_gram9_run0Rows.map Grid.ofRows
private theorem box30328_4_gram9_run0_eq : (box30328_4_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_4_gram9_run0 := by decide +kernel

private theorem box30328_4_gram9_run : box30328_4_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_4_gram9_run0 :=
  box30328_4_gram9_run0_eq

private def box30328_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram9_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram9_left : Option (Grid 12) := box30328_4_gram9_leftRows.map Grid.ofRows
private theorem box30328_4_gram9_left_eq : splitChild? row30328Orientation.signs box30328_4_gram9_run0 0 0 0 7 (86612758542120) false = box30328_4_gram9_left := by decide +kernel

private def box30328_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram9_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram9_right : Option (Grid 12) := box30328_4_gram9_rightRows.map Grid.ofRows
private theorem box30328_4_gram9_right_eq : splitChild? row30328Orientation.signs box30328_4_gram9_run0 0 0 0 7 (86612758542120) true = box30328_4_gram9_right := by decide +kernel

private def box30328_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_4_gram10_run0 : Option (Grid 12) := box30328_4_gram10_run0Rows.map Grid.ofRows
private theorem box30328_4_gram10_run0_eq : (box30328_4_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_4_gram10_run0 := by decide +kernel

private theorem box30328_4_gram10_run : box30328_4_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_4_gram10_run0 :=
  box30328_4_gram10_run0_eq

def box30328_4_gram10 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_4_gram10_checked : box30328_4_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram10_run (by decide +kernel)

private def box30328_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230))).map Grid.toRows)
private def box30328_4_gram11_run0 : Option (Grid 12) := box30328_4_gram11_run0Rows.map Grid.ofRows
private theorem box30328_4_gram11_run0_eq : (box30328_4_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230)) = box30328_4_gram11_run0 := by decide +kernel

private theorem box30328_4_gram11_run : box30328_4_gram9_right.bind (run row30328Orientation.signs 6 0x70a5a07575a0a07272507230) = box30328_4_gram11_run0 :=
  box30328_4_gram11_run0_eq

def box30328_4_gram11 : Tree 12 := .close 6 0x70a5a07575a0a07272507230
private theorem box30328_4_gram11_checked : box30328_4_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram11_run (by decide +kernel)

def box30328_4_gram9 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (86612758542120) box30328_4_gram10 box30328_4_gram11
private theorem box30328_4_gram9_checked : box30328_4_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram9_run box30328_4_gram9_left_eq box30328_4_gram9_right_eq box30328_4_gram10_checked box30328_4_gram11_checked

private def box30328_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_4_gram12_run0 : Option (Grid 12) := box30328_4_gram12_run0Rows.map Grid.ofRows
private theorem box30328_4_gram12_run0_eq : (box30328_4_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_4_gram12_run0 := by decide +kernel

private theorem box30328_4_gram12_run : box30328_4_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_4_gram12_run0 :=
  box30328_4_gram12_run0_eq

def box30328_4_gram12 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_4_gram12_checked : box30328_4_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram12_run (by decide +kernel)

def box30328_4_gram8 : Tree 12 := .split 7 0x502121505021215050212150a052 5 7 (-159029961506795) box30328_4_gram9 box30328_4_gram12
private theorem box30328_4_gram8_checked : box30328_4_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram8_run box30328_4_gram8_left_eq box30328_4_gram8_right_eq box30328_4_gram9_checked box30328_4_gram12_checked

def box30328_4_gram4 : Tree 12 := .split 1 0xb051 0 7 (62993015669375) box30328_4_gram5 box30328_4_gram8
private theorem box30328_4_gram4_checked : box30328_4_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram4_run box30328_4_gram4_left_eq box30328_4_gram4_right_eq box30328_4_gram5_checked box30328_4_gram8_checked

private def box30328_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_4_gram13_run0 : Option (Grid 12) := box30328_4_gram13_run0Rows.map Grid.ofRows
private theorem box30328_4_gram13_run0_eq : (box30328_4_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_4_gram13_run0 := by decide +kernel

private theorem box30328_4_gram13_run : box30328_4_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_4_gram13_run0 :=
  box30328_4_gram13_run0_eq

private def box30328_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram13_run0 0 0 0 7 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram13_left : Option (Grid 12) := box30328_4_gram13_leftRows.map Grid.ofRows
private theorem box30328_4_gram13_left_eq : splitChild? row30328Orientation.signs box30328_4_gram13_run0 0 0 0 7 (62993015669375) false = box30328_4_gram13_left := by decide +kernel

private def box30328_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram13_run0 0 0 0 7 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram13_right : Option (Grid 12) := box30328_4_gram13_rightRows.map Grid.ofRows
private theorem box30328_4_gram13_right_eq : splitChild? row30328Orientation.signs box30328_4_gram13_run0 0 0 0 7 (62993015669375) true = box30328_4_gram13_right := by decide +kernel

private def box30328_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_4_gram14_run0 : Option (Grid 12) := box30328_4_gram14_run0Rows.map Grid.ofRows
private theorem box30328_4_gram14_run0_eq : (box30328_4_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_4_gram14_run0 := by decide +kernel

private theorem box30328_4_gram14_run : box30328_4_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_4_gram14_run0 :=
  box30328_4_gram14_run0_eq

private def box30328_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram14_run0 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram14_left : Option (Grid 12) := box30328_4_gram14_leftRows.map Grid.ofRows
private theorem box30328_4_gram14_left_eq : splitChild? row30328Orientation.signs box30328_4_gram14_run0 0 0 5 7 (-159029961506795) false = box30328_4_gram14_left := by decide +kernel

private def box30328_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram14_run0 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram14_right : Option (Grid 12) := box30328_4_gram14_rightRows.map Grid.ofRows
private theorem box30328_4_gram14_right_eq : splitChild? row30328Orientation.signs box30328_4_gram14_run0 0 0 5 7 (-159029961506795) true = box30328_4_gram14_right := by decide +kernel

private def box30328_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram14_left.bind (run row30328Orientation.signs 14 0x50a770a5a072a05172a0a12050a7a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_4_gram15_run0 : Option (Grid 12) := box30328_4_gram15_run0Rows.map Grid.ofRows
private theorem box30328_4_gram15_run0_eq : (box30328_4_gram14_left.bind (run row30328Orientation.signs 14 0x50a770a5a072a05172a0a12050a7a072a05172b5a1b5b2a572a5ba75)) = box30328_4_gram15_run0 := by decide +kernel

private theorem box30328_4_gram15_run : box30328_4_gram14_left.bind (run row30328Orientation.signs 14 0x50a770a5a072a05172a0a12050a7a072a05172b5a1b5b2a572a5ba75) = box30328_4_gram15_run0 :=
  box30328_4_gram15_run0_eq

def box30328_4_gram15 : Tree 12 := .close 14 0x50a770a5a072a05172a0a12050a7a072a05172b5a1b5b2a572a5ba75
private theorem box30328_4_gram15_checked : box30328_4_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram15_run (by decide +kernel)

private def box30328_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_4_gram16_run0 : Option (Grid 12) := box30328_4_gram16_run0Rows.map Grid.ofRows
private theorem box30328_4_gram16_run0_eq : (box30328_4_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75)) = box30328_4_gram16_run0 := by decide +kernel

private theorem box30328_4_gram16_run : box30328_4_gram14_right.bind (run row30328Orientation.signs 7 0x70b5b075b052b210b0a7a0b5ba75) = box30328_4_gram16_run0 :=
  box30328_4_gram16_run0_eq

def box30328_4_gram16 : Tree 12 := .close 7 0x70b5b075b052b210b0a7a0b5ba75
private theorem box30328_4_gram16_checked : box30328_4_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram16_run (by decide +kernel)

def box30328_4_gram14 : Tree 12 := .split 1 0xb073 5 7 (-159029961506795) box30328_4_gram15 box30328_4_gram16
private theorem box30328_4_gram14_checked : box30328_4_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram14_run box30328_4_gram14_left_eq box30328_4_gram14_right_eq box30328_4_gram15_checked box30328_4_gram16_checked

private theorem box30328_4_gram17_run : box30328_4_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram13_right

private def box30328_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram13_right 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram17_left : Option (Grid 12) := box30328_4_gram17_leftRows.map Grid.ofRows
private theorem box30328_4_gram17_left_eq : splitChild? row30328Orientation.signs box30328_4_gram13_right 0 0 5 7 (-159029961506795) false = box30328_4_gram17_left := by decide +kernel

private def box30328_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram13_right 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram17_right : Option (Grid 12) := box30328_4_gram17_rightRows.map Grid.ofRows
private theorem box30328_4_gram17_right_eq : splitChild? row30328Orientation.signs box30328_4_gram13_right 0 0 5 7 (-159029961506795) true = box30328_4_gram17_right := by decide +kernel

private def box30328_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram18_run0 : Option (Grid 12) := box30328_4_gram18_run0Rows.map Grid.ofRows
private theorem box30328_4_gram18_run0_eq : (box30328_4_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_4_gram18_run0 := by decide +kernel

private theorem box30328_4_gram18_run : box30328_4_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_4_gram18_run0 :=
  box30328_4_gram18_run0_eq

private def box30328_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram18_run0 0 0 0 5 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram18_left : Option (Grid 12) := box30328_4_gram18_leftRows.map Grid.ofRows
private theorem box30328_4_gram18_left_eq : splitChild? row30328Orientation.signs box30328_4_gram18_run0 0 0 0 5 (86612758542120) false = box30328_4_gram18_left := by decide +kernel

private def box30328_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram18_run0 0 0 0 5 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram18_right : Option (Grid 12) := box30328_4_gram18_rightRows.map Grid.ofRows
private theorem box30328_4_gram18_right_eq : splitChild? row30328Orientation.signs box30328_4_gram18_run0 0 0 0 5 (86612758542120) true = box30328_4_gram18_right := by decide +kernel

private def box30328_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_4_gram19_run0 : Option (Grid 12) := box30328_4_gram19_run0Rows.map Grid.ofRows
private theorem box30328_4_gram19_run0_eq : (box30328_4_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_4_gram19_run0 := by decide +kernel

private theorem box30328_4_gram19_run : box30328_4_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_4_gram19_run0 :=
  box30328_4_gram19_run0_eq

private def box30328_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram19_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram19_left : Option (Grid 12) := box30328_4_gram19_leftRows.map Grid.ofRows
private theorem box30328_4_gram19_left_eq : splitChild? row30328Orientation.signs box30328_4_gram19_run0 0 0 0 7 (86612758542120) false = box30328_4_gram19_left := by decide +kernel

private def box30328_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram19_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram19_right : Option (Grid 12) := box30328_4_gram19_rightRows.map Grid.ofRows
private theorem box30328_4_gram19_right_eq : splitChild? row30328Orientation.signs box30328_4_gram19_run0 0 0 0 7 (86612758542120) true = box30328_4_gram19_right := by decide +kernel

private def box30328_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram19_left.bind (run row30328Orientation.signs 32 0x50b770b5b073b3a2a372b052b271ba7032702170721072b571a5b073b3a2a072b052b271a051a3703270a1207120721072b571a5a072b271a051a12071207210a07272a07120a0727250))).map Grid.toRows)
private def box30328_4_gram20_run0 : Option (Grid 12) := box30328_4_gram20_run0Rows.map Grid.ofRows
private theorem box30328_4_gram20_run0_eq : (box30328_4_gram19_left.bind (run row30328Orientation.signs 32 0x50b770b5b073b3a2a372b052b271ba7032702170721072b571a5b073b3a2a072b052b271a051a3703270a1207120721072b571a5a072b271a051a12071207210a07272a07120a0727250)) = box30328_4_gram20_run0 := by decide +kernel

private def box30328_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram20_run0.bind (run row30328Orientation.signs 5 0x50b770b5b073b3a2a372))).map Grid.toRows)
private def box30328_4_gram20_run32 : Option (Grid 12) := box30328_4_gram20_run32Rows.map Grid.ofRows
private theorem box30328_4_gram20_run32_eq : (box30328_4_gram20_run0.bind (run row30328Orientation.signs 5 0x50b770b5b073b3a2a372)) = box30328_4_gram20_run32 := by decide +kernel

private theorem box30328_4_gram20_run : box30328_4_gram19_left.bind (run row30328Orientation.signs 37 0x50b770b5b073b3a2a372b052b271ba7032702170721072b571a5b073b3a2a072b052b271a051a3703270a1207120721072b571a5a072b271a051a12071207210a07272a07120a0727250) = box30328_4_gram20_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x50b770b5b073b3a2a372b052b271ba7032702170721072b571a5b073b3a2a072b052b271a051a3703270a1207120721072b571a5a072b271a051a12071207210a07272a07120a0727250 box30328_4_gram20_run0_eq (box30328_4_gram20_run32_eq)

def box30328_4_gram20 : Tree 12 := .close 37 0x50b770b5b073b3a2a372b052b271ba7032702170721072b571a5b073b3a2a072b052b271a051a3703270a1207120721072b571a5a072b271a051a12071207210a07272a07120a0727250
private theorem box30328_4_gram20_checked : box30328_4_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram20_run (by decide +kernel)

private def box30328_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram19_right.bind (run row30328Orientation.signs 22 0xa072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a07272507230))).map Grid.toRows)
private def box30328_4_gram21_run0 : Option (Grid 12) := box30328_4_gram21_run0Rows.map Grid.ofRows
private theorem box30328_4_gram21_run0_eq : (box30328_4_gram19_right.bind (run row30328Orientation.signs 22 0xa072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a07272507230)) = box30328_4_gram21_run0 := by decide +kernel

private theorem box30328_4_gram21_run : box30328_4_gram19_right.bind (run row30328Orientation.signs 22 0xa072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a07272507230) = box30328_4_gram21_run0 :=
  box30328_4_gram21_run0_eq

private def box30328_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram21_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram21_left : Option (Grid 12) := box30328_4_gram21_leftRows.map Grid.ofRows
private theorem box30328_4_gram21_left_eq : splitChild? row30328Orientation.signs box30328_4_gram21_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram21_left := by decide +kernel

private def box30328_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram21_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram21_right : Option (Grid 12) := box30328_4_gram21_rightRows.map Grid.ofRows
private theorem box30328_4_gram21_right_eq : splitChild? row30328Orientation.signs box30328_4_gram21_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram21_right := by decide +kernel

private def box30328_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram21_left.bind (run row30328Orientation.signs 32 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a071203120b210721071a5b073b3a2a372a072b052a0513270721072b5a1b5b2a571a5ba75a1207120))).map Grid.toRows)
private def box30328_4_gram22_run0 : Option (Grid 12) := box30328_4_gram22_run0Rows.map Grid.ofRows
private theorem box30328_4_gram22_run0_eq : (box30328_4_gram21_left.bind (run row30328Orientation.signs 32 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a071203120b210721071a5b073b3a2a372a072b052a0513270721072b5a1b5b2a571a5ba75a1207120)) = box30328_4_gram22_run0 := by decide +kernel

private def box30328_4_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram22_run0.bind (run row30328Orientation.signs 22 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b07130))).map Grid.toRows)
private def box30328_4_gram22_run32 : Option (Grid 12) := box30328_4_gram22_run32Rows.map Grid.ofRows
private theorem box30328_4_gram22_run32_eq : (box30328_4_gram22_run0.bind (run row30328Orientation.signs 22 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b07130)) = box30328_4_gram22_run32 := by decide +kernel

private theorem box30328_4_gram22_run : box30328_4_gram21_left.bind (run row30328Orientation.signs 54 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a071203120b210721071a5b073b3a2a372a072b052a0513270721072b5a1b5b2a571a5ba75a1207120) = box30328_4_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a071203120b210721071a5b073b3a2a372a072b052a0513270721072b5a1b5b2a571a5ba75a1207120 box30328_4_gram22_run0_eq (box30328_4_gram22_run32_eq)

def box30328_4_gram22 : Tree 12 := .close 54 0x60b5b0756583b0735073705363726072635265b08650652053207210321053b731b771a580536072a1b0713053203120b310321053b731b772b571a5b073b052a1b0b3a071203120b210721071a5b073b3a2a372a072b052a0513270721072b5a1b5b2a571a5ba75a1207120
private theorem box30328_4_gram22_checked : box30328_4_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram22_run (by decide +kernel)

private def box30328_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram21_right.bind (run row30328Orientation.signs 9 0xa075a072a051a1b772b5b2a571a5ba757120))).map Grid.toRows)
private def box30328_4_gram23_run0 : Option (Grid 12) := box30328_4_gram23_run0Rows.map Grid.ofRows
private theorem box30328_4_gram23_run0_eq : (box30328_4_gram21_right.bind (run row30328Orientation.signs 9 0xa075a072a051a1b772b5b2a571a5ba757120)) = box30328_4_gram23_run0 := by decide +kernel

private theorem box30328_4_gram23_run : box30328_4_gram21_right.bind (run row30328Orientation.signs 9 0xa075a072a051a1b772b5b2a571a5ba757120) = box30328_4_gram23_run0 :=
  box30328_4_gram23_run0_eq

def box30328_4_gram23 : Tree 12 := .close 9 0xa075a072a051a1b772b5b2a571a5ba757120
private theorem box30328_4_gram23_checked : box30328_4_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram23_run (by decide +kernel)

def box30328_4_gram21 : Tree 12 := .split 22 0xa072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a07272507230 5 7 (-181870717206320) box30328_4_gram22 box30328_4_gram23
private theorem box30328_4_gram21_checked : box30328_4_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram21_run box30328_4_gram21_left_eq box30328_4_gram21_right_eq box30328_4_gram22_checked box30328_4_gram23_checked

def box30328_4_gram19 : Tree 12 := .split 2 0xa0512150 0 7 (86612758542120) box30328_4_gram20 box30328_4_gram21
private theorem box30328_4_gram19_checked : box30328_4_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram19_run box30328_4_gram19_left_eq box30328_4_gram19_right_eq box30328_4_gram20_checked box30328_4_gram21_checked

private def box30328_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram18_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150))).map Grid.toRows)
private def box30328_4_gram24_run0 : Option (Grid 12) := box30328_4_gram24_run0Rows.map Grid.ofRows
private theorem box30328_4_gram24_run0_eq : (box30328_4_gram18_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150)) = box30328_4_gram24_run0 := by decide +kernel

private theorem box30328_4_gram24_run : box30328_4_gram18_right.bind (run row30328Orientation.signs 7 0x72a031203210a0b5b052a0512150) = box30328_4_gram24_run0 :=
  box30328_4_gram24_run0_eq

private def box30328_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram24_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram24_left : Option (Grid 12) := box30328_4_gram24_leftRows.map Grid.ofRows
private theorem box30328_4_gram24_left_eq : splitChild? row30328Orientation.signs box30328_4_gram24_run0 0 0 0 7 (86612758542120) false = box30328_4_gram24_left := by decide +kernel

private def box30328_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram24_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram24_right : Option (Grid 12) := box30328_4_gram24_rightRows.map Grid.ofRows
private theorem box30328_4_gram24_right_eq : splitChild? row30328Orientation.signs box30328_4_gram24_run0 0 0 0 7 (86612758542120) true = box30328_4_gram24_right := by decide +kernel

private def box30328_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram24_left.bind (run row30328Orientation.signs 24 0xa075a07275a0a27050a772b570a5a072a05175a072b5a172a072b271a051712072b5b271721071a5a120a07271207210))).map Grid.toRows)
private def box30328_4_gram25_run0 : Option (Grid 12) := box30328_4_gram25_run0Rows.map Grid.ofRows
private theorem box30328_4_gram25_run0_eq : (box30328_4_gram24_left.bind (run row30328Orientation.signs 24 0xa075a07275a0a27050a772b570a5a072a05175a072b5a172a072b271a051712072b5b271721071a5a120a07271207210)) = box30328_4_gram25_run0 := by decide +kernel

private theorem box30328_4_gram25_run : box30328_4_gram24_left.bind (run row30328Orientation.signs 24 0xa075a07275a0a27050a772b570a5a072a05175a072b5a172a072b271a051712072b5b271721071a5a120a07271207210) = box30328_4_gram25_run0 :=
  box30328_4_gram25_run0_eq

def box30328_4_gram25 : Tree 12 := .close 24 0xa075a07275a0a27050a772b570a5a072a05175a072b5a172a072b271a051712072b5b271721071a5a120a07271207210
private theorem box30328_4_gram25_checked : box30328_4_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram25_run (by decide +kernel)

private def box30328_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram24_right.bind (run row30328Orientation.signs 31 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a0727230))).map Grid.toRows)
private def box30328_4_gram26_run0 : Option (Grid 12) := box30328_4_gram26_run0Rows.map Grid.ofRows
private theorem box30328_4_gram26_run0_eq : (box30328_4_gram24_right.bind (run row30328Orientation.signs 31 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a0727230)) = box30328_4_gram26_run0 := by decide +kernel

private theorem box30328_4_gram26_run : box30328_4_gram24_right.bind (run row30328Orientation.signs 31 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a0727230) = box30328_4_gram26_run0 :=
  box30328_4_gram26_run0_eq

private def box30328_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram26_run0 0 0 5 7 (-181870717206320) false).map Grid.toRows)
private def box30328_4_gram26_left : Option (Grid 12) := box30328_4_gram26_leftRows.map Grid.ofRows
private theorem box30328_4_gram26_left_eq : splitChild? row30328Orientation.signs box30328_4_gram26_run0 0 0 5 7 (-181870717206320) false = box30328_4_gram26_left := by decide +kernel

private def box30328_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram26_run0 0 0 5 7 (-181870717206320) true).map Grid.toRows)
private def box30328_4_gram26_right : Option (Grid 12) := box30328_4_gram26_rightRows.map Grid.ofRows
private theorem box30328_4_gram26_right_eq : splitChild? row30328Orientation.signs box30328_4_gram26_run0 0 0 5 7 (-181870717206320) true = box30328_4_gram26_right := by decide +kernel

private def box30328_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram26_left.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5b073a0726072a051a1b071b0b310721031b772b571a5b073b05271b0b3a0a120b210b073b3a2a372a072b052a05132707210a8b572b5a1b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_4_gram27_run0 : Option (Grid 12) := box30328_4_gram27_run0Rows.map Grid.ofRows
private theorem box30328_4_gram27_run0_eq : (box30328_4_gram26_left.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5b073a0726072a051a1b071b0b310721031b772b571a5b073b05271b0b3a0a120b210b073b3a2a372a072b052a05132707210a8b572b5a1b5b2a571a5ba75a120)) = box30328_4_gram27_run0 := by decide +kernel

private def box30328_4_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram27_run0.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5))).map Grid.toRows)
private def box30328_4_gram27_run32 : Option (Grid 12) := box30328_4_gram27_run32Rows.map Grid.ofRows
private theorem box30328_4_gram27_run32_eq : (box30328_4_gram27_run0.bind (run row30328Orientation.signs 32 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5)) = box30328_4_gram27_run32 := by decide +kernel

private def box30328_4_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram27_run32.bind (run row30328Orientation.signs 1 0x8653))).map Grid.toRows)
private def box30328_4_gram27_run64 : Option (Grid 12) := box30328_4_gram27_run64Rows.map Grid.ofRows
private theorem box30328_4_gram27_run64_eq : (box30328_4_gram27_run32.bind (run row30328Orientation.signs 1 0x8653)) = box30328_4_gram27_run64 := by decide +kernel

private theorem box30328_4_gram27_run : box30328_4_gram26_left.bind (run row30328Orientation.signs 65 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5b073a0726072a051a1b071b0b310721031b772b571a5b073b05271b0b3a0a120b210b073b3a2a372a072b052a05132707210a8b572b5a1b5b2a571a5ba75a120) = box30328_4_gram27_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5b073a0726072a051a1b071b0b310721031b772b571a5b073b05271b0b3a0a120b210b073b3a2a372a072b052a05132707210a8b572b5a1b5b2a571a5ba75a120 box30328_4_gram27_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5 box30328_4_gram27_run32_eq (box30328_4_gram27_run64_eq))

def box30328_4_gram27 : Tree 12 := .close 65 0x8653856253626352653263b882b6658386538253637265b0823063205320321086ba53b7b073a853a37260726052a6b065b0b370317053207210321053b731b771a5b073a0726072a051a1b071b0b310721031b772b571a5b073b05271b0b3a0a120b210b073b3a2a372a072b052a05132707210a8b572b5a1b5b2a571a5ba75a120
private theorem box30328_4_gram27_checked : box30328_4_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram27_run (by decide +kernel)

private def box30328_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram26_right.bind (run row30328Orientation.signs 32 0xb075b06570656583865365726372b071507165b0712053107210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_4_gram28_run0 : Option (Grid 12) := box30328_4_gram28_run0Rows.map Grid.ofRows
private theorem box30328_4_gram28_run0_eq : (box30328_4_gram26_right.bind (run row30328Orientation.signs 32 0xb075b06570656583865365726372b071507165b0712053107210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75)) = box30328_4_gram28_run0 := by decide +kernel

private theorem box30328_4_gram28_run : box30328_4_gram26_right.bind (run row30328Orientation.signs 32 0xb075b06570656583865365726372b071507165b0712053107210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75) = box30328_4_gram28_run0 :=
  box30328_4_gram28_run0_eq

def box30328_4_gram28 : Tree 12 := .close 32 0xb075b06570656583865365726372b071507165b0712053107210321053b731b772b571a5b073b3a2a372a1726072b052b27132707120721072b5b2a571a5ba75
private theorem box30328_4_gram28_checked : box30328_4_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram28_run (by decide +kernel)

def box30328_4_gram26 : Tree 12 := .split 31 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a08073a0727230 5 7 (-181870717206320) box30328_4_gram27 box30328_4_gram28
private theorem box30328_4_gram26_checked : box30328_4_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram26_run box30328_4_gram26_left_eq box30328_4_gram26_right_eq box30328_4_gram27_checked box30328_4_gram28_checked

def box30328_4_gram24 : Tree 12 := .split 7 0x72a031203210a0b5b052a0512150 0 7 (86612758542120) box30328_4_gram25 box30328_4_gram26
private theorem box30328_4_gram24_checked : box30328_4_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram24_run box30328_4_gram24_left_eq box30328_4_gram24_right_eq box30328_4_gram25_checked box30328_4_gram26_checked

def box30328_4_gram18 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (86612758542120) box30328_4_gram19 box30328_4_gram24
private theorem box30328_4_gram18_checked : box30328_4_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram18_run box30328_4_gram18_left_eq box30328_4_gram18_right_eq box30328_4_gram19_checked box30328_4_gram24_checked

private def box30328_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_4_gram29_run0 : Option (Grid 12) := box30328_4_gram29_run0Rows.map Grid.ofRows
private theorem box30328_4_gram29_run0_eq : (box30328_4_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_4_gram29_run0 := by decide +kernel

private theorem box30328_4_gram29_run : box30328_4_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_4_gram29_run0 :=
  box30328_4_gram29_run0_eq

private def box30328_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram29_run0 0 0 0 5 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram29_left : Option (Grid 12) := box30328_4_gram29_leftRows.map Grid.ofRows
private theorem box30328_4_gram29_left_eq : splitChild? row30328Orientation.signs box30328_4_gram29_run0 0 0 0 5 (86612758542120) false = box30328_4_gram29_left := by decide +kernel

private def box30328_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram29_run0 0 0 0 5 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram29_right : Option (Grid 12) := box30328_4_gram29_rightRows.map Grid.ofRows
private theorem box30328_4_gram29_right_eq : splitChild? row30328Orientation.signs box30328_4_gram29_run0 0 0 0 5 (86612758542120) true = box30328_4_gram29_right := by decide +kernel

private def box30328_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram29_left.bind (run row30328Orientation.signs 26 0x7650761071a56075615260526570a120a0b7a072607272a0a07272a072b5a072b21072b5b05272a0b210b0a7a0b5a052b0512150))).map Grid.toRows)
private def box30328_4_gram30_run0 : Option (Grid 12) := box30328_4_gram30_run0Rows.map Grid.ofRows
private theorem box30328_4_gram30_run0_eq : (box30328_4_gram29_left.bind (run row30328Orientation.signs 26 0x7650761071a56075615260526570a120a0b7a072607272a0a07272a072b5a072b21072b5b05272a0b210b0a7a0b5a052b0512150)) = box30328_4_gram30_run0 := by decide +kernel

private theorem box30328_4_gram30_run : box30328_4_gram29_left.bind (run row30328Orientation.signs 26 0x7650761071a56075615260526570a120a0b7a072607272a0a07272a072b5a072b21072b5b05272a0b210b0a7a0b5a052b0512150) = box30328_4_gram30_run0 :=
  box30328_4_gram30_run0_eq

def box30328_4_gram30 : Tree 12 := .close 26 0x7650761071a56075615260526570a120a0b7a072607272a0a07272a072b5a072b21072b5b05272a0b210b0a7a0b5a052b0512150
private theorem box30328_4_gram30_checked : box30328_4_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram30_run (by decide +kernel)

private def box30328_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram29_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_4_gram31_run0 : Option (Grid 12) := box30328_4_gram31_run0Rows.map Grid.ofRows
private theorem box30328_4_gram31_run0_eq : (box30328_4_gram29_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_4_gram31_run0 := by decide +kernel

private theorem box30328_4_gram31_run : box30328_4_gram29_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_4_gram31_run0 :=
  box30328_4_gram31_run0_eq

private def box30328_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram31_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram31_left : Option (Grid 12) := box30328_4_gram31_leftRows.map Grid.ofRows
private theorem box30328_4_gram31_left_eq : splitChild? row30328Orientation.signs box30328_4_gram31_run0 0 0 0 7 (86612758542120) false = box30328_4_gram31_left := by decide +kernel

private def box30328_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram31_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram31_right : Option (Grid 12) := box30328_4_gram31_rightRows.map Grid.ofRows
private theorem box30328_4_gram31_right_eq : splitChild? row30328Orientation.signs box30328_4_gram31_run0 0 0 0 7 (86612758542120) true = box30328_4_gram31_right := by decide +kernel

private def box30328_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7))).map Grid.toRows)
private def box30328_4_gram32_run0 : Option (Grid 12) := box30328_4_gram32_run0Rows.map Grid.ofRows
private theorem box30328_4_gram32_run0_eq : (box30328_4_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7)) = box30328_4_gram32_run0 := by decide +kernel

private theorem box30328_4_gram32_run : box30328_4_gram31_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7) = box30328_4_gram32_run0 :=
  box30328_4_gram32_run0_eq

def box30328_4_gram32 : Tree 12 := .close 12 0xa072a05172a07250a1b7a07272517150712072b5b210b0a7
private theorem box30328_4_gram32_checked : box30328_4_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram32_run (by decide +kernel)

private def box30328_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram31_right.bind (run row30328Orientation.signs 15 0x725172507120721072b571a5b210a1b7b0a771a5a051a1b7712072507230))).map Grid.toRows)
private def box30328_4_gram33_run0 : Option (Grid 12) := box30328_4_gram33_run0Rows.map Grid.ofRows
private theorem box30328_4_gram33_run0_eq : (box30328_4_gram31_right.bind (run row30328Orientation.signs 15 0x725172507120721072b571a5b210a1b7b0a771a5a051a1b7712072507230)) = box30328_4_gram33_run0 := by decide +kernel

private theorem box30328_4_gram33_run : box30328_4_gram31_right.bind (run row30328Orientation.signs 15 0x725172507120721072b571a5b210a1b7b0a771a5a051a1b7712072507230) = box30328_4_gram33_run0 :=
  box30328_4_gram33_run0_eq

def box30328_4_gram33 : Tree 12 := .close 15 0x725172507120721072b571a5b210a1b7b0a771a5a051a1b7712072507230
private theorem box30328_4_gram33_checked : box30328_4_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram31_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram33_run (by decide +kernel)

def box30328_4_gram31 : Tree 12 := .split 1 0x2150 0 7 (86612758542120) box30328_4_gram32 box30328_4_gram33
private theorem box30328_4_gram31_checked : box30328_4_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram29_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram31_run box30328_4_gram31_left_eq box30328_4_gram31_right_eq box30328_4_gram32_checked box30328_4_gram33_checked

def box30328_4_gram29 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (86612758542120) box30328_4_gram30 box30328_4_gram31
private theorem box30328_4_gram29_checked : box30328_4_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram29_run box30328_4_gram29_left_eq box30328_4_gram29_right_eq box30328_4_gram30_checked box30328_4_gram31_checked

def box30328_4_gram17 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram18 box30328_4_gram29
private theorem box30328_4_gram17_checked : box30328_4_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram17_run box30328_4_gram17_left_eq box30328_4_gram17_right_eq box30328_4_gram18_checked box30328_4_gram29_checked

def box30328_4_gram13 : Tree 12 := .split 1 0x2150 0 7 (62993015669375) box30328_4_gram14 box30328_4_gram17
private theorem box30328_4_gram13_checked : box30328_4_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram13_run box30328_4_gram13_left_eq box30328_4_gram13_right_eq box30328_4_gram14_checked box30328_4_gram17_checked

def box30328_4_gram3 : Tree 12 := .split 0 0x0 0 5 (62993015669375) box30328_4_gram4 box30328_4_gram13
private theorem box30328_4_gram3_checked : box30328_4_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram3_run box30328_4_gram3_left_eq box30328_4_gram3_right_eq box30328_4_gram4_checked box30328_4_gram13_checked

private def box30328_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram2_right.bind (run row30328Orientation.signs 4 0x8075607565b787b5))).map Grid.toRows)
private def box30328_4_gram34_run0 : Option (Grid 12) := box30328_4_gram34_run0Rows.map Grid.ofRows
private theorem box30328_4_gram34_run0_eq : (box30328_4_gram2_right.bind (run row30328Orientation.signs 4 0x8075607565b787b5)) = box30328_4_gram34_run0 := by decide +kernel

private theorem box30328_4_gram34_run : box30328_4_gram2_right.bind (run row30328Orientation.signs 4 0x8075607565b787b5) = box30328_4_gram34_run0 :=
  box30328_4_gram34_run0_eq

private def box30328_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram34_run0 0 0 0 5 (62993015669375) false).map Grid.toRows)
private def box30328_4_gram34_left : Option (Grid 12) := box30328_4_gram34_leftRows.map Grid.ofRows
private theorem box30328_4_gram34_left_eq : splitChild? row30328Orientation.signs box30328_4_gram34_run0 0 0 0 5 (62993015669375) false = box30328_4_gram34_left := by decide +kernel

private def box30328_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram34_run0 0 0 0 5 (62993015669375) true).map Grid.toRows)
private def box30328_4_gram34_right : Option (Grid 12) := box30328_4_gram34_rightRows.map Grid.ofRows
private theorem box30328_4_gram34_right_eq : splitChild? row30328Orientation.signs box30328_4_gram34_run0 0 0 0 5 (62993015669375) true = box30328_4_gram34_right := by decide +kernel

private def box30328_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150))).map Grid.toRows)
private def box30328_4_gram35_run0 : Option (Grid 12) := box30328_4_gram35_run0Rows.map Grid.ofRows
private theorem box30328_4_gram35_run0_eq : (box30328_4_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150)) = box30328_4_gram35_run0 := by decide +kernel

private theorem box30328_4_gram35_run : box30328_4_gram34_left.bind (run row30328Orientation.signs 8 0x70657083807360525021657087502150) = box30328_4_gram35_run0 :=
  box30328_4_gram35_run0_eq

def box30328_4_gram35 : Tree 12 := .close 8 0x70657083807360525021657087502150
private theorem box30328_4_gram35_checked : box30328_4_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram35_run (by decide +kernel)

private def box30328_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520))).map Grid.toRows)
private def box30328_4_gram36_run0 : Option (Grid 12) := box30328_4_gram36_run0Rows.map Grid.ofRows
private theorem box30328_4_gram36_run0_eq : (box30328_4_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520)) = box30328_4_gram36_run0 := by decide +kernel

private theorem box30328_4_gram36_run : box30328_4_gram34_right.bind (run row30328Orientation.signs 5 0x76506520507660526520) = box30328_4_gram36_run0 :=
  box30328_4_gram36_run0_eq

def box30328_4_gram36 : Tree 12 := .close 5 0x76506520507660526520
private theorem box30328_4_gram36_checked : box30328_4_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram36_run (by decide +kernel)

def box30328_4_gram34 : Tree 12 := .split 4 0x8075607565b787b5 0 5 (62993015669375) box30328_4_gram35 box30328_4_gram36
private theorem box30328_4_gram34_checked : box30328_4_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram34_run box30328_4_gram34_left_eq box30328_4_gram34_right_eq box30328_4_gram35_checked box30328_4_gram36_checked

def box30328_4_gram2 : Tree 12 := .split 1 0xb073 5 7 (-113348450107744) box30328_4_gram3 box30328_4_gram34
theorem box30328_4_gram2_checked : box30328_4_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram2_run box30328_4_gram2_left_eq box30328_4_gram2_right_eq box30328_4_gram3_checked box30328_4_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
