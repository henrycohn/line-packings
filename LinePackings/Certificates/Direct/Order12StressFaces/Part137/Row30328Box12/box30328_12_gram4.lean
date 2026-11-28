module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram3_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150b05150212150))).map Grid.toRows)
private def box30328_12_gram4_run0 : Option (Grid 12) := box30328_12_gram4_run0Rows.map Grid.ofRows
private theorem box30328_12_gram4_run0_eq : (box30328_12_gram3_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150b05150212150)) = box30328_12_gram4_run0 := by decide +kernel

private theorem box30328_12_gram4_run : box30328_12_gram3_left.bind (run row30328Orientation.signs 11 0x50212150502121505021215050212150b05150212150) = box30328_12_gram4_run0 :=
  box30328_12_gram4_run0_eq

private def box30328_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram4_run0 0 0 0 7 (66595385197877) false).map Grid.toRows)
private def box30328_12_gram4_left : Option (Grid 12) := box30328_12_gram4_leftRows.map Grid.ofRows
private theorem box30328_12_gram4_left_eq : splitChild? row30328Orientation.signs box30328_12_gram4_run0 0 0 0 7 (66595385197877) false = box30328_12_gram4_left := by decide +kernel

private def box30328_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram4_run0 0 0 0 7 (66595385197877) true).map Grid.toRows)
private def box30328_12_gram4_right : Option (Grid 12) := box30328_12_gram4_rightRows.map Grid.ofRows
private theorem box30328_12_gram4_right_eq : splitChild? row30328Orientation.signs box30328_12_gram4_run0 0 0 0 7 (66595385197877) true = box30328_12_gram4_right := by decide +kernel

private def box30328_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram4_left.bind (run row30328Orientation.signs 13 0xa075a07275b07230b0a770b5502172a02150b0a7a05250212150))).map Grid.toRows)
private def box30328_12_gram5_run0 : Option (Grid 12) := box30328_12_gram5_run0Rows.map Grid.ofRows
private theorem box30328_12_gram5_run0_eq : (box30328_12_gram4_left.bind (run row30328Orientation.signs 13 0xa075a07275b07230b0a770b5502172a02150b0a7a05250212150)) = box30328_12_gram5_run0 := by decide +kernel

private theorem box30328_12_gram5_run : box30328_12_gram4_left.bind (run row30328Orientation.signs 13 0xa075a07275b07230b0a770b5502172a02150b0a7a05250212150) = box30328_12_gram5_run0 :=
  box30328_12_gram5_run0_eq

def box30328_12_gram5 : Tree 12 := .close 13 0xa075a07275b07230b0a770b5502172a02150b0a7a05250212150
private theorem box30328_12_gram5_checked : box30328_12_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram5_run (by decide +kernel)

private def box30328_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram4_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_12_gram6_run0 : Option (Grid 12) := box30328_12_gram6_run0Rows.map Grid.ofRows
private theorem box30328_12_gram6_run0_eq : (box30328_12_gram4_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_12_gram6_run0 := by decide +kernel

private theorem box30328_12_gram6_run : box30328_12_gram4_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_12_gram6_run0 :=
  box30328_12_gram6_run0_eq

private def box30328_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram6_run0 0 0 5 7 (-162099482761146) false).map Grid.toRows)
private def box30328_12_gram6_left : Option (Grid 12) := box30328_12_gram6_leftRows.map Grid.ofRows
private theorem box30328_12_gram6_left_eq : splitChild? row30328Orientation.signs box30328_12_gram6_run0 0 0 5 7 (-162099482761146) false = box30328_12_gram6_left := by decide +kernel

private def box30328_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram6_run0 0 0 5 7 (-162099482761146) true).map Grid.toRows)
private def box30328_12_gram6_right : Option (Grid 12) := box30328_12_gram6_rightRows.map Grid.ofRows
private theorem box30328_12_gram6_right_eq : splitChild? row30328Orientation.signs box30328_12_gram6_run0 0 0 5 7 (-162099482761146) true = box30328_12_gram6_right := by decide +kernel

private def box30328_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_12_gram7_run0 : Option (Grid 12) := box30328_12_gram7_run0Rows.map Grid.ofRows
private theorem box30328_12_gram7_run0_eq : (box30328_12_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_12_gram7_run0 := by decide +kernel

private theorem box30328_12_gram7_run : box30328_12_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_12_gram7_run0 :=
  box30328_12_gram7_run0_eq

private def box30328_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram7_run0 0 0 0 7 (89861023753827) false).map Grid.toRows)
private def box30328_12_gram7_left : Option (Grid 12) := box30328_12_gram7_leftRows.map Grid.ofRows
private theorem box30328_12_gram7_left_eq : splitChild? row30328Orientation.signs box30328_12_gram7_run0 0 0 0 7 (89861023753827) false = box30328_12_gram7_left := by decide +kernel

private def box30328_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram7_run0 0 0 0 7 (89861023753827) true).map Grid.toRows)
private def box30328_12_gram7_right : Option (Grid 12) := box30328_12_gram7_rightRows.map Grid.ofRows
private theorem box30328_12_gram7_right_eq : splitChild? row30328Orientation.signs box30328_12_gram7_run0 0 0 0 7 (89861023753827) true = box30328_12_gram7_right := by decide +kernel

private def box30328_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram7_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727250))).map Grid.toRows)
private def box30328_12_gram8_run0 : Option (Grid 12) := box30328_12_gram8_run0Rows.map Grid.ofRows
private theorem box30328_12_gram8_run0_eq : (box30328_12_gram7_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727250)) = box30328_12_gram8_run0 := by decide +kernel

private theorem box30328_12_gram8_run : box30328_12_gram7_left.bind (run row30328Orientation.signs 5 0x50a770a5a075a0727250) = box30328_12_gram8_run0 :=
  box30328_12_gram8_run0_eq

def box30328_12_gram8 : Tree 12 := .close 5 0x50a770a5a075a0727250
private theorem box30328_12_gram8_checked : box30328_12_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram8_run (by decide +kernel)

private def box30328_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram7_right.bind (run row30328Orientation.signs 27 0xa072a052a2707250723070b5b073b3a0b385ba75b073a37253b7b38572a0532053a7a07275a0327072a0a370a07272a0a07272507230))).map Grid.toRows)
private def box30328_12_gram9_run0 : Option (Grid 12) := box30328_12_gram9_run0Rows.map Grid.ofRows
private theorem box30328_12_gram9_run0_eq : (box30328_12_gram7_right.bind (run row30328Orientation.signs 27 0xa072a052a2707250723070b5b073b3a0b385ba75b073a37253b7b38572a0532053a7a07275a0327072a0a370a07272a0a07272507230)) = box30328_12_gram9_run0 := by decide +kernel

private theorem box30328_12_gram9_run : box30328_12_gram7_right.bind (run row30328Orientation.signs 27 0xa072a052a2707250723070b5b073b3a0b385ba75b073a37253b7b38572a0532053a7a07275a0327072a0a370a07272a0a07272507230) = box30328_12_gram9_run0 :=
  box30328_12_gram9_run0_eq

def box30328_12_gram9 : Tree 12 := .close 27 0xa072a052a2707250723070b5b073b3a0b385ba75b073a37253b7b38572a0532053a7a07275a0327072a0a370a07272a0a07272507230
private theorem box30328_12_gram9_checked : box30328_12_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram9_run (by decide +kernel)

def box30328_12_gram7 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (89861023753827) box30328_12_gram8 box30328_12_gram9
private theorem box30328_12_gram7_checked : box30328_12_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram7_run box30328_12_gram7_left_eq box30328_12_gram7_right_eq box30328_12_gram8_checked box30328_12_gram9_checked

private def box30328_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_12_gram10_run0 : Option (Grid 12) := box30328_12_gram10_run0Rows.map Grid.ofRows
private theorem box30328_12_gram10_run0_eq : (box30328_12_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_12_gram10_run0 := by decide +kernel

private theorem box30328_12_gram10_run : box30328_12_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_12_gram10_run0 :=
  box30328_12_gram10_run0_eq

def box30328_12_gram10 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_12_gram10_checked : box30328_12_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram10_run (by decide +kernel)

def box30328_12_gram6 : Tree 12 := .split 1 0xa052 5 7 (-162099482761146) box30328_12_gram7 box30328_12_gram10
private theorem box30328_12_gram6_checked : box30328_12_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram6_run box30328_12_gram6_left_eq box30328_12_gram6_right_eq box30328_12_gram7_checked box30328_12_gram10_checked

def box30328_12_gram4 : Tree 12 := .split 11 0x50212150502121505021215050212150b05150212150 0 7 (66595385197877) box30328_12_gram5 box30328_12_gram6
theorem box30328_12_gram4_checked : box30328_12_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram4_run box30328_12_gram4_left_eq box30328_12_gram4_right_eq box30328_12_gram5_checked box30328_12_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
