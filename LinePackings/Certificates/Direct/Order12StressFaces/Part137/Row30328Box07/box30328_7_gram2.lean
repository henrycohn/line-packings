module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_7_gram2_run : box30328_7_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram1_left

private def box30328_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram1_left 0 0 5 7 (-115044865380636) false).map Grid.toRows)
private def box30328_7_gram2_left : Option (Grid 12) := box30328_7_gram2_leftRows.map Grid.ofRows
private theorem box30328_7_gram2_left_eq : splitChild? row30328Orientation.signs box30328_7_gram1_left 0 0 5 7 (-115044865380636) false = box30328_7_gram2_left := by decide +kernel

private def box30328_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram1_left 0 0 5 7 (-115044865380636) true).map Grid.toRows)
private def box30328_7_gram2_right : Option (Grid 12) := box30328_7_gram2_rightRows.map Grid.ofRows
private theorem box30328_7_gram2_right_eq : splitChild? row30328Orientation.signs box30328_7_gram1_left 0 0 5 7 (-115044865380636) true = box30328_7_gram2_right := by decide +kernel

private theorem box30328_7_gram3_run : box30328_7_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram2_left

private def box30328_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram2_left 0 0 0 5 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram3_left : Option (Grid 12) := box30328_7_gram3_leftRows.map Grid.ofRows
private theorem box30328_7_gram3_left_eq : splitChild? row30328Orientation.signs box30328_7_gram2_left 0 0 0 5 (64341176766531) false = box30328_7_gram3_left := by decide +kernel

private def box30328_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram2_left 0 0 0 5 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram3_right : Option (Grid 12) := box30328_7_gram3_rightRows.map Grid.ofRows
private theorem box30328_7_gram3_right_eq : splitChild? row30328Orientation.signs box30328_7_gram2_left 0 0 0 5 (64341176766531) true = box30328_7_gram3_right := by decide +kernel

private def box30328_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram3_left.bind (run row30328Orientation.signs 1 0xb051))).map Grid.toRows)
private def box30328_7_gram4_run0 : Option (Grid 12) := box30328_7_gram4_run0Rows.map Grid.ofRows
private theorem box30328_7_gram4_run0_eq : (box30328_7_gram3_left.bind (run row30328Orientation.signs 1 0xb051)) = box30328_7_gram4_run0 := by decide +kernel

private theorem box30328_7_gram4_run : box30328_7_gram3_left.bind (run row30328Orientation.signs 1 0xb051) = box30328_7_gram4_run0 :=
  box30328_7_gram4_run0_eq

private def box30328_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram4_run0 0 0 0 7 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram4_left : Option (Grid 12) := box30328_7_gram4_leftRows.map Grid.ofRows
private theorem box30328_7_gram4_left_eq : splitChild? row30328Orientation.signs box30328_7_gram4_run0 0 0 0 7 (64341176766531) false = box30328_7_gram4_left := by decide +kernel

private def box30328_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram4_run0 0 0 0 7 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram4_right : Option (Grid 12) := box30328_7_gram4_rightRows.map Grid.ofRows
private theorem box30328_7_gram4_right_eq : splitChild? row30328Orientation.signs box30328_7_gram4_run0 0 0 0 7 (64341176766531) true = box30328_7_gram4_right := by decide +kernel

private def box30328_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150))).map Grid.toRows)
private def box30328_7_gram5_run0 : Option (Grid 12) := box30328_7_gram5_run0Rows.map Grid.ofRows
private theorem box30328_7_gram5_run0_eq : (box30328_7_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150)) = box30328_7_gram5_run0 := by decide +kernel

private theorem box30328_7_gram5_run : box30328_7_gram4_left.bind (run row30328Orientation.signs 6 0xb0a7a0525021215050212150) = box30328_7_gram5_run0 :=
  box30328_7_gram5_run0_eq

private def box30328_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram5_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram5_left : Option (Grid 12) := box30328_7_gram5_leftRows.map Grid.ofRows
private theorem box30328_7_gram5_left_eq : splitChild? row30328Orientation.signs box30328_7_gram5_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram5_left := by decide +kernel

private def box30328_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram5_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram5_right : Option (Grid 12) := box30328_7_gram5_rightRows.map Grid.ofRows
private theorem box30328_7_gram5_right_eq : splitChild? row30328Orientation.signs box30328_7_gram5_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram5_right := by decide +kernel

private def box30328_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box30328_7_gram6_run0 : Option (Grid 12) := box30328_7_gram6_run0Rows.map Grid.ofRows
private theorem box30328_7_gram6_run0_eq : (box30328_7_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075)) = box30328_7_gram6_run0 := by decide +kernel

private theorem box30328_7_gram6_run : box30328_7_gram5_left.bind (run row30328Orientation.signs 2 0x70b5b075) = box30328_7_gram6_run0 :=
  box30328_7_gram6_run0_eq

def box30328_7_gram6 : Tree 12 := .close 2 0x70b5b075
private theorem box30328_7_gram6_checked : box30328_7_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram6_run (by decide +kernel)

private def box30328_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570))).map Grid.toRows)
private def box30328_7_gram7_run0 : Option (Grid 12) := box30328_7_gram7_run0Rows.map Grid.ofRows
private theorem box30328_7_gram7_run0_eq : (box30328_7_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570)) = box30328_7_gram7_run0 := by decide +kernel

private theorem box30328_7_gram7_run : box30328_7_gram5_right.bind (run row30328Orientation.signs 4 0x7065605275b06570) = box30328_7_gram7_run0 :=
  box30328_7_gram7_run0_eq

def box30328_7_gram7 : Tree 12 := .close 4 0x7065605275b06570
private theorem box30328_7_gram7_checked : box30328_7_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram7_run (by decide +kernel)

def box30328_7_gram5 : Tree 12 := .split 6 0xb0a7a0525021215050212150 5 7 (-160155246073441) box30328_7_gram6 box30328_7_gram7
private theorem box30328_7_gram5_checked : box30328_7_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram5_run box30328_7_gram5_left_eq box30328_7_gram5_right_eq box30328_7_gram6_checked box30328_7_gram7_checked

private def box30328_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram4_right.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150))).map Grid.toRows)
private def box30328_7_gram8_run0 : Option (Grid 12) := box30328_7_gram8_run0Rows.map Grid.ofRows
private theorem box30328_7_gram8_run0_eq : (box30328_7_gram4_right.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150)) = box30328_7_gram8_run0 := by decide +kernel

private theorem box30328_7_gram8_run : box30328_7_gram4_right.bind (run row30328Orientation.signs 7 0x5021215050212150a05250212150) = box30328_7_gram8_run0 :=
  box30328_7_gram8_run0_eq

private def box30328_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram8_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram8_left : Option (Grid 12) := box30328_7_gram8_leftRows.map Grid.ofRows
private theorem box30328_7_gram8_left_eq : splitChild? row30328Orientation.signs box30328_7_gram8_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram8_left := by decide +kernel

private def box30328_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram8_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram8_right : Option (Grid 12) := box30328_7_gram8_rightRows.map Grid.ofRows
private theorem box30328_7_gram8_right_eq : splitChild? row30328Orientation.signs box30328_7_gram8_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram8_right := by decide +kernel

private def box30328_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram9_run0 : Option (Grid 12) := box30328_7_gram9_run0Rows.map Grid.ofRows
private theorem box30328_7_gram9_run0_eq : (box30328_7_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_7_gram9_run0 := by decide +kernel

private theorem box30328_7_gram9_run : box30328_7_gram8_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_7_gram9_run0 :=
  box30328_7_gram9_run0_eq

private def box30328_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram9_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram9_left : Option (Grid 12) := box30328_7_gram9_leftRows.map Grid.ofRows
private theorem box30328_7_gram9_left_eq : splitChild? row30328Orientation.signs box30328_7_gram9_run0 0 0 0 7 (87828585099816) false = box30328_7_gram9_left := by decide +kernel

private def box30328_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram9_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram9_right : Option (Grid 12) := box30328_7_gram9_rightRows.map Grid.ofRows
private theorem box30328_7_gram9_right_eq : splitChild? row30328Orientation.signs box30328_7_gram9_run0 0 0 0 7 (87828585099816) true = box30328_7_gram9_right := by decide +kernel

private def box30328_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_7_gram10_run0 : Option (Grid 12) := box30328_7_gram10_run0Rows.map Grid.ofRows
private theorem box30328_7_gram10_run0_eq : (box30328_7_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_7_gram10_run0 := by decide +kernel

private theorem box30328_7_gram10_run : box30328_7_gram9_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_7_gram10_run0 :=
  box30328_7_gram10_run0_eq

def box30328_7_gram10 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_7_gram10_checked : box30328_7_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram10_run (by decide +kernel)

private def box30328_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram9_right.bind (run row30328Orientation.signs 8 0x70a5a07575a0a07272a0a07272507230))).map Grid.toRows)
private def box30328_7_gram11_run0 : Option (Grid 12) := box30328_7_gram11_run0Rows.map Grid.ofRows
private theorem box30328_7_gram11_run0_eq : (box30328_7_gram9_right.bind (run row30328Orientation.signs 8 0x70a5a07575a0a07272a0a07272507230)) = box30328_7_gram11_run0 := by decide +kernel

private theorem box30328_7_gram11_run : box30328_7_gram9_right.bind (run row30328Orientation.signs 8 0x70a5a07575a0a07272a0a07272507230) = box30328_7_gram11_run0 :=
  box30328_7_gram11_run0_eq

def box30328_7_gram11 : Tree 12 := .close 8 0x70a5a07575a0a07272a0a07272507230
private theorem box30328_7_gram11_checked : box30328_7_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram11_run (by decide +kernel)

def box30328_7_gram9 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (87828585099816) box30328_7_gram10 box30328_7_gram11
private theorem box30328_7_gram9_checked : box30328_7_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram9_run box30328_7_gram9_left_eq box30328_7_gram9_right_eq box30328_7_gram10_checked box30328_7_gram11_checked

private def box30328_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_7_gram12_run0 : Option (Grid 12) := box30328_7_gram12_run0Rows.map Grid.ofRows
private theorem box30328_7_gram12_run0_eq : (box30328_7_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_7_gram12_run0 := by decide +kernel

private theorem box30328_7_gram12_run : box30328_7_gram8_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_7_gram12_run0 :=
  box30328_7_gram12_run0_eq

def box30328_7_gram12 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_7_gram12_checked : box30328_7_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram12_run (by decide +kernel)

def box30328_7_gram8 : Tree 12 := .split 7 0x5021215050212150a05250212150 5 7 (-160155246073441) box30328_7_gram9 box30328_7_gram12
private theorem box30328_7_gram8_checked : box30328_7_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram8_run box30328_7_gram8_left_eq box30328_7_gram8_right_eq box30328_7_gram9_checked box30328_7_gram12_checked

def box30328_7_gram4 : Tree 12 := .split 1 0xb051 0 7 (64341176766531) box30328_7_gram5 box30328_7_gram8
private theorem box30328_7_gram4_checked : box30328_7_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram4_run box30328_7_gram4_left_eq box30328_7_gram4_right_eq box30328_7_gram5_checked box30328_7_gram8_checked

private def box30328_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram3_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_7_gram13_run0 : Option (Grid 12) := box30328_7_gram13_run0Rows.map Grid.ofRows
private theorem box30328_7_gram13_run0_eq : (box30328_7_gram3_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_7_gram13_run0 := by decide +kernel

private theorem box30328_7_gram13_run : box30328_7_gram3_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_7_gram13_run0 :=
  box30328_7_gram13_run0_eq

private def box30328_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram13_run0 0 0 0 7 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram13_left : Option (Grid 12) := box30328_7_gram13_leftRows.map Grid.ofRows
private theorem box30328_7_gram13_left_eq : splitChild? row30328Orientation.signs box30328_7_gram13_run0 0 0 0 7 (64341176766531) false = box30328_7_gram13_left := by decide +kernel

private def box30328_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram13_run0 0 0 0 7 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram13_right : Option (Grid 12) := box30328_7_gram13_rightRows.map Grid.ofRows
private theorem box30328_7_gram13_right_eq : splitChild? row30328Orientation.signs box30328_7_gram13_run0 0 0 0 7 (64341176766531) true = box30328_7_gram13_right := by decide +kernel

private def box30328_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram13_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_7_gram14_run0 : Option (Grid 12) := box30328_7_gram14_run0Rows.map Grid.ofRows
private theorem box30328_7_gram14_run0_eq : (box30328_7_gram13_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_7_gram14_run0 := by decide +kernel

private theorem box30328_7_gram14_run : box30328_7_gram13_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_7_gram14_run0 :=
  box30328_7_gram14_run0_eq

private def box30328_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram14_run0 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram14_left : Option (Grid 12) := box30328_7_gram14_leftRows.map Grid.ofRows
private theorem box30328_7_gram14_left_eq : splitChild? row30328Orientation.signs box30328_7_gram14_run0 0 0 5 7 (-160155246073441) false = box30328_7_gram14_left := by decide +kernel

private def box30328_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram14_run0 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram14_right : Option (Grid 12) := box30328_7_gram14_rightRows.map Grid.ofRows
private theorem box30328_7_gram14_right_eq : splitChild? row30328Orientation.signs box30328_7_gram14_run0 0 0 5 7 (-160155246073441) true = box30328_7_gram14_right := by decide +kernel

private def box30328_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram14_left.bind (run row30328Orientation.signs 21 0x72507520721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_7_gram15_run0 : Option (Grid 12) := box30328_7_gram15_run0Rows.map Grid.ofRows
private theorem box30328_7_gram15_run0_eq : (box30328_7_gram14_left.bind (run row30328Orientation.signs 21 0x72507520721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75)) = box30328_7_gram15_run0 := by decide +kernel

private theorem box30328_7_gram15_run : box30328_7_gram14_left.bind (run row30328Orientation.signs 21 0x72507520721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75) = box30328_7_gram15_run0 :=
  box30328_7_gram15_run0_eq

def box30328_7_gram15 : Tree 12 := .close 21 0x72507520721050a772b5b2a571a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_7_gram15_checked : box30328_7_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram15_run (by decide +kernel)

private def box30328_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram14_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_7_gram16_run0 : Option (Grid 12) := box30328_7_gram16_run0Rows.map Grid.ofRows
private theorem box30328_7_gram16_run0_eq : (box30328_7_gram14_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75)) = box30328_7_gram16_run0 := by decide +kernel

private theorem box30328_7_gram16_run : box30328_7_gram14_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75) = box30328_7_gram16_run0 :=
  box30328_7_gram16_run0_eq

def box30328_7_gram16 : Tree 12 := .close 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75
private theorem box30328_7_gram16_checked : box30328_7_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram16_run (by decide +kernel)

def box30328_7_gram14 : Tree 12 := .split 1 0xb073 5 7 (-160155246073441) box30328_7_gram15 box30328_7_gram16
private theorem box30328_7_gram14_checked : box30328_7_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram14_run box30328_7_gram14_left_eq box30328_7_gram14_right_eq box30328_7_gram15_checked box30328_7_gram16_checked

private theorem box30328_7_gram17_run : box30328_7_gram13_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram13_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram13_right

private def box30328_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram13_right 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram17_left : Option (Grid 12) := box30328_7_gram17_leftRows.map Grid.ofRows
private theorem box30328_7_gram17_left_eq : splitChild? row30328Orientation.signs box30328_7_gram13_right 0 0 5 7 (-160155246073441) false = box30328_7_gram17_left := by decide +kernel

private def box30328_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram13_right 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram17_right : Option (Grid 12) := box30328_7_gram17_rightRows.map Grid.ofRows
private theorem box30328_7_gram17_right_eq : splitChild? row30328Orientation.signs box30328_7_gram13_right 0 0 5 7 (-160155246073441) true = box30328_7_gram17_right := by decide +kernel

private def box30328_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram18_run0 : Option (Grid 12) := box30328_7_gram18_run0Rows.map Grid.ofRows
private theorem box30328_7_gram18_run0_eq : (box30328_7_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_7_gram18_run0 := by decide +kernel

private theorem box30328_7_gram18_run : box30328_7_gram17_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_7_gram18_run0 :=
  box30328_7_gram18_run0_eq

private def box30328_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram18_run0 0 0 0 5 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram18_left : Option (Grid 12) := box30328_7_gram18_leftRows.map Grid.ofRows
private theorem box30328_7_gram18_left_eq : splitChild? row30328Orientation.signs box30328_7_gram18_run0 0 0 0 5 (87828585099816) false = box30328_7_gram18_left := by decide +kernel

private def box30328_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram18_run0 0 0 0 5 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram18_right : Option (Grid 12) := box30328_7_gram18_rightRows.map Grid.ofRows
private theorem box30328_7_gram18_right_eq : splitChild? row30328Orientation.signs box30328_7_gram18_run0 0 0 0 5 (87828585099816) true = box30328_7_gram18_right := by decide +kernel

private def box30328_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_7_gram19_run0 : Option (Grid 12) := box30328_7_gram19_run0Rows.map Grid.ofRows
private theorem box30328_7_gram19_run0_eq : (box30328_7_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_7_gram19_run0 := by decide +kernel

private theorem box30328_7_gram19_run : box30328_7_gram18_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_7_gram19_run0 :=
  box30328_7_gram19_run0_eq

private def box30328_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram19_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram19_left : Option (Grid 12) := box30328_7_gram19_leftRows.map Grid.ofRows
private theorem box30328_7_gram19_left_eq : splitChild? row30328Orientation.signs box30328_7_gram19_run0 0 0 0 7 (87828585099816) false = box30328_7_gram19_left := by decide +kernel

private def box30328_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram19_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram19_right : Option (Grid 12) := box30328_7_gram19_rightRows.map Grid.ofRows
private theorem box30328_7_gram19_right_eq : splitChild? row30328Orientation.signs box30328_7_gram19_run0 0 0 0 7 (87828585099816) true = box30328_7_gram19_right := by decide +kernel

private def box30328_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram19_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a120712072b5b271a0517120721071a5a1207120a072a051a120721071a5a072a051a1207210a0727120721072a07120a072))).map Grid.toRows)
private def box30328_7_gram20_run0 : Option (Grid 12) := box30328_7_gram20_run0Rows.map Grid.ofRows
private theorem box30328_7_gram20_run0_eq : (box30328_7_gram19_left.bind (run row30328Orientation.signs 32 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a120712072b5b271a0517120721071a5a1207120a072a051a120721071a5a072a051a1207210a0727120721072a07120a072)) = box30328_7_gram20_run0 := by decide +kernel

private def box30328_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram20_run0.bind (run row30328Orientation.signs 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051))).map Grid.toRows)
private def box30328_7_gram20_run32 : Option (Grid 12) := box30328_7_gram20_run32Rows.map Grid.ofRows
private theorem box30328_7_gram20_run32_eq : (box30328_7_gram20_run0.bind (run row30328Orientation.signs 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051)) = box30328_7_gram20_run32 := by decide +kernel

private theorem box30328_7_gram20_run : box30328_7_gram19_left.bind (run row30328Orientation.signs 61 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a120712072b5b271a0517120721071a5a1207120a072a051a120721071a5a072a051a1207210a0727120721072a07120a072) = box30328_7_gram20_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a120712072b5b271a0517120721071a5a1207120a072a051a120721071a5a072a051a1207210a0727120721072a07120a072 box30328_7_gram20_run0_eq (box30328_7_gram20_run32_eq)

def box30328_7_gram20 : Tree 12 := .close 61 0x715075207120721050a772b571a570a5a172a072b271a05175a0a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a051a1207120721072b571a5a072b271a120712072b5b271a0517120721071a5a1207120a072a051a120721071a5a072a051a1207210a0727120721072a07120a072
private theorem box30328_7_gram20_checked : box30328_7_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram20_run (by decide +kernel)

private def box30328_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram19_right.bind (run row30328Orientation.signs 4 0xa07272a0a0727230))).map Grid.toRows)
private def box30328_7_gram21_run0 : Option (Grid 12) := box30328_7_gram21_run0Rows.map Grid.ofRows
private theorem box30328_7_gram21_run0_eq : (box30328_7_gram19_right.bind (run row30328Orientation.signs 4 0xa07272a0a0727230)) = box30328_7_gram21_run0 := by decide +kernel

private theorem box30328_7_gram21_run : box30328_7_gram19_right.bind (run row30328Orientation.signs 4 0xa07272a0a0727230) = box30328_7_gram21_run0 :=
  box30328_7_gram21_run0_eq

private def box30328_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram21_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram21_left : Option (Grid 12) := box30328_7_gram21_leftRows.map Grid.ofRows
private theorem box30328_7_gram21_left_eq : splitChild? row30328Orientation.signs box30328_7_gram21_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram21_left := by decide +kernel

private def box30328_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram21_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram21_right : Option (Grid 12) := box30328_7_gram21_rightRows.map Grid.ofRows
private theorem box30328_7_gram21_right_eq : splitChild? row30328Orientation.signs box30328_7_gram21_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram21_right := by decide +kernel

private def box30328_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram21_left.bind (run row30328Orientation.signs 32 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5b073b3a2a3726072a1b0b2507130b210321031b772b571a5b073a1b0b3a071203120b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram22_run0 : Option (Grid 12) := box30328_7_gram22_run0Rows.map Grid.ofRows
private theorem box30328_7_gram22_run0_eq : (box30328_7_gram21_left.bind (run row30328Orientation.signs 32 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5b073b3a2a3726072a1b0b2507130b210321031b772b571a5b073a1b0b3a071203120b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75)) = box30328_7_gram22_run0 := by decide +kernel

private def box30328_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram22_run0.bind (run row30328Orientation.signs 28 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5))).map Grid.toRows)
private def box30328_7_gram22_run32 : Option (Grid 12) := box30328_7_gram22_run32Rows.map Grid.ofRows
private theorem box30328_7_gram22_run32_eq : (box30328_7_gram22_run0.bind (run row30328Orientation.signs 28 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5)) = box30328_7_gram22_run32 := by decide +kernel

private theorem box30328_7_gram22_run : box30328_7_gram21_left.bind (run row30328Orientation.signs 60 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5b073b3a2a3726072a1b0b2507130b210321031b772b571a5b073a1b0b3a071203120b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75) = box30328_7_gram22_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5b073b3a2a3726072a1b0b2507130b210321031b772b571a5b073a1b0b3a071203120b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75 box30328_7_gram22_run0_eq (box30328_7_gram22_run32_eq)

def box30328_7_gram22 : Tree 12 := .close 60 0x65838573637287627632653287b086b0823053207210321063b853b7865380536372635265b03150713053203120b310321053b731b771a5b073b3a2a3726072a1b0b2507130b210321031b772b571a5b073a1b0b3a071203120b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_7_gram22_checked : box30328_7_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram22_run (by decide +kernel)

private def box30328_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721072b5b2a571a5ba7572a07120))).map Grid.toRows)
private def box30328_7_gram23_run0 : Option (Grid 12) := box30328_7_gram23_run0Rows.map Grid.ofRows
private theorem box30328_7_gram23_run0_eq : (box30328_7_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721072b5b2a571a5ba7572a07120)) = box30328_7_gram23_run0 := by decide +kernel

private theorem box30328_7_gram23_run : box30328_7_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721072b5b2a571a5ba7572a07120) = box30328_7_gram23_run0 :=
  box30328_7_gram23_run0_eq

def box30328_7_gram23 : Tree 12 := .close 14 0x70b5b075b073b3a2a372b0523270721072b5b2a571a5ba7572a07120
private theorem box30328_7_gram23_checked : box30328_7_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram23_run (by decide +kernel)

def box30328_7_gram21 : Tree 12 := .split 4 0xa07272a0a0727230 5 7 (-182710436419843) box30328_7_gram22 box30328_7_gram23
private theorem box30328_7_gram21_checked : box30328_7_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram21_run box30328_7_gram21_left_eq box30328_7_gram21_right_eq box30328_7_gram22_checked box30328_7_gram23_checked

def box30328_7_gram19 : Tree 12 := .split 2 0xa0512150 0 7 (87828585099816) box30328_7_gram20 box30328_7_gram21
private theorem box30328_7_gram19_checked : box30328_7_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram19_run box30328_7_gram19_left_eq box30328_7_gram19_right_eq box30328_7_gram20_checked box30328_7_gram21_checked

private def box30328_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150))).map Grid.toRows)
private def box30328_7_gram24_run0 : Option (Grid 12) := box30328_7_gram24_run0Rows.map Grid.ofRows
private theorem box30328_7_gram24_run0_eq : (box30328_7_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150)) = box30328_7_gram24_run0 := by decide +kernel

private theorem box30328_7_gram24_run : box30328_7_gram18_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150) = box30328_7_gram24_run0 :=
  box30328_7_gram24_run0_eq

private def box30328_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram24_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram24_left : Option (Grid 12) := box30328_7_gram24_leftRows.map Grid.ofRows
private theorem box30328_7_gram24_left_eq : splitChild? row30328Orientation.signs box30328_7_gram24_run0 0 0 0 7 (87828585099816) false = box30328_7_gram24_left := by decide +kernel

private def box30328_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram24_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram24_right : Option (Grid 12) := box30328_7_gram24_rightRows.map Grid.ofRows
private theorem box30328_7_gram24_right_eq : splitChild? row30328Orientation.signs box30328_7_gram24_run0 0 0 0 7 (87828585099816) true = box30328_7_gram24_right := by decide +kernel

private def box30328_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram24_left.bind (run row30328Orientation.signs 15 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721072a0))).map Grid.toRows)
private def box30328_7_gram25_run0 : Option (Grid 12) := box30328_7_gram25_run0Rows.map Grid.ofRows
private theorem box30328_7_gram25_run0_eq : (box30328_7_gram24_left.bind (run row30328Orientation.signs 15 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721072a0)) = box30328_7_gram25_run0 := by decide +kernel

private theorem box30328_7_gram25_run : box30328_7_gram24_left.bind (run row30328Orientation.signs 15 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721072a0) = box30328_7_gram25_run0 :=
  box30328_7_gram25_run0_eq

private def box30328_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram25_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram25_left : Option (Grid 12) := box30328_7_gram25_leftRows.map Grid.ofRows
private theorem box30328_7_gram25_left_eq : splitChild? row30328Orientation.signs box30328_7_gram25_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram25_left := by decide +kernel

private def box30328_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram25_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram25_right : Option (Grid 12) := box30328_7_gram25_rightRows.map Grid.ofRows
private theorem box30328_7_gram25_right_eq : splitChild? row30328Orientation.signs box30328_7_gram25_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram25_right := by decide +kernel

private def box30328_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram25_left.bind (run row30328Orientation.signs 32 0xb26565838653637265b05320b2107210321053b76072b071b170317021707120b310721031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_7_gram26_run0 : Option (Grid 12) := box30328_7_gram26_run0Rows.map Grid.ofRows
private theorem box30328_7_gram26_run0_eq : (box30328_7_gram25_left.bind (run row30328Orientation.signs 32 0xb26565838653637265b05320b2107210321053b76072b071b170317021707120b310721031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120)) = box30328_7_gram26_run0 := by decide +kernel

private def box30328_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram26_run0.bind (run row30328Orientation.signs 3 0xb26565838653))).map Grid.toRows)
private def box30328_7_gram26_run32 : Option (Grid 12) := box30328_7_gram26_run32Rows.map Grid.ofRows
private theorem box30328_7_gram26_run32_eq : (box30328_7_gram26_run0.bind (run row30328Orientation.signs 3 0xb26565838653)) = box30328_7_gram26_run32 := by decide +kernel

private theorem box30328_7_gram26_run : box30328_7_gram25_left.bind (run row30328Orientation.signs 35 0xb26565838653637265b05320b2107210321053b76072b071b170317021707120b310721031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120) = box30328_7_gram26_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xb26565838653637265b05320b2107210321053b76072b071b170317021707120b310721031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120 box30328_7_gram26_run0_eq (box30328_7_gram26_run32_eq)

def box30328_7_gram26 : Tree 12 := .close 35 0xb26565838653637265b05320b2107210321053b76072b071b170317021707120b310721031b772b571a5b073b3a2a372a172b052b27132707120721072b5b2a571a5ba75a120
private theorem box30328_7_gram26_checked : box30328_7_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram26_run (by decide +kernel)

private def box30328_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075))).map Grid.toRows)
private def box30328_7_gram27_run0 : Option (Grid 12) := box30328_7_gram27_run0Rows.map Grid.ofRows
private theorem box30328_7_gram27_run0_eq : (box30328_7_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075)) = box30328_7_gram27_run0 := by decide +kernel

private theorem box30328_7_gram27_run : box30328_7_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075) = box30328_7_gram27_run0 :=
  box30328_7_gram27_run0_eq

def box30328_7_gram27 : Tree 12 := .close 7 0x20a772b5a0b5b2a5ba75b075a075
private theorem box30328_7_gram27_checked : box30328_7_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram27_run (by decide +kernel)

def box30328_7_gram25 : Tree 12 := .split 15 0xa072721071a5a120a072721071a5a120a072721071a5a120a072721072a0 5 7 (-182710436419843) box30328_7_gram26 box30328_7_gram27
private theorem box30328_7_gram25_checked : box30328_7_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram25_run box30328_7_gram25_left_eq box30328_7_gram25_right_eq box30328_7_gram26_checked box30328_7_gram27_checked

private def box30328_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram24_right.bind (run row30328Orientation.signs 23 0xa07272a0a051a120a07272a0a051a120a07272a0a051a120a07272a0a072a05172a0a120a07272a08073a0727230))).map Grid.toRows)
private def box30328_7_gram28_run0 : Option (Grid 12) := box30328_7_gram28_run0Rows.map Grid.ofRows
private theorem box30328_7_gram28_run0_eq : (box30328_7_gram24_right.bind (run row30328Orientation.signs 23 0xa07272a0a051a120a07272a0a051a120a07272a0a051a120a07272a0a072a05172a0a120a07272a08073a0727230)) = box30328_7_gram28_run0 := by decide +kernel

private theorem box30328_7_gram28_run : box30328_7_gram24_right.bind (run row30328Orientation.signs 23 0xa07272a0a051a120a07272a0a051a120a07272a0a051a120a07272a0a072a05172a0a120a07272a08073a0727230) = box30328_7_gram28_run0 :=
  box30328_7_gram28_run0_eq

private def box30328_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram28_run0 0 0 5 7 (-182710436419843) false).map Grid.toRows)
private def box30328_7_gram28_left : Option (Grid 12) := box30328_7_gram28_leftRows.map Grid.ofRows
private theorem box30328_7_gram28_left_eq : splitChild? row30328Orientation.signs box30328_7_gram28_run0 0 0 5 7 (-182710436419843) false = box30328_7_gram28_left := by decide +kernel

private def box30328_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram28_run0 0 0 5 7 (-182710436419843) true).map Grid.toRows)
private def box30328_7_gram28_right : Option (Grid 12) := box30328_7_gram28_rightRows.map Grid.ofRows
private theorem box30328_7_gram28_right_eq : splitChild? row30328Orientation.signs box30328_7_gram28_run0 0 0 5 7 (-182710436419843) true = box30328_7_gram28_right := by decide +kernel

private def box30328_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram28_left.bind (run row30328Orientation.signs 32 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b731b7b07365b27130b310b21031b771a5b073b3a0a120a372a0723270712072b5b052b210b073b3a092a6b073b3a2a3723270721071a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_7_gram29_run0 : Option (Grid 12) := box30328_7_gram29_run0Rows.map Grid.ofRows
private theorem box30328_7_gram29_run0_eq : (box30328_7_gram28_left.bind (run row30328Orientation.signs 32 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b731b7b07365b27130b310b21031b771a5b073b3a0a120a372a0723270712072b5b052b210b073b3a092a6b073b3a2a3723270721071a5b052a051a1b5b2a5ba75)) = box30328_7_gram29_run0 := by decide +kernel

private def box30328_7_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram29_run0.bind (run row30328Orientation.signs 28 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b7))).map Grid.toRows)
private def box30328_7_gram29_run32 : Option (Grid 12) := box30328_7_gram29_run32Rows.map Grid.ofRows
private theorem box30328_7_gram29_run32_eq : (box30328_7_gram29_run0.bind (run row30328Orientation.signs 28 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b7)) = box30328_7_gram29_run32 := by decide +kernel

private theorem box30328_7_gram29_run : box30328_7_gram28_left.bind (run row30328Orientation.signs 60 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b731b7b07365b27130b310b21031b771a5b073b3a0a120a372a0723270712072b5b052b210b073b3a092a6b073b3a2a3723270721071a5b052a051a1b5b2a5ba75) = box30328_7_gram29_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b731b7b07365b27130b310b21031b771a5b073b3a0a120a372a0723270712072b5b052b210b073b3a092a6b073b3a2a3723270721071a5b052a051a1b5b2a5ba75 box30328_7_gram29_run0_eq (box30328_7_gram29_run32_eq)

private def box30328_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram29_run32 0 0 0 5 (99572289266459) false).map Grid.toRows)
private def box30328_7_gram29_left : Option (Grid 12) := box30328_7_gram29_leftRows.map Grid.ofRows
private theorem box30328_7_gram29_left_eq : splitChild? row30328Orientation.signs box30328_7_gram29_run32 0 0 0 5 (99572289266459) false = box30328_7_gram29_left := by decide +kernel

private def box30328_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram29_run32 0 0 0 5 (99572289266459) true).map Grid.toRows)
private def box30328_7_gram29_right : Option (Grid 12) := box30328_7_gram29_rightRows.map Grid.ofRows
private theorem box30328_7_gram29_right_eq : splitChild? row30328Orientation.signs box30328_7_gram29_run32 0 0 0 5 (99572289266459) true = box30328_7_gram29_right := by decide +kernel

private def box30328_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram29_left.bind (run row30328Orientation.signs 19 0x917671a5768591846583856371635382987286726372815261528732763285326532a1322150))).map Grid.toRows)
private def box30328_7_gram30_run0 : Option (Grid 12) := box30328_7_gram30_run0Rows.map Grid.ofRows
private theorem box30328_7_gram30_run0_eq : (box30328_7_gram29_left.bind (run row30328Orientation.signs 19 0x917671a5768591846583856371635382987286726372815261528732763285326532a1322150)) = box30328_7_gram30_run0 := by decide +kernel

private theorem box30328_7_gram30_run : box30328_7_gram29_left.bind (run row30328Orientation.signs 19 0x917671a5768591846583856371635382987286726372815261528732763285326532a1322150) = box30328_7_gram30_run0 :=
  box30328_7_gram30_run0_eq

def box30328_7_gram30 : Tree 12 := .close 19 0x917671a5768591846583856371635382987286726372815261528732763285326532a1322150
private theorem box30328_7_gram30_checked : box30328_7_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram30_run (by decide +kernel)

private def box30328_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram29_right.bind (run row30328Orientation.signs 6 0x807387628052763282508520))).map Grid.toRows)
private def box30328_7_gram31_run0 : Option (Grid 12) := box30328_7_gram31_run0Rows.map Grid.ofRows
private theorem box30328_7_gram31_run0_eq : (box30328_7_gram29_right.bind (run row30328Orientation.signs 6 0x807387628052763282508520)) = box30328_7_gram31_run0 := by decide +kernel

private theorem box30328_7_gram31_run : box30328_7_gram29_right.bind (run row30328Orientation.signs 6 0x807387628052763282508520) = box30328_7_gram31_run0 :=
  box30328_7_gram31_run0_eq

def box30328_7_gram31 : Tree 12 := .close 6 0x807387628052763282508520
private theorem box30328_7_gram31_checked : box30328_7_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram31_run (by decide +kernel)

def box30328_7_gram29 : Tree 12 := .split 60 0x63b882b680b6608565838073876286b08650805397a28032603265b0a2538253a372637260725320321072b5315082305320b210321053b731b7b07365b27130b310b21031b771a5b073b3a0a120a372a0723270712072b5b052b210b073b3a092a6b073b3a2a3723270721071a5b052a051a1b5b2a5ba75 0 5 (99572289266459) box30328_7_gram30 box30328_7_gram31
private theorem box30328_7_gram29_checked : box30328_7_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram29_run box30328_7_gram29_left_eq box30328_7_gram29_right_eq box30328_7_gram30_checked box30328_7_gram31_checked

private def box30328_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram28_right.bind (run row30328Orientation.signs 32 0xb275b26565838653637265b053207210321053b731b772b571a5a175b0736072b352b052217053207120b2107210321053b731b772b571a5b073b3a2a372a172b27132707120721072b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_7_gram32_run0 : Option (Grid 12) := box30328_7_gram32_run0Rows.map Grid.ofRows
private theorem box30328_7_gram32_run0_eq : (box30328_7_gram28_right.bind (run row30328Orientation.signs 32 0xb275b26565838653637265b053207210321053b731b772b571a5a175b0736072b352b052217053207120b2107210321053b731b772b571a5b073b3a2a372a172b27132707120721072b5b2a571a5ba75a120)) = box30328_7_gram32_run0 := by decide +kernel

private def box30328_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram32_run0.bind (run row30328Orientation.signs 9 0xb275b26565838653637265b0532072103210))).map Grid.toRows)
private def box30328_7_gram32_run32 : Option (Grid 12) := box30328_7_gram32_run32Rows.map Grid.ofRows
private theorem box30328_7_gram32_run32_eq : (box30328_7_gram32_run0.bind (run row30328Orientation.signs 9 0xb275b26565838653637265b0532072103210)) = box30328_7_gram32_run32 := by decide +kernel

private theorem box30328_7_gram32_run : box30328_7_gram28_right.bind (run row30328Orientation.signs 41 0xb275b26565838653637265b053207210321053b731b772b571a5a175b0736072b352b052217053207120b2107210321053b731b772b571a5b073b3a2a372a172b27132707120721072b5b2a571a5ba75a120) = box30328_7_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xb275b26565838653637265b053207210321053b731b772b571a5a175b0736072b352b052217053207120b2107210321053b731b772b571a5b073b3a2a372a172b27132707120721072b5b2a571a5ba75a120 box30328_7_gram32_run0_eq (box30328_7_gram32_run32_eq)

def box30328_7_gram32 : Tree 12 := .close 41 0xb275b26565838653637265b053207210321053b731b772b571a5a175b0736072b352b052217053207120b2107210321053b731b772b571a5b073b3a2a372a172b27132707120721072b5b2a571a5ba75a120
private theorem box30328_7_gram32_checked : box30328_7_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram32_run (by decide +kernel)

def box30328_7_gram28 : Tree 12 := .split 23 0xa07272a0a051a120a07272a0a051a120a07272a0a051a120a07272a0a072a05172a0a120a07272a08073a0727230 5 7 (-182710436419843) box30328_7_gram29 box30328_7_gram32
private theorem box30328_7_gram28_checked : box30328_7_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram28_run box30328_7_gram28_left_eq box30328_7_gram28_right_eq box30328_7_gram29_checked box30328_7_gram32_checked

def box30328_7_gram24 : Tree 12 := .split 5 0x3120a0b5b052a0512150 0 7 (87828585099816) box30328_7_gram25 box30328_7_gram28
private theorem box30328_7_gram24_checked : box30328_7_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram24_run box30328_7_gram24_left_eq box30328_7_gram24_right_eq box30328_7_gram25_checked box30328_7_gram28_checked

def box30328_7_gram18 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (87828585099816) box30328_7_gram19 box30328_7_gram24
private theorem box30328_7_gram18_checked : box30328_7_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram18_run box30328_7_gram18_left_eq box30328_7_gram18_right_eq box30328_7_gram19_checked box30328_7_gram24_checked

private def box30328_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_7_gram33_run0 : Option (Grid 12) := box30328_7_gram33_run0Rows.map Grid.ofRows
private theorem box30328_7_gram33_run0_eq : (box30328_7_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_7_gram33_run0 := by decide +kernel

private theorem box30328_7_gram33_run : box30328_7_gram17_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_7_gram33_run0 :=
  box30328_7_gram33_run0_eq

private def box30328_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram33_run0 0 0 0 5 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram33_left : Option (Grid 12) := box30328_7_gram33_leftRows.map Grid.ofRows
private theorem box30328_7_gram33_left_eq : splitChild? row30328Orientation.signs box30328_7_gram33_run0 0 0 0 5 (87828585099816) false = box30328_7_gram33_left := by decide +kernel

private def box30328_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram33_run0 0 0 0 5 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram33_right : Option (Grid 12) := box30328_7_gram33_rightRows.map Grid.ofRows
private theorem box30328_7_gram33_right_eq : splitChild? row30328Orientation.signs box30328_7_gram33_run0 0 0 0 5 (87828585099816) true = box30328_7_gram33_right := by decide +kernel

private def box30328_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150))).map Grid.toRows)
private def box30328_7_gram34_run0 : Option (Grid 12) := box30328_7_gram34_run0Rows.map Grid.ofRows
private theorem box30328_7_gram34_run0_eq : (box30328_7_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150)) = box30328_7_gram34_run0 := by decide +kernel

private theorem box30328_7_gram34_run : box30328_7_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150) = box30328_7_gram34_run0 :=
  box30328_7_gram34_run0_eq

private def box30328_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram34_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram34_left : Option (Grid 12) := box30328_7_gram34_leftRows.map Grid.ofRows
private theorem box30328_7_gram34_left_eq : splitChild? row30328Orientation.signs box30328_7_gram34_run0 0 0 0 7 (87828585099816) false = box30328_7_gram34_left := by decide +kernel

private def box30328_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram34_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram34_right : Option (Grid 12) := box30328_7_gram34_rightRows.map Grid.ofRows
private theorem box30328_7_gram34_right_eq : splitChild? row30328Orientation.signs box30328_7_gram34_run0 0 0 0 7 (87828585099816) true = box30328_7_gram34_right := by decide +kernel

private def box30328_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0))).map Grid.toRows)
private def box30328_7_gram35_run0 : Option (Grid 12) := box30328_7_gram35_run0Rows.map Grid.ofRows
private theorem box30328_7_gram35_run0_eq : (box30328_7_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0)) = box30328_7_gram35_run0 := by decide +kernel

private theorem box30328_7_gram35_run : box30328_7_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0) = box30328_7_gram35_run0 :=
  box30328_7_gram35_run0_eq

def box30328_7_gram35 : Tree 12 := .close 4 0x75a0a0b7a07272a0
private theorem box30328_7_gram35_checked : box30328_7_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram35_run (by decide +kernel)

private def box30328_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram34_right.bind (run row30328Orientation.signs 19 0x75a0a076a6b560756052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230))).map Grid.toRows)
private def box30328_7_gram36_run0 : Option (Grid 12) := box30328_7_gram36_run0Rows.map Grid.ofRows
private theorem box30328_7_gram36_run0_eq : (box30328_7_gram34_right.bind (run row30328Orientation.signs 19 0x75a0a076a6b560756052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230)) = box30328_7_gram36_run0 := by decide +kernel

private theorem box30328_7_gram36_run : box30328_7_gram34_right.bind (run row30328Orientation.signs 19 0x75a0a076a6b560756052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230) = box30328_7_gram36_run0 :=
  box30328_7_gram36_run0_eq

def box30328_7_gram36 : Tree 12 := .close 19 0x75a0a076a6b560756052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230
private theorem box30328_7_gram36_checked : box30328_7_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram36_run (by decide +kernel)

def box30328_7_gram34 : Tree 12 := .split 7 0x72b5b210b0a7a0b5a052b0512150 0 7 (87828585099816) box30328_7_gram35 box30328_7_gram36
private theorem box30328_7_gram34_checked : box30328_7_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram34_run box30328_7_gram34_left_eq box30328_7_gram34_right_eq box30328_7_gram35_checked box30328_7_gram36_checked

private def box30328_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram33_right.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_7_gram37_run0 : Option (Grid 12) := box30328_7_gram37_run0Rows.map Grid.ofRows
private theorem box30328_7_gram37_run0_eq : (box30328_7_gram33_right.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_7_gram37_run0 := by decide +kernel

private theorem box30328_7_gram37_run : box30328_7_gram33_right.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_7_gram37_run0 :=
  box30328_7_gram37_run0_eq

private def box30328_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram37_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram37_left : Option (Grid 12) := box30328_7_gram37_leftRows.map Grid.ofRows
private theorem box30328_7_gram37_left_eq : splitChild? row30328Orientation.signs box30328_7_gram37_run0 0 0 0 7 (87828585099816) false = box30328_7_gram37_left := by decide +kernel

private def box30328_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram37_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram37_right : Option (Grid 12) := box30328_7_gram37_rightRows.map Grid.ofRows
private theorem box30328_7_gram37_right_eq : splitChild? row30328Orientation.signs box30328_7_gram37_run0 0 0 0 7 (87828585099816) true = box30328_7_gram37_right := by decide +kernel

private def box30328_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram37_left.bind (run row30328Orientation.signs 5 0x72b5b210b052b210b0a7))).map Grid.toRows)
private def box30328_7_gram38_run0 : Option (Grid 12) := box30328_7_gram38_run0Rows.map Grid.ofRows
private theorem box30328_7_gram38_run0_eq : (box30328_7_gram37_left.bind (run row30328Orientation.signs 5 0x72b5b210b052b210b0a7)) = box30328_7_gram38_run0 := by decide +kernel

private theorem box30328_7_gram38_run : box30328_7_gram37_left.bind (run row30328Orientation.signs 5 0x72b5b210b052b210b0a7) = box30328_7_gram38_run0 :=
  box30328_7_gram38_run0_eq

private def box30328_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram38_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram38_left : Option (Grid 12) := box30328_7_gram38_leftRows.map Grid.ofRows
private theorem box30328_7_gram38_left_eq : splitChild? row30328Orientation.signs box30328_7_gram38_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram38_left := by decide +kernel

private def box30328_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram38_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram38_right : Option (Grid 12) := box30328_7_gram38_rightRows.map Grid.ofRows
private theorem box30328_7_gram38_right_eq : splitChild? row30328Orientation.signs box30328_7_gram38_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram38_right := by decide +kernel

private def box30328_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram38_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a120a0b7b0a772b5b2a5ba75a0727250))).map Grid.toRows)
private def box30328_7_gram39_run0 : Option (Grid 12) := box30328_7_gram39_run0Rows.map Grid.ofRows
private theorem box30328_7_gram39_run0_eq : (box30328_7_gram38_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a120a0b7b0a772b5b2a5ba75a0727250)) = box30328_7_gram39_run0 := by decide +kernel

private theorem box30328_7_gram39_run : box30328_7_gram38_left.bind (run row30328Orientation.signs 12 0xa072a05172a07250a120a0b7b0a772b5b2a5ba75a0727250) = box30328_7_gram39_run0 :=
  box30328_7_gram39_run0_eq

def box30328_7_gram39 : Tree 12 := .close 12 0xa072a05172a07250a120a0b7b0a772b5b2a5ba75a0727250
private theorem box30328_7_gram39_checked : box30328_7_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram39_run (by decide +kernel)

private def box30328_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram38_right.bind (run row30328Orientation.signs 11 0xa0727251a05172a07150a1207120a0b772b5a0b5ba75))).map Grid.toRows)
private def box30328_7_gram40_run0 : Option (Grid 12) := box30328_7_gram40_run0Rows.map Grid.ofRows
private theorem box30328_7_gram40_run0_eq : (box30328_7_gram38_right.bind (run row30328Orientation.signs 11 0xa0727251a05172a07150a1207120a0b772b5a0b5ba75)) = box30328_7_gram40_run0 := by decide +kernel

private theorem box30328_7_gram40_run : box30328_7_gram38_right.bind (run row30328Orientation.signs 11 0xa0727251a05172a07150a1207120a0b772b5a0b5ba75) = box30328_7_gram40_run0 :=
  box30328_7_gram40_run0_eq

def box30328_7_gram40 : Tree 12 := .close 11 0xa0727251a05172a07150a1207120a0b772b5a0b5ba75
private theorem box30328_7_gram40_checked : box30328_7_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram40_run (by decide +kernel)

def box30328_7_gram38 : Tree 12 := .split 5 0x72b5b210b052b210b0a7 5 7 (-137600055727039) box30328_7_gram39 box30328_7_gram40
private theorem box30328_7_gram38_checked : box30328_7_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram38_run box30328_7_gram38_left_eq box30328_7_gram38_right_eq box30328_7_gram39_checked box30328_7_gram40_checked

private def box30328_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram37_right.bind (run row30328Orientation.signs 24 0x7251725071507120721072b571a5a120b210a0b7b0a7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230))).map Grid.toRows)
private def box30328_7_gram41_run0 : Option (Grid 12) := box30328_7_gram41_run0Rows.map Grid.ofRows
private theorem box30328_7_gram41_run0_eq : (box30328_7_gram37_right.bind (run row30328Orientation.signs 24 0x7251725071507120721072b571a5a120b210a0b7b0a7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230)) = box30328_7_gram41_run0 := by decide +kernel

private theorem box30328_7_gram41_run : box30328_7_gram37_right.bind (run row30328Orientation.signs 24 0x7251725071507120721072b571a5a120b210a0b7b0a7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230) = box30328_7_gram41_run0 :=
  box30328_7_gram41_run0_eq

def box30328_7_gram41 : Tree 12 := .close 24 0x7251725071507120721072b571a5a120b210a0b7b0a7a072b052a05172a0b210a1b7b0a771a5a051a1b7712072507230
private theorem box30328_7_gram41_checked : box30328_7_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram41_run (by decide +kernel)

def box30328_7_gram37 : Tree 12 := .split 2 0xa0512150 0 7 (87828585099816) box30328_7_gram38 box30328_7_gram41
private theorem box30328_7_gram37_checked : box30328_7_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram37_run box30328_7_gram37_left_eq box30328_7_gram37_right_eq box30328_7_gram38_checked box30328_7_gram41_checked

def box30328_7_gram33 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (87828585099816) box30328_7_gram34 box30328_7_gram37
private theorem box30328_7_gram33_checked : box30328_7_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram33_run box30328_7_gram33_left_eq box30328_7_gram33_right_eq box30328_7_gram34_checked box30328_7_gram37_checked

def box30328_7_gram17 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram18 box30328_7_gram33
private theorem box30328_7_gram17_checked : box30328_7_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram17_run box30328_7_gram17_left_eq box30328_7_gram17_right_eq box30328_7_gram18_checked box30328_7_gram33_checked

def box30328_7_gram13 : Tree 12 := .split 1 0x2150 0 7 (64341176766531) box30328_7_gram14 box30328_7_gram17
private theorem box30328_7_gram13_checked : box30328_7_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram13_run box30328_7_gram13_left_eq box30328_7_gram13_right_eq box30328_7_gram14_checked box30328_7_gram17_checked

def box30328_7_gram3 : Tree 12 := .split 0 0x0 0 5 (64341176766531) box30328_7_gram4 box30328_7_gram13
private theorem box30328_7_gram3_checked : box30328_7_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram3_run box30328_7_gram3_left_eq box30328_7_gram3_right_eq box30328_7_gram4_checked box30328_7_gram13_checked

private def box30328_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram2_right.bind (run row30328Orientation.signs 5 0x8075607565b765a787b5))).map Grid.toRows)
private def box30328_7_gram42_run0 : Option (Grid 12) := box30328_7_gram42_run0Rows.map Grid.ofRows
private theorem box30328_7_gram42_run0_eq : (box30328_7_gram2_right.bind (run row30328Orientation.signs 5 0x8075607565b765a787b5)) = box30328_7_gram42_run0 := by decide +kernel

private theorem box30328_7_gram42_run : box30328_7_gram2_right.bind (run row30328Orientation.signs 5 0x8075607565b765a787b5) = box30328_7_gram42_run0 :=
  box30328_7_gram42_run0_eq

private def box30328_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram42_run0 0 0 0 5 (64341176766531) false).map Grid.toRows)
private def box30328_7_gram42_left : Option (Grid 12) := box30328_7_gram42_leftRows.map Grid.ofRows
private theorem box30328_7_gram42_left_eq : splitChild? row30328Orientation.signs box30328_7_gram42_run0 0 0 0 5 (64341176766531) false = box30328_7_gram42_left := by decide +kernel

private def box30328_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram42_run0 0 0 0 5 (64341176766531) true).map Grid.toRows)
private def box30328_7_gram42_right : Option (Grid 12) := box30328_7_gram42_rightRows.map Grid.ofRows
private theorem box30328_7_gram42_right_eq : splitChild? row30328Orientation.signs box30328_7_gram42_run0 0 0 0 5 (64341176766531) true = box30328_7_gram42_right := by decide +kernel

private def box30328_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150))).map Grid.toRows)
private def box30328_7_gram43_run0 : Option (Grid 12) := box30328_7_gram43_run0Rows.map Grid.ofRows
private theorem box30328_7_gram43_run0_eq : (box30328_7_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150)) = box30328_7_gram43_run0 := by decide +kernel

private theorem box30328_7_gram43_run : box30328_7_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150) = box30328_7_gram43_run0 :=
  box30328_7_gram43_run0_eq

def box30328_7_gram43 : Tree 12 := .close 7 0x7065708360525021657087502150
private theorem box30328_7_gram43_checked : box30328_7_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram43_run (by decide +kernel)

private def box30328_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram42_right.bind (run row30328Orientation.signs 5 0x76506520507660526520))).map Grid.toRows)
private def box30328_7_gram44_run0 : Option (Grid 12) := box30328_7_gram44_run0Rows.map Grid.ofRows
private theorem box30328_7_gram44_run0_eq : (box30328_7_gram42_right.bind (run row30328Orientation.signs 5 0x76506520507660526520)) = box30328_7_gram44_run0 := by decide +kernel

private theorem box30328_7_gram44_run : box30328_7_gram42_right.bind (run row30328Orientation.signs 5 0x76506520507660526520) = box30328_7_gram44_run0 :=
  box30328_7_gram44_run0_eq

def box30328_7_gram44 : Tree 12 := .close 5 0x76506520507660526520
private theorem box30328_7_gram44_checked : box30328_7_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram44_run (by decide +kernel)

def box30328_7_gram42 : Tree 12 := .split 5 0x8075607565b765a787b5 0 5 (64341176766531) box30328_7_gram43 box30328_7_gram44
private theorem box30328_7_gram42_checked : box30328_7_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram42_run box30328_7_gram42_left_eq box30328_7_gram42_right_eq box30328_7_gram43_checked box30328_7_gram44_checked

def box30328_7_gram2 : Tree 12 := .split 0 0x0 5 7 (-115044865380636) box30328_7_gram3 box30328_7_gram42
theorem box30328_7_gram2_checked : box30328_7_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram2_run box30328_7_gram2_left_eq box30328_7_gram2_right_eq box30328_7_gram3_checked box30328_7_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
