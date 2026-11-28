module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_8_gram2_run : box30328_8_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram1_left

private def box30328_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram1_left 0 0 5 7 (-115623976489496) false).map Grid.toRows)
private def box30328_8_gram2_left : Option (Grid 12) := box30328_8_gram2_leftRows.map Grid.ofRows
private theorem box30328_8_gram2_left_eq : splitChild? row30328Orientation.signs box30328_8_gram1_left 0 0 5 7 (-115623976489496) false = box30328_8_gram2_left := by decide +kernel

private def box30328_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram1_left 0 0 5 7 (-115623976489496) true).map Grid.toRows)
private def box30328_8_gram2_right : Option (Grid 12) := box30328_8_gram2_rightRows.map Grid.ofRows
private theorem box30328_8_gram2_right_eq : splitChild? row30328Orientation.signs box30328_8_gram1_left 0 0 5 7 (-115623976489496) true = box30328_8_gram2_right := by decide +kernel

private theorem box30328_8_gram3_run : box30328_8_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram2_left

private def box30328_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram2_left 0 0 0 5 (64791291125860) false).map Grid.toRows)
private def box30328_8_gram3_left : Option (Grid 12) := box30328_8_gram3_leftRows.map Grid.ofRows
private theorem box30328_8_gram3_left_eq : splitChild? row30328Orientation.signs box30328_8_gram2_left 0 0 0 5 (64791291125860) false = box30328_8_gram3_left := by decide +kernel

private def box30328_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram2_left 0 0 0 5 (64791291125860) true).map Grid.toRows)
private def box30328_8_gram3_right : Option (Grid 12) := box30328_8_gram3_rightRows.map Grid.ofRows
private theorem box30328_8_gram3_right_eq : splitChild? row30328Orientation.signs box30328_8_gram2_left 0 0 0 5 (64791291125860) true = box30328_8_gram3_right := by decide +kernel

private def box30328_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150))).map Grid.toRows)
private def box30328_8_gram4_run0 : Option (Grid 12) := box30328_8_gram4_run0Rows.map Grid.ofRows
private theorem box30328_8_gram4_run0_eq : (box30328_8_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150)) = box30328_8_gram4_run0 := by decide +kernel

private theorem box30328_8_gram4_run : box30328_8_gram3_left.bind (run row30328Orientation.signs 9 0x502121505021215050212150b05150212150) = box30328_8_gram4_run0 :=
  box30328_8_gram4_run0_eq

private def box30328_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram4_run0 0 0 0 7 (64791291125860) false).map Grid.toRows)
private def box30328_8_gram4_left : Option (Grid 12) := box30328_8_gram4_leftRows.map Grid.ofRows
private theorem box30328_8_gram4_left_eq : splitChild? row30328Orientation.signs box30328_8_gram4_run0 0 0 0 7 (64791291125860) false = box30328_8_gram4_left := by decide +kernel

private def box30328_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram4_run0 0 0 0 7 (64791291125860) true).map Grid.toRows)
private def box30328_8_gram4_right : Option (Grid 12) := box30328_8_gram4_rightRows.map Grid.ofRows
private theorem box30328_8_gram4_right_eq : splitChild? row30328Orientation.signs box30328_8_gram4_run0 0 0 0 7 (64791291125860) true = box30328_8_gram4_right := by decide +kernel

private def box30328_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram4_left.bind (run row30328Orientation.signs 9 0x50b7b0a770b550212150b0a7a05250212150))).map Grid.toRows)
private def box30328_8_gram5_run0 : Option (Grid 12) := box30328_8_gram5_run0Rows.map Grid.ofRows
private theorem box30328_8_gram5_run0_eq : (box30328_8_gram4_left.bind (run row30328Orientation.signs 9 0x50b7b0a770b550212150b0a7a05250212150)) = box30328_8_gram5_run0 := by decide +kernel

private theorem box30328_8_gram5_run : box30328_8_gram4_left.bind (run row30328Orientation.signs 9 0x50b7b0a770b550212150b0a7a05250212150) = box30328_8_gram5_run0 :=
  box30328_8_gram5_run0_eq

def box30328_8_gram5 : Tree 12 := .close 9 0x50b7b0a770b550212150b0a7a05250212150
private theorem box30328_8_gram5_checked : box30328_8_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram5_run (by decide +kernel)

private def box30328_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram4_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_8_gram6_run0 : Option (Grid 12) := box30328_8_gram6_run0Rows.map Grid.ofRows
private theorem box30328_8_gram6_run0_eq : (box30328_8_gram4_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_8_gram6_run0 := by decide +kernel

private theorem box30328_8_gram6_run : box30328_8_gram4_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_8_gram6_run0 :=
  box30328_8_gram6_run0_eq

private def box30328_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram6_run0 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram6_left : Option (Grid 12) := box30328_8_gram6_leftRows.map Grid.ofRows
private theorem box30328_8_gram6_left_eq : splitChild? row30328Orientation.signs box30328_8_gram6_run0 0 0 5 7 (-160537160604604) false = box30328_8_gram6_left := by decide +kernel

private def box30328_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram6_run0 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram6_right : Option (Grid 12) := box30328_8_gram6_rightRows.map Grid.ofRows
private theorem box30328_8_gram6_right_eq : splitChild? row30328Orientation.signs box30328_8_gram6_run0 0 0 5 7 (-160537160604604) true = box30328_8_gram6_right := by decide +kernel

private def box30328_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram7_run0 : Option (Grid 12) := box30328_8_gram7_run0Rows.map Grid.ofRows
private theorem box30328_8_gram7_run0_eq : (box30328_8_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_8_gram7_run0 := by decide +kernel

private theorem box30328_8_gram7_run : box30328_8_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_8_gram7_run0 :=
  box30328_8_gram7_run0_eq

private def box30328_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram7_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram7_left : Option (Grid 12) := box30328_8_gram7_leftRows.map Grid.ofRows
private theorem box30328_8_gram7_left_eq : splitChild? row30328Orientation.signs box30328_8_gram7_run0 0 0 0 7 (88234466724835) false = box30328_8_gram7_left := by decide +kernel

private def box30328_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram7_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram7_right : Option (Grid 12) := box30328_8_gram7_rightRows.map Grid.ofRows
private theorem box30328_8_gram7_right_eq : splitChild? row30328Orientation.signs box30328_8_gram7_run0 0 0 0 7 (88234466724835) true = box30328_8_gram7_right := by decide +kernel

private def box30328_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram7_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_8_gram8_run0 : Option (Grid 12) := box30328_8_gram8_run0Rows.map Grid.ofRows
private theorem box30328_8_gram8_run0_eq : (box30328_8_gram7_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_8_gram8_run0 := by decide +kernel

private theorem box30328_8_gram8_run : box30328_8_gram7_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_8_gram8_run0 :=
  box30328_8_gram8_run0_eq

def box30328_8_gram8 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_8_gram8_checked : box30328_8_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram8_run (by decide +kernel)

private def box30328_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram7_right.bind (run row30328Orientation.signs 17 0x217072507230721071a570a5a07275a07230a120712070a5a07272a0a07272507230))).map Grid.toRows)
private def box30328_8_gram9_run0 : Option (Grid 12) := box30328_8_gram9_run0Rows.map Grid.ofRows
private theorem box30328_8_gram9_run0_eq : (box30328_8_gram7_right.bind (run row30328Orientation.signs 17 0x217072507230721071a570a5a07275a07230a120712070a5a07272a0a07272507230)) = box30328_8_gram9_run0 := by decide +kernel

private theorem box30328_8_gram9_run : box30328_8_gram7_right.bind (run row30328Orientation.signs 17 0x217072507230721071a570a5a07275a07230a120712070a5a07272a0a07272507230) = box30328_8_gram9_run0 :=
  box30328_8_gram9_run0_eq

def box30328_8_gram9 : Tree 12 := .close 17 0x217072507230721071a570a5a07275a07230a120712070a5a07272a0a07272507230
private theorem box30328_8_gram9_checked : box30328_8_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram9_run (by decide +kernel)

def box30328_8_gram7 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (88234466724835) box30328_8_gram8 box30328_8_gram9
private theorem box30328_8_gram7_checked : box30328_8_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram7_run box30328_8_gram7_left_eq box30328_8_gram7_right_eq box30328_8_gram8_checked box30328_8_gram9_checked

private def box30328_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_8_gram10_run0 : Option (Grid 12) := box30328_8_gram10_run0Rows.map Grid.ofRows
private theorem box30328_8_gram10_run0_eq : (box30328_8_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_8_gram10_run0 := by decide +kernel

private theorem box30328_8_gram10_run : box30328_8_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_8_gram10_run0 :=
  box30328_8_gram10_run0_eq

def box30328_8_gram10 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_8_gram10_checked : box30328_8_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram10_run (by decide +kernel)

def box30328_8_gram6 : Tree 12 := .split 1 0xa052 5 7 (-160537160604604) box30328_8_gram7 box30328_8_gram10
private theorem box30328_8_gram6_checked : box30328_8_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram6_run box30328_8_gram6_left_eq box30328_8_gram6_right_eq box30328_8_gram7_checked box30328_8_gram10_checked

def box30328_8_gram4 : Tree 12 := .split 9 0x502121505021215050212150b05150212150 0 7 (64791291125860) box30328_8_gram5 box30328_8_gram6
private theorem box30328_8_gram4_checked : box30328_8_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram4_run box30328_8_gram4_left_eq box30328_8_gram4_right_eq box30328_8_gram5_checked box30328_8_gram6_checked

private theorem box30328_8_gram11_run : box30328_8_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram3_right

private def box30328_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram3_right 0 0 0 7 (64791291125860) false).map Grid.toRows)
private def box30328_8_gram11_left : Option (Grid 12) := box30328_8_gram11_leftRows.map Grid.ofRows
private theorem box30328_8_gram11_left_eq : splitChild? row30328Orientation.signs box30328_8_gram3_right 0 0 0 7 (64791291125860) false = box30328_8_gram11_left := by decide +kernel

private def box30328_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram3_right 0 0 0 7 (64791291125860) true).map Grid.toRows)
private def box30328_8_gram11_right : Option (Grid 12) := box30328_8_gram11_rightRows.map Grid.ofRows
private theorem box30328_8_gram11_right_eq : splitChild? row30328Orientation.signs box30328_8_gram3_right 0 0 0 7 (64791291125860) true = box30328_8_gram11_right := by decide +kernel

private def box30328_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram11_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_8_gram12_run0 : Option (Grid 12) := box30328_8_gram12_run0Rows.map Grid.ofRows
private theorem box30328_8_gram12_run0_eq : (box30328_8_gram11_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_8_gram12_run0 := by decide +kernel

private theorem box30328_8_gram12_run : box30328_8_gram11_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_8_gram12_run0 :=
  box30328_8_gram12_run0_eq

private def box30328_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram12_run0 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram12_left : Option (Grid 12) := box30328_8_gram12_leftRows.map Grid.ofRows
private theorem box30328_8_gram12_left_eq : splitChild? row30328Orientation.signs box30328_8_gram12_run0 0 0 5 7 (-160537160604604) false = box30328_8_gram12_left := by decide +kernel

private def box30328_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram12_run0 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram12_right : Option (Grid 12) := box30328_8_gram12_rightRows.map Grid.ofRows
private theorem box30328_8_gram12_right_eq : splitChild? row30328Orientation.signs box30328_8_gram12_run0 0 0 5 7 (-160537160604604) true = box30328_8_gram12_right := by decide +kernel

private def box30328_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram12_left.bind (run row30328Orientation.signs 20 0xa075a07275a050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_8_gram13_run0 : Option (Grid 12) := box30328_8_gram13_run0Rows.map Grid.ofRows
private theorem box30328_8_gram13_run0_eq : (box30328_8_gram12_left.bind (run row30328Orientation.signs 20 0xa075a07275a050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75)) = box30328_8_gram13_run0 := by decide +kernel

private theorem box30328_8_gram13_run : box30328_8_gram12_left.bind (run row30328Orientation.signs 20 0xa075a07275a050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75) = box30328_8_gram13_run0 :=
  box30328_8_gram13_run0_eq

def box30328_8_gram13 : Tree 12 := .close 20 0xa075a07275a050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_8_gram13_checked : box30328_8_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram13_run (by decide +kernel)

private def box30328_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_8_gram14_run0 : Option (Grid 12) := box30328_8_gram14_run0Rows.map Grid.ofRows
private theorem box30328_8_gram14_run0_eq : (box30328_8_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75)) = box30328_8_gram14_run0 := by decide +kernel

private theorem box30328_8_gram14_run : box30328_8_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75) = box30328_8_gram14_run0 :=
  box30328_8_gram14_run0_eq

def box30328_8_gram14 : Tree 12 := .close 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75
private theorem box30328_8_gram14_checked : box30328_8_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram14_run (by decide +kernel)

def box30328_8_gram12 : Tree 12 := .split 1 0xb073 5 7 (-160537160604604) box30328_8_gram13 box30328_8_gram14
private theorem box30328_8_gram12_checked : box30328_8_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram12_run box30328_8_gram12_left_eq box30328_8_gram12_right_eq box30328_8_gram13_checked box30328_8_gram14_checked

private def box30328_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_8_gram15_run0 : Option (Grid 12) := box30328_8_gram15_run0Rows.map Grid.ofRows
private theorem box30328_8_gram15_run0_eq : (box30328_8_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_8_gram15_run0 := by decide +kernel

private theorem box30328_8_gram15_run : box30328_8_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_8_gram15_run0 :=
  box30328_8_gram15_run0_eq

private def box30328_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram15_run0 0 0 5 7 (-160537160604604) false).map Grid.toRows)
private def box30328_8_gram15_left : Option (Grid 12) := box30328_8_gram15_leftRows.map Grid.ofRows
private theorem box30328_8_gram15_left_eq : splitChild? row30328Orientation.signs box30328_8_gram15_run0 0 0 5 7 (-160537160604604) false = box30328_8_gram15_left := by decide +kernel

private def box30328_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram15_run0 0 0 5 7 (-160537160604604) true).map Grid.toRows)
private def box30328_8_gram15_right : Option (Grid 12) := box30328_8_gram15_rightRows.map Grid.ofRows
private theorem box30328_8_gram15_right_eq : splitChild? row30328Orientation.signs box30328_8_gram15_run0 0 0 5 7 (-160537160604604) true = box30328_8_gram15_right := by decide +kernel

private def box30328_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram16_run0 : Option (Grid 12) := box30328_8_gram16_run0Rows.map Grid.ofRows
private theorem box30328_8_gram16_run0_eq : (box30328_8_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_8_gram16_run0 := by decide +kernel

private theorem box30328_8_gram16_run : box30328_8_gram15_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_8_gram16_run0 :=
  box30328_8_gram16_run0_eq

private def box30328_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram16_run0 0 0 0 5 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram16_left : Option (Grid 12) := box30328_8_gram16_leftRows.map Grid.ofRows
private theorem box30328_8_gram16_left_eq : splitChild? row30328Orientation.signs box30328_8_gram16_run0 0 0 0 5 (88234466724835) false = box30328_8_gram16_left := by decide +kernel

private def box30328_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram16_run0 0 0 0 5 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram16_right : Option (Grid 12) := box30328_8_gram16_rightRows.map Grid.ofRows
private theorem box30328_8_gram16_right_eq : splitChild? row30328Orientation.signs box30328_8_gram16_run0 0 0 0 5 (88234466724835) true = box30328_8_gram16_right := by decide +kernel

private def box30328_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram16_left.bind (run row30328Orientation.signs 2 0xa0512150))).map Grid.toRows)
private def box30328_8_gram17_run0 : Option (Grid 12) := box30328_8_gram17_run0Rows.map Grid.ofRows
private theorem box30328_8_gram17_run0_eq : (box30328_8_gram16_left.bind (run row30328Orientation.signs 2 0xa0512150)) = box30328_8_gram17_run0 := by decide +kernel

private theorem box30328_8_gram17_run : box30328_8_gram16_left.bind (run row30328Orientation.signs 2 0xa0512150) = box30328_8_gram17_run0 :=
  box30328_8_gram17_run0_eq

private def box30328_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram17_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram17_left : Option (Grid 12) := box30328_8_gram17_leftRows.map Grid.ofRows
private theorem box30328_8_gram17_left_eq : splitChild? row30328Orientation.signs box30328_8_gram17_run0 0 0 0 7 (88234466724835) false = box30328_8_gram17_left := by decide +kernel

private def box30328_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram17_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram17_right : Option (Grid 12) := box30328_8_gram17_rightRows.map Grid.ofRows
private theorem box30328_8_gram17_right_eq : splitChild? row30328Orientation.signs box30328_8_gram17_run0 0 0 0 7 (88234466724835) true = box30328_8_gram17_right := by decide +kernel

private def box30328_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram17_left.bind (run row30328Orientation.signs 3 0xa07272a0a072))).map Grid.toRows)
private def box30328_8_gram18_run0 : Option (Grid 12) := box30328_8_gram18_run0Rows.map Grid.ofRows
private theorem box30328_8_gram18_run0_eq : (box30328_8_gram17_left.bind (run row30328Orientation.signs 3 0xa07272a0a072)) = box30328_8_gram18_run0 := by decide +kernel

private theorem box30328_8_gram18_run : box30328_8_gram17_left.bind (run row30328Orientation.signs 3 0xa07272a0a072) = box30328_8_gram18_run0 :=
  box30328_8_gram18_run0_eq

private def box30328_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram18_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram18_left : Option (Grid 12) := box30328_8_gram18_leftRows.map Grid.ofRows
private theorem box30328_8_gram18_left_eq : splitChild? row30328Orientation.signs box30328_8_gram18_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram18_left := by decide +kernel

private def box30328_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram18_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram18_right : Option (Grid 12) := box30328_8_gram18_rightRows.map Grid.ofRows
private theorem box30328_8_gram18_right_eq : splitChild? row30328Orientation.signs box30328_8_gram18_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram18_right := by decide +kernel

private def box30328_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram18_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram19_run0 : Option (Grid 12) := box30328_8_gram19_run0Rows.map Grid.ofRows
private theorem box30328_8_gram19_run0_eq : (box30328_8_gram18_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75)) = box30328_8_gram19_run0 := by decide +kernel

private theorem box30328_8_gram19_run : box30328_8_gram18_left.bind (run row30328Orientation.signs 7 0xa075a072a05172b5a1b5b2a5ba75) = box30328_8_gram19_run0 :=
  box30328_8_gram19_run0_eq

def box30328_8_gram19 : Tree 12 := .close 7 0xa075a072a05172b5a1b5b2a5ba75
private theorem box30328_8_gram19_checked : box30328_8_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram19_run (by decide +kernel)

private def box30328_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram18_right.bind (run row30328Orientation.signs 2 0x70a5a075))).map Grid.toRows)
private def box30328_8_gram20_run0 : Option (Grid 12) := box30328_8_gram20_run0Rows.map Grid.ofRows
private theorem box30328_8_gram20_run0_eq : (box30328_8_gram18_right.bind (run row30328Orientation.signs 2 0x70a5a075)) = box30328_8_gram20_run0 := by decide +kernel

private theorem box30328_8_gram20_run : box30328_8_gram18_right.bind (run row30328Orientation.signs 2 0x70a5a075) = box30328_8_gram20_run0 :=
  box30328_8_gram20_run0_eq

def box30328_8_gram20 : Tree 12 := .close 2 0x70a5a075
private theorem box30328_8_gram20_checked : box30328_8_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram20_run (by decide +kernel)

def box30328_8_gram18 : Tree 12 := .split 3 0xa07272a0a072 5 7 (-182993752662158) box30328_8_gram19 box30328_8_gram20
private theorem box30328_8_gram18_checked : box30328_8_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram18_run box30328_8_gram18_left_eq box30328_8_gram18_right_eq box30328_8_gram19_checked box30328_8_gram20_checked

private def box30328_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram17_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_8_gram21_run0 : Option (Grid 12) := box30328_8_gram21_run0Rows.map Grid.ofRows
private theorem box30328_8_gram21_run0_eq : (box30328_8_gram17_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_8_gram21_run0 := by decide +kernel

private theorem box30328_8_gram21_run : box30328_8_gram17_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_8_gram21_run0 :=
  box30328_8_gram21_run0_eq

private def box30328_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram21_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram21_left : Option (Grid 12) := box30328_8_gram21_leftRows.map Grid.ofRows
private theorem box30328_8_gram21_left_eq : splitChild? row30328Orientation.signs box30328_8_gram21_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram21_left := by decide +kernel

private def box30328_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram21_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram21_right : Option (Grid 12) := box30328_8_gram21_rightRows.map Grid.ofRows
private theorem box30328_8_gram21_right_eq : splitChild? row30328Orientation.signs box30328_8_gram21_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram21_right := by decide +kernel

private def box30328_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram21_left.bind (run row30328Orientation.signs 32 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b25053207120b210321053b731b772b5b073a072b052b3a071203120b2107210b073b3a2a3726372a07274b132707120721071a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram22_run0 : Option (Grid 12) := box30328_8_gram22_run0Rows.map Grid.ofRows
private theorem box30328_8_gram22_run0_eq : (box30328_8_gram21_left.bind (run row30328Orientation.signs 32 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b25053207120b210321053b731b772b5b073a072b052b3a071203120b2107210b073b3a2a3726372a07274b132707120721071a5b052a051712072b5a1b5b2a5ba75)) = box30328_8_gram22_run0 := by decide +kernel

private def box30328_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram22_run0.bind (run row30328Orientation.signs 32 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b250))).map Grid.toRows)
private def box30328_8_gram22_run32 : Option (Grid 12) := box30328_8_gram22_run32Rows.map Grid.ofRows
private theorem box30328_8_gram22_run32_eq : (box30328_8_gram22_run0.bind (run row30328Orientation.signs 32 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b250)) = box30328_8_gram22_run32 := by decide +kernel

private def box30328_8_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram22_run32.bind (run row30328Orientation.signs 29 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a372))).map Grid.toRows)
private def box30328_8_gram22_run64 : Option (Grid 12) := box30328_8_gram22_run64Rows.map Grid.ofRows
private theorem box30328_8_gram22_run64_eq : (box30328_8_gram22_run32.bind (run row30328Orientation.signs 29 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a372)) = box30328_8_gram22_run64 := by decide +kernel

private theorem box30328_8_gram22_run : box30328_8_gram21_left.bind (run row30328Orientation.signs 93 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b25053207120b210321053b731b772b5b073a072b052b3a071203120b2107210b073b3a2a3726372a07274b132707120721071a5b052a051712072b5a1b5b2a5ba75) = box30328_8_gram22_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b25053207120b210321053b731b772b5b073a072b052b3a071203120b2107210b073b3a2a3726372a07274b132707120721071a5b052a051712072b5a1b5b2a5ba75 box30328_8_gram22_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b250 box30328_8_gram22_run32_eq (box30328_8_gram22_run64_eq))

def box30328_8_gram22 : Tree 12 := .close 93 0x814343a24382a3728152853242714231748082307230713021303120321043b872868276b37574834283807387538653a253825380537053a3728732653240313150823053207210321063b843b853b731b782b671a5a1b0b3706370865071303120b310321031b771a5b0738053b3a2a372a0726072a1b0b25053207120b210321053b731b772b5b073a072b052b3a071203120b2107210b073b3a2a3726372a07274b132707120721071a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_8_gram22_checked : box30328_8_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram22_run (by decide +kernel)

private def box30328_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram23_run0 : Option (Grid 12) := box30328_8_gram23_run0Rows.map Grid.ofRows
private theorem box30328_8_gram23_run0_eq : (box30328_8_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721071a5712072b5a1b5b2a5ba75)) = box30328_8_gram23_run0 := by decide +kernel

private theorem box30328_8_gram23_run : box30328_8_gram21_right.bind (run row30328Orientation.signs 15 0xb075b073b3a2a372b052b27132707120721071a5712072b5a1b5b2a5ba75) = box30328_8_gram23_run0 :=
  box30328_8_gram23_run0_eq

def box30328_8_gram23 : Tree 12 := .close 15 0xb075b073b3a2a372b052b27132707120721071a5712072b5a1b5b2a5ba75
private theorem box30328_8_gram23_checked : box30328_8_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram23_run (by decide +kernel)

def box30328_8_gram21 : Tree 12 := .split 2 0x80737230 5 7 (-182993752662158) box30328_8_gram22 box30328_8_gram23
private theorem box30328_8_gram21_checked : box30328_8_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram21_run box30328_8_gram21_left_eq box30328_8_gram21_right_eq box30328_8_gram22_checked box30328_8_gram23_checked

def box30328_8_gram17 : Tree 12 := .split 2 0xa0512150 0 7 (88234466724835) box30328_8_gram18 box30328_8_gram21
private theorem box30328_8_gram17_checked : box30328_8_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram17_run box30328_8_gram17_left_eq box30328_8_gram17_right_eq box30328_8_gram18_checked box30328_8_gram21_checked

private def box30328_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram16_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150))).map Grid.toRows)
private def box30328_8_gram24_run0 : Option (Grid 12) := box30328_8_gram24_run0Rows.map Grid.ofRows
private theorem box30328_8_gram24_run0_eq : (box30328_8_gram16_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150)) = box30328_8_gram24_run0 := by decide +kernel

private theorem box30328_8_gram24_run : box30328_8_gram16_right.bind (run row30328Orientation.signs 5 0x3120a0b5b052a0512150) = box30328_8_gram24_run0 :=
  box30328_8_gram24_run0_eq

private def box30328_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram24_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram24_left : Option (Grid 12) := box30328_8_gram24_leftRows.map Grid.ofRows
private theorem box30328_8_gram24_left_eq : splitChild? row30328Orientation.signs box30328_8_gram24_run0 0 0 0 7 (88234466724835) false = box30328_8_gram24_left := by decide +kernel

private def box30328_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram24_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram24_right : Option (Grid 12) := box30328_8_gram24_rightRows.map Grid.ofRows
private theorem box30328_8_gram24_right_eq : splitChild? row30328Orientation.signs box30328_8_gram24_run0 0 0 0 7 (88234466724835) true = box30328_8_gram24_right := by decide +kernel

private def box30328_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram24_left.bind (run row30328Orientation.signs 2 0x721072a0))).map Grid.toRows)
private def box30328_8_gram25_run0 : Option (Grid 12) := box30328_8_gram25_run0Rows.map Grid.ofRows
private theorem box30328_8_gram25_run0_eq : (box30328_8_gram24_left.bind (run row30328Orientation.signs 2 0x721072a0)) = box30328_8_gram25_run0 := by decide +kernel

private theorem box30328_8_gram25_run : box30328_8_gram24_left.bind (run row30328Orientation.signs 2 0x721072a0) = box30328_8_gram25_run0 :=
  box30328_8_gram25_run0_eq

private def box30328_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram25_run0 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram25_left : Option (Grid 12) := box30328_8_gram25_leftRows.map Grid.ofRows
private theorem box30328_8_gram25_left_eq : splitChild? row30328Orientation.signs box30328_8_gram25_run0 0 0 5 7 (-182993752662158) false = box30328_8_gram25_left := by decide +kernel

private def box30328_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram25_run0 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram25_right : Option (Grid 12) := box30328_8_gram25_rightRows.map Grid.ofRows
private theorem box30328_8_gram25_right_eq : splitChild? row30328Orientation.signs box30328_8_gram25_run0 0 0 5 7 (-182993752662158) true = box30328_8_gram25_right := by decide +kernel

private def box30328_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram25_left.bind (run row30328Orientation.signs 32 0x86535362635265323210638565838653637265b031702170215053207210321053b731b750b772b570b56072b052b271b071b3a02170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram26_run0 : Option (Grid 12) := box30328_8_gram26_run0Rows.map Grid.ofRows
private theorem box30328_8_gram26_run0_eq : (box30328_8_gram25_left.bind (run row30328Orientation.signs 32 0x86535362635265323210638565838653637265b031702170215053207210321053b731b750b772b570b56072b052b271b071b3a02170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75)) = box30328_8_gram26_run0 := by decide +kernel

private def box30328_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram26_run0.bind (run row30328Orientation.signs 12 0x86535362635265323210638565838653637265b031702170))).map Grid.toRows)
private def box30328_8_gram26_run32 : Option (Grid 12) := box30328_8_gram26_run32Rows.map Grid.ofRows
private theorem box30328_8_gram26_run32_eq : (box30328_8_gram26_run0.bind (run row30328Orientation.signs 12 0x86535362635265323210638565838653637265b031702170)) = box30328_8_gram26_run32 := by decide +kernel

private theorem box30328_8_gram26_run : box30328_8_gram25_left.bind (run row30328Orientation.signs 44 0x86535362635265323210638565838653637265b031702170215053207210321053b731b750b772b570b56072b052b271b071b3a02170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75) = box30328_8_gram26_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x86535362635265323210638565838653637265b031702170215053207210321053b731b750b772b570b56072b052b271b071b3a02170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75 box30328_8_gram26_run0_eq (box30328_8_gram26_run32_eq)

def box30328_8_gram26 : Tree 12 := .close 44 0x86535362635265323210638565838653637265b031702170215053207210321053b731b750b772b570b56072b052b271b071b3a02170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75
private theorem box30328_8_gram26_checked : box30328_8_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram26_run (by decide +kernel)

private def box30328_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075))).map Grid.toRows)
private def box30328_8_gram27_run0 : Option (Grid 12) := box30328_8_gram27_run0Rows.map Grid.ofRows
private theorem box30328_8_gram27_run0_eq : (box30328_8_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075)) = box30328_8_gram27_run0 := by decide +kernel

private theorem box30328_8_gram27_run : box30328_8_gram25_right.bind (run row30328Orientation.signs 7 0x20a772b5a0b5b2a5ba75b075a075) = box30328_8_gram27_run0 :=
  box30328_8_gram27_run0_eq

def box30328_8_gram27 : Tree 12 := .close 7 0x20a772b5a0b5b2a5ba75b075a075
private theorem box30328_8_gram27_checked : box30328_8_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram27_run (by decide +kernel)

def box30328_8_gram25 : Tree 12 := .split 2 0x721072a0 5 7 (-182993752662158) box30328_8_gram26 box30328_8_gram27
private theorem box30328_8_gram25_checked : box30328_8_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram25_run box30328_8_gram25_left_eq box30328_8_gram25_right_eq box30328_8_gram26_checked box30328_8_gram27_checked

private def box30328_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram24_right.bind (run row30328Orientation.signs 32 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a07272a08073a0727230))).map Grid.toRows)
private def box30328_8_gram28_run0 : Option (Grid 12) := box30328_8_gram28_run0Rows.map Grid.ofRows
private theorem box30328_8_gram28_run0_eq : (box30328_8_gram24_right.bind (run row30328Orientation.signs 32 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a07272a08073a0727230)) = box30328_8_gram28_run0 := by decide +kernel

private def box30328_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram28_run0.bind (run row30328Orientation.signs 3 0xa07272a0a072))).map Grid.toRows)
private def box30328_8_gram28_run32 : Option (Grid 12) := box30328_8_gram28_run32Rows.map Grid.ofRows
private theorem box30328_8_gram28_run32_eq : (box30328_8_gram28_run0.bind (run row30328Orientation.signs 3 0xa07272a0a072)) = box30328_8_gram28_run32 := by decide +kernel

private theorem box30328_8_gram28_run : box30328_8_gram24_right.bind (run row30328Orientation.signs 35 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a07272a08073a0727230) = box30328_8_gram28_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a07272a08073a0727230 box30328_8_gram28_run0_eq (box30328_8_gram28_run32_eq)

private def box30328_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram28_run32 0 0 5 7 (-182993752662158) false).map Grid.toRows)
private def box30328_8_gram28_left : Option (Grid 12) := box30328_8_gram28_leftRows.map Grid.ofRows
private theorem box30328_8_gram28_left_eq : splitChild? row30328Orientation.signs box30328_8_gram28_run32 0 0 5 7 (-182993752662158) false = box30328_8_gram28_left := by decide +kernel

private def box30328_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram28_run32 0 0 5 7 (-182993752662158) true).map Grid.toRows)
private def box30328_8_gram28_right : Option (Grid 12) := box30328_8_gram28_rightRows.map Grid.ofRows
private theorem box30328_8_gram28_right_eq : splitChild? row30328Orientation.signs box30328_8_gram28_run32 0 0 5 7 (-182993752662158) true = box30328_8_gram28_right := by decide +kernel

private def box30328_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram28_left.bind (run row30328Orientation.signs 32 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b071b0b3a072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a072a0b210b073b3a0b073b3a2a372a0723270721071a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram29_run0 : Option (Grid 12) := box30328_8_gram29_run0Rows.map Grid.ofRows
private theorem box30328_8_gram29_run0_eq : (box30328_8_gram28_left.bind (run row30328Orientation.signs 32 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b071b0b3a072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a072a0b210b073b3a0b073b3a2a372a0723270721071a5b052a051a1b5b2a5ba75)) = box30328_8_gram29_run0 := by decide +kernel

private def box30328_8_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram29_run0.bind (run row30328Orientation.signs 31 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b0))).map Grid.toRows)
private def box30328_8_gram29_run32 : Option (Grid 12) := box30328_8_gram29_run32Rows.map Grid.ofRows
private theorem box30328_8_gram29_run32_eq : (box30328_8_gram29_run0.bind (run row30328Orientation.signs 31 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b0)) = box30328_8_gram29_run32 := by decide +kernel

private theorem box30328_8_gram29_run : box30328_8_gram28_left.bind (run row30328Orientation.signs 63 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b071b0b3a072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a072a0b210b073b3a0b073b3a2a372a0723270721071a5b052a051a1b5b2a5ba75) = box30328_8_gram29_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b071b0b3a072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a072a0b210b073b3a0b073b3a2a372a0723270721071a5b052a051a1b5b2a5ba75 box30328_8_gram29_run0_eq (box30328_8_gram29_run32_eq)

private def box30328_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram29_run32 0 0 0 5 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram29_left : Option (Grid 12) := box30328_8_gram29_leftRows.map Grid.ofRows
private theorem box30328_8_gram29_left_eq : splitChild? row30328Orientation.signs box30328_8_gram29_run32 0 0 0 5 (99956054524322) false = box30328_8_gram29_left := by decide +kernel

private def box30328_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram29_run32 0 0 0 5 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram29_right : Option (Grid 12) := box30328_8_gram29_rightRows.map Grid.ofRows
private theorem box30328_8_gram29_right_eq : splitChild? row30328Orientation.signs box30328_8_gram29_run32 0 0 0 5 (99956054524322) true = box30328_8_gram29_right := by decide +kernel

private def box30328_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram29_left.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150))).map Grid.toRows)
private def box30328_8_gram30_run0 : Option (Grid 12) := box30328_8_gram30_run0Rows.map Grid.ofRows
private theorem box30328_8_gram30_run0_eq : (box30328_8_gram29_left.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150)) = box30328_8_gram30_run0 := by decide +kernel

private theorem box30328_8_gram30_run : box30328_8_gram29_left.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150) = box30328_8_gram30_run0 :=
  box30328_8_gram30_run0_eq

def box30328_8_gram30 : Tree 12 := .close 11 0x65836372763265325320321063b886b0865031502150
private theorem box30328_8_gram30_checked : box30328_8_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram30_run (by decide +kernel)

private def box30328_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram29_right.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150))).map Grid.toRows)
private def box30328_8_gram31_run0 : Option (Grid 12) := box30328_8_gram31_run0Rows.map Grid.ofRows
private theorem box30328_8_gram31_run0_eq : (box30328_8_gram29_right.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150)) = box30328_8_gram31_run0 := by decide +kernel

private theorem box30328_8_gram31_run : box30328_8_gram29_right.bind (run row30328Orientation.signs 11 0x65836372763265325320321063b886b0865031502150) = box30328_8_gram31_run0 :=
  box30328_8_gram31_run0_eq

def box30328_8_gram31 : Tree 12 := .close 11 0x65836372763265325320321063b886b0865031502150
private theorem box30328_8_gram31_checked : box30328_8_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram31_run (by decide +kernel)

def box30328_8_gram29 : Tree 12 := .split 63 0x805380526532603265b08253637253203210315082305320321053b731b772b5b07365b2b310b21031b771a5b073a1b071b0b31031b771a5b0736072a1b071b0b3a072b5b073a372a072b052b3a03270b21072b5b073a372a072b052b3a072a0b210b073b3a0b073b3a2a372a0723270721071a5b052a051a1b5b2a5ba75 0 5 (99956054524322) box30328_8_gram30 box30328_8_gram31
private theorem box30328_8_gram29_checked : box30328_8_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram29_run box30328_8_gram29_left_eq box30328_8_gram29_right_eq box30328_8_gram30_checked box30328_8_gram31_checked

private def box30328_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram28_right.bind (run row30328Orientation.signs 32 0x6583637286b065b086505320321053b7805365726072b071317021705320b3107210321053b731b772b571a5b3a0a1207120b21072b5b073b3a2a372a072b052b271a05132707120721072b5a1b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_8_gram32_run0 : Option (Grid 12) := box30328_8_gram32_run0Rows.map Grid.ofRows
private theorem box30328_8_gram32_run0_eq : (box30328_8_gram28_right.bind (run row30328Orientation.signs 32 0x6583637286b065b086505320321053b7805365726072b071317021705320b3107210321053b731b772b571a5b3a0a1207120b21072b5b073b3a2a372a072b052b271a05132707120721072b5a1b5b2a571a5ba75a120)) = box30328_8_gram32_run0 := by decide +kernel

private def box30328_8_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram32_run0.bind (run row30328Orientation.signs 11 0x6583637286b065b086505320321053b7805365726072))).map Grid.toRows)
private def box30328_8_gram32_run32 : Option (Grid 12) := box30328_8_gram32_run32Rows.map Grid.ofRows
private theorem box30328_8_gram32_run32_eq : (box30328_8_gram32_run0.bind (run row30328Orientation.signs 11 0x6583637286b065b086505320321053b7805365726072)) = box30328_8_gram32_run32 := by decide +kernel

private theorem box30328_8_gram32_run : box30328_8_gram28_right.bind (run row30328Orientation.signs 43 0x6583637286b065b086505320321053b7805365726072b071317021705320b3107210321053b731b772b571a5b3a0a1207120b21072b5b073b3a2a372a072b052b271a05132707120721072b5a1b5b2a571a5ba75a120) = box30328_8_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x6583637286b065b086505320321053b7805365726072b071317021705320b3107210321053b731b772b571a5b3a0a1207120b21072b5b073b3a2a372a072b052b271a05132707120721072b5a1b5b2a571a5ba75a120 box30328_8_gram32_run0_eq (box30328_8_gram32_run32_eq)

def box30328_8_gram32 : Tree 12 := .close 43 0x6583637286b065b086505320321053b7805365726072b071317021705320b3107210321053b731b772b571a5b3a0a1207120b21072b5b073b3a2a372a072b052b271a05132707120721072b5a1b5b2a571a5ba75a120
private theorem box30328_8_gram32_checked : box30328_8_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram32_run (by decide +kernel)

def box30328_8_gram28 : Tree 12 := .split 35 0xa07272a0a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a072a05172a0a120a072a05172a0a120a07272a08073a0727230 5 7 (-182993752662158) box30328_8_gram29 box30328_8_gram32
private theorem box30328_8_gram28_checked : box30328_8_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram28_run box30328_8_gram28_left_eq box30328_8_gram28_right_eq box30328_8_gram29_checked box30328_8_gram32_checked

def box30328_8_gram24 : Tree 12 := .split 5 0x3120a0b5b052a0512150 0 7 (88234466724835) box30328_8_gram25 box30328_8_gram28
private theorem box30328_8_gram24_checked : box30328_8_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram24_run box30328_8_gram24_left_eq box30328_8_gram24_right_eq box30328_8_gram25_checked box30328_8_gram28_checked

def box30328_8_gram16 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (88234466724835) box30328_8_gram17 box30328_8_gram24
private theorem box30328_8_gram16_checked : box30328_8_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram16_run box30328_8_gram16_left_eq box30328_8_gram16_right_eq box30328_8_gram17_checked box30328_8_gram24_checked

private def box30328_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_8_gram33_run0 : Option (Grid 12) := box30328_8_gram33_run0Rows.map Grid.ofRows
private theorem box30328_8_gram33_run0_eq : (box30328_8_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_8_gram33_run0 := by decide +kernel

private theorem box30328_8_gram33_run : box30328_8_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_8_gram33_run0 :=
  box30328_8_gram33_run0_eq

private def box30328_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram33_run0 0 0 0 5 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram33_left : Option (Grid 12) := box30328_8_gram33_leftRows.map Grid.ofRows
private theorem box30328_8_gram33_left_eq : splitChild? row30328Orientation.signs box30328_8_gram33_run0 0 0 0 5 (88234466724835) false = box30328_8_gram33_left := by decide +kernel

private def box30328_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram33_run0 0 0 0 5 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram33_right : Option (Grid 12) := box30328_8_gram33_rightRows.map Grid.ofRows
private theorem box30328_8_gram33_right_eq : splitChild? row30328Orientation.signs box30328_8_gram33_run0 0 0 0 5 (88234466724835) true = box30328_8_gram33_right := by decide +kernel

private def box30328_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150))).map Grid.toRows)
private def box30328_8_gram34_run0 : Option (Grid 12) := box30328_8_gram34_run0Rows.map Grid.ofRows
private theorem box30328_8_gram34_run0_eq : (box30328_8_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150)) = box30328_8_gram34_run0 := by decide +kernel

private theorem box30328_8_gram34_run : box30328_8_gram33_left.bind (run row30328Orientation.signs 7 0x72b5b210b0a7a0b5a052b0512150) = box30328_8_gram34_run0 :=
  box30328_8_gram34_run0_eq

private def box30328_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram34_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram34_left : Option (Grid 12) := box30328_8_gram34_leftRows.map Grid.ofRows
private theorem box30328_8_gram34_left_eq : splitChild? row30328Orientation.signs box30328_8_gram34_run0 0 0 0 7 (88234466724835) false = box30328_8_gram34_left := by decide +kernel

private def box30328_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram34_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram34_right : Option (Grid 12) := box30328_8_gram34_rightRows.map Grid.ofRows
private theorem box30328_8_gram34_right_eq : splitChild? row30328Orientation.signs box30328_8_gram34_run0 0 0 0 7 (88234466724835) true = box30328_8_gram34_right := by decide +kernel

private def box30328_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0))).map Grid.toRows)
private def box30328_8_gram35_run0 : Option (Grid 12) := box30328_8_gram35_run0Rows.map Grid.ofRows
private theorem box30328_8_gram35_run0_eq : (box30328_8_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0)) = box30328_8_gram35_run0 := by decide +kernel

private theorem box30328_8_gram35_run : box30328_8_gram34_left.bind (run row30328Orientation.signs 4 0x75a0a0b7a07272a0) = box30328_8_gram35_run0 :=
  box30328_8_gram35_run0_eq

def box30328_8_gram35 : Tree 12 := .close 4 0x75a0a0b7a07272a0
private theorem box30328_8_gram35_checked : box30328_8_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram35_run (by decide +kernel)

private def box30328_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram34_right.bind (run row30328Orientation.signs 20 0x65b06570b0a76075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230))).map Grid.toRows)
private def box30328_8_gram36_run0 : Option (Grid 12) := box30328_8_gram36_run0Rows.map Grid.ofRows
private theorem box30328_8_gram36_run0_eq : (box30328_8_gram34_right.bind (run row30328Orientation.signs 20 0x65b06570b0a76075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230)) = box30328_8_gram36_run0 := by decide +kernel

private theorem box30328_8_gram36_run : box30328_8_gram34_right.bind (run row30328Orientation.signs 20 0x65b06570b0a76075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230) = box30328_8_gram36_run0 :=
  box30328_8_gram36_run0_eq

def box30328_8_gram36 : Tree 12 := .close 20 0x65b06570b0a76075b0656052a0516570a1b771a5607272a0a1207120a0b7a07272a0a07272507230
private theorem box30328_8_gram36_checked : box30328_8_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram36_run (by decide +kernel)

def box30328_8_gram34 : Tree 12 := .split 7 0x72b5b210b0a7a0b5a052b0512150 0 7 (88234466724835) box30328_8_gram35 box30328_8_gram36
private theorem box30328_8_gram34_checked : box30328_8_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram34_run box30328_8_gram34_left_eq box30328_8_gram34_right_eq box30328_8_gram35_checked box30328_8_gram36_checked

private def box30328_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram33_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_8_gram37_run0 : Option (Grid 12) := box30328_8_gram37_run0Rows.map Grid.ofRows
private theorem box30328_8_gram37_run0_eq : (box30328_8_gram33_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_8_gram37_run0 := by decide +kernel

private theorem box30328_8_gram37_run : box30328_8_gram33_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_8_gram37_run0 :=
  box30328_8_gram37_run0_eq

private def box30328_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram37_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram37_left : Option (Grid 12) := box30328_8_gram37_leftRows.map Grid.ofRows
private theorem box30328_8_gram37_left_eq : splitChild? row30328Orientation.signs box30328_8_gram37_run0 0 0 0 7 (88234466724835) false = box30328_8_gram37_left := by decide +kernel

private def box30328_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram37_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram37_right : Option (Grid 12) := box30328_8_gram37_rightRows.map Grid.ofRows
private theorem box30328_8_gram37_right_eq : splitChild? row30328Orientation.signs box30328_8_gram37_run0 0 0 0 7 (88234466724835) true = box30328_8_gram37_right := by decide +kernel

private def box30328_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram37_left.bind (run row30328Orientation.signs 2 0x71207250))).map Grid.toRows)
private def box30328_8_gram38_run0 : Option (Grid 12) := box30328_8_gram38_run0Rows.map Grid.ofRows
private theorem box30328_8_gram38_run0_eq : (box30328_8_gram37_left.bind (run row30328Orientation.signs 2 0x71207250)) = box30328_8_gram38_run0 := by decide +kernel

private theorem box30328_8_gram38_run : box30328_8_gram37_left.bind (run row30328Orientation.signs 2 0x71207250) = box30328_8_gram38_run0 :=
  box30328_8_gram38_run0_eq

private def box30328_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram38_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram38_left : Option (Grid 12) := box30328_8_gram38_leftRows.map Grid.ofRows
private theorem box30328_8_gram38_left_eq : splitChild? row30328Orientation.signs box30328_8_gram38_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram38_left := by decide +kernel

private def box30328_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram38_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram38_right : Option (Grid 12) := box30328_8_gram38_rightRows.map Grid.ofRows
private theorem box30328_8_gram38_right_eq : splitChild? row30328Orientation.signs box30328_8_gram38_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram38_right := by decide +kernel

private def box30328_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram38_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_8_gram39_run0 : Option (Grid 12) := box30328_8_gram39_run0Rows.map Grid.ofRows
private theorem box30328_8_gram39_run0_eq : (box30328_8_gram38_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_8_gram39_run0 := by decide +kernel

private theorem box30328_8_gram39_run : box30328_8_gram38_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_8_gram39_run0 :=
  box30328_8_gram39_run0_eq

def box30328_8_gram39 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_8_gram39_checked : box30328_8_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram39_run (by decide +kernel)

private def box30328_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram38_right.bind (run row30328Orientation.signs 13 0xa07272b17251a05171507120b210a1b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_8_gram40_run0 : Option (Grid 12) := box30328_8_gram40_run0Rows.map Grid.ofRows
private theorem box30328_8_gram40_run0_eq : (box30328_8_gram38_right.bind (run row30328Orientation.signs 13 0xa07272b17251a05171507120b210a1b7b0a772b5b2a571a5ba75)) = box30328_8_gram40_run0 := by decide +kernel

private theorem box30328_8_gram40_run : box30328_8_gram38_right.bind (run row30328Orientation.signs 13 0xa07272b17251a05171507120b210a1b7b0a772b5b2a571a5ba75) = box30328_8_gram40_run0 :=
  box30328_8_gram40_run0_eq

def box30328_8_gram40 : Tree 12 := .close 13 0xa07272b17251a05171507120b210a1b7b0a772b5b2a571a5ba75
private theorem box30328_8_gram40_checked : box30328_8_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram40_run (by decide +kernel)

def box30328_8_gram38 : Tree 12 := .split 2 0x71207250 5 7 (-138080568547050) box30328_8_gram39 box30328_8_gram40
private theorem box30328_8_gram38_checked : box30328_8_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram38_run box30328_8_gram38_left_eq box30328_8_gram38_right_eq box30328_8_gram39_checked box30328_8_gram40_checked

private def box30328_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram37_right.bind (run row30328Orientation.signs 16 0x50717150712072b571a5b210a1b7b0a771a5a051a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_8_gram41_run0 : Option (Grid 12) := box30328_8_gram41_run0Rows.map Grid.ofRows
private theorem box30328_8_gram41_run0_eq : (box30328_8_gram37_right.bind (run row30328Orientation.signs 16 0x50717150712072b571a5b210a1b7b0a771a5a051a1b771a5a1b7712072507230)) = box30328_8_gram41_run0 := by decide +kernel

private theorem box30328_8_gram41_run : box30328_8_gram37_right.bind (run row30328Orientation.signs 16 0x50717150712072b571a5b210a1b7b0a771a5a051a1b771a5a1b7712072507230) = box30328_8_gram41_run0 :=
  box30328_8_gram41_run0_eq

def box30328_8_gram41 : Tree 12 := .close 16 0x50717150712072b571a5b210a1b7b0a771a5a051a1b771a5a1b7712072507230
private theorem box30328_8_gram41_checked : box30328_8_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram41_run (by decide +kernel)

def box30328_8_gram37 : Tree 12 := .split 1 0x2150 0 7 (88234466724835) box30328_8_gram38 box30328_8_gram41
private theorem box30328_8_gram37_checked : box30328_8_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram37_run box30328_8_gram37_left_eq box30328_8_gram37_right_eq box30328_8_gram38_checked box30328_8_gram41_checked

def box30328_8_gram33 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (88234466724835) box30328_8_gram34 box30328_8_gram37
private theorem box30328_8_gram33_checked : box30328_8_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram33_run box30328_8_gram33_left_eq box30328_8_gram33_right_eq box30328_8_gram34_checked box30328_8_gram37_checked

def box30328_8_gram15 : Tree 12 := .split 1 0x7230 5 7 (-160537160604604) box30328_8_gram16 box30328_8_gram33
private theorem box30328_8_gram15_checked : box30328_8_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram15_run box30328_8_gram15_left_eq box30328_8_gram15_right_eq box30328_8_gram16_checked box30328_8_gram33_checked

def box30328_8_gram11 : Tree 12 := .split 0 0x0 0 7 (64791291125860) box30328_8_gram12 box30328_8_gram15
private theorem box30328_8_gram11_checked : box30328_8_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram11_run box30328_8_gram11_left_eq box30328_8_gram11_right_eq box30328_8_gram12_checked box30328_8_gram15_checked

def box30328_8_gram3 : Tree 12 := .split 0 0x0 0 5 (64791291125860) box30328_8_gram4 box30328_8_gram11
private theorem box30328_8_gram3_checked : box30328_8_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram3_run box30328_8_gram3_left_eq box30328_8_gram3_right_eq box30328_8_gram4_checked box30328_8_gram11_checked

private def box30328_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram2_right.bind (run row30328Orientation.signs 7 0x8075607565b775a687b565b765a7))).map Grid.toRows)
private def box30328_8_gram42_run0 : Option (Grid 12) := box30328_8_gram42_run0Rows.map Grid.ofRows
private theorem box30328_8_gram42_run0_eq : (box30328_8_gram2_right.bind (run row30328Orientation.signs 7 0x8075607565b775a687b565b765a7)) = box30328_8_gram42_run0 := by decide +kernel

private theorem box30328_8_gram42_run : box30328_8_gram2_right.bind (run row30328Orientation.signs 7 0x8075607565b775a687b565b765a7) = box30328_8_gram42_run0 :=
  box30328_8_gram42_run0_eq

private def box30328_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram42_run0 0 0 0 5 (64791291125860) false).map Grid.toRows)
private def box30328_8_gram42_left : Option (Grid 12) := box30328_8_gram42_leftRows.map Grid.ofRows
private theorem box30328_8_gram42_left_eq : splitChild? row30328Orientation.signs box30328_8_gram42_run0 0 0 0 5 (64791291125860) false = box30328_8_gram42_left := by decide +kernel

private def box30328_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram42_run0 0 0 0 5 (64791291125860) true).map Grid.toRows)
private def box30328_8_gram42_right : Option (Grid 12) := box30328_8_gram42_rightRows.map Grid.ofRows
private theorem box30328_8_gram42_right_eq : splitChild? row30328Orientation.signs box30328_8_gram42_run0 0 0 0 5 (64791291125860) true = box30328_8_gram42_right := by decide +kernel

private def box30328_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150))).map Grid.toRows)
private def box30328_8_gram43_run0 : Option (Grid 12) := box30328_8_gram43_run0Rows.map Grid.ofRows
private theorem box30328_8_gram43_run0_eq : (box30328_8_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150)) = box30328_8_gram43_run0 := by decide +kernel

private theorem box30328_8_gram43_run : box30328_8_gram42_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150) = box30328_8_gram43_run0 :=
  box30328_8_gram43_run0_eq

def box30328_8_gram43 : Tree 12 := .close 7 0x7065708360525021657087502150
private theorem box30328_8_gram43_checked : box30328_8_gram43.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram43_run (by decide +kernel)

private def box30328_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram42_right.bind (run row30328Orientation.signs 6 0x765065205076607560526520))).map Grid.toRows)
private def box30328_8_gram44_run0 : Option (Grid 12) := box30328_8_gram44_run0Rows.map Grid.ofRows
private theorem box30328_8_gram44_run0_eq : (box30328_8_gram42_right.bind (run row30328Orientation.signs 6 0x765065205076607560526520)) = box30328_8_gram44_run0 := by decide +kernel

private theorem box30328_8_gram44_run : box30328_8_gram42_right.bind (run row30328Orientation.signs 6 0x765065205076607560526520) = box30328_8_gram44_run0 :=
  box30328_8_gram44_run0_eq

def box30328_8_gram44 : Tree 12 := .close 6 0x765065205076607560526520
private theorem box30328_8_gram44_checked : box30328_8_gram44.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram44_run (by decide +kernel)

def box30328_8_gram42 : Tree 12 := .split 7 0x8075607565b775a687b565b765a7 0 5 (64791291125860) box30328_8_gram43 box30328_8_gram44
private theorem box30328_8_gram42_checked : box30328_8_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram42_run box30328_8_gram42_left_eq box30328_8_gram42_right_eq box30328_8_gram43_checked box30328_8_gram44_checked

def box30328_8_gram2 : Tree 12 := .split 0 0x0 5 7 (-115623976489496) box30328_8_gram3 box30328_8_gram42
theorem box30328_8_gram2_checked : box30328_8_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram2_run box30328_8_gram2_left_eq box30328_8_gram2_right_eq box30328_8_gram3_checked box30328_8_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
