module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_10_gram2_run : box30328_10_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram1_left

private def box30328_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram1_left 0 0 5 7 (-116802910961758) false).map Grid.toRows)
private def box30328_10_gram2_left : Option (Grid 12) := box30328_10_gram2_leftRows.map Grid.ofRows
private theorem box30328_10_gram2_left_eq : splitChild? row30328Orientation.signs box30328_10_gram1_left 0 0 5 7 (-116802910961758) false = box30328_10_gram2_left := by decide +kernel

private def box30328_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram1_left 0 0 5 7 (-116802910961758) true).map Grid.toRows)
private def box30328_10_gram2_right : Option (Grid 12) := box30328_10_gram2_rightRows.map Grid.ofRows
private theorem box30328_10_gram2_right_eq : splitChild? row30328Orientation.signs box30328_10_gram1_left 0 0 5 7 (-116802910961758) true = box30328_10_gram2_right := by decide +kernel

private theorem box30328_10_gram3_run : box30328_10_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram2_left

private def box30328_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram2_left 0 0 0 5 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram3_left : Option (Grid 12) := box30328_10_gram3_leftRows.map Grid.ofRows
private theorem box30328_10_gram3_left_eq : splitChild? row30328Orientation.signs box30328_10_gram2_left 0 0 0 5 (65692610834925) false = box30328_10_gram3_left := by decide +kernel

private def box30328_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram2_left 0 0 0 5 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram3_right : Option (Grid 12) := box30328_10_gram3_rightRows.map Grid.ofRows
private theorem box30328_10_gram3_right_eq : splitChild? row30328Orientation.signs box30328_10_gram2_left 0 0 0 5 (65692610834925) true = box30328_10_gram3_right := by decide +kernel

private def box30328_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram3_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150))).map Grid.toRows)
private def box30328_10_gram4_run0 : Option (Grid 12) := box30328_10_gram4_run0Rows.map Grid.ofRows
private theorem box30328_10_gram4_run0_eq : (box30328_10_gram3_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150)) = box30328_10_gram4_run0 := by decide +kernel

private theorem box30328_10_gram4_run : box30328_10_gram3_left.bind (run row30328Orientation.signs 7 0x5021215050212150b05150212150) = box30328_10_gram4_run0 :=
  box30328_10_gram4_run0_eq

private def box30328_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram4_run0 0 0 0 7 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram4_left : Option (Grid 12) := box30328_10_gram4_leftRows.map Grid.ofRows
private theorem box30328_10_gram4_left_eq : splitChild? row30328Orientation.signs box30328_10_gram4_run0 0 0 0 7 (65692610834925) false = box30328_10_gram4_left := by decide +kernel

private def box30328_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram4_run0 0 0 0 7 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram4_right : Option (Grid 12) := box30328_10_gram4_rightRows.map Grid.ofRows
private theorem box30328_10_gram4_right_eq : splitChild? row30328Orientation.signs box30328_10_gram4_run0 0 0 0 7 (65692610834925) true = box30328_10_gram4_right := by decide +kernel

private def box30328_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b072a07230b0a770b5b0a7a05250212150))).map Grid.toRows)
private def box30328_10_gram5_run0 : Option (Grid 12) := box30328_10_gram5_run0Rows.map Grid.ofRows
private theorem box30328_10_gram5_run0_eq : (box30328_10_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b072a07230b0a770b5b0a7a05250212150)) = box30328_10_gram5_run0 := by decide +kernel

private theorem box30328_10_gram5_run : box30328_10_gram4_left.bind (run row30328Orientation.signs 11 0xa075a07275b072a07230b0a770b5b0a7a05250212150) = box30328_10_gram5_run0 :=
  box30328_10_gram5_run0_eq

def box30328_10_gram5 : Tree 12 := .close 11 0xa075a07275b072a07230b0a770b5b0a7a05250212150
private theorem box30328_10_gram5_checked : box30328_10_gram5.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram5_run (by decide +kernel)

private def box30328_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram4_right.bind (run row30328Orientation.signs 3 0x5021a0522150))).map Grid.toRows)
private def box30328_10_gram6_run0 : Option (Grid 12) := box30328_10_gram6_run0Rows.map Grid.ofRows
private theorem box30328_10_gram6_run0_eq : (box30328_10_gram4_right.bind (run row30328Orientation.signs 3 0x5021a0522150)) = box30328_10_gram6_run0 := by decide +kernel

private theorem box30328_10_gram6_run : box30328_10_gram4_right.bind (run row30328Orientation.signs 3 0x5021a0522150) = box30328_10_gram6_run0 :=
  box30328_10_gram6_run0_eq

private def box30328_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram6_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram6_left : Option (Grid 12) := box30328_10_gram6_leftRows.map Grid.ofRows
private theorem box30328_10_gram6_left_eq : splitChild? row30328Orientation.signs box30328_10_gram6_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram6_left := by decide +kernel

private def box30328_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram6_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram6_right : Option (Grid 12) := box30328_10_gram6_rightRows.map Grid.ofRows
private theorem box30328_10_gram6_right_eq : splitChild? row30328Orientation.signs box30328_10_gram6_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram6_right := by decide +kernel

private def box30328_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram7_run0 : Option (Grid 12) := box30328_10_gram7_run0Rows.map Grid.ofRows
private theorem box30328_10_gram7_run0_eq : (box30328_10_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75)) = box30328_10_gram7_run0 := by decide +kernel

private theorem box30328_10_gram7_run : box30328_10_gram6_left.bind (run row30328Orientation.signs 3 0x72b5b2a5ba75) = box30328_10_gram7_run0 :=
  box30328_10_gram7_run0_eq

private def box30328_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram7_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram7_left : Option (Grid 12) := box30328_10_gram7_leftRows.map Grid.ofRows
private theorem box30328_10_gram7_left_eq : splitChild? row30328Orientation.signs box30328_10_gram7_run0 0 0 0 7 (89047139133544) false = box30328_10_gram7_left := by decide +kernel

private def box30328_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram7_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram7_right : Option (Grid 12) := box30328_10_gram7_rightRows.map Grid.ofRows
private theorem box30328_10_gram7_right_eq : splitChild? row30328Orientation.signs box30328_10_gram7_run0 0 0 0 7 (89047139133544) true = box30328_10_gram7_right := by decide +kernel

private def box30328_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250))).map Grid.toRows)
private def box30328_10_gram8_run0 : Option (Grid 12) := box30328_10_gram8_run0Rows.map Grid.ofRows
private theorem box30328_10_gram8_run0_eq : (box30328_10_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250)) = box30328_10_gram8_run0 := by decide +kernel

private theorem box30328_10_gram8_run : box30328_10_gram7_left.bind (run row30328Orientation.signs 4 0x70a5a075a0727250) = box30328_10_gram8_run0 :=
  box30328_10_gram8_run0_eq

def box30328_10_gram8 : Tree 12 := .close 4 0x70a5a075a0727250
private theorem box30328_10_gram8_checked : box30328_10_gram8.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram8_run (by decide +kernel)

private def box30328_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram7_right.bind (run row30328Orientation.signs 22 0x2170725072307120721071a570a5a07275a07230a120712070a5a07272a0723070a5a07272a0a07272507230))).map Grid.toRows)
private def box30328_10_gram9_run0 : Option (Grid 12) := box30328_10_gram9_run0Rows.map Grid.ofRows
private theorem box30328_10_gram9_run0_eq : (box30328_10_gram7_right.bind (run row30328Orientation.signs 22 0x2170725072307120721071a570a5a07275a07230a120712070a5a07272a0723070a5a07272a0a07272507230)) = box30328_10_gram9_run0 := by decide +kernel

private theorem box30328_10_gram9_run : box30328_10_gram7_right.bind (run row30328Orientation.signs 22 0x2170725072307120721071a570a5a07275a07230a120712070a5a07272a0723070a5a07272a0a07272507230) = box30328_10_gram9_run0 :=
  box30328_10_gram9_run0_eq

def box30328_10_gram9 : Tree 12 := .close 22 0x2170725072307120721071a570a5a07275a07230a120712070a5a07272a0723070a5a07272a0a07272507230
private theorem box30328_10_gram9_checked : box30328_10_gram9.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram9_run (by decide +kernel)

def box30328_10_gram7 : Tree 12 := .split 3 0x72b5b2a5ba75 0 7 (89047139133544) box30328_10_gram8 box30328_10_gram9
private theorem box30328_10_gram7_checked : box30328_10_gram7.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram7_run box30328_10_gram7_left_eq box30328_10_gram7_right_eq box30328_10_gram8_checked box30328_10_gram9_checked

private def box30328_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075))).map Grid.toRows)
private def box30328_10_gram10_run0 : Option (Grid 12) := box30328_10_gram10_run0Rows.map Grid.ofRows
private theorem box30328_10_gram10_run0_eq : (box30328_10_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075)) = box30328_10_gram10_run0 := by decide +kernel

private theorem box30328_10_gram10_run : box30328_10_gram6_right.bind (run row30328Orientation.signs 4 0xb0a7a0b5ba75b075) = box30328_10_gram10_run0 :=
  box30328_10_gram10_run0_eq

def box30328_10_gram10 : Tree 12 := .close 4 0xb0a7a0b5ba75b075
private theorem box30328_10_gram10_checked : box30328_10_gram10.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram10_run (by decide +kernel)

def box30328_10_gram6 : Tree 12 := .split 3 0x5021a0522150 5 7 (-161311345794201) box30328_10_gram7 box30328_10_gram10
private theorem box30328_10_gram6_checked : box30328_10_gram6.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram6_run box30328_10_gram6_left_eq box30328_10_gram6_right_eq box30328_10_gram7_checked box30328_10_gram10_checked

def box30328_10_gram4 : Tree 12 := .split 7 0x5021215050212150b05150212150 0 7 (65692610834925) box30328_10_gram5 box30328_10_gram6
private theorem box30328_10_gram4_checked : box30328_10_gram4.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram4_run box30328_10_gram4_left_eq box30328_10_gram4_right_eq box30328_10_gram5_checked box30328_10_gram6_checked

private theorem box30328_10_gram11_run : box30328_10_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram3_right

private def box30328_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram3_right 0 0 0 7 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram11_left : Option (Grid 12) := box30328_10_gram11_leftRows.map Grid.ofRows
private theorem box30328_10_gram11_left_eq : splitChild? row30328Orientation.signs box30328_10_gram3_right 0 0 0 7 (65692610834925) false = box30328_10_gram11_left := by decide +kernel

private def box30328_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram3_right 0 0 0 7 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram11_right : Option (Grid 12) := box30328_10_gram11_rightRows.map Grid.ofRows
private theorem box30328_10_gram11_right_eq : splitChild? row30328Orientation.signs box30328_10_gram3_right 0 0 0 7 (65692610834925) true = box30328_10_gram11_right := by decide +kernel

private def box30328_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram11_left.bind (run row30328Orientation.signs 1 0xb073))).map Grid.toRows)
private def box30328_10_gram12_run0 : Option (Grid 12) := box30328_10_gram12_run0Rows.map Grid.ofRows
private theorem box30328_10_gram12_run0_eq : (box30328_10_gram11_left.bind (run row30328Orientation.signs 1 0xb073)) = box30328_10_gram12_run0 := by decide +kernel

private theorem box30328_10_gram12_run : box30328_10_gram11_left.bind (run row30328Orientation.signs 1 0xb073) = box30328_10_gram12_run0 :=
  box30328_10_gram12_run0_eq

private def box30328_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram12_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram12_left : Option (Grid 12) := box30328_10_gram12_leftRows.map Grid.ofRows
private theorem box30328_10_gram12_left_eq : splitChild? row30328Orientation.signs box30328_10_gram12_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram12_left := by decide +kernel

private def box30328_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram12_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram12_right : Option (Grid 12) := box30328_10_gram12_rightRows.map Grid.ofRows
private theorem box30328_10_gram12_right_eq : splitChild? row30328Orientation.signs box30328_10_gram12_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram12_right := by decide +kernel

private def box30328_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram12_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a05175a0a12050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram13_run0 : Option (Grid 12) := box30328_10_gram13_run0Rows.map Grid.ofRows
private theorem box30328_10_gram13_run0_eq : (box30328_10_gram12_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a05175a0a12050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75)) = box30328_10_gram13_run0 := by decide +kernel

private theorem box30328_10_gram13_run : box30328_10_gram12_left.bind (run row30328Orientation.signs 22 0x70a5a075a072a05175a0a12050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75) = box30328_10_gram13_run0 :=
  box30328_10_gram13_run0_eq

def box30328_10_gram13 : Tree 12 := .close 22 0x70a5a075a072a05175a0a12050a772b5b2a570a5a072a05172a0ba70a120a072b052a05172b5a1b5b2a5ba75
private theorem box30328_10_gram13_checked : box30328_10_gram13.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram13_run (by decide +kernel)

private def box30328_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75))).map Grid.toRows)
private def box30328_10_gram14_run0 : Option (Grid 12) := box30328_10_gram14_run0Rows.map Grid.ofRows
private theorem box30328_10_gram14_run0_eq : (box30328_10_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75)) = box30328_10_gram14_run0 := by decide +kernel

private theorem box30328_10_gram14_run : box30328_10_gram12_right.bind (run row30328Orientation.signs 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75) = box30328_10_gram14_run0 :=
  box30328_10_gram14_run0_eq

def box30328_10_gram14 : Tree 12 := .close 8 0x75b0b0a7a0b5b052b210b0a7a0b5ba75
private theorem box30328_10_gram14_checked : box30328_10_gram14.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram14_run (by decide +kernel)

def box30328_10_gram12 : Tree 12 := .split 1 0xb073 5 7 (-161311345794201) box30328_10_gram13 box30328_10_gram14
private theorem box30328_10_gram12_checked : box30328_10_gram12.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram12_run box30328_10_gram12_left_eq box30328_10_gram12_right_eq box30328_10_gram13_checked box30328_10_gram14_checked

private def box30328_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram11_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
private def box30328_10_gram15_run0 : Option (Grid 12) := box30328_10_gram15_run0Rows.map Grid.ofRows
private theorem box30328_10_gram15_run0_eq : (box30328_10_gram11_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_10_gram15_run0 := by decide +kernel

private theorem box30328_10_gram15_run : box30328_10_gram11_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_10_gram15_run0 :=
  box30328_10_gram15_run0_eq

private def box30328_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram15_run0 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram15_left : Option (Grid 12) := box30328_10_gram15_leftRows.map Grid.ofRows
private theorem box30328_10_gram15_left_eq : splitChild? row30328Orientation.signs box30328_10_gram15_run0 0 0 5 7 (-161311345794201) false = box30328_10_gram15_left := by decide +kernel

private def box30328_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram15_run0 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram15_right : Option (Grid 12) := box30328_10_gram15_rightRows.map Grid.ofRows
private theorem box30328_10_gram15_right_eq : splitChild? row30328Orientation.signs box30328_10_gram15_run0 0 0 5 7 (-161311345794201) true = box30328_10_gram15_right := by decide +kernel

private def box30328_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram15_left.bind (run row30328Orientation.signs 3 0x72b5a1b5ba75))).map Grid.toRows)
private def box30328_10_gram16_run0 : Option (Grid 12) := box30328_10_gram16_run0Rows.map Grid.ofRows
private theorem box30328_10_gram16_run0_eq : (box30328_10_gram15_left.bind (run row30328Orientation.signs 3 0x72b5a1b5ba75)) = box30328_10_gram16_run0 := by decide +kernel

private theorem box30328_10_gram16_run : box30328_10_gram15_left.bind (run row30328Orientation.signs 3 0x72b5a1b5ba75) = box30328_10_gram16_run0 :=
  box30328_10_gram16_run0_eq

private def box30328_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram16_run0 0 0 0 5 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram16_left : Option (Grid 12) := box30328_10_gram16_leftRows.map Grid.ofRows
private theorem box30328_10_gram16_left_eq : splitChild? row30328Orientation.signs box30328_10_gram16_run0 0 0 0 5 (89047139133544) false = box30328_10_gram16_left := by decide +kernel

private def box30328_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram16_run0 0 0 0 5 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram16_right : Option (Grid 12) := box30328_10_gram16_rightRows.map Grid.ofRows
private theorem box30328_10_gram16_right_eq : splitChild? row30328Orientation.signs box30328_10_gram16_run0 0 0 0 5 (89047139133544) true = box30328_10_gram16_right := by decide +kernel

private def box30328_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram16_left.bind (run row30328Orientation.signs 3 0xb051a0512150))).map Grid.toRows)
private def box30328_10_gram17_run0 : Option (Grid 12) := box30328_10_gram17_run0Rows.map Grid.ofRows
private theorem box30328_10_gram17_run0_eq : (box30328_10_gram16_left.bind (run row30328Orientation.signs 3 0xb051a0512150)) = box30328_10_gram17_run0 := by decide +kernel

private theorem box30328_10_gram17_run : box30328_10_gram16_left.bind (run row30328Orientation.signs 3 0xb051a0512150) = box30328_10_gram17_run0 :=
  box30328_10_gram17_run0_eq

private def box30328_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram17_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram17_left : Option (Grid 12) := box30328_10_gram17_leftRows.map Grid.ofRows
private theorem box30328_10_gram17_left_eq : splitChild? row30328Orientation.signs box30328_10_gram17_run0 0 0 0 7 (89047139133544) false = box30328_10_gram17_left := by decide +kernel

private def box30328_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram17_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram17_right : Option (Grid 12) := box30328_10_gram17_rightRows.map Grid.ofRows
private theorem box30328_10_gram17_right_eq : splitChild? row30328Orientation.signs box30328_10_gram17_run0 0 0 0 7 (89047139133544) true = box30328_10_gram17_right := by decide +kernel

private theorem box30328_10_gram18_run : box30328_10_gram17_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram17_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram17_left

private def box30328_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram17_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram18_left : Option (Grid 12) := box30328_10_gram18_leftRows.map Grid.ofRows
private theorem box30328_10_gram18_left_eq : splitChild? row30328Orientation.signs box30328_10_gram17_left 0 0 5 7 (-183565563210422) false = box30328_10_gram18_left := by decide +kernel

private def box30328_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram17_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram18_right : Option (Grid 12) := box30328_10_gram18_rightRows.map Grid.ofRows
private theorem box30328_10_gram18_right_eq : splitChild? row30328Orientation.signs box30328_10_gram17_left 0 0 5 7 (-183565563210422) true = box30328_10_gram18_right := by decide +kernel

private def box30328_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram19_run0 : Option (Grid 12) := box30328_10_gram19_run0Rows.map Grid.ofRows
private theorem box30328_10_gram19_run0_eq : (box30328_10_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75)) = box30328_10_gram19_run0 := by decide +kernel

private theorem box30328_10_gram19_run : box30328_10_gram18_left.bind (run row30328Orientation.signs 9 0xa075a072a051721072b5a1b5b2a571a5ba75) = box30328_10_gram19_run0 :=
  box30328_10_gram19_run0_eq

def box30328_10_gram19 : Tree 12 := .close 9 0xa075a072a051721072b5a1b5b2a571a5ba75
private theorem box30328_10_gram19_checked : box30328_10_gram19.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram19_run (by decide +kernel)

private def box30328_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_10_gram20_run0 : Option (Grid 12) := box30328_10_gram20_run0Rows.map Grid.ofRows
private theorem box30328_10_gram20_run0_eq : (box30328_10_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075)) = box30328_10_gram20_run0 := by decide +kernel

private theorem box30328_10_gram20_run : box30328_10_gram18_right.bind (run row30328Orientation.signs 5 0x70b5b0a5ba75b075a075) = box30328_10_gram20_run0 :=
  box30328_10_gram20_run0_eq

def box30328_10_gram20 : Tree 12 := .close 5 0x70b5b0a5ba75b075a075
private theorem box30328_10_gram20_checked : box30328_10_gram20.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram20_run (by decide +kernel)

def box30328_10_gram18 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram19 box30328_10_gram20
private theorem box30328_10_gram18_checked : box30328_10_gram18.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram18_run box30328_10_gram18_left_eq box30328_10_gram18_right_eq box30328_10_gram19_checked box30328_10_gram20_checked

private def box30328_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram17_right.bind (run row30328Orientation.signs 2 0x80737230))).map Grid.toRows)
private def box30328_10_gram21_run0 : Option (Grid 12) := box30328_10_gram21_run0Rows.map Grid.ofRows
private theorem box30328_10_gram21_run0_eq : (box30328_10_gram17_right.bind (run row30328Orientation.signs 2 0x80737230)) = box30328_10_gram21_run0 := by decide +kernel

private theorem box30328_10_gram21_run : box30328_10_gram17_right.bind (run row30328Orientation.signs 2 0x80737230) = box30328_10_gram21_run0 :=
  box30328_10_gram21_run0_eq

private def box30328_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram21_run0 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram21_left : Option (Grid 12) := box30328_10_gram21_leftRows.map Grid.ofRows
private theorem box30328_10_gram21_left_eq : splitChild? row30328Orientation.signs box30328_10_gram21_run0 0 0 5 7 (-183565563210422) false = box30328_10_gram21_left := by decide +kernel

private def box30328_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram21_run0 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram21_right : Option (Grid 12) := box30328_10_gram21_rightRows.map Grid.ofRows
private theorem box30328_10_gram21_right_eq : splitChild? row30328Orientation.signs box30328_10_gram21_run0 0 0 5 7 (-183565563210422) true = box30328_10_gram21_right := by decide +kernel

private def box30328_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram21_left.bind (run row30328Orientation.signs 32 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0b3a0b073a372a072b3a07120321031b772b5b052b3a071203120b210b073b052b3a0b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram22_run0 : Option (Grid 12) := box30328_10_gram22_run0Rows.map Grid.ofRows
private theorem box30328_10_gram22_run0_eq : (box30328_10_gram21_left.bind (run row30328Orientation.signs 32 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0b3a0b073a372a072b3a07120321031b772b5b052b3a071203120b210b073b052b3a0b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75)) = box30328_10_gram22_run0 := by decide +kernel

private def box30328_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram22_run0.bind (run row30328Orientation.signs 32 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0))).map Grid.toRows)
private def box30328_10_gram22_run32 : Option (Grid 12) := box30328_10_gram22_run32Rows.map Grid.ofRows
private theorem box30328_10_gram22_run32_eq : (box30328_10_gram22_run0.bind (run row30328Orientation.signs 32 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0)) = box30328_10_gram22_run32 := by decide +kernel

private def box30328_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram22_run32.bind (run row30328Orientation.signs 17 0x87628732823072303210728682768753865382538053705387326532315082302130))).map Grid.toRows)
private def box30328_10_gram22_run64 : Option (Grid 12) := box30328_10_gram22_run64Rows.map Grid.ofRows
private theorem box30328_10_gram22_run64_eq : (box30328_10_gram22_run32.bind (run row30328Orientation.signs 17 0x87628732823072303210728682768753865382538053705387326532315082302130)) = box30328_10_gram22_run64 := by decide +kernel

private theorem box30328_10_gram22_run : box30328_10_gram21_left.bind (run row30328Orientation.signs 81 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0b3a0b073a372a072b3a07120321031b772b5b052b3a071203120b210b073b052b3a0b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75) = box30328_10_gram22_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0b3a0b073a372a072b3a07120321031b772b5b052b3a071203120b210b073b052b3a0b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75 box30328_10_gram22_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0 box30328_10_gram22_run32_eq (box30328_10_gram22_run64_eq))

def box30328_10_gram22 : Tree 12 := .close 81 0x8762873282307230321072868276875386538253805370538732653231508230213053207210321063b853b782b68650315071305320b310321053b731b771a58053b3a2a37263726072a1b0713053203120b2107210321053b731b771a5b073a1b0b3a0b073a372a072b3a07120321031b772b5b052b3a071203120b210b073b052b3a0b210b073b3a2a372a0723270721071a5b052a051712072b5a1b5b2a5ba75
private theorem box30328_10_gram22_checked : box30328_10_gram22.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram22_run (by decide +kernel)

private def box30328_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721071a5712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram23_run0 : Option (Grid 12) := box30328_10_gram23_run0Rows.map Grid.ofRows
private theorem box30328_10_gram23_run0_eq : (box30328_10_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721071a5712072b5a1b5b2a5ba75)) = box30328_10_gram23_run0 := by decide +kernel

private theorem box30328_10_gram23_run : box30328_10_gram21_right.bind (run row30328Orientation.signs 14 0x70b5b075b073b3a2a372b0523270721071a5712072b5a1b5b2a5ba75) = box30328_10_gram23_run0 :=
  box30328_10_gram23_run0_eq

def box30328_10_gram23 : Tree 12 := .close 14 0x70b5b075b073b3a2a372b0523270721071a5712072b5a1b5b2a5ba75
private theorem box30328_10_gram23_checked : box30328_10_gram23.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram23_run (by decide +kernel)

def box30328_10_gram21 : Tree 12 := .split 2 0x80737230 5 7 (-183565563210422) box30328_10_gram22 box30328_10_gram23
private theorem box30328_10_gram21_checked : box30328_10_gram21.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram21_run box30328_10_gram21_left_eq box30328_10_gram21_right_eq box30328_10_gram22_checked box30328_10_gram23_checked

def box30328_10_gram17 : Tree 12 := .split 3 0xb051a0512150 0 7 (89047139133544) box30328_10_gram18 box30328_10_gram21
private theorem box30328_10_gram17_checked : box30328_10_gram17.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram17_run box30328_10_gram17_left_eq box30328_10_gram17_right_eq box30328_10_gram18_checked box30328_10_gram21_checked

private def box30328_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram16_right.bind (run row30328Orientation.signs 4 0x31203210a0512150))).map Grid.toRows)
private def box30328_10_gram24_run0 : Option (Grid 12) := box30328_10_gram24_run0Rows.map Grid.ofRows
private theorem box30328_10_gram24_run0_eq : (box30328_10_gram16_right.bind (run row30328Orientation.signs 4 0x31203210a0512150)) = box30328_10_gram24_run0 := by decide +kernel

private theorem box30328_10_gram24_run : box30328_10_gram16_right.bind (run row30328Orientation.signs 4 0x31203210a0512150) = box30328_10_gram24_run0 :=
  box30328_10_gram24_run0_eq

private def box30328_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram24_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram24_left : Option (Grid 12) := box30328_10_gram24_leftRows.map Grid.ofRows
private theorem box30328_10_gram24_left_eq : splitChild? row30328Orientation.signs box30328_10_gram24_run0 0 0 0 7 (89047139133544) false = box30328_10_gram24_left := by decide +kernel

private def box30328_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram24_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram24_right : Option (Grid 12) := box30328_10_gram24_rightRows.map Grid.ofRows
private theorem box30328_10_gram24_right_eq : splitChild? row30328Orientation.signs box30328_10_gram24_run0 0 0 0 7 (89047139133544) true = box30328_10_gram24_right := by decide +kernel

private theorem box30328_10_gram25_run : box30328_10_gram24_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram24_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram24_left

private def box30328_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram24_left 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram25_left : Option (Grid 12) := box30328_10_gram25_leftRows.map Grid.ofRows
private theorem box30328_10_gram25_left_eq : splitChild? row30328Orientation.signs box30328_10_gram24_left 0 0 5 7 (-183565563210422) false = box30328_10_gram25_left := by decide +kernel

private def box30328_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram24_left 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram25_right : Option (Grid 12) := box30328_10_gram25_rightRows.map Grid.ofRows
private theorem box30328_10_gram25_right_eq : splitChild? row30328Orientation.signs box30328_10_gram24_left 0 0 5 7 (-183565563210422) true = box30328_10_gram25_right := by decide +kernel

private def box30328_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram25_left.bind (run row30328Orientation.signs 32 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b2107210321053b731b792a672b5a672a0726072b052b271b071a051b3a0ba70a3702170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram26_run0 : Option (Grid 12) := box30328_10_gram26_run0Rows.map Grid.ofRows
private theorem box30328_10_gram26_run0_eq : (box30328_10_gram25_left.bind (run row30328Orientation.signs 32 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b2107210321053b731b792a672b5a672a0726072b052b271b071a051b3a0ba70a3702170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75)) = box30328_10_gram26_run0 := by decide +kernel

private def box30328_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram26_run0.bind (run row30328Orientation.signs 32 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b21072103210))).map Grid.toRows)
private def box30328_10_gram26_run32 : Option (Grid 12) := box30328_10_gram26_run32Rows.map Grid.ofRows
private theorem box30328_10_gram26_run32_eq : (box30328_10_gram26_run0.bind (run row30328Orientation.signs 32 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b21072103210)) = box30328_10_gram26_run32 := by decide +kernel

private def box30328_10_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram26_run32.bind (run row30328Orientation.signs 11 0x917676859184658385638163865397a2538298726372))).map Grid.toRows)
private def box30328_10_gram26_run64 : Option (Grid 12) := box30328_10_gram26_run64Rows.map Grid.ofRows
private theorem box30328_10_gram26_run64_eq : (box30328_10_gram26_run32.bind (run row30328Orientation.signs 11 0x917676859184658385638163865397a2538298726372)) = box30328_10_gram26_run64 := by decide +kernel

private theorem box30328_10_gram26_run : box30328_10_gram25_left.bind (run row30328Orientation.signs 75 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b2107210321053b731b792a672b5a672a0726072b052b271b071a051b3a0ba70a3702170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75) = box30328_10_gram26_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b2107210321053b731b792a672b5a672a0726072b052b271b071a051b3a0ba70a3702170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75 box30328_10_gram26_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b21072103210 box30328_10_gram26_run32_eq (box30328_10_gram26_run64_eq))

def box30328_10_gram26 : Tree 12 := .close 75 0x917676859184658385638163865397a253829872637281726172873276328532653297a07210321063b853b782b692a687658653a25390a2a672a3726372a072a6b065b0ba70b3703170217053207120b2107210321053b731b792a672b5a672a0726072b052b271b071a051b3a0ba70a3702170721071a5b073b3a2a372a172a072b052a05132707120721072b5a1b5b2a571a5ba75
private theorem box30328_10_gram26_checked : box30328_10_gram26.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram26_run (by decide +kernel)

private def box30328_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram25_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram27_run0 : Option (Grid 12) := box30328_10_gram27_run0Rows.map Grid.ofRows
private theorem box30328_10_gram27_run0_eq : (box30328_10_gram25_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75)) = box30328_10_gram27_run0 := by decide +kernel

private theorem box30328_10_gram27_run : box30328_10_gram25_right.bind (run row30328Orientation.signs 7 0x50717150712072b5b2a571a5ba75) = box30328_10_gram27_run0 :=
  box30328_10_gram27_run0_eq

def box30328_10_gram27 : Tree 12 := .close 7 0x50717150712072b5b2a571a5ba75
private theorem box30328_10_gram27_checked : box30328_10_gram27.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram27_run (by decide +kernel)

def box30328_10_gram25 : Tree 12 := .split 0 0x0 5 7 (-183565563210422) box30328_10_gram26 box30328_10_gram27
private theorem box30328_10_gram25_checked : box30328_10_gram25.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram25_run box30328_10_gram25_left_eq box30328_10_gram25_right_eq box30328_10_gram26_checked box30328_10_gram27_checked

private def box30328_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram24_right.bind (run row30328Orientation.signs 32 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a051a120a07272a0a07272a0a07272a08073a0727230))).map Grid.toRows)
private def box30328_10_gram28_run0 : Option (Grid 12) := box30328_10_gram28_run0Rows.map Grid.ofRows
private theorem box30328_10_gram28_run0_eq : (box30328_10_gram24_right.bind (run row30328Orientation.signs 32 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a051a120a07272a0a07272a0a07272a08073a0727230)) = box30328_10_gram28_run0 := by decide +kernel

private def box30328_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram28_run0.bind (run row30328Orientation.signs 3 0xa07272a0a072))).map Grid.toRows)
private def box30328_10_gram28_run32 : Option (Grid 12) := box30328_10_gram28_run32Rows.map Grid.ofRows
private theorem box30328_10_gram28_run32_eq : (box30328_10_gram28_run0.bind (run row30328Orientation.signs 3 0xa07272a0a072)) = box30328_10_gram28_run32 := by decide +kernel

private theorem box30328_10_gram28_run : box30328_10_gram24_right.bind (run row30328Orientation.signs 35 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a051a120a07272a0a07272a0a07272a08073a0727230) = box30328_10_gram28_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a051a120a07272a0a07272a0a07272a08073a0727230 box30328_10_gram28_run0_eq (box30328_10_gram28_run32_eq)

private def box30328_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram28_run32 0 0 5 7 (-183565563210422) false).map Grid.toRows)
private def box30328_10_gram28_left : Option (Grid 12) := box30328_10_gram28_leftRows.map Grid.ofRows
private theorem box30328_10_gram28_left_eq : splitChild? row30328Orientation.signs box30328_10_gram28_run32 0 0 5 7 (-183565563210422) false = box30328_10_gram28_left := by decide +kernel

private def box30328_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram28_run32 0 0 5 7 (-183565563210422) true).map Grid.toRows)
private def box30328_10_gram28_right : Option (Grid 12) := box30328_10_gram28_rightRows.map Grid.ofRows
private theorem box30328_10_gram28_right_eq : splitChild? row30328Orientation.signs box30328_10_gram28_run32 0 0 5 7 (-183565563210422) true = box30328_10_gram28_right := by decide +kernel

private def box30328_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram28_left.bind (run row30328Orientation.signs 10 0xb073a072b3a771a5a372327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram29_run0 : Option (Grid 12) := box30328_10_gram29_run0Rows.map Grid.ofRows
private theorem box30328_10_gram29_run0_eq : (box30328_10_gram28_left.bind (run row30328Orientation.signs 10 0xb073a072b3a771a5a372327072b5a1b5b2a5ba75)) = box30328_10_gram29_run0 := by decide +kernel

private theorem box30328_10_gram29_run : box30328_10_gram28_left.bind (run row30328Orientation.signs 10 0xb073a072b3a771a5a372327072b5a1b5b2a5ba75) = box30328_10_gram29_run0 :=
  box30328_10_gram29_run0_eq

private def box30328_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram29_run0 0 0 0 5 (100724403282854) false).map Grid.toRows)
private def box30328_10_gram29_left : Option (Grid 12) := box30328_10_gram29_leftRows.map Grid.ofRows
private theorem box30328_10_gram29_left_eq : splitChild? row30328Orientation.signs box30328_10_gram29_run0 0 0 0 5 (100724403282854) false = box30328_10_gram29_left := by decide +kernel

private def box30328_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram29_run0 0 0 0 5 (100724403282854) true).map Grid.toRows)
private def box30328_10_gram29_right : Option (Grid 12) := box30328_10_gram29_rightRows.map Grid.ofRows
private theorem box30328_10_gram29_right_eq : splitChild? row30328Orientation.signs box30328_10_gram29_run0 0 0 0 5 (100724403282854) true = box30328_10_gram29_right := by decide +kernel

private def box30328_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram29_left.bind (run row30328Orientation.signs 32 0x8562853282766583875386538253637287b065b086505320321053b772b5b07380536072b250315082305320b310321053b731b772b5b31031b771a5b073b052b3a0a12071203120b210b073a372a072b3a0a37032707210b052a0512150))).map Grid.toRows)
private def box30328_10_gram30_run0 : Option (Grid 12) := box30328_10_gram30_run0Rows.map Grid.ofRows
private theorem box30328_10_gram30_run0_eq : (box30328_10_gram29_left.bind (run row30328Orientation.signs 32 0x8562853282766583875386538253637287b065b086505320321053b772b5b07380536072b250315082305320b310321053b731b772b5b31031b771a5b073b052b3a0a12071203120b210b073a372a072b3a0a37032707210b052a0512150)) = box30328_10_gram30_run0 := by decide +kernel

private def box30328_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram30_run0.bind (run row30328Orientation.signs 15 0x8562853282766583875386538253637287b065b086505320321053b772b5))).map Grid.toRows)
private def box30328_10_gram30_run32 : Option (Grid 12) := box30328_10_gram30_run32Rows.map Grid.ofRows
private theorem box30328_10_gram30_run32_eq : (box30328_10_gram30_run0.bind (run row30328Orientation.signs 15 0x8562853282766583875386538253637287b065b086505320321053b772b5)) = box30328_10_gram30_run32 := by decide +kernel

private theorem box30328_10_gram30_run : box30328_10_gram29_left.bind (run row30328Orientation.signs 47 0x8562853282766583875386538253637287b065b086505320321053b772b5b07380536072b250315082305320b310321053b731b772b5b31031b771a5b073b052b3a0a12071203120b210b073a372a072b3a0a37032707210b052a0512150) = box30328_10_gram30_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x8562853282766583875386538253637287b065b086505320321053b772b5b07380536072b250315082305320b310321053b731b772b5b31031b771a5b073b052b3a0a12071203120b210b073a372a072b3a0a37032707210b052a0512150 box30328_10_gram30_run0_eq (box30328_10_gram30_run32_eq)

def box30328_10_gram30 : Tree 12 := .close 47 0x8562853282766583875386538253637287b065b086505320321053b772b5b07380536072b250315082305320b310321053b731b772b5b31031b771a5b073b052b3a0a12071203120b210b073a372a072b3a0a37032707210b052a0512150
private theorem box30328_10_gram30_checked : box30328_10_gram30.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram30_run (by decide +kernel)

private def box30328_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram29_right.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310b21053b731b772b5b07365b2b310b21031b771a5b073b3a0a372a172a07271b0327072b5b073b052b3a0b250b210b073a072b3a072a0a370b0a5b052a0512150))).map Grid.toRows)
private def box30328_10_gram31_run0 : Option (Grid 12) := box30328_10_gram31_run0Rows.map Grid.ofRows
private theorem box30328_10_gram31_run0_eq : (box30328_10_gram29_right.bind (run row30328Orientation.signs 32 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310b21053b731b772b5b07365b2b310b21031b771a5b073b3a0a372a172a07271b0327072b5b073b052b3a0b250b210b073a072b3a072a0a370b0a5b052a0512150)) = box30328_10_gram31_run0 := by decide +kernel

private def box30328_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram31_run0.bind (run row30328Orientation.signs 25 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310))).map Grid.toRows)
private def box30328_10_gram31_run32 : Option (Grid 12) := box30328_10_gram31_run32Rows.map Grid.ofRows
private theorem box30328_10_gram31_run32_eq : (box30328_10_gram31_run0.bind (run row30328Orientation.signs 25 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310)) = box30328_10_gram31_run32 := by decide +kernel

private theorem box30328_10_gram31_run : box30328_10_gram29_right.bind (run row30328Orientation.signs 57 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310b21053b731b772b5b07365b2b310b21031b771a5b073b3a0a372a172a07271b0327072b5b073b052b3a0b250b210b073a072b3a072a0a370b0a5b052a0512150) = box30328_10_gram31_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310b21053b731b772b5b07365b2b310b21031b771a5b073b3a0a372a172a07271b0327072b5b073b052b3a0b250b210b073a072b3a072a0a370b0a5b052a0512150 box30328_10_gram31_run0_eq (box30328_10_gram31_run32_eq)

def box30328_10_gram31 : Tree 12 := .close 57 0x856086508520652060b882b680b665838073876286b0865080538052603265b08253637282305320321072b5607231505310b21053b731b772b5b07365b2b310b21031b771a5b073b3a0a372a172a07271b0327072b5b073b052b3a0b250b210b073a072b3a072a0a370b0a5b052a0512150
private theorem box30328_10_gram31_checked : box30328_10_gram31.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram31_run (by decide +kernel)

def box30328_10_gram29 : Tree 12 := .split 10 0xb073a072b3a771a5a372327072b5a1b5b2a5ba75 0 5 (100724403282854) box30328_10_gram30 box30328_10_gram31
private theorem box30328_10_gram29_checked : box30328_10_gram29.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram29_run box30328_10_gram29_left_eq box30328_10_gram29_right_eq box30328_10_gram30_checked box30328_10_gram31_checked

private def box30328_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram28_right.bind (run row30328Orientation.signs 32 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310721031b772b571a5b073a172b052b3a07120b210721072b571a5b073b3a2a372b052b271a0513270a120721071a5a0727120721072b5a1b5b2a571a5ba75a120))).map Grid.toRows)
private def box30328_10_gram32_run0 : Option (Grid 12) := box30328_10_gram32_run0Rows.map Grid.ofRows
private theorem box30328_10_gram32_run0_eq : (box30328_10_gram28_right.bind (run row30328Orientation.signs 32 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310721031b772b571a5b073a172b052b3a07120b210721072b571a5b073b3a2a372b052b271a0513270a120721071a5a0727120721072b5a1b5b2a571a5ba75a120)) = box30328_10_gram32_run0 := by decide +kernel

private def box30328_10_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram32_run0.bind (run row30328Orientation.signs 20 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310))).map Grid.toRows)
private def box30328_10_gram32_run32 : Option (Grid 12) := box30328_10_gram32_run32Rows.map Grid.ofRows
private theorem box30328_10_gram32_run32_eq : (box30328_10_gram32_run0.bind (run row30328Orientation.signs 20 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310)) = box30328_10_gram32_run32 := by decide +kernel

private theorem box30328_10_gram32_run : box30328_10_gram28_right.bind (run row30328Orientation.signs 52 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310721031b772b571a5b073a172b052b3a07120b210721072b571a5b073b3a2a372b052b271a0513270a120721071a5a0727120721072b5a1b5b2a571a5ba75a120) = box30328_10_gram32_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310721031b772b571a5b073a172b052b3a07120b210721072b571a5b073b3a2a372b052b271a0513270a120721071a5a0727120721072b5a1b5b2a571a5ba75a120 box30328_10_gram32_run0_eq (box30328_10_gram32_run32_eq)

def box30328_10_gram32 : Tree 12 := .close 52 0x82656583865382536372635265b0823053207210321053b771a5a175b0736072317021707120b310721031b772b571a5b073a172b052b3a07120b210721072b571a5b073b3a2a372b052b271a0513270a120721071a5a0727120721072b5a1b5b2a571a5ba75a120
private theorem box30328_10_gram32_checked : box30328_10_gram32.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram32_run (by decide +kernel)

def box30328_10_gram28 : Tree 12 := .split 35 0xa07272a0a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a072a05172a0a120a07272a0a051a120a07272a0a07272a0a07272a08073a0727230 5 7 (-183565563210422) box30328_10_gram29 box30328_10_gram32
private theorem box30328_10_gram28_checked : box30328_10_gram28.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram28_run box30328_10_gram28_left_eq box30328_10_gram28_right_eq box30328_10_gram29_checked box30328_10_gram32_checked

def box30328_10_gram24 : Tree 12 := .split 4 0x31203210a0512150 0 7 (89047139133544) box30328_10_gram25 box30328_10_gram28
private theorem box30328_10_gram24_checked : box30328_10_gram24.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram24_run box30328_10_gram24_left_eq box30328_10_gram24_right_eq box30328_10_gram25_checked box30328_10_gram28_checked

def box30328_10_gram16 : Tree 12 := .split 3 0x72b5a1b5ba75 0 5 (89047139133544) box30328_10_gram17 box30328_10_gram24
private theorem box30328_10_gram16_checked : box30328_10_gram16.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram16_run box30328_10_gram16_left_eq box30328_10_gram16_right_eq box30328_10_gram17_checked box30328_10_gram24_checked

private def box30328_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75))).map Grid.toRows)
private def box30328_10_gram33_run0 : Option (Grid 12) := box30328_10_gram33_run0Rows.map Grid.ofRows
private theorem box30328_10_gram33_run0_eq : (box30328_10_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75)) = box30328_10_gram33_run0 := by decide +kernel

private theorem box30328_10_gram33_run : box30328_10_gram15_right.bind (run row30328Orientation.signs 3 0x71a5a1b5ba75) = box30328_10_gram33_run0 :=
  box30328_10_gram33_run0_eq

private def box30328_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram33_run0 0 0 0 5 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram33_left : Option (Grid 12) := box30328_10_gram33_leftRows.map Grid.ofRows
private theorem box30328_10_gram33_left_eq : splitChild? row30328Orientation.signs box30328_10_gram33_run0 0 0 0 5 (89047139133544) false = box30328_10_gram33_left := by decide +kernel

private def box30328_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram33_run0 0 0 0 5 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram33_right : Option (Grid 12) := box30328_10_gram33_rightRows.map Grid.ofRows
private theorem box30328_10_gram33_right_eq : splitChild? row30328Orientation.signs box30328_10_gram33_run0 0 0 0 5 (89047139133544) true = box30328_10_gram33_right := by decide +kernel

private def box30328_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram33_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150))).map Grid.toRows)
private def box30328_10_gram34_run0 : Option (Grid 12) := box30328_10_gram34_run0Rows.map Grid.ofRows
private theorem box30328_10_gram34_run0_eq : (box30328_10_gram33_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150)) = box30328_10_gram34_run0 := by decide +kernel

private theorem box30328_10_gram34_run : box30328_10_gram33_left.bind (run row30328Orientation.signs 4 0xb0a7a052b0512150) = box30328_10_gram34_run0 :=
  box30328_10_gram34_run0_eq

private def box30328_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram34_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram34_left : Option (Grid 12) := box30328_10_gram34_leftRows.map Grid.ofRows
private theorem box30328_10_gram34_left_eq : splitChild? row30328Orientation.signs box30328_10_gram34_run0 0 0 0 7 (89047139133544) false = box30328_10_gram34_left := by decide +kernel

private def box30328_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram34_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram34_right : Option (Grid 12) := box30328_10_gram34_rightRows.map Grid.ofRows
private theorem box30328_10_gram34_right_eq : splitChild? row30328Orientation.signs box30328_10_gram34_run0 0 0 0 7 (89047139133544) true = box30328_10_gram34_right := by decide +kernel

private def box30328_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram34_left.bind (run row30328Orientation.signs 4 0x75b0b0a7a07272a0))).map Grid.toRows)
private def box30328_10_gram35_run0 : Option (Grid 12) := box30328_10_gram35_run0Rows.map Grid.ofRows
private theorem box30328_10_gram35_run0_eq : (box30328_10_gram34_left.bind (run row30328Orientation.signs 4 0x75b0b0a7a07272a0)) = box30328_10_gram35_run0 := by decide +kernel

private theorem box30328_10_gram35_run : box30328_10_gram34_left.bind (run row30328Orientation.signs 4 0x75b0b0a7a07272a0) = box30328_10_gram35_run0 :=
  box30328_10_gram35_run0_eq

def box30328_10_gram35 : Tree 12 := .close 4 0x75b0b0a7a07272a0
private theorem box30328_10_gram35_checked : box30328_10_gram35.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram35_run (by decide +kernel)

private def box30328_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram34_right.bind (run row30328Orientation.signs 25 0x65b065a0a67065707650b0a7a076a6b56075b0656052a0516570a1b7607272a07120a07272a0a0b7a07272a0a07272507230))).map Grid.toRows)
private def box30328_10_gram36_run0 : Option (Grid 12) := box30328_10_gram36_run0Rows.map Grid.ofRows
private theorem box30328_10_gram36_run0_eq : (box30328_10_gram34_right.bind (run row30328Orientation.signs 25 0x65b065a0a67065707650b0a7a076a6b56075b0656052a0516570a1b7607272a07120a07272a0a0b7a07272a0a07272507230)) = box30328_10_gram36_run0 := by decide +kernel

private theorem box30328_10_gram36_run : box30328_10_gram34_right.bind (run row30328Orientation.signs 25 0x65b065a0a67065707650b0a7a076a6b56075b0656052a0516570a1b7607272a07120a07272a0a0b7a07272a0a07272507230) = box30328_10_gram36_run0 :=
  box30328_10_gram36_run0_eq

def box30328_10_gram36 : Tree 12 := .close 25 0x65b065a0a67065707650b0a7a076a6b56075b0656052a0516570a1b7607272a07120a07272a0a0b7a07272a0a07272507230
private theorem box30328_10_gram36_checked : box30328_10_gram36.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram36_run (by decide +kernel)

def box30328_10_gram34 : Tree 12 := .split 4 0xb0a7a052b0512150 0 7 (89047139133544) box30328_10_gram35 box30328_10_gram36
private theorem box30328_10_gram34_checked : box30328_10_gram34.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram34_run box30328_10_gram34_left_eq box30328_10_gram34_right_eq box30328_10_gram35_checked box30328_10_gram36_checked

private def box30328_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram33_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_10_gram37_run0 : Option (Grid 12) := box30328_10_gram37_run0Rows.map Grid.ofRows
private theorem box30328_10_gram37_run0_eq : (box30328_10_gram33_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_10_gram37_run0 := by decide +kernel

private theorem box30328_10_gram37_run : box30328_10_gram33_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_10_gram37_run0 :=
  box30328_10_gram37_run0_eq

private def box30328_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram37_run0 0 0 0 7 (89047139133544) false).map Grid.toRows)
private def box30328_10_gram37_left : Option (Grid 12) := box30328_10_gram37_leftRows.map Grid.ofRows
private theorem box30328_10_gram37_left_eq : splitChild? row30328Orientation.signs box30328_10_gram37_run0 0 0 0 7 (89047139133544) false = box30328_10_gram37_left := by decide +kernel

private def box30328_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram37_run0 0 0 0 7 (89047139133544) true).map Grid.toRows)
private def box30328_10_gram37_right : Option (Grid 12) := box30328_10_gram37_rightRows.map Grid.ofRows
private theorem box30328_10_gram37_right_eq : splitChild? row30328Orientation.signs box30328_10_gram37_run0 0 0 0 7 (89047139133544) true = box30328_10_gram37_right := by decide +kernel

private def box30328_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram37_left.bind (run row30328Orientation.signs 16 0x50b7b0a770b5b075b052a051b210a1b7b0a771a5a051a1b771a5a1b771207250))).map Grid.toRows)
private def box30328_10_gram38_run0 : Option (Grid 12) := box30328_10_gram38_run0Rows.map Grid.ofRows
private theorem box30328_10_gram38_run0_eq : (box30328_10_gram37_left.bind (run row30328Orientation.signs 16 0x50b7b0a770b5b075b052a051b210a1b7b0a771a5a051a1b771a5a1b771207250)) = box30328_10_gram38_run0 := by decide +kernel

private theorem box30328_10_gram38_run : box30328_10_gram37_left.bind (run row30328Orientation.signs 16 0x50b7b0a770b5b075b052a051b210a1b7b0a771a5a051a1b771a5a1b771207250) = box30328_10_gram38_run0 :=
  box30328_10_gram38_run0_eq

def box30328_10_gram38 : Tree 12 := .close 16 0x50b7b0a770b5b075b052a051b210a1b7b0a771a5a051a1b771a5a1b771207250
private theorem box30328_10_gram38_checked : box30328_10_gram38.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram38_run (by decide +kernel)

private def box30328_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram37_right.bind (run row30328Orientation.signs 20 0x50727250721072b571a5a120b210a0b7a072b05272a0b210b0a7a051a1b771a5a1b7712072507230))).map Grid.toRows)
private def box30328_10_gram39_run0 : Option (Grid 12) := box30328_10_gram39_run0Rows.map Grid.ofRows
private theorem box30328_10_gram39_run0_eq : (box30328_10_gram37_right.bind (run row30328Orientation.signs 20 0x50727250721072b571a5a120b210a0b7a072b05272a0b210b0a7a051a1b771a5a1b7712072507230)) = box30328_10_gram39_run0 := by decide +kernel

private theorem box30328_10_gram39_run : box30328_10_gram37_right.bind (run row30328Orientation.signs 20 0x50727250721072b571a5a120b210a0b7a072b05272a0b210b0a7a051a1b771a5a1b7712072507230) = box30328_10_gram39_run0 :=
  box30328_10_gram39_run0_eq

def box30328_10_gram39 : Tree 12 := .close 20 0x50727250721072b571a5a120b210a0b7a072b05272a0b210b0a7a051a1b771a5a1b7712072507230
private theorem box30328_10_gram39_checked : box30328_10_gram39.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram39_run (by decide +kernel)

def box30328_10_gram37 : Tree 12 := .split 1 0x2150 0 7 (89047139133544) box30328_10_gram38 box30328_10_gram39
private theorem box30328_10_gram37_checked : box30328_10_gram37.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram37_run box30328_10_gram37_left_eq box30328_10_gram37_right_eq box30328_10_gram38_checked box30328_10_gram39_checked

def box30328_10_gram33 : Tree 12 := .split 3 0x71a5a1b5ba75 0 5 (89047139133544) box30328_10_gram34 box30328_10_gram37
private theorem box30328_10_gram33_checked : box30328_10_gram33.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram33_run box30328_10_gram33_left_eq box30328_10_gram33_right_eq box30328_10_gram34_checked box30328_10_gram37_checked

def box30328_10_gram15 : Tree 12 := .split 1 0x7230 5 7 (-161311345794201) box30328_10_gram16 box30328_10_gram33
private theorem box30328_10_gram15_checked : box30328_10_gram15.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram15_run box30328_10_gram15_left_eq box30328_10_gram15_right_eq box30328_10_gram16_checked box30328_10_gram33_checked

def box30328_10_gram11 : Tree 12 := .split 0 0x0 0 7 (65692610834925) box30328_10_gram12 box30328_10_gram15
private theorem box30328_10_gram11_checked : box30328_10_gram11.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram11_run box30328_10_gram11_left_eq box30328_10_gram11_right_eq box30328_10_gram12_checked box30328_10_gram15_checked

def box30328_10_gram3 : Tree 12 := .split 0 0x0 0 5 (65692610834925) box30328_10_gram4 box30328_10_gram11
private theorem box30328_10_gram3_checked : box30328_10_gram3.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram3_run box30328_10_gram3_left_eq box30328_10_gram3_right_eq box30328_10_gram4_checked box30328_10_gram11_checked

private def box30328_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram2_right.bind (run row30328Orientation.signs 9 0x607265b772a68075a6b765a787b572a5ba75))).map Grid.toRows)
private def box30328_10_gram40_run0 : Option (Grid 12) := box30328_10_gram40_run0Rows.map Grid.ofRows
private theorem box30328_10_gram40_run0_eq : (box30328_10_gram2_right.bind (run row30328Orientation.signs 9 0x607265b772a68075a6b765a787b572a5ba75)) = box30328_10_gram40_run0 := by decide +kernel

private theorem box30328_10_gram40_run : box30328_10_gram2_right.bind (run row30328Orientation.signs 9 0x607265b772a68075a6b765a787b572a5ba75) = box30328_10_gram40_run0 :=
  box30328_10_gram40_run0_eq

private def box30328_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram40_run0 0 0 0 5 (65692610834925) false).map Grid.toRows)
private def box30328_10_gram40_left : Option (Grid 12) := box30328_10_gram40_leftRows.map Grid.ofRows
private theorem box30328_10_gram40_left_eq : splitChild? row30328Orientation.signs box30328_10_gram40_run0 0 0 0 5 (65692610834925) false = box30328_10_gram40_left := by decide +kernel

private def box30328_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram40_run0 0 0 0 5 (65692610834925) true).map Grid.toRows)
private def box30328_10_gram40_right : Option (Grid 12) := box30328_10_gram40_rightRows.map Grid.ofRows
private theorem box30328_10_gram40_right_eq : splitChild? row30328Orientation.signs box30328_10_gram40_run0 0 0 0 5 (65692610834925) true = box30328_10_gram40_right := by decide +kernel

private def box30328_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram40_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150))).map Grid.toRows)
private def box30328_10_gram41_run0 : Option (Grid 12) := box30328_10_gram41_run0Rows.map Grid.ofRows
private theorem box30328_10_gram41_run0_eq : (box30328_10_gram40_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150)) = box30328_10_gram41_run0 := by decide +kernel

private theorem box30328_10_gram41_run : box30328_10_gram40_left.bind (run row30328Orientation.signs 7 0x7065708360525021657087502150) = box30328_10_gram41_run0 :=
  box30328_10_gram41_run0_eq

def box30328_10_gram41 : Tree 12 := .close 7 0x7065708360525021657087502150
private theorem box30328_10_gram41_checked : box30328_10_gram41.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram41_run (by decide +kernel)

private def box30328_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram40_right.bind (run row30328Orientation.signs 6 0x657075607650652060756052))).map Grid.toRows)
private def box30328_10_gram42_run0 : Option (Grid 12) := box30328_10_gram42_run0Rows.map Grid.ofRows
private theorem box30328_10_gram42_run0_eq : (box30328_10_gram40_right.bind (run row30328Orientation.signs 6 0x657075607650652060756052)) = box30328_10_gram42_run0 := by decide +kernel

private theorem box30328_10_gram42_run : box30328_10_gram40_right.bind (run row30328Orientation.signs 6 0x657075607650652060756052) = box30328_10_gram42_run0 :=
  box30328_10_gram42_run0_eq

def box30328_10_gram42 : Tree 12 := .close 6 0x657075607650652060756052
private theorem box30328_10_gram42_checked : box30328_10_gram42.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram42_run (by decide +kernel)

def box30328_10_gram40 : Tree 12 := .split 9 0x607265b772a68075a6b765a787b572a5ba75 0 5 (65692610834925) box30328_10_gram41 box30328_10_gram42
private theorem box30328_10_gram40_checked : box30328_10_gram40.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram40_run box30328_10_gram40_left_eq box30328_10_gram40_right_eq box30328_10_gram41_checked box30328_10_gram42_checked

def box30328_10_gram2 : Tree 12 := .split 0 0x0 5 7 (-116802910961758) box30328_10_gram3 box30328_10_gram40
theorem box30328_10_gram2_checked : box30328_10_gram2.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram2_run box30328_10_gram2_left_eq box30328_10_gram2_right_eq box30328_10_gram3_checked box30328_10_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
