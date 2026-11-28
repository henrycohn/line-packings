module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11109_8_start : Option (Grid 12) := box11109_8_startRows.map Grid.ofRows
private theorem box11109_8_start_eq : (some (angleStart row11109Pattern row11109Cuts (206743370393976, 207112806300908))) = box11109_8_start := by decide +kernel

private def box11109_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_start.bind (run row11109Orientation.signs 1 0xa697))).map Grid.toRows)
private def box11109_8_gram0_run0 : Option (Grid 12) := box11109_8_gram0_run0Rows.map Grid.ofRows
private theorem box11109_8_gram0_run0_eq : (box11109_8_start.bind (run row11109Orientation.signs 1 0xa697)) = box11109_8_gram0_run0 := by decide +kernel

private theorem box11109_8_gram0_run : box11109_8_start.bind (run row11109Orientation.signs 1 0xa697) = box11109_8_gram0_run0 :=
  box11109_8_gram0_run0_eq

private def box11109_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram0_run0 0 0 4 5 (114671920349500) false).map Grid.toRows)
private def box11109_8_gram0_left : Option (Grid 12) := box11109_8_gram0_leftRows.map Grid.ofRows
private theorem box11109_8_gram0_left_eq : splitChild? row11109Orientation.signs box11109_8_gram0_run0 0 0 4 5 (114671920349500) false = box11109_8_gram0_left := by decide +kernel

private def box11109_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram0_run0 0 0 4 5 (114671920349500) true).map Grid.toRows)
private def box11109_8_gram0_right : Option (Grid 12) := box11109_8_gram0_rightRows.map Grid.ofRows
private theorem box11109_8_gram0_right_eq : splitChild? row11109Orientation.signs box11109_8_gram0_run0 0 0 4 5 (114671920349500) true = box11109_8_gram0_right := by decide +kernel

private theorem box11109_8_gram1_run : box11109_8_gram0_left.bind (run row11109Orientation.signs 0 0x0) = box11109_8_gram0_left :=
  run_from_zero row11109Orientation.signs 0 box11109_8_gram0_left

private def box11109_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram0_left 0 0 5 9 (-114671920349500) false).map Grid.toRows)
private def box11109_8_gram1_left : Option (Grid 12) := box11109_8_gram1_leftRows.map Grid.ofRows
private theorem box11109_8_gram1_left_eq : splitChild? row11109Orientation.signs box11109_8_gram0_left 0 0 5 9 (-114671920349500) false = box11109_8_gram1_left := by decide +kernel

private def box11109_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram0_left 0 0 5 9 (-114671920349500) true).map Grid.toRows)
private def box11109_8_gram1_right : Option (Grid 12) := box11109_8_gram1_rightRows.map Grid.ofRows
private theorem box11109_8_gram1_right_eq : splitChild? row11109Orientation.signs box11109_8_gram0_left 0 0 5 9 (-114671920349500) true = box11109_8_gram1_right := by decide +kernel

private def box11109_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_8_gram2_run0 : Option (Grid 12) := box11109_8_gram2_run0Rows.map Grid.ofRows
private theorem box11109_8_gram2_run0_eq : (box11109_8_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_8_gram2_run0 := by decide +kernel

private theorem box11109_8_gram2_run : box11109_8_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_8_gram2_run0 :=
  box11109_8_gram2_run0_eq

def box11109_8_gram2 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_8_gram2_checked : box11109_8_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box11109_8_gram2_run (by decide +kernel)

private theorem box11109_8_gram3_run : box11109_8_gram1_right.bind (run row11109Orientation.signs 0 0x0) = box11109_8_gram1_right :=
  run_from_zero row11109Orientation.signs 0 box11109_8_gram1_right

private def box11109_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram1_right 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box11109_8_gram3_left : Option (Grid 12) := box11109_8_gram3_leftRows.map Grid.ofRows
private theorem box11109_8_gram3_left_eq : splitChild? row11109Orientation.signs box11109_8_gram1_right 0 0 4 5 (68451477373796) false = box11109_8_gram3_left := by decide +kernel

private def box11109_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram1_right 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box11109_8_gram3_right : Option (Grid 12) := box11109_8_gram3_rightRows.map Grid.ofRows
private theorem box11109_8_gram3_right_eq : splitChild? row11109Orientation.signs box11109_8_gram1_right 0 0 4 5 (68451477373796) true = box11109_8_gram3_right := by decide +kernel

private theorem box11109_8_gram4_run : box11109_8_gram3_left.bind (run row11109Orientation.signs 0 0x0) = box11109_8_gram3_left :=
  run_from_zero row11109Orientation.signs 0 box11109_8_gram3_left

private def box11109_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram3_left 0 0 5 9 (-68451477373796) false).map Grid.toRows)
private def box11109_8_gram4_left : Option (Grid 12) := box11109_8_gram4_leftRows.map Grid.ofRows
private theorem box11109_8_gram4_left_eq : splitChild? row11109Orientation.signs box11109_8_gram3_left 0 0 5 9 (-68451477373796) false = box11109_8_gram4_left := by decide +kernel

private def box11109_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram3_left 0 0 5 9 (-68451477373796) true).map Grid.toRows)
private def box11109_8_gram4_right : Option (Grid 12) := box11109_8_gram4_rightRows.map Grid.ofRows
private theorem box11109_8_gram4_right_eq : splitChild? row11109Orientation.signs box11109_8_gram3_left 0 0 5 9 (-68451477373796) true = box11109_8_gram4_right := by decide +kernel

private def box11109_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram4_left.bind (run row11109Orientation.signs 1 0x98b5))).map Grid.toRows)
private def box11109_8_gram5_run0 : Option (Grid 12) := box11109_8_gram5_run0Rows.map Grid.ofRows
private theorem box11109_8_gram5_run0_eq : (box11109_8_gram4_left.bind (run row11109Orientation.signs 1 0x98b5)) = box11109_8_gram5_run0 := by decide +kernel

private theorem box11109_8_gram5_run : box11109_8_gram4_left.bind (run row11109Orientation.signs 1 0x98b5) = box11109_8_gram5_run0 :=
  box11109_8_gram5_run0_eq

private def box11109_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram5_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box11109_8_gram5_left : Option (Grid 12) := box11109_8_gram5_leftRows.map Grid.ofRows
private theorem box11109_8_gram5_left_eq : splitChild? row11109Orientation.signs box11109_8_gram5_run0 0 0 4 5 (45341255885944) false = box11109_8_gram5_left := by decide +kernel

private def box11109_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram5_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box11109_8_gram5_right : Option (Grid 12) := box11109_8_gram5_rightRows.map Grid.ofRows
private theorem box11109_8_gram5_right_eq : splitChild? row11109Orientation.signs box11109_8_gram5_run0 0 0 4 5 (45341255885944) true = box11109_8_gram5_right := by decide +kernel

private def box11109_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram5_left.bind (run row11109Orientation.signs 9 0x87a5a8958795a964a654a6b97596b6a56594))).map Grid.toRows)
private def box11109_8_gram6_run0 : Option (Grid 12) := box11109_8_gram6_run0Rows.map Grid.ofRows
private theorem box11109_8_gram6_run0_eq : (box11109_8_gram5_left.bind (run row11109Orientation.signs 9 0x87a5a8958795a964a654a6b97596b6a56594)) = box11109_8_gram6_run0 := by decide +kernel

private theorem box11109_8_gram6_run : box11109_8_gram5_left.bind (run row11109Orientation.signs 9 0x87a5a8958795a964a654a6b97596b6a56594) = box11109_8_gram6_run0 :=
  box11109_8_gram6_run0_eq

def box11109_8_gram6 : Tree 12 := .close 9 0x87a5a8958795a964a654a6b97596b6a56594
private theorem box11109_8_gram6_checked : box11109_8_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box11109_8_gram6_run (by decide +kernel)

private def box11109_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram5_right.bind (run row11109Orientation.signs 10 0x85a995b898a7a8978795a85275a975966594a254))).map Grid.toRows)
private def box11109_8_gram7_run0 : Option (Grid 12) := box11109_8_gram7_run0Rows.map Grid.ofRows
private theorem box11109_8_gram7_run0_eq : (box11109_8_gram5_right.bind (run row11109Orientation.signs 10 0x85a995b898a7a8978795a85275a975966594a254)) = box11109_8_gram7_run0 := by decide +kernel

private theorem box11109_8_gram7_run : box11109_8_gram5_right.bind (run row11109Orientation.signs 10 0x85a995b898a7a8978795a85275a975966594a254) = box11109_8_gram7_run0 :=
  box11109_8_gram7_run0_eq

def box11109_8_gram7 : Tree 12 := .close 10 0x85a995b898a7a8978795a85275a975966594a254
private theorem box11109_8_gram7_checked : box11109_8_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box11109_8_gram7_run (by decide +kernel)

def box11109_8_gram5 : Tree 12 := .split 1 0x98b5 4 5 (45341255885944) box11109_8_gram6 box11109_8_gram7
private theorem box11109_8_gram5_checked : box11109_8_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box11109_8_gram5_run box11109_8_gram5_left_eq box11109_8_gram5_right_eq box11109_8_gram6_checked box11109_8_gram7_checked

private def box11109_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a654a6b9b496b6956594))).map Grid.toRows)
private def box11109_8_gram8_run0 : Option (Grid 12) := box11109_8_gram8_run0Rows.map Grid.ofRows
private theorem box11109_8_gram8_run0_eq : (box11109_8_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a654a6b9b496b6956594)) = box11109_8_gram8_run0 := by decide +kernel

private theorem box11109_8_gram8_run : box11109_8_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a654a6b9b496b6956594) = box11109_8_gram8_run0 :=
  box11109_8_gram8_run0_eq

def box11109_8_gram8 : Tree 12 := .close 8 0xb6a9b694a964a654a6b9b496b6956594
private theorem box11109_8_gram8_checked : box11109_8_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11109_8_gram8_run (by decide +kernel)

def box11109_8_gram4 : Tree 12 := .split 0 0x0 5 9 (-68451477373796) box11109_8_gram5 box11109_8_gram8
private theorem box11109_8_gram4_checked : box11109_8_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_8_gram4_run box11109_8_gram4_left_eq box11109_8_gram4_right_eq box11109_8_gram5_checked box11109_8_gram8_checked

private def box11109_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452))).map Grid.toRows)
private def box11109_8_gram9_run0 : Option (Grid 12) := box11109_8_gram9_run0Rows.map Grid.ofRows
private theorem box11109_8_gram9_run0_eq : (box11109_8_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452)) = box11109_8_gram9_run0 := by decide +kernel

private theorem box11109_8_gram9_run : box11109_8_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452) = box11109_8_gram9_run0 :=
  box11109_8_gram9_run0_eq

private def box11109_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram9_run0 0 0 5 9 (-68451477373796) false).map Grid.toRows)
private def box11109_8_gram9_left : Option (Grid 12) := box11109_8_gram9_leftRows.map Grid.ofRows
private theorem box11109_8_gram9_left_eq : splitChild? row11109Orientation.signs box11109_8_gram9_run0 0 0 5 9 (-68451477373796) false = box11109_8_gram9_left := by decide +kernel

private def box11109_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram9_run0 0 0 5 9 (-68451477373796) true).map Grid.toRows)
private def box11109_8_gram9_right : Option (Grid 12) := box11109_8_gram9_rightRows.map Grid.ofRows
private theorem box11109_8_gram9_right_eq : splitChild? row11109Orientation.signs box11109_8_gram9_run0 0 0 5 9 (-68451477373796) true = box11109_8_gram9_right := by decide +kernel

private def box11109_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram9_left.bind (run row11109Orientation.signs 2 0x98b56594))).map Grid.toRows)
private def box11109_8_gram10_run0 : Option (Grid 12) := box11109_8_gram10_run0Rows.map Grid.ofRows
private theorem box11109_8_gram10_run0_eq : (box11109_8_gram9_left.bind (run row11109Orientation.signs 2 0x98b56594)) = box11109_8_gram10_run0 := by decide +kernel

private theorem box11109_8_gram10_run : box11109_8_gram9_left.bind (run row11109Orientation.signs 2 0x98b56594) = box11109_8_gram10_run0 :=
  box11109_8_gram10_run0_eq

private def box11109_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram10_run0 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box11109_8_gram10_left : Option (Grid 12) := box11109_8_gram10_leftRows.map Grid.ofRows
private theorem box11109_8_gram10_left_eq : splitChild? row11109Orientation.signs box11109_8_gram10_run0 0 0 4 5 (91561698861648) false = box11109_8_gram10_left := by decide +kernel

private def box11109_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_8_gram10_run0 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box11109_8_gram10_right : Option (Grid 12) := box11109_8_gram10_rightRows.map Grid.ofRows
private theorem box11109_8_gram10_right_eq : splitChild? row11109Orientation.signs box11109_8_gram10_run0 0 0 4 5 (91561698861648) true = box11109_8_gram10_right := by decide +kernel

private def box11109_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram10_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254))).map Grid.toRows)
private def box11109_8_gram11_run0 : Option (Grid 12) := box11109_8_gram11_run0Rows.map Grid.ofRows
private theorem box11109_8_gram11_run0_eq : (box11109_8_gram10_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254)) = box11109_8_gram11_run0 := by decide +kernel

private theorem box11109_8_gram11_run : box11109_8_gram10_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254) = box11109_8_gram11_run0 :=
  box11109_8_gram11_run0_eq

def box11109_8_gram11 : Tree 12 := .close 7 0x948684658694865484a5a852a254
private theorem box11109_8_gram11_checked : box11109_8_gram11.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box11109_8_gram11_run (by decide +kernel)

private def box11109_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram10_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452))).map Grid.toRows)
private def box11109_8_gram12_run0 : Option (Grid 12) := box11109_8_gram12_run0Rows.map Grid.ofRows
private theorem box11109_8_gram12_run0_eq : (box11109_8_gram10_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452)) = box11109_8_gram12_run0 := by decide +kernel

private theorem box11109_8_gram12_run : box11109_8_gram10_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452) = box11109_8_gram12_run0 :=
  box11109_8_gram12_run0_eq

def box11109_8_gram12 : Tree 12 := .close 7 0x6498849684a58465869486548452
private theorem box11109_8_gram12_checked : box11109_8_gram12.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box11109_8_gram12_run (by decide +kernel)

def box11109_8_gram10 : Tree 12 := .split 2 0x98b56594 4 5 (91561698861648) box11109_8_gram11 box11109_8_gram12
private theorem box11109_8_gram10_checked : box11109_8_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box11109_8_gram10_run box11109_8_gram10_left_eq box11109_8_gram10_right_eq box11109_8_gram11_checked box11109_8_gram12_checked

private def box11109_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram9_right.bind (run row11109Orientation.signs 11 0x95b895a898b598a5a89595b898a5a875879575a998b5))).map Grid.toRows)
private def box11109_8_gram13_run0 : Option (Grid 12) := box11109_8_gram13_run0Rows.map Grid.ofRows
private theorem box11109_8_gram13_run0_eq : (box11109_8_gram9_right.bind (run row11109Orientation.signs 11 0x95b895a898b598a5a89595b898a5a875879575a998b5)) = box11109_8_gram13_run0 := by decide +kernel

private theorem box11109_8_gram13_run : box11109_8_gram9_right.bind (run row11109Orientation.signs 11 0x95b895a898b598a5a89595b898a5a875879575a998b5) = box11109_8_gram13_run0 :=
  box11109_8_gram13_run0_eq

def box11109_8_gram13 : Tree 12 := .close 11 0x95b895a898b598a5a89595b898a5a875879575a998b5
private theorem box11109_8_gram13_checked : box11109_8_gram13.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11109_8_gram13_run (by decide +kernel)

def box11109_8_gram9 : Tree 12 := .split 4 0x84a5a852a2548452 5 9 (-68451477373796) box11109_8_gram10 box11109_8_gram13
private theorem box11109_8_gram9_checked : box11109_8_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11109_8_gram9_run box11109_8_gram9_left_eq box11109_8_gram9_right_eq box11109_8_gram10_checked box11109_8_gram13_checked

def box11109_8_gram3 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box11109_8_gram4 box11109_8_gram9
private theorem box11109_8_gram3_checked : box11109_8_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11109_8_gram3_run box11109_8_gram3_left_eq box11109_8_gram3_right_eq box11109_8_gram4_checked box11109_8_gram9_checked

def box11109_8_gram1 : Tree 12 := .split 0 0x0 5 9 (-114671920349500) box11109_8_gram2 box11109_8_gram3
private theorem box11109_8_gram1_checked : box11109_8_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11109_8_gram1_run box11109_8_gram1_left_eq box11109_8_gram1_right_eq box11109_8_gram2_checked box11109_8_gram3_checked

private def box11109_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_8_gram0_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_8_gram14_run0 : Option (Grid 12) := box11109_8_gram14_run0Rows.map Grid.ofRows
private theorem box11109_8_gram14_run0_eq : (box11109_8_gram0_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_8_gram14_run0 := by decide +kernel

private theorem box11109_8_gram14_run : box11109_8_gram0_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_8_gram14_run0 :=
  box11109_8_gram14_run0_eq

def box11109_8_gram14 : Tree 12 := .close 1 0x42a5
private theorem box11109_8_gram14_checked : box11109_8_gram14.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11109_8_gram14_run (by decide +kernel)

def box11109_8_gram0 : Tree 12 := .split 1 0xa697 4 5 (114671920349500) box11109_8_gram1 box11109_8_gram14
private theorem box11109_8_gram0_checked : box11109_8_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_8_start = true :=
  Tree.checkToFrom_split_eq box11109_8_gram0_run box11109_8_gram0_left_eq box11109_8_gram0_right_eq box11109_8_gram1_checked box11109_8_gram14_checked

def box11109_8 : CoherenceTree 12 := .box box11109_8_gram0

theorem box11109_8_checked : box11109_8.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11109_8_gram0)
    box11109_8_start_eq box11109_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
