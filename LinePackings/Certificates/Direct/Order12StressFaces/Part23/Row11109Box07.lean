module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11109Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11109 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11109_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11109Pattern row11109Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11109_7_start : Option (Grid 12) := box11109_7_startRows.map Grid.ofRows
private theorem box11109_7_start_eq : (some (angleStart row11109Pattern row11109Cuts (206373934487043, 206743370393976))) = box11109_7_start := by decide +kernel

private theorem box11109_7_gram0_run : box11109_7_start.bind (run row11109Orientation.signs 0 0x0) = box11109_7_start :=
  run_from_zero row11109Orientation.signs 0 box11109_7_start

private def box11109_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_start 0 0 4 5 (113944985933378) false).map Grid.toRows)
private def box11109_7_gram0_left : Option (Grid 12) := box11109_7_gram0_leftRows.map Grid.ofRows
private theorem box11109_7_gram0_left_eq : splitChild? row11109Orientation.signs box11109_7_start 0 0 4 5 (113944985933378) false = box11109_7_gram0_left := by decide +kernel

private def box11109_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_start 0 0 4 5 (113944985933378) true).map Grid.toRows)
private def box11109_7_gram0_right : Option (Grid 12) := box11109_7_gram0_rightRows.map Grid.ofRows
private theorem box11109_7_gram0_right_eq : splitChild? row11109Orientation.signs box11109_7_start 0 0 4 5 (113944985933378) true = box11109_7_gram0_right := by decide +kernel

private theorem box11109_7_gram1_run : box11109_7_gram0_left.bind (run row11109Orientation.signs 0 0x0) = box11109_7_gram0_left :=
  run_from_zero row11109Orientation.signs 0 box11109_7_gram0_left

private def box11109_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram0_left 0 0 5 9 (-113944985933378) false).map Grid.toRows)
private def box11109_7_gram1_left : Option (Grid 12) := box11109_7_gram1_leftRows.map Grid.ofRows
private theorem box11109_7_gram1_left_eq : splitChild? row11109Orientation.signs box11109_7_gram0_left 0 0 5 9 (-113944985933378) false = box11109_7_gram1_left := by decide +kernel

private def box11109_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram0_left 0 0 5 9 (-113944985933378) true).map Grid.toRows)
private def box11109_7_gram1_right : Option (Grid 12) := box11109_7_gram1_rightRows.map Grid.ofRows
private theorem box11109_7_gram1_right_eq : splitChild? row11109Orientation.signs box11109_7_gram0_left 0 0 5 9 (-113944985933378) true = box11109_7_gram1_right := by decide +kernel

private def box11109_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5))).map Grid.toRows)
private def box11109_7_gram2_run0 : Option (Grid 12) := box11109_7_gram2_run0Rows.map Grid.ofRows
private theorem box11109_7_gram2_run0_eq : (box11109_7_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5)) = box11109_7_gram2_run0 := by decide +kernel

private theorem box11109_7_gram2_run : box11109_7_gram1_left.bind (run row11109Orientation.signs 5 0x85b995b898b595b898b5) = box11109_7_gram2_run0 :=
  box11109_7_gram2_run0_eq

def box11109_7_gram2 : Tree 12 := .close 5 0x85b995b898b595b898b5
private theorem box11109_7_gram2_checked : box11109_7_gram2.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box11109_7_gram2_run (by decide +kernel)

private theorem box11109_7_gram3_run : box11109_7_gram1_right.bind (run row11109Orientation.signs 0 0x0) = box11109_7_gram1_right :=
  run_from_zero row11109Orientation.signs 0 box11109_7_gram1_right

private def box11109_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram1_right 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box11109_7_gram3_left : Option (Grid 12) := box11109_7_gram3_leftRows.map Grid.ofRows
private theorem box11109_7_gram3_left_eq : splitChild? row11109Orientation.signs box11109_7_gram1_right 0 0 4 5 (67545793703079) false = box11109_7_gram3_left := by decide +kernel

private def box11109_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram1_right 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box11109_7_gram3_right : Option (Grid 12) := box11109_7_gram3_rightRows.map Grid.ofRows
private theorem box11109_7_gram3_right_eq : splitChild? row11109Orientation.signs box11109_7_gram1_right 0 0 4 5 (67545793703079) true = box11109_7_gram3_right := by decide +kernel

private theorem box11109_7_gram4_run : box11109_7_gram3_left.bind (run row11109Orientation.signs 0 0x0) = box11109_7_gram3_left :=
  run_from_zero row11109Orientation.signs 0 box11109_7_gram3_left

private def box11109_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram3_left 0 0 5 9 (-67545793703079) false).map Grid.toRows)
private def box11109_7_gram4_left : Option (Grid 12) := box11109_7_gram4_leftRows.map Grid.ofRows
private theorem box11109_7_gram4_left_eq : splitChild? row11109Orientation.signs box11109_7_gram3_left 0 0 5 9 (-67545793703079) false = box11109_7_gram4_left := by decide +kernel

private def box11109_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram3_left 0 0 5 9 (-67545793703079) true).map Grid.toRows)
private def box11109_7_gram4_right : Option (Grid 12) := box11109_7_gram4_rightRows.map Grid.ofRows
private theorem box11109_7_gram4_right_eq : splitChild? row11109Orientation.signs box11109_7_gram3_left 0 0 5 9 (-67545793703079) true = box11109_7_gram4_right := by decide +kernel

private def box11109_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram4_left.bind (run row11109Orientation.signs 11 0x98a7a8978795a985a8757598879575a9759698b56594))).map Grid.toRows)
private def box11109_7_gram5_run0 : Option (Grid 12) := box11109_7_gram5_run0Rows.map Grid.ofRows
private theorem box11109_7_gram5_run0_eq : (box11109_7_gram4_left.bind (run row11109Orientation.signs 11 0x98a7a8978795a985a8757598879575a9759698b56594)) = box11109_7_gram5_run0 := by decide +kernel

private theorem box11109_7_gram5_run : box11109_7_gram4_left.bind (run row11109Orientation.signs 11 0x98a7a8978795a985a8757598879575a9759698b56594) = box11109_7_gram5_run0 :=
  box11109_7_gram5_run0_eq

def box11109_7_gram5 : Tree 12 := .close 11 0x98a7a8978795a985a8757598879575a9759698b56594
private theorem box11109_7_gram5_checked : box11109_7_gram5.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box11109_7_gram5_run (by decide +kernel)

private def box11109_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a6b9b496b695a6956594))).map Grid.toRows)
private def box11109_7_gram6_run0 : Option (Grid 12) := box11109_7_gram6_run0Rows.map Grid.ofRows
private theorem box11109_7_gram6_run0_eq : (box11109_7_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a6b9b496b695a6956594)) = box11109_7_gram6_run0 := by decide +kernel

private theorem box11109_7_gram6_run : box11109_7_gram4_right.bind (run row11109Orientation.signs 8 0xb6a9b694a964a6b9b496b695a6956594) = box11109_7_gram6_run0 :=
  box11109_7_gram6_run0_eq

def box11109_7_gram6 : Tree 12 := .close 8 0xb6a9b694a964a6b9b496b695a6956594
private theorem box11109_7_gram6_checked : box11109_7_gram6.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box11109_7_gram6_run (by decide +kernel)

def box11109_7_gram4 : Tree 12 := .split 0 0x0 5 9 (-67545793703079) box11109_7_gram5 box11109_7_gram6
private theorem box11109_7_gram4_checked : box11109_7_gram4.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box11109_7_gram4_run box11109_7_gram4_left_eq box11109_7_gram4_right_eq box11109_7_gram5_checked box11109_7_gram6_checked

private def box11109_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452))).map Grid.toRows)
private def box11109_7_gram7_run0 : Option (Grid 12) := box11109_7_gram7_run0Rows.map Grid.ofRows
private theorem box11109_7_gram7_run0_eq : (box11109_7_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452)) = box11109_7_gram7_run0 := by decide +kernel

private theorem box11109_7_gram7_run : box11109_7_gram3_right.bind (run row11109Orientation.signs 4 0x84a5a852a2548452) = box11109_7_gram7_run0 :=
  box11109_7_gram7_run0_eq

private def box11109_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram7_run0 0 0 5 9 (-67545793703079) false).map Grid.toRows)
private def box11109_7_gram7_left : Option (Grid 12) := box11109_7_gram7_leftRows.map Grid.ofRows
private theorem box11109_7_gram7_left_eq : splitChild? row11109Orientation.signs box11109_7_gram7_run0 0 0 5 9 (-67545793703079) false = box11109_7_gram7_left := by decide +kernel

private def box11109_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram7_run0 0 0 5 9 (-67545793703079) true).map Grid.toRows)
private def box11109_7_gram7_right : Option (Grid 12) := box11109_7_gram7_rightRows.map Grid.ofRows
private theorem box11109_7_gram7_right_eq : splitChild? row11109Orientation.signs box11109_7_gram7_run0 0 0 5 9 (-67545793703079) true = box11109_7_gram7_right := by decide +kernel

private def box11109_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram7_left.bind (run row11109Orientation.signs 2 0x98b56594))).map Grid.toRows)
private def box11109_7_gram8_run0 : Option (Grid 12) := box11109_7_gram8_run0Rows.map Grid.ofRows
private theorem box11109_7_gram8_run0_eq : (box11109_7_gram7_left.bind (run row11109Orientation.signs 2 0x98b56594)) = box11109_7_gram8_run0 := by decide +kernel

private theorem box11109_7_gram8_run : box11109_7_gram7_left.bind (run row11109Orientation.signs 2 0x98b56594) = box11109_7_gram8_run0 :=
  box11109_7_gram8_run0_eq

private def box11109_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram8_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box11109_7_gram8_left : Option (Grid 12) := box11109_7_gram8_leftRows.map Grid.ofRows
private theorem box11109_7_gram8_left_eq : splitChild? row11109Orientation.signs box11109_7_gram8_run0 0 0 4 5 (90745389818228) false = box11109_7_gram8_left := by decide +kernel

private def box11109_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11109Orientation.signs box11109_7_gram8_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box11109_7_gram8_right : Option (Grid 12) := box11109_7_gram8_rightRows.map Grid.ofRows
private theorem box11109_7_gram8_right_eq : splitChild? row11109Orientation.signs box11109_7_gram8_run0 0 0 4 5 (90745389818228) true = box11109_7_gram8_right := by decide +kernel

private def box11109_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram8_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254))).map Grid.toRows)
private def box11109_7_gram9_run0 : Option (Grid 12) := box11109_7_gram9_run0Rows.map Grid.ofRows
private theorem box11109_7_gram9_run0_eq : (box11109_7_gram8_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254)) = box11109_7_gram9_run0 := by decide +kernel

private theorem box11109_7_gram9_run : box11109_7_gram8_left.bind (run row11109Orientation.signs 7 0x948684658694865484a5a852a254) = box11109_7_gram9_run0 :=
  box11109_7_gram9_run0_eq

def box11109_7_gram9 : Tree 12 := .close 7 0x948684658694865484a5a852a254
private theorem box11109_7_gram9_checked : box11109_7_gram9.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11109_7_gram9_run (by decide +kernel)

private def box11109_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram8_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452))).map Grid.toRows)
private def box11109_7_gram10_run0 : Option (Grid 12) := box11109_7_gram10_run0Rows.map Grid.ofRows
private theorem box11109_7_gram10_run0_eq : (box11109_7_gram8_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452)) = box11109_7_gram10_run0 := by decide +kernel

private theorem box11109_7_gram10_run : box11109_7_gram8_right.bind (run row11109Orientation.signs 7 0x6498849684a58465869486548452) = box11109_7_gram10_run0 :=
  box11109_7_gram10_run0_eq

def box11109_7_gram10 : Tree 12 := .close 7 0x6498849684a58465869486548452
private theorem box11109_7_gram10_checked : box11109_7_gram10.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box11109_7_gram10_run (by decide +kernel)

def box11109_7_gram8 : Tree 12 := .split 2 0x98b56594 4 5 (90745389818228) box11109_7_gram9 box11109_7_gram10
private theorem box11109_7_gram8_checked : box11109_7_gram8.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box11109_7_gram8_run box11109_7_gram8_left_eq box11109_7_gram8_right_eq box11109_7_gram9_checked box11109_7_gram10_checked

private def box11109_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram7_right.bind (run row11109Orientation.signs 10 0x95a898b598a5a89595b898a5a875879575a998b5))).map Grid.toRows)
private def box11109_7_gram11_run0 : Option (Grid 12) := box11109_7_gram11_run0Rows.map Grid.ofRows
private theorem box11109_7_gram11_run0_eq : (box11109_7_gram7_right.bind (run row11109Orientation.signs 10 0x95a898b598a5a89595b898a5a875879575a998b5)) = box11109_7_gram11_run0 := by decide +kernel

private theorem box11109_7_gram11_run : box11109_7_gram7_right.bind (run row11109Orientation.signs 10 0x95a898b598a5a89595b898a5a875879575a998b5) = box11109_7_gram11_run0 :=
  box11109_7_gram11_run0_eq

def box11109_7_gram11 : Tree 12 := .close 10 0x95a898b598a5a89595b898a5a875879575a998b5
private theorem box11109_7_gram11_checked : box11109_7_gram11.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11109_7_gram11_run (by decide +kernel)

def box11109_7_gram7 : Tree 12 := .split 4 0x84a5a852a2548452 5 9 (-67545793703079) box11109_7_gram8 box11109_7_gram11
private theorem box11109_7_gram7_checked : box11109_7_gram7.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11109_7_gram7_run box11109_7_gram7_left_eq box11109_7_gram7_right_eq box11109_7_gram8_checked box11109_7_gram11_checked

def box11109_7_gram3 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box11109_7_gram4 box11109_7_gram7
private theorem box11109_7_gram3_checked : box11109_7_gram3.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11109_7_gram3_run box11109_7_gram3_left_eq box11109_7_gram3_right_eq box11109_7_gram4_checked box11109_7_gram7_checked

def box11109_7_gram1 : Tree 12 := .split 0 0x0 5 9 (-113944985933378) box11109_7_gram2 box11109_7_gram3
private theorem box11109_7_gram1_checked : box11109_7_gram1.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11109_7_gram1_run box11109_7_gram1_left_eq box11109_7_gram1_right_eq box11109_7_gram2_checked box11109_7_gram3_checked

private def box11109_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11109_7_gram0_right.bind (run row11109Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11109_7_gram12_run0 : Option (Grid 12) := box11109_7_gram12_run0Rows.map Grid.ofRows
private theorem box11109_7_gram12_run0_eq : (box11109_7_gram0_right.bind (run row11109Orientation.signs 1 0x42a5)) = box11109_7_gram12_run0 := by decide +kernel

private theorem box11109_7_gram12_run : box11109_7_gram0_right.bind (run row11109Orientation.signs 1 0x42a5) = box11109_7_gram12_run0 :=
  box11109_7_gram12_run0_eq

def box11109_7_gram12 : Tree 12 := .close 1 0x42a5
private theorem box11109_7_gram12_checked : box11109_7_gram12.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11109_7_gram12_run (by decide +kernel)

def box11109_7_gram0 : Tree 12 := .split 0 0x0 4 5 (113944985933378) box11109_7_gram1 box11109_7_gram12
private theorem box11109_7_gram0_checked : box11109_7_gram0.checkToFrom row11109Orientation.signs (fun _ => false) box11109_7_start = true :=
  Tree.checkToFrom_split_eq box11109_7_gram0_run box11109_7_gram0_left_eq box11109_7_gram0_right_eq box11109_7_gram1_checked box11109_7_gram12_checked

def box11109_7 : CoherenceTree 12 := .box box11109_7_gram0

theorem box11109_7_checked : box11109_7.withAngles row11109Pattern row11109Orientation.signs row11109Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11109Pattern) (s := row11109Orientation.signs) (cuts := row11109Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11109_7_gram0)
    box11109_7_start_eq box11109_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
