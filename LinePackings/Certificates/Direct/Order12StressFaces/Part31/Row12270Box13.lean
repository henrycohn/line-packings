module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12270Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12270 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12270_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12270Pattern row12270Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12270_13_start : Option (Grid 12) := box12270_13_startRows.map Grid.ofRows
private theorem box12270_13_start_eq : (some (angleStart row12270Pattern row12270Cuts (208959985835573, 209329421742506))) = box12270_13_start := by decide +kernel

private def box12270_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_start.bind (run row12270Orientation.signs 9 0x2130321091a4a19491a4213097b6a194b052))).map Grid.toRows)
private def box12270_13_gram0_run0 : Option (Grid 12) := box12270_13_gram0_run0Rows.map Grid.ofRows
private theorem box12270_13_gram0_run0_eq : (box12270_13_start.bind (run row12270Orientation.signs 9 0x2130321091a4a19491a4213097b6a194b052)) = box12270_13_gram0_run0 := by decide +kernel

private theorem box12270_13_gram0_run : box12270_13_start.bind (run row12270Orientation.signs 9 0x2130321091a4a19491a4213097b6a194b052) = box12270_13_gram0_run0 :=
  box12270_13_gram0_run0_eq

private def box12270_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram0_run0 0 0 3 9 (111627858407474) false).map Grid.toRows)
private def box12270_13_gram0_left : Option (Grid 12) := box12270_13_gram0_leftRows.map Grid.ofRows
private theorem box12270_13_gram0_left_eq : splitChild? row12270Orientation.signs box12270_13_gram0_run0 0 0 3 9 (111627858407474) false = box12270_13_gram0_left := by decide +kernel

private def box12270_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram0_run0 0 0 3 9 (111627858407474) true).map Grid.toRows)
private def box12270_13_gram0_right : Option (Grid 12) := box12270_13_gram0_rightRows.map Grid.ofRows
private theorem box12270_13_gram0_right_eq : splitChild? row12270Orientation.signs box12270_13_gram0_run0 0 0 3 9 (111627858407474) true = box12270_13_gram0_right := by decide +kernel

private theorem box12270_13_gram1_run : box12270_13_gram0_left.bind (run row12270Orientation.signs 0 0x0) = box12270_13_gram0_left :=
  run_from_zero row12270Orientation.signs 0 box12270_13_gram0_left

private def box12270_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram0_left 0 0 7 9 (-133202044065257) false).map Grid.toRows)
private def box12270_13_gram1_left : Option (Grid 12) := box12270_13_gram1_leftRows.map Grid.ofRows
private theorem box12270_13_gram1_left_eq : splitChild? row12270Orientation.signs box12270_13_gram0_left 0 0 7 9 (-133202044065257) false = box12270_13_gram1_left := by decide +kernel

private def box12270_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram0_left 0 0 7 9 (-133202044065257) true).map Grid.toRows)
private def box12270_13_gram1_right : Option (Grid 12) := box12270_13_gram1_rightRows.map Grid.ofRows
private theorem box12270_13_gram1_right_eq : splitChild? row12270Orientation.signs box12270_13_gram0_left 0 0 7 9 (-133202044065257) true = box12270_13_gram1_right := by decide +kernel

private theorem box12270_13_gram2_run : box12270_13_gram1_left.bind (run row12270Orientation.signs 0 0x0) = box12270_13_gram1_left :=
  run_from_zero row12270Orientation.signs 0 box12270_13_gram1_left

private def box12270_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram1_left 0 0 3 9 (69972093702129) false).map Grid.toRows)
private def box12270_13_gram2_left : Option (Grid 12) := box12270_13_gram2_leftRows.map Grid.ofRows
private theorem box12270_13_gram2_left_eq : splitChild? row12270Orientation.signs box12270_13_gram1_left 0 0 3 9 (69972093702129) false = box12270_13_gram2_left := by decide +kernel

private def box12270_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram1_left 0 0 3 9 (69972093702129) true).map Grid.toRows)
private def box12270_13_gram2_right : Option (Grid 12) := box12270_13_gram2_rightRows.map Grid.ofRows
private theorem box12270_13_gram2_right_eq : splitChild? row12270Orientation.signs box12270_13_gram1_left 0 0 3 9 (69972093702129) true = box12270_13_gram2_right := by decide +kernel

private def box12270_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram2_left.bind (run row12270Orientation.signs 25 0xb096907660b497a3b473b073904343a9b3a7b39793a4a39497a370939043903140314310a3944031431040314310403143a9))).map Grid.toRows)
private def box12270_13_gram3_run0 : Option (Grid 12) := box12270_13_gram3_run0Rows.map Grid.ofRows
private theorem box12270_13_gram3_run0_eq : (box12270_13_gram2_left.bind (run row12270Orientation.signs 25 0xb096907660b497a3b473b073904343a9b3a7b39793a4a39497a370939043903140314310a3944031431040314310403143a9)) = box12270_13_gram3_run0 := by decide +kernel

private theorem box12270_13_gram3_run : box12270_13_gram2_left.bind (run row12270Orientation.signs 25 0xb096907660b497a3b473b073904343a9b3a7b39793a4a39497a370939043903140314310a3944031431040314310403143a9) = box12270_13_gram3_run0 :=
  box12270_13_gram3_run0_eq

def box12270_13_gram3 : Tree 12 := .close 25 0xb096907660b497a3b473b073904343a9b3a7b39793a4a39497a370939043903140314310a3944031431040314310403143a9
private theorem box12270_13_gram3_checked : box12270_13_gram3.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box12270_13_gram3_run (by decide +kernel)

private def box12270_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram2_right.bind (run row12270Orientation.signs 1 0x9073))).map Grid.toRows)
private def box12270_13_gram4_run0 : Option (Grid 12) := box12270_13_gram4_run0Rows.map Grid.ofRows
private theorem box12270_13_gram4_run0_eq : (box12270_13_gram2_right.bind (run row12270Orientation.signs 1 0x9073)) = box12270_13_gram4_run0 := by decide +kernel

private theorem box12270_13_gram4_run : box12270_13_gram2_right.bind (run row12270Orientation.signs 1 0x9073) = box12270_13_gram4_run0 :=
  box12270_13_gram4_run0_eq

def box12270_13_gram4 : Tree 12 := .close 1 0x9073
private theorem box12270_13_gram4_checked : box12270_13_gram4.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram2_right = true :=
  Tree.checkToFrom_close_eq box12270_13_gram4_run (by decide +kernel)

def box12270_13_gram2 : Tree 12 := .split 0 0x0 3 9 (69972093702129) box12270_13_gram3 box12270_13_gram4
private theorem box12270_13_gram2_checked : box12270_13_gram2.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box12270_13_gram2_run box12270_13_gram2_left_eq box12270_13_gram2_right_eq box12270_13_gram3_checked box12270_13_gram4_checked

private def box12270_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram1_right.bind (run row12270Orientation.signs 6 0x617461a9a697a19461949174))).map Grid.toRows)
private def box12270_13_gram5_run0 : Option (Grid 12) := box12270_13_gram5_run0Rows.map Grid.ofRows
private theorem box12270_13_gram5_run0_eq : (box12270_13_gram1_right.bind (run row12270Orientation.signs 6 0x617461a9a697a19461949174)) = box12270_13_gram5_run0 := by decide +kernel

private theorem box12270_13_gram5_run : box12270_13_gram1_right.bind (run row12270Orientation.signs 6 0x617461a9a697a19461949174) = box12270_13_gram5_run0 :=
  box12270_13_gram5_run0_eq

private def box12270_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram5_run0 0 0 3 9 (70203110333092) false).map Grid.toRows)
private def box12270_13_gram5_left : Option (Grid 12) := box12270_13_gram5_leftRows.map Grid.ofRows
private theorem box12270_13_gram5_left_eq : splitChild? row12270Orientation.signs box12270_13_gram5_run0 0 0 3 9 (70203110333092) false = box12270_13_gram5_left := by decide +kernel

private def box12270_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram5_run0 0 0 3 9 (70203110333092) true).map Grid.toRows)
private def box12270_13_gram5_right : Option (Grid 12) := box12270_13_gram5_rightRows.map Grid.ofRows
private theorem box12270_13_gram5_right_eq : splitChild? row12270Orientation.signs box12270_13_gram5_run0 0 0 3 9 (70203110333092) true = box12270_13_gram5_right := by decide +kernel

private def box12270_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram5_left.bind (run row12270Orientation.signs 13 0x94a34310a394403143a993a443104031431040314310403143a9))).map Grid.toRows)
private def box12270_13_gram6_run0 : Option (Grid 12) := box12270_13_gram6_run0Rows.map Grid.ofRows
private theorem box12270_13_gram6_run0_eq : (box12270_13_gram5_left.bind (run row12270Orientation.signs 13 0x94a34310a394403143a993a443104031431040314310403143a9)) = box12270_13_gram6_run0 := by decide +kernel

private theorem box12270_13_gram6_run : box12270_13_gram5_left.bind (run row12270Orientation.signs 13 0x94a34310a394403143a993a443104031431040314310403143a9) = box12270_13_gram6_run0 :=
  box12270_13_gram6_run0_eq

def box12270_13_gram6 : Tree 12 := .close 13 0x94a34310a394403143a993a443104031431040314310403143a9
private theorem box12270_13_gram6_checked : box12270_13_gram6.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box12270_13_gram6_run (by decide +kernel)

private def box12270_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram5_right.bind (run row12270Orientation.signs 6 0x607363716120709343919031))).map Grid.toRows)
private def box12270_13_gram7_run0 : Option (Grid 12) := box12270_13_gram7_run0Rows.map Grid.ofRows
private theorem box12270_13_gram7_run0_eq : (box12270_13_gram5_right.bind (run row12270Orientation.signs 6 0x607363716120709343919031)) = box12270_13_gram7_run0 := by decide +kernel

private theorem box12270_13_gram7_run : box12270_13_gram5_right.bind (run row12270Orientation.signs 6 0x607363716120709343919031) = box12270_13_gram7_run0 :=
  box12270_13_gram7_run0_eq

private def box12270_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram7_run0 0 0 7 9 (-95138355226632) false).map Grid.toRows)
private def box12270_13_gram7_left : Option (Grid 12) := box12270_13_gram7_leftRows.map Grid.ofRows
private theorem box12270_13_gram7_left_eq : splitChild? row12270Orientation.signs box12270_13_gram7_run0 0 0 7 9 (-95138355226632) false = box12270_13_gram7_left := by decide +kernel

private def box12270_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12270Orientation.signs box12270_13_gram7_run0 0 0 7 9 (-95138355226632) true).map Grid.toRows)
private def box12270_13_gram7_right : Option (Grid 12) := box12270_13_gram7_rightRows.map Grid.ofRows
private theorem box12270_13_gram7_right_eq : splitChild? row12270Orientation.signs box12270_13_gram7_run0 0 0 7 9 (-95138355226632) true = box12270_13_gram7_right := by decide +kernel

private def box12270_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram7_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173))).map Grid.toRows)
private def box12270_13_gram8_run0 : Option (Grid 12) := box12270_13_gram8_run0Rows.map Grid.ofRows
private theorem box12270_13_gram8_run0_eq : (box12270_13_gram7_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173)) = box12270_13_gram8_run0 := by decide +kernel

private theorem box12270_13_gram8_run : box12270_13_gram7_left.bind (run row12270Orientation.signs 5 0xa197a194719491749173) = box12270_13_gram8_run0 :=
  box12270_13_gram8_run0_eq

def box12270_13_gram8 : Tree 12 := .close 5 0xa197a194719491749173
private theorem box12270_13_gram8_checked : box12270_13_gram8.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box12270_13_gram8_run (by decide +kernel)

private def box12270_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram7_right.bind (run row12270Orientation.signs 18 0x43104076607470644391603140316130431060b964a9a6976397b0977496b97691744031))).map Grid.toRows)
private def box12270_13_gram9_run0 : Option (Grid 12) := box12270_13_gram9_run0Rows.map Grid.ofRows
private theorem box12270_13_gram9_run0_eq : (box12270_13_gram7_right.bind (run row12270Orientation.signs 18 0x43104076607470644391603140316130431060b964a9a6976397b0977496b97691744031)) = box12270_13_gram9_run0 := by decide +kernel

private theorem box12270_13_gram9_run : box12270_13_gram7_right.bind (run row12270Orientation.signs 18 0x43104076607470644391603140316130431060b964a9a6976397b0977496b97691744031) = box12270_13_gram9_run0 :=
  box12270_13_gram9_run0_eq

def box12270_13_gram9 : Tree 12 := .close 18 0x43104076607470644391603140316130431060b964a9a6976397b0977496b97691744031
private theorem box12270_13_gram9_checked : box12270_13_gram9.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box12270_13_gram9_run (by decide +kernel)

def box12270_13_gram7 : Tree 12 := .split 6 0x607363716120709343919031 7 9 (-95138355226632) box12270_13_gram8 box12270_13_gram9
private theorem box12270_13_gram7_checked : box12270_13_gram7.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box12270_13_gram7_run box12270_13_gram7_left_eq box12270_13_gram7_right_eq box12270_13_gram8_checked box12270_13_gram9_checked

def box12270_13_gram5 : Tree 12 := .split 6 0x617461a9a697a19461949174 3 9 (70203110333092) box12270_13_gram6 box12270_13_gram7
private theorem box12270_13_gram5_checked : box12270_13_gram5.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box12270_13_gram5_run box12270_13_gram5_left_eq box12270_13_gram5_right_eq box12270_13_gram6_checked box12270_13_gram7_checked

def box12270_13_gram1 : Tree 12 := .split 0 0x0 7 9 (-133202044065257) box12270_13_gram2 box12270_13_gram5
private theorem box12270_13_gram1_checked : box12270_13_gram1.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12270_13_gram1_run box12270_13_gram1_left_eq box12270_13_gram1_right_eq box12270_13_gram2_checked box12270_13_gram5_checked

private def box12270_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12270_13_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731))).map Grid.toRows)
private def box12270_13_gram10_run0 : Option (Grid 12) := box12270_13_gram10_run0Rows.map Grid.ofRows
private theorem box12270_13_gram10_run0_eq : (box12270_13_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731)) = box12270_13_gram10_run0 := by decide +kernel

private theorem box12270_13_gram10_run : box12270_13_gram0_right.bind (run row12270Orientation.signs 5 0x91a7a194917491739731) = box12270_13_gram10_run0 :=
  box12270_13_gram10_run0_eq

def box12270_13_gram10 : Tree 12 := .close 5 0x91a7a194917491739731
private theorem box12270_13_gram10_checked : box12270_13_gram10.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box12270_13_gram10_run (by decide +kernel)

def box12270_13_gram0 : Tree 12 := .split 9 0x2130321091a4a19491a4213097b6a194b052 3 9 (111627858407474) box12270_13_gram1 box12270_13_gram10
private theorem box12270_13_gram0_checked : box12270_13_gram0.checkToFrom row12270Orientation.signs (fun _ => false) box12270_13_start = true :=
  Tree.checkToFrom_split_eq box12270_13_gram0_run box12270_13_gram0_left_eq box12270_13_gram0_right_eq box12270_13_gram1_checked box12270_13_gram10_checked

def box12270_13 : CoherenceTree 12 := .box box12270_13_gram0

theorem box12270_13_checked : box12270_13.withAngles row12270Pattern row12270Orientation.signs row12270Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12270Pattern) (s := row12270Orientation.signs) (cuts := row12270Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12270_13_gram0)
    box12270_13_start_eq box12270_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
