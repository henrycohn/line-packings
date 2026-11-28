module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21892Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21892 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21892_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21892Pattern row21892Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21892_6_start : Option (Grid 12) := box21892_6_startRows.map Grid.ofRows
private theorem box21892_6_start_eq : (some (angleStart row21892Pattern row21892Cuts (206743370393976, 207112806300908))) = box21892_6_start := by decide +kernel

private def box21892_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_start.bind (run row21892Orientation.signs 31 0xb283215382712130321021532130321021532130321021532130321021532130321021533210a265b093b15321539572a062537173513251946021303210))).map Grid.toRows)
private def box21892_6_gram0_run0 : Option (Grid 12) := box21892_6_gram0_run0Rows.map Grid.ofRows
private theorem box21892_6_gram0_run0_eq : (box21892_6_start.bind (run row21892Orientation.signs 31 0xb283215382712130321021532130321021532130321021532130321021532130321021533210a265b093b15321539572a062537173513251946021303210)) = box21892_6_gram0_run0 := by decide +kernel

private theorem box21892_6_gram0_run : box21892_6_start.bind (run row21892Orientation.signs 31 0xb283215382712130321021532130321021532130321021532130321021532130321021533210a265b093b15321539572a062537173513251946021303210) = box21892_6_gram0_run0 :=
  box21892_6_gram0_run0_eq

private def box21892_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram0_run0 0 0 2 11 (-103181583579995) false).map Grid.toRows)
private def box21892_6_gram0_left : Option (Grid 12) := box21892_6_gram0_leftRows.map Grid.ofRows
private theorem box21892_6_gram0_left_eq : splitChild? row21892Orientation.signs box21892_6_gram0_run0 0 0 2 11 (-103181583579995) false = box21892_6_gram0_left := by decide +kernel

private def box21892_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram0_run0 0 0 2 11 (-103181583579995) true).map Grid.toRows)
private def box21892_6_gram0_right : Option (Grid 12) := box21892_6_gram0_rightRows.map Grid.ofRows
private theorem box21892_6_gram0_right_eq : splitChild? row21892Orientation.signs box21892_6_gram0_run0 0 0 2 11 (-103181583579995) true = box21892_6_gram0_right := by decide +kernel

private def box21892_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210))).map Grid.toRows)
private def box21892_6_gram1_run0 : Option (Grid 12) := box21892_6_gram1_run0Rows.map Grid.ofRows
private theorem box21892_6_gram1_run0_eq : (box21892_6_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210)) = box21892_6_gram1_run0 := by decide +kernel

private theorem box21892_6_gram1_run : box21892_6_gram0_left.bind (run row21892Orientation.signs 3 0xb352b5323210) = box21892_6_gram1_run0 :=
  box21892_6_gram1_run0_eq

def box21892_6_gram1 : Tree 12 := .close 3 0xb352b5323210
private theorem box21892_6_gram1_checked : box21892_6_gram1.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box21892_6_gram1_run (by decide +kernel)

private def box21892_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram0_right.bind (run row21892Orientation.signs 11 0x4351a154b273b253b19854979175b5739573b7537532))).map Grid.toRows)
private def box21892_6_gram2_run0 : Option (Grid 12) := box21892_6_gram2_run0Rows.map Grid.ofRows
private theorem box21892_6_gram2_run0_eq : (box21892_6_gram0_right.bind (run row21892Orientation.signs 11 0x4351a154b273b253b19854979175b5739573b7537532)) = box21892_6_gram2_run0 := by decide +kernel

private theorem box21892_6_gram2_run : box21892_6_gram0_right.bind (run row21892Orientation.signs 11 0x4351a154b273b253b19854979175b5739573b7537532) = box21892_6_gram2_run0 :=
  box21892_6_gram2_run0_eq

private def box21892_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram2_run0 0 0 3 10 (-20706600424842) false).map Grid.toRows)
private def box21892_6_gram2_left : Option (Grid 12) := box21892_6_gram2_leftRows.map Grid.ofRows
private theorem box21892_6_gram2_left_eq : splitChild? row21892Orientation.signs box21892_6_gram2_run0 0 0 3 10 (-20706600424842) false = box21892_6_gram2_left := by decide +kernel

private def box21892_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram2_run0 0 0 3 10 (-20706600424842) true).map Grid.toRows)
private def box21892_6_gram2_right : Option (Grid 12) := box21892_6_gram2_rightRows.map Grid.ofRows
private theorem box21892_6_gram2_right_eq : splitChild? row21892Orientation.signs box21892_6_gram2_run0 0 0 3 10 (-20706600424842) true = box21892_6_gram2_right := by decide +kernel

private def box21892_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram2_left.bind (run row21892Orientation.signs 11 0xa893a983a8b9a3b9a9b8a9b3a8b9a3b9a9b8a9b3a8b3))).map Grid.toRows)
private def box21892_6_gram3_run0 : Option (Grid 12) := box21892_6_gram3_run0Rows.map Grid.ofRows
private theorem box21892_6_gram3_run0_eq : (box21892_6_gram2_left.bind (run row21892Orientation.signs 11 0xa893a983a8b9a3b9a9b8a9b3a8b9a3b9a9b8a9b3a8b3)) = box21892_6_gram3_run0 := by decide +kernel

private theorem box21892_6_gram3_run : box21892_6_gram2_left.bind (run row21892Orientation.signs 11 0xa893a983a8b9a3b9a9b8a9b3a8b9a3b9a9b8a9b3a8b3) = box21892_6_gram3_run0 :=
  box21892_6_gram3_run0_eq

def box21892_6_gram3 : Tree 12 := .close 11 0xa893a983a8b9a3b9a9b8a9b3a8b9a3b9a9b8a9b3a8b3
private theorem box21892_6_gram3_checked : box21892_6_gram3.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box21892_6_gram3_run (by decide +kernel)

private theorem box21892_6_gram4_run : box21892_6_gram2_right.bind (run row21892Orientation.signs 0 0x0) = box21892_6_gram2_right :=
  run_from_zero row21892Orientation.signs 0 box21892_6_gram2_right

private def box21892_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram2_right 0 0 0 10 (23744532090911) false).map Grid.toRows)
private def box21892_6_gram4_left : Option (Grid 12) := box21892_6_gram4_leftRows.map Grid.ofRows
private theorem box21892_6_gram4_left_eq : splitChild? row21892Orientation.signs box21892_6_gram2_right 0 0 0 10 (23744532090911) false = box21892_6_gram4_left := by decide +kernel

private def box21892_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram2_right 0 0 0 10 (23744532090911) true).map Grid.toRows)
private def box21892_6_gram4_right : Option (Grid 12) := box21892_6_gram4_rightRows.map Grid.ofRows
private theorem box21892_6_gram4_right_eq : splitChild? row21892Orientation.signs box21892_6_gram2_right 0 0 0 10 (23744532090911) true = box21892_6_gram4_right := by decide +kernel

private def box21892_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860))).map Grid.toRows)
private def box21892_6_gram5_run0 : Option (Grid 12) := box21892_6_gram5_run0Rows.map Grid.ofRows
private theorem box21892_6_gram5_run0_eq : (box21892_6_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860)) = box21892_6_gram5_run0 := by decide +kernel

private theorem box21892_6_gram5_run : box21892_6_gram4_left.bind (run row21892Orientation.signs 5 0x98baa8b9a9b8a960a860) = box21892_6_gram5_run0 :=
  box21892_6_gram5_run0_eq

def box21892_6_gram5 : Tree 12 := .close 5 0x98baa8b9a9b8a960a860
private theorem box21892_6_gram5_checked : box21892_6_gram5.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box21892_6_gram5_run (by decide +kernel)

private theorem box21892_6_gram6_run : box21892_6_gram4_right.bind (run row21892Orientation.signs 0 0x0) = box21892_6_gram4_right :=
  run_from_zero row21892Orientation.signs 0 box21892_6_gram4_right

private def box21892_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram4_right 0 0 4 11 (-114671920349500) false).map Grid.toRows)
private def box21892_6_gram6_left : Option (Grid 12) := box21892_6_gram6_leftRows.map Grid.ofRows
private theorem box21892_6_gram6_left_eq : splitChild? row21892Orientation.signs box21892_6_gram4_right 0 0 4 11 (-114671920349500) false = box21892_6_gram6_left := by decide +kernel

private def box21892_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21892Orientation.signs box21892_6_gram4_right 0 0 4 11 (-114671920349500) true).map Grid.toRows)
private def box21892_6_gram6_right : Option (Grid 12) := box21892_6_gram6_rightRows.map Grid.ofRows
private theorem box21892_6_gram6_right_eq : splitChild? row21892Orientation.signs box21892_6_gram4_right 0 0 4 11 (-114671920349500) true = box21892_6_gram6_right := by decide +kernel

private def box21892_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram6_left.bind (run row21892Orientation.signs 7 0xb03232b1b231b031b1a4a15454ba))).map Grid.toRows)
private def box21892_6_gram7_run0 : Option (Grid 12) := box21892_6_gram7_run0Rows.map Grid.ofRows
private theorem box21892_6_gram7_run0_eq : (box21892_6_gram6_left.bind (run row21892Orientation.signs 7 0xb03232b1b231b031b1a4a15454ba)) = box21892_6_gram7_run0 := by decide +kernel

private theorem box21892_6_gram7_run : box21892_6_gram6_left.bind (run row21892Orientation.signs 7 0xb03232b1b231b031b1a4a15454ba) = box21892_6_gram7_run0 :=
  box21892_6_gram7_run0_eq

def box21892_6_gram7 : Tree 12 := .close 7 0xb03232b1b231b031b1a4a15454ba
private theorem box21892_6_gram7_checked : box21892_6_gram7.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box21892_6_gram7_run (by decide +kernel)

private def box21892_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21892_6_gram6_right.bind (run row21892Orientation.signs 15 0xb2a3a253a3b2a321a253a132a341a253a132a341a3b2a132a253a34143b8))).map Grid.toRows)
private def box21892_6_gram8_run0 : Option (Grid 12) := box21892_6_gram8_run0Rows.map Grid.ofRows
private theorem box21892_6_gram8_run0_eq : (box21892_6_gram6_right.bind (run row21892Orientation.signs 15 0xb2a3a253a3b2a321a253a132a341a253a132a341a3b2a132a253a34143b8)) = box21892_6_gram8_run0 := by decide +kernel

private theorem box21892_6_gram8_run : box21892_6_gram6_right.bind (run row21892Orientation.signs 15 0xb2a3a253a3b2a321a253a132a341a253a132a341a3b2a132a253a34143b8) = box21892_6_gram8_run0 :=
  box21892_6_gram8_run0_eq

def box21892_6_gram8 : Tree 12 := .close 15 0xb2a3a253a3b2a321a253a132a341a253a132a341a3b2a132a253a34143b8
private theorem box21892_6_gram8_checked : box21892_6_gram8.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box21892_6_gram8_run (by decide +kernel)

def box21892_6_gram6 : Tree 12 := .split 0 0x0 4 11 (-114671920349500) box21892_6_gram7 box21892_6_gram8
private theorem box21892_6_gram6_checked : box21892_6_gram6.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box21892_6_gram6_run box21892_6_gram6_left_eq box21892_6_gram6_right_eq box21892_6_gram7_checked box21892_6_gram8_checked

def box21892_6_gram4 : Tree 12 := .split 0 0x0 0 10 (23744532090911) box21892_6_gram5 box21892_6_gram6
private theorem box21892_6_gram4_checked : box21892_6_gram4.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box21892_6_gram4_run box21892_6_gram4_left_eq box21892_6_gram4_right_eq box21892_6_gram5_checked box21892_6_gram6_checked

def box21892_6_gram2 : Tree 12 := .split 11 0x4351a154b273b253b19854979175b5739573b7537532 3 10 (-20706600424842) box21892_6_gram3 box21892_6_gram4
private theorem box21892_6_gram2_checked : box21892_6_gram2.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box21892_6_gram2_run box21892_6_gram2_left_eq box21892_6_gram2_right_eq box21892_6_gram3_checked box21892_6_gram4_checked

def box21892_6_gram0 : Tree 12 := .split 31 0xb283215382712130321021532130321021532130321021532130321021532130321021533210a265b093b15321539572a062537173513251946021303210 2 11 (-103181583579995) box21892_6_gram1 box21892_6_gram2
private theorem box21892_6_gram0_checked : box21892_6_gram0.checkToFrom row21892Orientation.signs (fun _ => false) box21892_6_start = true :=
  Tree.checkToFrom_split_eq box21892_6_gram0_run box21892_6_gram0_left_eq box21892_6_gram0_right_eq box21892_6_gram1_checked box21892_6_gram2_checked

def box21892_6 : CoherenceTree 12 := .box box21892_6_gram0

theorem box21892_6_checked : box21892_6.withAngles row21892Pattern row21892Orientation.signs row21892Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21892Pattern) (s := row21892Orientation.signs) (cuts := row21892Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21892_6_gram0)
    box21892_6_start_eq box21892_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
