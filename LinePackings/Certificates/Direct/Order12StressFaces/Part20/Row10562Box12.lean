module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10562Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10562 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10562_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10562Pattern row10562Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box10562_12_start : Option (Grid 12) := box10562_12_startRows.map Grid.ofRows
private theorem box10562_12_start_eq : (some (angleStart row10562Pattern row10562Cuts (208221114021707, 208590549928640))) = box10562_12_start := by decide +kernel

private def box10562_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_start.bind (run row10562Orientation.signs 7 0xa38787a360322130a38765823260))).map Grid.toRows)
private def box10562_12_gram0_run0 : Option (Grid 12) := box10562_12_gram0_run0Rows.map Grid.ofRows
private theorem box10562_12_gram0_run0_eq : (box10562_12_start.bind (run row10562Orientation.signs 7 0xa38787a360322130a38765823260)) = box10562_12_gram0_run0 := by decide +kernel

private theorem box10562_12_gram0_run : box10562_12_start.bind (run row10562Orientation.signs 7 0xa38787a360322130a38765823260) = box10562_12_gram0_run0 :=
  box10562_12_gram0_run0_eq

private def box10562_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram0_run0 0 0 4 7 (-116964059257700) false).map Grid.toRows)
private def box10562_12_gram0_left : Option (Grid 12) := box10562_12_gram0_leftRows.map Grid.ofRows
private theorem box10562_12_gram0_left_eq : splitChild? row10562Orientation.signs box10562_12_gram0_run0 0 0 4 7 (-116964059257700) false = box10562_12_gram0_left := by decide +kernel

private def box10562_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram0_run0 0 0 4 7 (-116964059257700) true).map Grid.toRows)
private def box10562_12_gram0_right : Option (Grid 12) := box10562_12_gram0_rightRows.map Grid.ofRows
private theorem box10562_12_gram0_right_eq : splitChild? row10562Orientation.signs box10562_12_gram0_run0 0 0 4 7 (-116964059257700) true = box10562_12_gram0_right := by decide +kernel

private def box10562_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram0_left.bind (run row10562Orientation.signs 1 0x6487))).map Grid.toRows)
private def box10562_12_gram1_run0 : Option (Grid 12) := box10562_12_gram1_run0Rows.map Grid.ofRows
private theorem box10562_12_gram1_run0_eq : (box10562_12_gram0_left.bind (run row10562Orientation.signs 1 0x6487)) = box10562_12_gram1_run0 := by decide +kernel

private theorem box10562_12_gram1_run : box10562_12_gram0_left.bind (run row10562Orientation.signs 1 0x6487) = box10562_12_gram1_run0 :=
  box10562_12_gram1_run0_eq

private def box10562_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram1_run0 0 0 3 4 (89464031462235) false).map Grid.toRows)
private def box10562_12_gram1_left : Option (Grid 12) := box10562_12_gram1_leftRows.map Grid.ofRows
private theorem box10562_12_gram1_left_eq : splitChild? row10562Orientation.signs box10562_12_gram1_run0 0 0 3 4 (89464031462235) false = box10562_12_gram1_left := by decide +kernel

private def box10562_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram1_run0 0 0 3 4 (89464031462235) true).map Grid.toRows)
private def box10562_12_gram1_right : Option (Grid 12) := box10562_12_gram1_rightRows.map Grid.ofRows
private theorem box10562_12_gram1_right_eq : splitChild? row10562Orientation.signs box10562_12_gram1_run0 0 0 3 4 (89464031462235) true = box10562_12_gram1_right := by decide +kernel

private theorem box10562_12_gram2_run : box10562_12_gram1_left.bind (run row10562Orientation.signs 0 0x0) = box10562_12_gram1_left :=
  run_from_zero row10562Orientation.signs 0 box10562_12_gram1_left

private def box10562_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram1_left 0 0 4 7 (-145509152617509) false).map Grid.toRows)
private def box10562_12_gram2_left : Option (Grid 12) := box10562_12_gram2_leftRows.map Grid.ofRows
private theorem box10562_12_gram2_left_eq : splitChild? row10562Orientation.signs box10562_12_gram1_left 0 0 4 7 (-145509152617509) false = box10562_12_gram2_left := by decide +kernel

private def box10562_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram1_left 0 0 4 7 (-145509152617509) true).map Grid.toRows)
private def box10562_12_gram2_right : Option (Grid 12) := box10562_12_gram2_rightRows.map Grid.ofRows
private theorem box10562_12_gram2_right_eq : splitChild? row10562Orientation.signs box10562_12_gram1_left 0 0 4 7 (-145509152617509) true = box10562_12_gram2_right := by decide +kernel

private def box10562_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174))).map Grid.toRows)
private def box10562_12_gram3_run0 : Option (Grid 12) := box10562_12_gram3_run0Rows.map Grid.ofRows
private theorem box10562_12_gram3_run0_eq : (box10562_12_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174)) = box10562_12_gram3_run0 := by decide +kernel

private theorem box10562_12_gram3_run : box10562_12_gram2_left.bind (run row10562Orientation.signs 3 0x704343818174) = box10562_12_gram3_run0 :=
  box10562_12_gram3_run0_eq

def box10562_12_gram3 : Tree 12 := .close 3 0x704343818174
private theorem box10562_12_gram3_checked : box10562_12_gram3.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box10562_12_gram3_run (by decide +kernel)

private def box10562_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram2_right.bind (run row10562Orientation.signs 11 0x85baba8585baba8585baba85a04142a8a8b5ba94a974))).map Grid.toRows)
private def box10562_12_gram4_run0 : Option (Grid 12) := box10562_12_gram4_run0Rows.map Grid.ofRows
private theorem box10562_12_gram4_run0_eq : (box10562_12_gram2_right.bind (run row10562Orientation.signs 11 0x85baba8585baba8585baba85a04142a8a8b5ba94a974)) = box10562_12_gram4_run0 := by decide +kernel

private theorem box10562_12_gram4_run : box10562_12_gram2_right.bind (run row10562Orientation.signs 11 0x85baba8585baba8585baba85a04142a8a8b5ba94a974) = box10562_12_gram4_run0 :=
  box10562_12_gram4_run0_eq

private def box10562_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram4_run0 0 0 3 4 (71780690033819) false).map Grid.toRows)
private def box10562_12_gram4_left : Option (Grid 12) := box10562_12_gram4_leftRows.map Grid.ofRows
private theorem box10562_12_gram4_left_eq : splitChild? row10562Orientation.signs box10562_12_gram4_run0 0 0 3 4 (71780690033819) false = box10562_12_gram4_left := by decide +kernel

private def box10562_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram4_run0 0 0 3 4 (71780690033819) true).map Grid.toRows)
private def box10562_12_gram4_right : Option (Grid 12) := box10562_12_gram4_rightRows.map Grid.ofRows
private theorem box10562_12_gram4_right_eq : splitChild? row10562Orientation.signs box10562_12_gram4_run0 0 0 3 4 (71780690033819) true = box10562_12_gram4_right := by decide +kernel

private def box10562_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043))).map Grid.toRows)
private def box10562_12_gram5_run0 : Option (Grid 12) := box10562_12_gram5_run0Rows.map Grid.ofRows
private theorem box10562_12_gram5_run0_eq : (box10562_12_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043)) = box10562_12_gram5_run0 := by decide +kernel

private theorem box10562_12_gram5_run : box10562_12_gram4_left.bind (run row10562Orientation.signs 11 0x21802130218381438043328032404310421040838043) = box10562_12_gram5_run0 :=
  box10562_12_gram5_run0_eq

def box10562_12_gram5 : Tree 12 := .close 11 0x21802130218381438043328032404310421040838043
private theorem box10562_12_gram5_checked : box10562_12_gram5.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box10562_12_gram5_run (by decide +kernel)

private def box10562_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram4_right.bind (run row10562Orientation.signs 32 0x4231428021303210428321833240423142a0324021304210a0b5b0a5324021304210a08732604250a09790b490a4b04350825062b086b384608487438143a043804370434031))).map Grid.toRows)
private def box10562_12_gram6_run0 : Option (Grid 12) := box10562_12_gram6_run0Rows.map Grid.ofRows
private theorem box10562_12_gram6_run0_eq : (box10562_12_gram4_right.bind (run row10562Orientation.signs 32 0x4231428021303210428321833240423142a0324021304210a0b5b0a5324021304210a08732604250a09790b490a4b04350825062b086b384608487438143a043804370434031)) = box10562_12_gram6_run0 := by decide +kernel

private def box10562_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram6_run0.bind (run row10562Orientation.signs 3 0x423142802130))).map Grid.toRows)
private def box10562_12_gram6_run32 : Option (Grid 12) := box10562_12_gram6_run32Rows.map Grid.ofRows
private theorem box10562_12_gram6_run32_eq : (box10562_12_gram6_run0.bind (run row10562Orientation.signs 3 0x423142802130)) = box10562_12_gram6_run32 := by decide +kernel

private theorem box10562_12_gram6_run : box10562_12_gram4_right.bind (run row10562Orientation.signs 35 0x4231428021303210428321833240423142a0324021304210a0b5b0a5324021304210a08732604250a09790b490a4b04350825062b086b384608487438143a043804370434031) = box10562_12_gram6_run32 :=
  run_from_eq row10562Orientation.signs 32 3 0x4231428021303210428321833240423142a0324021304210a0b5b0a5324021304210a08732604250a09790b490a4b04350825062b086b384608487438143a043804370434031 box10562_12_gram6_run0_eq (box10562_12_gram6_run32_eq)

def box10562_12_gram6 : Tree 12 := .close 35 0x4231428021303210428321833240423142a0324021304210a0b5b0a5324021304210a08732604250a09790b490a4b04350825062b086b384608487438143a043804370434031
private theorem box10562_12_gram6_checked : box10562_12_gram6.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram6_run (by decide +kernel)

def box10562_12_gram4 : Tree 12 := .split 11 0x85baba8585baba8585baba85a04142a8a8b5ba94a974 3 4 (71780690033819) box10562_12_gram5 box10562_12_gram6
private theorem box10562_12_gram4_checked : box10562_12_gram4.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box10562_12_gram4_run box10562_12_gram4_left_eq box10562_12_gram4_right_eq box10562_12_gram5_checked box10562_12_gram6_checked

def box10562_12_gram2 : Tree 12 := .split 0 0x0 4 7 (-145509152617509) box10562_12_gram3 box10562_12_gram4
private theorem box10562_12_gram2_checked : box10562_12_gram2.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box10562_12_gram2_run box10562_12_gram2_left_eq box10562_12_gram2_right_eq box10562_12_gram3_checked box10562_12_gram4_checked

private def box10562_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram1_right.bind (run row10562Orientation.signs 1 0x7043))).map Grid.toRows)
private def box10562_12_gram7_run0 : Option (Grid 12) := box10562_12_gram7_run0Rows.map Grid.ofRows
private theorem box10562_12_gram7_run0_eq : (box10562_12_gram1_right.bind (run row10562Orientation.signs 1 0x7043)) = box10562_12_gram7_run0 := by decide +kernel

private theorem box10562_12_gram7_run : box10562_12_gram1_right.bind (run row10562Orientation.signs 1 0x7043) = box10562_12_gram7_run0 :=
  box10562_12_gram7_run0_eq

def box10562_12_gram7 : Tree 12 := .close 1 0x7043
private theorem box10562_12_gram7_checked : box10562_12_gram7.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram7_run (by decide +kernel)

def box10562_12_gram1 : Tree 12 := .split 1 0x6487 3 4 (89464031462235) box10562_12_gram2 box10562_12_gram7
private theorem box10562_12_gram1_checked : box10562_12_gram1.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box10562_12_gram1_run box10562_12_gram1_left_eq box10562_12_gram1_right_eq box10562_12_gram2_checked box10562_12_gram7_checked

private def box10562_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b64031438043104031438040314310ba94a9744031))).map Grid.toRows)
private def box10562_12_gram8_run0 : Option (Grid 12) := box10562_12_gram8_run0Rows.map Grid.ofRows
private theorem box10562_12_gram8_run0_eq : (box10562_12_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b64031438043104031438040314310ba94a9744031)) = box10562_12_gram8_run0 := by decide +kernel

private theorem box10562_12_gram8_run : box10562_12_gram0_right.bind (run row10562Orientation.signs 20 0x40314380431065b885b640314380431065b885b64031438043104031438040314310ba94a9744031) = box10562_12_gram8_run0 :=
  box10562_12_gram8_run0_eq

private def box10562_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram8_run0 0 0 3 4 (98204838751594) false).map Grid.toRows)
private def box10562_12_gram8_left : Option (Grid 12) := box10562_12_gram8_leftRows.map Grid.ofRows
private theorem box10562_12_gram8_left_eq : splitChild? row10562Orientation.signs box10562_12_gram8_run0 0 0 3 4 (98204838751594) false = box10562_12_gram8_left := by decide +kernel

private def box10562_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram8_run0 0 0 3 4 (98204838751594) true).map Grid.toRows)
private def box10562_12_gram8_right : Option (Grid 12) := box10562_12_gram8_rightRows.map Grid.ofRows
private theorem box10562_12_gram8_right_eq : splitChild? row10562Orientation.signs box10562_12_gram8_run0 0 0 3 4 (98204838751594) true = box10562_12_gram8_right := by decide +kernel

private def box10562_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6))).map Grid.toRows)
private def box10562_12_gram9_run0 : Option (Grid 12) := box10562_12_gram9_run0Rows.map Grid.ofRows
private theorem box10562_12_gram9_run0_eq : (box10562_12_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6)) = box10562_12_gram9_run0 := by decide +kernel

private theorem box10562_12_gram9_run : box10562_12_gram8_left.bind (run row10562Orientation.signs 5 0x85b665b885b665b885b6) = box10562_12_gram9_run0 :=
  box10562_12_gram9_run0_eq

private def box10562_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram9_run0 0 0 4 7 (-71776110371079) false).map Grid.toRows)
private def box10562_12_gram9_left : Option (Grid 12) := box10562_12_gram9_leftRows.map Grid.ofRows
private theorem box10562_12_gram9_left_eq : splitChild? row10562Orientation.signs box10562_12_gram9_run0 0 0 4 7 (-71776110371079) false = box10562_12_gram9_left := by decide +kernel

private def box10562_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram9_run0 0 0 4 7 (-71776110371079) true).map Grid.toRows)
private def box10562_12_gram9_right : Option (Grid 12) := box10562_12_gram9_rightRows.map Grid.ofRows
private theorem box10562_12_gram9_right_eq : splitChild? row10562Orientation.signs box10562_12_gram9_run0 0 0 4 7 (-71776110371079) true = box10562_12_gram9_right := by decide +kernel

private theorem box10562_12_gram10_run : box10562_12_gram9_left.bind (run row10562Orientation.signs 0 0x0) = box10562_12_gram9_left :=
  run_from_zero row10562Orientation.signs 0 box10562_12_gram9_left

private def box10562_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram9_left 0 0 3 4 (74642141420412) false).map Grid.toRows)
private def box10562_12_gram10_left : Option (Grid 12) := box10562_12_gram10_leftRows.map Grid.ofRows
private theorem box10562_12_gram10_left_eq : splitChild? row10562Orientation.signs box10562_12_gram9_left 0 0 3 4 (74642141420412) false = box10562_12_gram10_left := by decide +kernel

private def box10562_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram9_left 0 0 3 4 (74642141420412) true).map Grid.toRows)
private def box10562_12_gram10_right : Option (Grid 12) := box10562_12_gram10_rightRows.map Grid.ofRows
private theorem box10562_12_gram10_right_eq : splitChild? row10562Orientation.signs box10562_12_gram9_left 0 0 3 4 (74642141420412) true = box10562_12_gram10_right := by decide +kernel

private def box10562_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram10_left.bind (run row10562Orientation.signs 17 0x21802130321021838143328032408043438042508043508250626084648342834083))).map Grid.toRows)
private def box10562_12_gram11_run0 : Option (Grid 12) := box10562_12_gram11_run0Rows.map Grid.ofRows
private theorem box10562_12_gram11_run0_eq : (box10562_12_gram10_left.bind (run row10562Orientation.signs 17 0x21802130321021838143328032408043438042508043508250626084648342834083)) = box10562_12_gram11_run0 := by decide +kernel

private theorem box10562_12_gram11_run : box10562_12_gram10_left.bind (run row10562Orientation.signs 17 0x21802130321021838143328032408043438042508043508250626084648342834083) = box10562_12_gram11_run0 :=
  box10562_12_gram11_run0_eq

def box10562_12_gram11 : Tree 12 := .close 17 0x21802130321021838143328032408043438042508043508250626084648342834083
private theorem box10562_12_gram11_checked : box10562_12_gram11.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box10562_12_gram11_run (by decide +kernel)

private def box10562_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram10_right.bind (run row10562Orientation.signs 3 0x213032606483))).map Grid.toRows)
private def box10562_12_gram12_run0 : Option (Grid 12) := box10562_12_gram12_run0Rows.map Grid.ofRows
private theorem box10562_12_gram12_run0_eq : (box10562_12_gram10_right.bind (run row10562Orientation.signs 3 0x213032606483)) = box10562_12_gram12_run0 := by decide +kernel

private theorem box10562_12_gram12_run : box10562_12_gram10_right.bind (run row10562Orientation.signs 3 0x213032606483) = box10562_12_gram12_run0 :=
  box10562_12_gram12_run0_eq

private def box10562_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram12_run0 0 0 4 7 (-94370084814390) false).map Grid.toRows)
private def box10562_12_gram12_left : Option (Grid 12) := box10562_12_gram12_leftRows.map Grid.ofRows
private theorem box10562_12_gram12_left_eq : splitChild? row10562Orientation.signs box10562_12_gram12_run0 0 0 4 7 (-94370084814390) false = box10562_12_gram12_left := by decide +kernel

private def box10562_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram12_run0 0 0 4 7 (-94370084814390) true).map Grid.toRows)
private def box10562_12_gram12_right : Option (Grid 12) := box10562_12_gram12_rightRows.map Grid.ofRows
private theorem box10562_12_gram12_right_eq : splitChild? row10562Orientation.signs box10562_12_gram12_run0 0 0 4 7 (-94370084814390) true = box10562_12_gram12_right := by decide +kernel

private def box10562_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram12_left.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974))).map Grid.toRows)
private def box10562_12_gram13_run0 : Option (Grid 12) := box10562_12_gram13_run0Rows.map Grid.ofRows
private theorem box10562_12_gram13_run0_eq : (box10562_12_gram12_left.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974)) = box10562_12_gram13_run0 := by decide +kernel

private theorem box10562_12_gram13_run : box10562_12_gram12_left.bind (run row10562Orientation.signs 4 0x42a8a8b5ba94a974) = box10562_12_gram13_run0 :=
  box10562_12_gram13_run0_eq

private def box10562_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram13_run0 0 0 3 4 (86423490086003) false).map Grid.toRows)
private def box10562_12_gram13_left : Option (Grid 12) := box10562_12_gram13_leftRows.map Grid.ofRows
private theorem box10562_12_gram13_left_eq : splitChild? row10562Orientation.signs box10562_12_gram13_run0 0 0 3 4 (86423490086003) false = box10562_12_gram13_left := by decide +kernel

private def box10562_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram13_run0 0 0 3 4 (86423490086003) true).map Grid.toRows)
private def box10562_12_gram13_right : Option (Grid 12) := box10562_12_gram13_rightRows.map Grid.ofRows
private theorem box10562_12_gram13_right_eq : splitChild? row10562Orientation.signs box10562_12_gram13_run0 0 0 3 4 (86423490086003) true = box10562_12_gram13_right := by decide +kernel

private def box10562_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram13_left.bind (run row10562Orientation.signs 20 0x40828231423121304210321021833280324021304210326042505082506260846483814380434031))).map Grid.toRows)
private def box10562_12_gram14_run0 : Option (Grid 12) := box10562_12_gram14_run0Rows.map Grid.ofRows
private theorem box10562_12_gram14_run0_eq : (box10562_12_gram13_left.bind (run row10562Orientation.signs 20 0x40828231423121304210321021833280324021304210326042505082506260846483814380434031)) = box10562_12_gram14_run0 := by decide +kernel

private theorem box10562_12_gram14_run : box10562_12_gram13_left.bind (run row10562Orientation.signs 20 0x40828231423121304210321021833280324021304210326042505082506260846483814380434031) = box10562_12_gram14_run0 :=
  box10562_12_gram14_run0_eq

def box10562_12_gram14 : Tree 12 := .close 20 0x40828231423121304210321021833280324021304210326042505082506260846483814380434031
private theorem box10562_12_gram14_checked : box10562_12_gram14.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box10562_12_gram14_run (by decide +kernel)

private def box10562_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram13_right.bind (run row10562Orientation.signs 18 0x432142802130421032102183324042314250213050825062324042108143804360434031))).map Grid.toRows)
private def box10562_12_gram15_run0 : Option (Grid 12) := box10562_12_gram15_run0Rows.map Grid.ofRows
private theorem box10562_12_gram15_run0_eq : (box10562_12_gram13_right.bind (run row10562Orientation.signs 18 0x432142802130421032102183324042314250213050825062324042108143804360434031)) = box10562_12_gram15_run0 := by decide +kernel

private theorem box10562_12_gram15_run : box10562_12_gram13_right.bind (run row10562Orientation.signs 18 0x432142802130421032102183324042314250213050825062324042108143804360434031) = box10562_12_gram15_run0 :=
  box10562_12_gram15_run0_eq

def box10562_12_gram15 : Tree 12 := .close 18 0x432142802130421032102183324042314250213050825062324042108143804360434031
private theorem box10562_12_gram15_checked : box10562_12_gram15.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram15_run (by decide +kernel)

def box10562_12_gram13 : Tree 12 := .split 4 0x42a8a8b5ba94a974 3 4 (86423490086003) box10562_12_gram14 box10562_12_gram15
private theorem box10562_12_gram13_checked : box10562_12_gram13.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box10562_12_gram13_run box10562_12_gram13_left_eq box10562_12_gram13_right_eq box10562_12_gram14_checked box10562_12_gram15_checked

private def box10562_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram12_right.bind (run row10562Orientation.signs 1 0xb794))).map Grid.toRows)
private def box10562_12_gram16_run0 : Option (Grid 12) := box10562_12_gram16_run0Rows.map Grid.ofRows
private theorem box10562_12_gram16_run0_eq : (box10562_12_gram12_right.bind (run row10562Orientation.signs 1 0xb794)) = box10562_12_gram16_run0 := by decide +kernel

private theorem box10562_12_gram16_run : box10562_12_gram12_right.bind (run row10562Orientation.signs 1 0xb794) = box10562_12_gram16_run0 :=
  box10562_12_gram16_run0_eq

private def box10562_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram16_run0 0 0 3 4 (86423490086003) false).map Grid.toRows)
private def box10562_12_gram16_left : Option (Grid 12) := box10562_12_gram16_leftRows.map Grid.ofRows
private theorem box10562_12_gram16_left_eq : splitChild? row10562Orientation.signs box10562_12_gram16_run0 0 0 3 4 (86423490086003) false = box10562_12_gram16_left := by decide +kernel

private def box10562_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10562Orientation.signs box10562_12_gram16_run0 0 0 3 4 (86423490086003) true).map Grid.toRows)
private def box10562_12_gram16_right : Option (Grid 12) := box10562_12_gram16_rightRows.map Grid.ofRows
private theorem box10562_12_gram16_right_eq : splitChild? row10562Orientation.signs box10562_12_gram16_run0 0 0 3 4 (86423490086003) true = box10562_12_gram16_right := by decide +kernel

private def box10562_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram16_left.bind (run row10562Orientation.signs 14 0xb0a5b074b783b04350825062b086b3846084a0746483a07370434031))).map Grid.toRows)
private def box10562_12_gram17_run0 : Option (Grid 12) := box10562_12_gram17_run0Rows.map Grid.ofRows
private theorem box10562_12_gram17_run0_eq : (box10562_12_gram16_left.bind (run row10562Orientation.signs 14 0xb0a5b074b783b04350825062b086b3846084a0746483a07370434031)) = box10562_12_gram17_run0 := by decide +kernel

private theorem box10562_12_gram17_run : box10562_12_gram16_left.bind (run row10562Orientation.signs 14 0xb0a5b074b783b04350825062b086b3846084a0746483a07370434031) = box10562_12_gram17_run0 :=
  box10562_12_gram17_run0_eq

def box10562_12_gram17 : Tree 12 := .close 14 0xb0a5b074b783b04350825062b086b3846084a0746483a07370434031
private theorem box10562_12_gram17_checked : box10562_12_gram17.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box10562_12_gram17_run (by decide +kernel)

private def box10562_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram16_right.bind (run row10562Orientation.signs 19 0xb054b043508285a054a0b340b086b0a5a07450825062a0979074a04380437043604390414031))).map Grid.toRows)
private def box10562_12_gram18_run0 : Option (Grid 12) := box10562_12_gram18_run0Rows.map Grid.ofRows
private theorem box10562_12_gram18_run0_eq : (box10562_12_gram16_right.bind (run row10562Orientation.signs 19 0xb054b043508285a054a0b340b086b0a5a07450825062a0979074a04380437043604390414031)) = box10562_12_gram18_run0 := by decide +kernel

private theorem box10562_12_gram18_run : box10562_12_gram16_right.bind (run row10562Orientation.signs 19 0xb054b043508285a054a0b340b086b0a5a07450825062a0979074a04380437043604390414031) = box10562_12_gram18_run0 :=
  box10562_12_gram18_run0_eq

def box10562_12_gram18 : Tree 12 := .close 19 0xb054b043508285a054a0b340b086b0a5a07450825062a0979074a04380437043604390414031
private theorem box10562_12_gram18_checked : box10562_12_gram18.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram18_run (by decide +kernel)

def box10562_12_gram16 : Tree 12 := .split 1 0xb794 3 4 (86423490086003) box10562_12_gram17 box10562_12_gram18
private theorem box10562_12_gram16_checked : box10562_12_gram16.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box10562_12_gram16_run box10562_12_gram16_left_eq box10562_12_gram16_right_eq box10562_12_gram17_checked box10562_12_gram18_checked

def box10562_12_gram12 : Tree 12 := .split 3 0x213032606483 4 7 (-94370084814390) box10562_12_gram13 box10562_12_gram16
private theorem box10562_12_gram12_checked : box10562_12_gram12.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box10562_12_gram12_run box10562_12_gram12_left_eq box10562_12_gram12_right_eq box10562_12_gram13_checked box10562_12_gram16_checked

def box10562_12_gram10 : Tree 12 := .split 0 0x0 3 4 (74642141420412) box10562_12_gram11 box10562_12_gram12
private theorem box10562_12_gram10_checked : box10562_12_gram10.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box10562_12_gram10_run box10562_12_gram10_left_eq box10562_12_gram10_right_eq box10562_12_gram11_checked box10562_12_gram12_checked

private def box10562_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974))).map Grid.toRows)
private def box10562_12_gram19_run0 : Option (Grid 12) := box10562_12_gram19_run0Rows.map Grid.ofRows
private theorem box10562_12_gram19_run0_eq : (box10562_12_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974)) = box10562_12_gram19_run0 := by decide +kernel

private theorem box10562_12_gram19_run : box10562_12_gram9_right.bind (run row10562Orientation.signs 7 0xa97474a9a97474a9a97474a9a974) = box10562_12_gram19_run0 :=
  box10562_12_gram19_run0_eq

def box10562_12_gram19 : Tree 12 := .close 7 0xa97474a9a97474a9a97474a9a974
private theorem box10562_12_gram19_checked : box10562_12_gram19.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram19_run (by decide +kernel)

def box10562_12_gram9 : Tree 12 := .split 5 0x85b665b885b665b885b6 4 7 (-71776110371079) box10562_12_gram10 box10562_12_gram19
private theorem box10562_12_gram9_checked : box10562_12_gram9.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box10562_12_gram9_run box10562_12_gram9_left_eq box10562_12_gram9_right_eq box10562_12_gram10_checked box10562_12_gram19_checked

private def box10562_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram8_right.bind (run row10562Orientation.signs 32 0x8241428021804250213081438043508250624231403132402130431085b6608480434231403132602130431042106043603240313260431065b885b6608442a3649340314310))).map Grid.toRows)
private def box10562_12_gram20_run0 : Option (Grid 12) := box10562_12_gram20_run0Rows.map Grid.ofRows
private theorem box10562_12_gram20_run0_eq : (box10562_12_gram8_right.bind (run row10562Orientation.signs 32 0x8241428021804250213081438043508250624231403132402130431085b6608480434231403132602130431042106043603240313260431065b885b6608442a3649340314310)) = box10562_12_gram20_run0 := by decide +kernel

private def box10562_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10562_12_gram20_run0.bind (run row10562Orientation.signs 3 0x824142802180))).map Grid.toRows)
private def box10562_12_gram20_run32 : Option (Grid 12) := box10562_12_gram20_run32Rows.map Grid.ofRows
private theorem box10562_12_gram20_run32_eq : (box10562_12_gram20_run0.bind (run row10562Orientation.signs 3 0x824142802180)) = box10562_12_gram20_run32 := by decide +kernel

private theorem box10562_12_gram20_run : box10562_12_gram8_right.bind (run row10562Orientation.signs 35 0x8241428021804250213081438043508250624231403132402130431085b6608480434231403132602130431042106043603240313260431065b885b6608442a3649340314310) = box10562_12_gram20_run32 :=
  run_from_eq row10562Orientation.signs 32 3 0x8241428021804250213081438043508250624231403132402130431085b6608480434231403132602130431042106043603240313260431065b885b6608442a3649340314310 box10562_12_gram20_run0_eq (box10562_12_gram20_run32_eq)

def box10562_12_gram20 : Tree 12 := .close 35 0x8241428021804250213081438043508250624231403132402130431085b6608480434231403132602130431042106043603240313260431065b885b6608442a3649340314310
private theorem box10562_12_gram20_checked : box10562_12_gram20.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box10562_12_gram20_run (by decide +kernel)

def box10562_12_gram8 : Tree 12 := .split 20 0x40314380431065b885b640314380431065b885b64031438043104031438040314310ba94a9744031 3 4 (98204838751594) box10562_12_gram9 box10562_12_gram20
private theorem box10562_12_gram8_checked : box10562_12_gram8.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box10562_12_gram8_run box10562_12_gram8_left_eq box10562_12_gram8_right_eq box10562_12_gram9_checked box10562_12_gram20_checked

def box10562_12_gram0 : Tree 12 := .split 7 0xa38787a360322130a38765823260 4 7 (-116964059257700) box10562_12_gram1 box10562_12_gram8
private theorem box10562_12_gram0_checked : box10562_12_gram0.checkToFrom row10562Orientation.signs (fun _ => false) box10562_12_start = true :=
  Tree.checkToFrom_split_eq box10562_12_gram0_run box10562_12_gram0_left_eq box10562_12_gram0_right_eq box10562_12_gram1_checked box10562_12_gram8_checked

def box10562_12 : CoherenceTree 12 := .box box10562_12_gram0

theorem box10562_12_checked : box10562_12.withAngles row10562Pattern row10562Orientation.signs row10562Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10562Pattern) (s := row10562Orientation.signs) (cuts := row10562Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box10562_12_gram0)
    box10562_12_start_eq box10562_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
