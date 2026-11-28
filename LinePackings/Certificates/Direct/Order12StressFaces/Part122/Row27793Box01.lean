module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27793Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27793 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27793_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27793Pattern row27793Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27793_1_start : Option (Grid 12) := box27793_1_startRows.map Grid.ofRows
private theorem box27793_1_start_eq : (some (angleStart row27793Pattern row27793Cuts (204157319045446, 204526754952379))) = box27793_1_start := by decide +kernel

private def box27793_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_start.bind (run row27793Orientation.signs 5 0xa78495a3a093a65384b1))).map Grid.toRows)
private def box27793_1_gram0_run0 : Option (Grid 12) := box27793_1_gram0_run0Rows.map Grid.ofRows
private theorem box27793_1_gram0_run0_eq : (box27793_1_start.bind (run row27793Orientation.signs 5 0xa78495a3a093a65384b1)) = box27793_1_gram0_run0 := by decide +kernel

private theorem box27793_1_gram0_run : box27793_1_start.bind (run row27793Orientation.signs 5 0xa78495a3a093a65384b1) = box27793_1_gram0_run0 :=
  box27793_1_gram0_run0_eq

private def box27793_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram0_run0 0 0 1 9 (123017388743602) false).map Grid.toRows)
private def box27793_1_gram0_left : Option (Grid 12) := box27793_1_gram0_leftRows.map Grid.ofRows
private theorem box27793_1_gram0_left_eq : splitChild? row27793Orientation.signs box27793_1_gram0_run0 0 0 1 9 (123017388743602) false = box27793_1_gram0_left := by decide +kernel

private def box27793_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram0_run0 0 0 1 9 (123017388743602) true).map Grid.toRows)
private def box27793_1_gram0_right : Option (Grid 12) := box27793_1_gram0_rightRows.map Grid.ofRows
private theorem box27793_1_gram0_right_eq : splitChild? row27793Orientation.signs box27793_1_gram0_run0 0 0 1 9 (123017388743602) true = box27793_1_gram0_right := by decide +kernel

private def box27793_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram0_left.bind (run row27793Orientation.signs 1 0xa193))).map Grid.toRows)
private def box27793_1_gram1_run0 : Option (Grid 12) := box27793_1_gram1_run0Rows.map Grid.ofRows
private theorem box27793_1_gram1_run0_eq : (box27793_1_gram0_left.bind (run row27793Orientation.signs 1 0xa193)) = box27793_1_gram1_run0 := by decide +kernel

private theorem box27793_1_gram1_run : box27793_1_gram0_left.bind (run row27793Orientation.signs 1 0xa193) = box27793_1_gram1_run0 :=
  box27793_1_gram1_run0_eq

private def box27793_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram1_run0 0 0 5 9 (-61116870325358) false).map Grid.toRows)
private def box27793_1_gram1_left : Option (Grid 12) := box27793_1_gram1_leftRows.map Grid.ofRows
private theorem box27793_1_gram1_left_eq : splitChild? row27793Orientation.signs box27793_1_gram1_run0 0 0 5 9 (-61116870325358) false = box27793_1_gram1_left := by decide +kernel

private def box27793_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram1_run0 0 0 5 9 (-61116870325358) true).map Grid.toRows)
private def box27793_1_gram1_right : Option (Grid 12) := box27793_1_gram1_rightRows.map Grid.ofRows
private theorem box27793_1_gram1_right_eq : splitChild? row27793Orientation.signs box27793_1_gram1_run0 0 0 5 9 (-61116870325358) true = box27793_1_gram1_right := by decide +kernel

private def box27793_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695))).map Grid.toRows)
private def box27793_1_gram2_run0 : Option (Grid 12) := box27793_1_gram2_run0Rows.map Grid.ofRows
private theorem box27793_1_gram2_run0_eq : (box27793_1_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695)) = box27793_1_gram2_run0 := by decide +kernel

private theorem box27793_1_gram2_run : box27793_1_gram1_left.bind (run row27793Orientation.signs 2 0xb365b695) = box27793_1_gram2_run0 :=
  box27793_1_gram2_run0_eq

private def box27793_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram2_run0 0 0 1 9 (82262705639213) false).map Grid.toRows)
private def box27793_1_gram2_left : Option (Grid 12) := box27793_1_gram2_leftRows.map Grid.ofRows
private theorem box27793_1_gram2_left_eq : splitChild? row27793Orientation.signs box27793_1_gram2_run0 0 0 1 9 (82262705639213) false = box27793_1_gram2_left := by decide +kernel

private def box27793_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram2_run0 0 0 1 9 (82262705639213) true).map Grid.toRows)
private def box27793_1_gram2_right : Option (Grid 12) := box27793_1_gram2_rightRows.map Grid.ofRows
private theorem box27793_1_gram2_right_eq : splitChild? row27793Orientation.signs box27793_1_gram2_run0 0 0 1 9 (82262705639213) true = box27793_1_gram2_right := by decide +kernel

private def box27793_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391))).map Grid.toRows)
private def box27793_1_gram3_run0 : Option (Grid 12) := box27793_1_gram3_run0Rows.map Grid.ofRows
private theorem box27793_1_gram3_run0_eq : (box27793_1_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391)) = box27793_1_gram3_run0 := by decide +kernel

private theorem box27793_1_gram3_run : box27793_1_gram2_left.bind (run row27793Orientation.signs 2 0xa7434391) = box27793_1_gram3_run0 :=
  box27793_1_gram3_run0_eq

def box27793_1_gram3 : Tree 12 := .close 2 0xa7434391
private theorem box27793_1_gram3_checked : box27793_1_gram3.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27793_1_gram3_run (by decide +kernel)

private def box27793_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram2_right.bind (run row27793Orientation.signs 3 0xba7143919031))).map Grid.toRows)
private def box27793_1_gram4_run0 : Option (Grid 12) := box27793_1_gram4_run0Rows.map Grid.ofRows
private theorem box27793_1_gram4_run0_eq : (box27793_1_gram2_right.bind (run row27793Orientation.signs 3 0xba7143919031)) = box27793_1_gram4_run0 := by decide +kernel

private theorem box27793_1_gram4_run : box27793_1_gram2_right.bind (run row27793Orientation.signs 3 0xba7143919031) = box27793_1_gram4_run0 :=
  box27793_1_gram4_run0_eq

private def box27793_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram4_run0 0 0 5 9 (-84334938373217) false).map Grid.toRows)
private def box27793_1_gram4_left : Option (Grid 12) := box27793_1_gram4_leftRows.map Grid.ofRows
private theorem box27793_1_gram4_left_eq : splitChild? row27793Orientation.signs box27793_1_gram4_run0 0 0 5 9 (-84334938373217) false = box27793_1_gram4_left := by decide +kernel

private def box27793_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram4_run0 0 0 5 9 (-84334938373217) true).map Grid.toRows)
private def box27793_1_gram4_right : Option (Grid 12) := box27793_1_gram4_rightRows.map Grid.ofRows
private theorem box27793_1_gram4_right_eq : splitChild? row27793Orientation.signs box27793_1_gram4_run0 0 0 5 9 (-84334938373217) true = box27793_1_gram4_right := by decide +kernel

private def box27793_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram4_left.bind (run row27793Orientation.signs 22 0x5063607276b1709197419731503163b963a953a960a9a6b5b1a5ba95b695b3956195a09571a4a194a9535091))).map Grid.toRows)
private def box27793_1_gram5_run0 : Option (Grid 12) := box27793_1_gram5_run0Rows.map Grid.ofRows
private theorem box27793_1_gram5_run0_eq : (box27793_1_gram4_left.bind (run row27793Orientation.signs 22 0x5063607276b1709197419731503163b963a953a960a9a6b5b1a5ba95b695b3956195a09571a4a194a9535091)) = box27793_1_gram5_run0 := by decide +kernel

private theorem box27793_1_gram5_run : box27793_1_gram4_left.bind (run row27793Orientation.signs 22 0x5063607276b1709197419731503163b963a953a960a9a6b5b1a5ba95b695b3956195a09571a4a194a9535091) = box27793_1_gram5_run0 :=
  box27793_1_gram5_run0_eq

def box27793_1_gram5 : Tree 12 := .close 22 0x5063607276b1709197419731503163b963a953a960a9a6b5b1a5ba95b695b3956195a09571a4a194a9535091
private theorem box27793_1_gram5_checked : box27793_1_gram5.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27793_1_gram5_run (by decide +kernel)

private def box27793_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram4_right.bind (run row27793Orientation.signs 18 0x706260b976a3b0838091734171a4a78498b184b1b1a5b395ba65b365a6b5ba95b695a195))).map Grid.toRows)
private def box27793_1_gram6_run0 : Option (Grid 12) := box27793_1_gram6_run0Rows.map Grid.ofRows
private theorem box27793_1_gram6_run0_eq : (box27793_1_gram4_right.bind (run row27793Orientation.signs 18 0x706260b976a3b0838091734171a4a78498b184b1b1a5b395ba65b365a6b5ba95b695a195)) = box27793_1_gram6_run0 := by decide +kernel

private theorem box27793_1_gram6_run : box27793_1_gram4_right.bind (run row27793Orientation.signs 18 0x706260b976a3b0838091734171a4a78498b184b1b1a5b395ba65b365a6b5ba95b695a195) = box27793_1_gram6_run0 :=
  box27793_1_gram6_run0_eq

private def box27793_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram6_run0 0 0 1 9 (102640047191407) false).map Grid.toRows)
private def box27793_1_gram6_left : Option (Grid 12) := box27793_1_gram6_leftRows.map Grid.ofRows
private theorem box27793_1_gram6_left_eq : splitChild? row27793Orientation.signs box27793_1_gram6_run0 0 0 1 9 (102640047191407) false = box27793_1_gram6_left := by decide +kernel

private def box27793_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram6_run0 0 0 1 9 (102640047191407) true).map Grid.toRows)
private def box27793_1_gram6_right : Option (Grid 12) := box27793_1_gram6_rightRows.map Grid.ofRows
private theorem box27793_1_gram6_right_eq : splitChild? row27793Orientation.signs box27793_1_gram6_run0 0 0 1 9 (102640047191407) true = box27793_1_gram6_right := by decide +kernel

private def box27793_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram6_left.bind (run row27793Orientation.signs 7 0x5096607270915091974197319031))).map Grid.toRows)
private def box27793_1_gram7_run0 : Option (Grid 12) := box27793_1_gram7_run0Rows.map Grid.ofRows
private theorem box27793_1_gram7_run0_eq : (box27793_1_gram6_left.bind (run row27793Orientation.signs 7 0x5096607270915091974197319031)) = box27793_1_gram7_run0 := by decide +kernel

private theorem box27793_1_gram7_run : box27793_1_gram6_left.bind (run row27793Orientation.signs 7 0x5096607270915091974197319031) = box27793_1_gram7_run0 :=
  box27793_1_gram7_run0_eq

def box27793_1_gram7 : Tree 12 := .close 7 0x5096607270915091974197319031
private theorem box27793_1_gram7_checked : box27793_1_gram7.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box27793_1_gram7_run (by decide +kernel)

private def box27793_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram6_right.bind (run row27793Orientation.signs 12 0x706276b170b1b09160b9b1a5a1956195b083b09180919031))).map Grid.toRows)
private def box27793_1_gram8_run0 : Option (Grid 12) := box27793_1_gram8_run0Rows.map Grid.ofRows
private theorem box27793_1_gram8_run0_eq : (box27793_1_gram6_right.bind (run row27793Orientation.signs 12 0x706276b170b1b09160b9b1a5a1956195b083b09180919031)) = box27793_1_gram8_run0 := by decide +kernel

private theorem box27793_1_gram8_run : box27793_1_gram6_right.bind (run row27793Orientation.signs 12 0x706276b170b1b09160b9b1a5a1956195b083b09180919031) = box27793_1_gram8_run0 :=
  box27793_1_gram8_run0_eq

def box27793_1_gram8 : Tree 12 := .close 12 0x706276b170b1b09160b9b1a5a1956195b083b09180919031
private theorem box27793_1_gram8_checked : box27793_1_gram8.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27793_1_gram8_run (by decide +kernel)

def box27793_1_gram6 : Tree 12 := .split 18 0x706260b976a3b0838091734171a4a78498b184b1b1a5b395ba65b365a6b5ba95b695a195 1 9 (102640047191407) box27793_1_gram7 box27793_1_gram8
private theorem box27793_1_gram6_checked : box27793_1_gram6.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27793_1_gram6_run box27793_1_gram6_left_eq box27793_1_gram6_right_eq box27793_1_gram7_checked box27793_1_gram8_checked

def box27793_1_gram4 : Tree 12 := .split 3 0xba7143919031 5 9 (-84334938373217) box27793_1_gram5 box27793_1_gram6
private theorem box27793_1_gram4_checked : box27793_1_gram4.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27793_1_gram4_run box27793_1_gram4_left_eq box27793_1_gram4_right_eq box27793_1_gram5_checked box27793_1_gram6_checked

def box27793_1_gram2 : Tree 12 := .split 2 0xb365b695 1 9 (82262705639213) box27793_1_gram3 box27793_1_gram4
private theorem box27793_1_gram2_checked : box27793_1_gram2.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27793_1_gram2_run box27793_1_gram2_left_eq box27793_1_gram2_right_eq box27793_1_gram3_checked box27793_1_gram4_checked

private def box27793_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram1_right.bind (run row27793Orientation.signs 7 0xb69595b6b69595b6b69595b6b695))).map Grid.toRows)
private def box27793_1_gram9_run0 : Option (Grid 12) := box27793_1_gram9_run0Rows.map Grid.ofRows
private theorem box27793_1_gram9_run0_eq : (box27793_1_gram1_right.bind (run row27793Orientation.signs 7 0xb69595b6b69595b6b69595b6b695)) = box27793_1_gram9_run0 := by decide +kernel

private theorem box27793_1_gram9_run : box27793_1_gram1_right.bind (run row27793Orientation.signs 7 0xb69595b6b69595b6b69595b6b695) = box27793_1_gram9_run0 :=
  box27793_1_gram9_run0_eq

def box27793_1_gram9 : Tree 12 := .close 7 0xb69595b6b69595b6b69595b6b695
private theorem box27793_1_gram9_checked : box27793_1_gram9.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27793_1_gram9_run (by decide +kernel)

def box27793_1_gram1 : Tree 12 := .split 1 0xa193 5 9 (-61116870325358) box27793_1_gram2 box27793_1_gram9
private theorem box27793_1_gram1_checked : box27793_1_gram1.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27793_1_gram1_run box27793_1_gram1_left_eq box27793_1_gram1_right_eq box27793_1_gram2_checked box27793_1_gram9_checked

private theorem box27793_1_gram10_run : box27793_1_gram0_right.bind (run row27793Orientation.signs 0 0x0) = box27793_1_gram0_right :=
  run_from_zero row27793Orientation.signs 0 box27793_1_gram0_right

private def box27793_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram0_right 0 0 5 9 (-61116870325358) false).map Grid.toRows)
private def box27793_1_gram10_left : Option (Grid 12) := box27793_1_gram10_leftRows.map Grid.ofRows
private theorem box27793_1_gram10_left_eq : splitChild? row27793Orientation.signs box27793_1_gram0_right 0 0 5 9 (-61116870325358) false = box27793_1_gram10_left := by decide +kernel

private def box27793_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram0_right 0 0 5 9 (-61116870325358) true).map Grid.toRows)
private def box27793_1_gram10_right : Option (Grid 12) := box27793_1_gram10_rightRows.map Grid.ofRows
private theorem box27793_1_gram10_right_eq : splitChild? row27793Orientation.signs box27793_1_gram0_right 0 0 5 9 (-61116870325358) true = box27793_1_gram10_right := by decide +kernel

private def box27793_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram10_left.bind (run row27793Orientation.signs 6 0x97b176b1a031b695a1956195))).map Grid.toRows)
private def box27793_1_gram11_run0 : Option (Grid 12) := box27793_1_gram11_run0Rows.map Grid.ofRows
private theorem box27793_1_gram11_run0_eq : (box27793_1_gram10_left.bind (run row27793Orientation.signs 6 0x97b176b1a031b695a1956195)) = box27793_1_gram11_run0 := by decide +kernel

private theorem box27793_1_gram11_run : box27793_1_gram10_left.bind (run row27793Orientation.signs 6 0x97b176b1a031b695a1956195) = box27793_1_gram11_run0 :=
  box27793_1_gram11_run0_eq

private def box27793_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram11_run0 0 0 1 9 (151837080962866) false).map Grid.toRows)
private def box27793_1_gram11_left : Option (Grid 12) := box27793_1_gram11_leftRows.map Grid.ofRows
private theorem box27793_1_gram11_left_eq : splitChild? row27793Orientation.signs box27793_1_gram11_run0 0 0 1 9 (151837080962866) false = box27793_1_gram11_left := by decide +kernel

private def box27793_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27793Orientation.signs box27793_1_gram11_run0 0 0 1 9 (151837080962866) true).map Grid.toRows)
private def box27793_1_gram11_right : Option (Grid 12) := box27793_1_gram11_rightRows.map Grid.ofRows
private theorem box27793_1_gram11_right_eq : splitChild? row27793Orientation.signs box27793_1_gram11_run0 0 0 1 9 (151837080962866) true = box27793_1_gram11_right := by decide +kernel

private def box27793_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031))).map Grid.toRows)
private def box27793_1_gram12_run0 : Option (Grid 12) := box27793_1_gram12_run0Rows.map Grid.ofRows
private theorem box27793_1_gram12_run0_eq : (box27793_1_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031)) = box27793_1_gram12_run0 := by decide +kernel

private theorem box27793_1_gram12_run : box27793_1_gram11_left.bind (run row27793Orientation.signs 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031) = box27793_1_gram12_run0 :=
  box27793_1_gram12_run0_eq

def box27793_1_gram12 : Tree 12 := .close 14 0x706276b170b160b9b06571a460a3a193a0936072b091709150919031
private theorem box27793_1_gram12_checked : box27793_1_gram12.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box27793_1_gram12_run (by decide +kernel)

private def box27793_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram11_right.bind (run row27793Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27793_1_gram13_run0 : Option (Grid 12) := box27793_1_gram13_run0Rows.map Grid.ofRows
private theorem box27793_1_gram13_run0_eq : (box27793_1_gram11_right.bind (run row27793Orientation.signs 1 0x9051)) = box27793_1_gram13_run0 := by decide +kernel

private theorem box27793_1_gram13_run : box27793_1_gram11_right.bind (run row27793Orientation.signs 1 0x9051) = box27793_1_gram13_run0 :=
  box27793_1_gram13_run0_eq

def box27793_1_gram13 : Tree 12 := .close 1 0x9051
private theorem box27793_1_gram13_checked : box27793_1_gram13.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box27793_1_gram13_run (by decide +kernel)

def box27793_1_gram11 : Tree 12 := .split 6 0x97b176b1a031b695a1956195 1 9 (151837080962866) box27793_1_gram12 box27793_1_gram13
private theorem box27793_1_gram11_checked : box27793_1_gram11.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box27793_1_gram11_run box27793_1_gram11_left_eq box27793_1_gram11_right_eq box27793_1_gram12_checked box27793_1_gram13_checked

private def box27793_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27793_1_gram10_right.bind (run row27793Orientation.signs 18 0x1063607276b170b1b091b0316031b7a8b1a5ba95b395a1956195b365915395b6ba96b695))).map Grid.toRows)
private def box27793_1_gram14_run0 : Option (Grid 12) := box27793_1_gram14_run0Rows.map Grid.ofRows
private theorem box27793_1_gram14_run0_eq : (box27793_1_gram10_right.bind (run row27793Orientation.signs 18 0x1063607276b170b1b091b0316031b7a8b1a5ba95b395a1956195b365915395b6ba96b695)) = box27793_1_gram14_run0 := by decide +kernel

private theorem box27793_1_gram14_run : box27793_1_gram10_right.bind (run row27793Orientation.signs 18 0x1063607276b170b1b091b0316031b7a8b1a5ba95b395a1956195b365915395b6ba96b695) = box27793_1_gram14_run0 :=
  box27793_1_gram14_run0_eq

def box27793_1_gram14 : Tree 12 := .close 18 0x1063607276b170b1b091b0316031b7a8b1a5ba95b395a1956195b365915395b6ba96b695
private theorem box27793_1_gram14_checked : box27793_1_gram14.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box27793_1_gram14_run (by decide +kernel)

def box27793_1_gram10 : Tree 12 := .split 0 0x0 5 9 (-61116870325358) box27793_1_gram11 box27793_1_gram14
private theorem box27793_1_gram10_checked : box27793_1_gram10.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27793_1_gram10_run box27793_1_gram10_left_eq box27793_1_gram10_right_eq box27793_1_gram11_checked box27793_1_gram14_checked

def box27793_1_gram0 : Tree 12 := .split 5 0xa78495a3a093a65384b1 1 9 (123017388743602) box27793_1_gram1 box27793_1_gram10
private theorem box27793_1_gram0_checked : box27793_1_gram0.checkToFrom row27793Orientation.signs (fun _ => false) box27793_1_start = true :=
  Tree.checkToFrom_split_eq box27793_1_gram0_run box27793_1_gram0_left_eq box27793_1_gram0_right_eq box27793_1_gram1_checked box27793_1_gram10_checked

def box27793_1 : CoherenceTree 12 := .box box27793_1_gram0

theorem box27793_1_checked : box27793_1.withAngles row27793Pattern row27793Orientation.signs row27793Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27793Pattern) (s := row27793Orientation.signs) (cuts := row27793Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27793_1_gram0)
    box27793_1_start_eq box27793_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
