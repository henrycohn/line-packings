module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box14882_2_start : Option (Grid 12) := box14882_2_startRows.map Grid.ofRows
private theorem box14882_2_start_eq : (some (angleStart row14882Pattern row14882Cuts (204526754952379, 204896190859312))) = box14882_2_start := by decide +kernel

private def box14882_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_start.bind (run row14882Orientation.signs 3 0x21309286b973))).map Grid.toRows)
private def box14882_2_gram0_run0 : Option (Grid 12) := box14882_2_gram0_run0Rows.map Grid.ofRows
private theorem box14882_2_gram0_run0_eq : (box14882_2_start.bind (run row14882Orientation.signs 3 0x21309286b973)) = box14882_2_gram0_run0 := by decide +kernel

private theorem box14882_2_gram0_run : box14882_2_start.bind (run row14882Orientation.signs 3 0x21309286b973) = box14882_2_gram0_run0 :=
  box14882_2_gram0_run0_eq

private def box14882_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram0_run0 0 0 2 7 (110324860391599) false).map Grid.toRows)
private def box14882_2_gram0_left : Option (Grid 12) := box14882_2_gram0_leftRows.map Grid.ofRows
private theorem box14882_2_gram0_left_eq : splitChild? row14882Orientation.signs box14882_2_gram0_run0 0 0 2 7 (110324860391599) false = box14882_2_gram0_left := by decide +kernel

private def box14882_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram0_run0 0 0 2 7 (110324860391599) true).map Grid.toRows)
private def box14882_2_gram0_right : Option (Grid 12) := box14882_2_gram0_rightRows.map Grid.ofRows
private theorem box14882_2_gram0_right_eq : splitChild? row14882Orientation.signs box14882_2_gram0_run0 0 0 2 7 (110324860391599) true = box14882_2_gram0_right := by decide +kernel

private def box14882_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram0_left.bind (run row14882Orientation.signs 2 0x61206072))).map Grid.toRows)
private def box14882_2_gram1_run0 : Option (Grid 12) := box14882_2_gram1_run0Rows.map Grid.ofRows
private theorem box14882_2_gram1_run0_eq : (box14882_2_gram0_left.bind (run row14882Orientation.signs 2 0x61206072)) = box14882_2_gram1_run0 := by decide +kernel

private theorem box14882_2_gram1_run : box14882_2_gram0_left.bind (run row14882Orientation.signs 2 0x61206072) = box14882_2_gram1_run0 :=
  box14882_2_gram1_run0_eq

private def box14882_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram1_run0 0 0 2 3 (82651441773904) false).map Grid.toRows)
private def box14882_2_gram1_left : Option (Grid 12) := box14882_2_gram1_leftRows.map Grid.ofRows
private theorem box14882_2_gram1_left_eq : splitChild? row14882Orientation.signs box14882_2_gram1_run0 0 0 2 3 (82651441773904) false = box14882_2_gram1_left := by decide +kernel

private def box14882_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram1_run0 0 0 2 3 (82651441773904) true).map Grid.toRows)
private def box14882_2_gram1_right : Option (Grid 12) := box14882_2_gram1_rightRows.map Grid.ofRows
private theorem box14882_2_gram1_right_eq : splitChild? row14882Orientation.signs box14882_2_gram1_run0 0 0 2 3 (82651441773904) true = box14882_2_gram1_right := by decide +kernel

private def box14882_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram1_left.bind (run row14882Orientation.signs 2 0x65829271))).map Grid.toRows)
private def box14882_2_gram2_run0 : Option (Grid 12) := box14882_2_gram2_run0Rows.map Grid.ofRows
private theorem box14882_2_gram2_run0_eq : (box14882_2_gram1_left.bind (run row14882Orientation.signs 2 0x65829271)) = box14882_2_gram2_run0 := by decide +kernel

private theorem box14882_2_gram2_run : box14882_2_gram1_left.bind (run row14882Orientation.signs 2 0x65829271) = box14882_2_gram2_run0 :=
  box14882_2_gram2_run0_eq

private def box14882_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram2_run0 0 0 2 7 (63039195157742) false).map Grid.toRows)
private def box14882_2_gram2_left : Option (Grid 12) := box14882_2_gram2_leftRows.map Grid.ofRows
private theorem box14882_2_gram2_left_eq : splitChild? row14882Orientation.signs box14882_2_gram2_run0 0 0 2 7 (63039195157742) false = box14882_2_gram2_left := by decide +kernel

private def box14882_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram2_run0 0 0 2 7 (63039195157742) true).map Grid.toRows)
private def box14882_2_gram2_right : Option (Grid 12) := box14882_2_gram2_rightRows.map Grid.ofRows
private theorem box14882_2_gram2_right_eq : splitChild? row14882Orientation.signs box14882_2_gram2_run0 0 0 2 7 (63039195157742) true = box14882_2_gram2_right := by decide +kernel

private theorem box14882_2_gram3_run : box14882_2_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_2_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_2_gram2_left

private def box14882_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram2_left 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box14882_2_gram3_left : Option (Grid 12) := box14882_2_gram3_leftRows.map Grid.ofRows
private theorem box14882_2_gram3_left_eq : splitChild? row14882Orientation.signs box14882_2_gram2_left 0 0 2 3 (49202485848895) false = box14882_2_gram3_left := by decide +kernel

private def box14882_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram2_left 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box14882_2_gram3_right : Option (Grid 12) := box14882_2_gram3_rightRows.map Grid.ofRows
private theorem box14882_2_gram3_right_eq : splitChild? row14882Orientation.signs box14882_2_gram2_left 0 0 2 3 (49202485848895) true = box14882_2_gram3_right := by decide +kernel

private def box14882_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram3_left.bind (run row14882Orientation.signs 5 0x82656582865282658273))).map Grid.toRows)
private def box14882_2_gram4_run0 : Option (Grid 12) := box14882_2_gram4_run0Rows.map Grid.ofRows
private theorem box14882_2_gram4_run0_eq : (box14882_2_gram3_left.bind (run row14882Orientation.signs 5 0x82656582865282658273)) = box14882_2_gram4_run0 := by decide +kernel

private theorem box14882_2_gram4_run : box14882_2_gram3_left.bind (run row14882Orientation.signs 5 0x82656582865282658273) = box14882_2_gram4_run0 :=
  box14882_2_gram4_run0_eq

private def box14882_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram4_run0 0 0 2 7 (39750287364090) false).map Grid.toRows)
private def box14882_2_gram4_left : Option (Grid 12) := box14882_2_gram4_leftRows.map Grid.ofRows
private theorem box14882_2_gram4_left_eq : splitChild? row14882Orientation.signs box14882_2_gram4_run0 0 0 2 7 (39750287364090) false = box14882_2_gram4_left := by decide +kernel

private def box14882_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram4_run0 0 0 2 7 (39750287364090) true).map Grid.toRows)
private def box14882_2_gram4_right : Option (Grid 12) := box14882_2_gram4_rightRows.map Grid.ofRows
private theorem box14882_2_gram4_right_eq : splitChild? row14882Orientation.signs box14882_2_gram4_run0 0 0 2 7 (39750287364090) true = box14882_2_gram4_right := by decide +kernel

private def box14882_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram4_left.bind (run row14882Orientation.signs 1 0x7382))).map Grid.toRows)
private def box14882_2_gram5_run0 : Option (Grid 12) := box14882_2_gram5_run0Rows.map Grid.ofRows
private theorem box14882_2_gram5_run0_eq : (box14882_2_gram4_left.bind (run row14882Orientation.signs 1 0x7382)) = box14882_2_gram5_run0 := by decide +kernel

private theorem box14882_2_gram5_run : box14882_2_gram4_left.bind (run row14882Orientation.signs 1 0x7382) = box14882_2_gram5_run0 :=
  box14882_2_gram5_run0_eq

def box14882_2_gram5 : Tree 12 := .close 1 0x7382
private theorem box14882_2_gram5_checked : box14882_2_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_2_gram5_run (by decide +kernel)

private def box14882_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram4_right.bind (run row14882Orientation.signs 11 0xb285b8329287a286b285826592736582b87263726072))).map Grid.toRows)
private def box14882_2_gram6_run0 : Option (Grid 12) := box14882_2_gram6_run0Rows.map Grid.ofRows
private theorem box14882_2_gram6_run0_eq : (box14882_2_gram4_right.bind (run row14882Orientation.signs 11 0xb285b8329287a286b285826592736582b87263726072)) = box14882_2_gram6_run0 := by decide +kernel

private theorem box14882_2_gram6_run : box14882_2_gram4_right.bind (run row14882Orientation.signs 11 0xb285b8329287a286b285826592736582b87263726072) = box14882_2_gram6_run0 :=
  box14882_2_gram6_run0_eq

private def box14882_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram6_run0 0 0 2 3 (32478007886390) false).map Grid.toRows)
private def box14882_2_gram6_left : Option (Grid 12) := box14882_2_gram6_leftRows.map Grid.ofRows
private theorem box14882_2_gram6_left_eq : splitChild? row14882Orientation.signs box14882_2_gram6_run0 0 0 2 3 (32478007886390) false = box14882_2_gram6_left := by decide +kernel

private def box14882_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram6_run0 0 0 2 3 (32478007886390) true).map Grid.toRows)
private def box14882_2_gram6_right : Option (Grid 12) := box14882_2_gram6_rightRows.map Grid.ofRows
private theorem box14882_2_gram6_right_eq : splitChild? row14882Orientation.signs box14882_2_gram6_run0 0 0 2 3 (32478007886390) true = box14882_2_gram6_right := by decide +kernel

private def box14882_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram6_left.bind (run row14882Orientation.signs 20 0xa186a1b4ba92a892b97261728652b13261809287a286b28582659283728382738073653270322130))).map Grid.toRows)
private def box14882_2_gram7_run0 : Option (Grid 12) := box14882_2_gram7_run0Rows.map Grid.ofRows
private theorem box14882_2_gram7_run0_eq : (box14882_2_gram6_left.bind (run row14882Orientation.signs 20 0xa186a1b4ba92a892b97261728652b13261809287a286b28582659283728382738073653270322130)) = box14882_2_gram7_run0 := by decide +kernel

private theorem box14882_2_gram7_run : box14882_2_gram6_left.bind (run row14882Orientation.signs 20 0xa186a1b4ba92a892b97261728652b13261809287a286b28582659283728382738073653270322130) = box14882_2_gram7_run0 :=
  box14882_2_gram7_run0_eq

def box14882_2_gram7 : Tree 12 := .close 20 0xa186a1b4ba92a892b97261728652b13261809287a286b28582659283728382738073653270322130
private theorem box14882_2_gram7_checked : box14882_2_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_2_gram7_run (by decide +kernel)

private def box14882_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram6_right.bind (run row14882Orientation.signs 19 0x81a6a896a1b4a19396839173ba92b97296726372b17261728652713292718271618072302130))).map Grid.toRows)
private def box14882_2_gram8_run0 : Option (Grid 12) := box14882_2_gram8_run0Rows.map Grid.ofRows
private theorem box14882_2_gram8_run0_eq : (box14882_2_gram6_right.bind (run row14882Orientation.signs 19 0x81a6a896a1b4a19396839173ba92b97296726372b17261728652713292718271618072302130)) = box14882_2_gram8_run0 := by decide +kernel

private theorem box14882_2_gram8_run : box14882_2_gram6_right.bind (run row14882Orientation.signs 19 0x81a6a896a1b4a19396839173ba92b97296726372b17261728652713292718271618072302130) = box14882_2_gram8_run0 :=
  box14882_2_gram8_run0_eq

def box14882_2_gram8 : Tree 12 := .close 19 0x81a6a896a1b4a19396839173ba92b97296726372b17261728652713292718271618072302130
private theorem box14882_2_gram8_checked : box14882_2_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram8_run (by decide +kernel)

def box14882_2_gram6 : Tree 12 := .split 11 0xb285b8329287a286b285826592736582b87263726072 2 3 (32478007886390) box14882_2_gram7 box14882_2_gram8
private theorem box14882_2_gram6_checked : box14882_2_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_2_gram6_run box14882_2_gram6_left_eq box14882_2_gram6_right_eq box14882_2_gram7_checked box14882_2_gram8_checked

def box14882_2_gram4 : Tree 12 := .split 5 0x82656582865282658273 2 7 (39750287364090) box14882_2_gram5 box14882_2_gram6
private theorem box14882_2_gram4_checked : box14882_2_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram4_run box14882_2_gram4_left_eq box14882_2_gram4_right_eq box14882_2_gram5_checked box14882_2_gram6_checked

private def box14882_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_2_gram9_run0 : Option (Grid 12) := box14882_2_gram9_run0Rows.map Grid.ofRows
private theorem box14882_2_gram9_run0_eq : (box14882_2_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_2_gram9_run0 := by decide +kernel

private theorem box14882_2_gram9_run : box14882_2_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_2_gram9_run0 :=
  box14882_2_gram9_run0_eq

def box14882_2_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_2_gram9_checked : box14882_2_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram9_run (by decide +kernel)

def box14882_2_gram3 : Tree 12 := .split 0 0x0 2 3 (49202485848895) box14882_2_gram4 box14882_2_gram9
private theorem box14882_2_gram3_checked : box14882_2_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram3_run box14882_2_gram3_left_eq box14882_2_gram3_right_eq box14882_2_gram4_checked box14882_2_gram9_checked

private def box14882_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram2_right.bind (run row14882Orientation.signs 1 0x6372))).map Grid.toRows)
private def box14882_2_gram10_run0 : Option (Grid 12) := box14882_2_gram10_run0Rows.map Grid.ofRows
private theorem box14882_2_gram10_run0_eq : (box14882_2_gram2_right.bind (run row14882Orientation.signs 1 0x6372)) = box14882_2_gram10_run0 := by decide +kernel

private theorem box14882_2_gram10_run : box14882_2_gram2_right.bind (run row14882Orientation.signs 1 0x6372) = box14882_2_gram10_run0 :=
  box14882_2_gram10_run0_eq

private def box14882_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram10_run0 0 0 2 3 (49202485848895) false).map Grid.toRows)
private def box14882_2_gram10_left : Option (Grid 12) := box14882_2_gram10_leftRows.map Grid.ofRows
private theorem box14882_2_gram10_left_eq : splitChild? row14882Orientation.signs box14882_2_gram10_run0 0 0 2 3 (49202485848895) false = box14882_2_gram10_left := by decide +kernel

private def box14882_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram10_run0 0 0 2 3 (49202485848895) true).map Grid.toRows)
private def box14882_2_gram10_right : Option (Grid 12) := box14882_2_gram10_rightRows.map Grid.ofRows
private theorem box14882_2_gram10_right_eq : splitChild? row14882Orientation.signs box14882_2_gram10_run0 0 0 2 3 (49202485848895) true = box14882_2_gram10_right := by decide +kernel

private def box14882_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram10_left.bind (run row14882Orientation.signs 5 0xb8328265b25365322130))).map Grid.toRows)
private def box14882_2_gram11_run0 : Option (Grid 12) := box14882_2_gram11_run0Rows.map Grid.ofRows
private theorem box14882_2_gram11_run0_eq : (box14882_2_gram10_left.bind (run row14882Orientation.signs 5 0xb8328265b25365322130)) = box14882_2_gram11_run0 := by decide +kernel

private theorem box14882_2_gram11_run : box14882_2_gram10_left.bind (run row14882Orientation.signs 5 0xb8328265b25365322130) = box14882_2_gram11_run0 :=
  box14882_2_gram11_run0_eq

private def box14882_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram11_run0 0 0 2 7 (86682027774670) false).map Grid.toRows)
private def box14882_2_gram11_left : Option (Grid 12) := box14882_2_gram11_leftRows.map Grid.ofRows
private theorem box14882_2_gram11_left_eq : splitChild? row14882Orientation.signs box14882_2_gram11_run0 0 0 2 7 (86682027774670) false = box14882_2_gram11_left := by decide +kernel

private def box14882_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram11_run0 0 0 2 7 (86682027774670) true).map Grid.toRows)
private def box14882_2_gram11_right : Option (Grid 12) := box14882_2_gram11_rightRows.map Grid.ofRows
private theorem box14882_2_gram11_right_eq : splitChild? row14882Orientation.signs box14882_2_gram11_run0 0 0 2 7 (86682027774670) true = box14882_2_gram11_right := by decide +kernel

private def box14882_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972618092736072))).map Grid.toRows)
private def box14882_2_gram12_run0 : Option (Grid 12) := box14882_2_gram12_run0Rows.map Grid.ofRows
private theorem box14882_2_gram12_run0_eq : (box14882_2_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972618092736072)) = box14882_2_gram12_run0 := by decide +kernel

private theorem box14882_2_gram12_run : box14882_2_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972618092736072) = box14882_2_gram12_run0 :=
  box14882_2_gram12_run0_eq

private def box14882_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram12_run0 0 0 2 3 (32478007886390) false).map Grid.toRows)
private def box14882_2_gram12_left : Option (Grid 12) := box14882_2_gram12_leftRows.map Grid.ofRows
private theorem box14882_2_gram12_left_eq : splitChild? row14882Orientation.signs box14882_2_gram12_run0 0 0 2 3 (32478007886390) false = box14882_2_gram12_left := by decide +kernel

private def box14882_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram12_run0 0 0 2 3 (32478007886390) true).map Grid.toRows)
private def box14882_2_gram12_right : Option (Grid 12) := box14882_2_gram12_rightRows.map Grid.ofRows
private theorem box14882_2_gram12_right_eq : splitChild? row14882Orientation.signs box14882_2_gram12_run0 0 0 2 3 (32478007886390) true = box14882_2_gram12_right := by decide +kernel

private def box14882_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram12_left.bind (run row14882Orientation.signs 22 0xa193a362a281a8618265a1b4ba92a892b97286526532b1326132a286826592738273b253b372637265322130))).map Grid.toRows)
private def box14882_2_gram13_run0 : Option (Grid 12) := box14882_2_gram13_run0Rows.map Grid.ofRows
private theorem box14882_2_gram13_run0_eq : (box14882_2_gram12_left.bind (run row14882Orientation.signs 22 0xa193a362a281a8618265a1b4ba92a892b97286526532b1326132a286826592738273b253b372637265322130)) = box14882_2_gram13_run0 := by decide +kernel

private theorem box14882_2_gram13_run : box14882_2_gram12_left.bind (run row14882Orientation.signs 22 0xa193a362a281a8618265a1b4ba92a892b97286526532b1326132a286826592738273b253b372637265322130) = box14882_2_gram13_run0 :=
  box14882_2_gram13_run0_eq

def box14882_2_gram13 : Tree 12 := .close 22 0xa193a362a281a8618265a1b4ba92a892b97286526532b1326132a286826592738273b253b372637265322130
private theorem box14882_2_gram13_checked : box14882_2_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box14882_2_gram13_run (by decide +kernel)

private def box14882_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram12_right.bind (run row14882Orientation.signs 27 0xa890a810a1b4a0b4a193ba92a892b972a362a062b132b032603240b19130b097b187a286b285927382739073807363727032b0212130))).map Grid.toRows)
private def box14882_2_gram14_run0 : Option (Grid 12) := box14882_2_gram14_run0Rows.map Grid.ofRows
private theorem box14882_2_gram14_run0_eq : (box14882_2_gram12_right.bind (run row14882Orientation.signs 27 0xa890a810a1b4a0b4a193ba92a892b972a362a062b132b032603240b19130b097b187a286b285927382739073807363727032b0212130)) = box14882_2_gram14_run0 := by decide +kernel

private theorem box14882_2_gram14_run : box14882_2_gram12_right.bind (run row14882Orientation.signs 27 0xa890a810a1b4a0b4a193ba92a892b972a362a062b132b032603240b19130b097b187a286b285927382739073807363727032b0212130) = box14882_2_gram14_run0 :=
  box14882_2_gram14_run0_eq

def box14882_2_gram14 : Tree 12 := .close 27 0xa890a810a1b4a0b4a193ba92a892b972a362a062b132b032603240b19130b097b187a286b285927382739073807363727032b0212130
private theorem box14882_2_gram14_checked : box14882_2_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram14_run (by decide +kernel)

def box14882_2_gram12 : Tree 12 := .split 5 0xb897b972618092736072 2 3 (32478007886390) box14882_2_gram13 box14882_2_gram14
private theorem box14882_2_gram12_checked : box14882_2_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram12_run box14882_2_gram12_left_eq box14882_2_gram12_right_eq box14882_2_gram13_checked box14882_2_gram14_checked

private def box14882_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram11_right.bind (run row14882Orientation.signs 12 0xb132b253b3875386b897b187b9726532b8739273b3726372))).map Grid.toRows)
private def box14882_2_gram15_run0 : Option (Grid 12) := box14882_2_gram15_run0Rows.map Grid.ofRows
private theorem box14882_2_gram15_run0_eq : (box14882_2_gram11_right.bind (run row14882Orientation.signs 12 0xb132b253b3875386b897b187b9726532b8739273b3726372)) = box14882_2_gram15_run0 := by decide +kernel

private theorem box14882_2_gram15_run : box14882_2_gram11_right.bind (run row14882Orientation.signs 12 0xb132b253b3875386b897b187b9726532b8739273b3726372) = box14882_2_gram15_run0 :=
  box14882_2_gram15_run0_eq

private def box14882_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram15_run0 0 0 2 3 (32478007886390) false).map Grid.toRows)
private def box14882_2_gram15_left : Option (Grid 12) := box14882_2_gram15_leftRows.map Grid.ofRows
private theorem box14882_2_gram15_left_eq : splitChild? row14882Orientation.signs box14882_2_gram15_run0 0 0 2 3 (32478007886390) false = box14882_2_gram15_left := by decide +kernel

private def box14882_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram15_run0 0 0 2 3 (32478007886390) true).map Grid.toRows)
private def box14882_2_gram15_right : Option (Grid 12) := box14882_2_gram15_rightRows.map Grid.ofRows
private theorem box14882_2_gram15_right_eq : splitChild? row14882Orientation.signs box14882_2_gram15_run0 0 0 2 3 (32478007886390) true = box14882_2_gram15_right := by decide +kernel

private def box14882_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram15_left.bind (run row14882Orientation.signs 15 0xa193a362a271a7b6a1b4ba92a28692b3b97392738273b253b3726372b632))).map Grid.toRows)
private def box14882_2_gram16_run0 : Option (Grid 12) := box14882_2_gram16_run0Rows.map Grid.ofRows
private theorem box14882_2_gram16_run0_eq : (box14882_2_gram15_left.bind (run row14882Orientation.signs 15 0xa193a362a271a7b6a1b4ba92a28692b3b97392738273b253b3726372b632)) = box14882_2_gram16_run0 := by decide +kernel

private theorem box14882_2_gram16_run : box14882_2_gram15_left.bind (run row14882Orientation.signs 15 0xa193a362a271a7b6a1b4ba92a28692b3b97392738273b253b3726372b632) = box14882_2_gram16_run0 :=
  box14882_2_gram16_run0_eq

def box14882_2_gram16 : Tree 12 := .close 15 0xa193a362a271a7b6a1b4ba92a28692b3b97392738273b253b3726372b632
private theorem box14882_2_gram16_checked : box14882_2_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_2_gram16_run (by decide +kernel)

private def box14882_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram15_right.bind (run row14882Orientation.signs 26 0xa890a810a1b4a0b4ba92b972a062603240b1a281a896a1b4819396839273827391738073b2536372b1327132b0327032b0212130))).map Grid.toRows)
private def box14882_2_gram17_run0 : Option (Grid 12) := box14882_2_gram17_run0Rows.map Grid.ofRows
private theorem box14882_2_gram17_run0_eq : (box14882_2_gram15_right.bind (run row14882Orientation.signs 26 0xa890a810a1b4a0b4ba92b972a062603240b1a281a896a1b4819396839273827391738073b2536372b1327132b0327032b0212130)) = box14882_2_gram17_run0 := by decide +kernel

private theorem box14882_2_gram17_run : box14882_2_gram15_right.bind (run row14882Orientation.signs 26 0xa890a810a1b4a0b4ba92b972a062603240b1a281a896a1b4819396839273827391738073b2536372b1327132b0327032b0212130) = box14882_2_gram17_run0 :=
  box14882_2_gram17_run0_eq

def box14882_2_gram17 : Tree 12 := .close 26 0xa890a810a1b4a0b4ba92b972a062603240b1a281a896a1b4819396839273827391738073b2536372b1327132b0327032b0212130
private theorem box14882_2_gram17_checked : box14882_2_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram17_run (by decide +kernel)

def box14882_2_gram15 : Tree 12 := .split 12 0xb132b253b3875386b897b187b9726532b8739273b3726372 2 3 (32478007886390) box14882_2_gram16 box14882_2_gram17
private theorem box14882_2_gram15_checked : box14882_2_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_2_gram15_run box14882_2_gram15_left_eq box14882_2_gram15_right_eq box14882_2_gram16_checked box14882_2_gram17_checked

def box14882_2_gram11 : Tree 12 := .split 5 0xb8328265b25365322130 2 7 (86682027774670) box14882_2_gram12 box14882_2_gram15
private theorem box14882_2_gram11_checked : box14882_2_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram11_run box14882_2_gram11_left_eq box14882_2_gram11_right_eq box14882_2_gram12_checked box14882_2_gram15_checked

private def box14882_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram10_right.bind (run row14882Orientation.signs 32 0xa861a821a89061802130a296a1b4a193819396839273ba92a892b972967263726072a062927182713270723091307130b987b187a286a086927390738073b253b872607271327032827172302130))).map Grid.toRows)
private def box14882_2_gram18_run0 : Option (Grid 12) := box14882_2_gram18_run0Rows.map Grid.ofRows
private theorem box14882_2_gram18_run0_eq : (box14882_2_gram10_right.bind (run row14882Orientation.signs 32 0xa861a821a89061802130a296a1b4a193819396839273ba92a892b972967263726072a062927182713270723091307130b987b187a286a086927390738073b253b872607271327032827172302130)) = box14882_2_gram18_run0 := by decide +kernel

private def box14882_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram18_run0.bind (run row14882Orientation.signs 7 0xa861a821a89061802130a296a1b4))).map Grid.toRows)
private def box14882_2_gram18_run32 : Option (Grid 12) := box14882_2_gram18_run32Rows.map Grid.ofRows
private theorem box14882_2_gram18_run32_eq : (box14882_2_gram18_run0.bind (run row14882Orientation.signs 7 0xa861a821a89061802130a296a1b4)) = box14882_2_gram18_run32 := by decide +kernel

private theorem box14882_2_gram18_run : box14882_2_gram10_right.bind (run row14882Orientation.signs 39 0xa861a821a89061802130a296a1b4a193819396839273ba92a892b972967263726072a062927182713270723091307130b987b187a286a086927390738073b253b872607271327032827172302130) = box14882_2_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 7 0xa861a821a89061802130a296a1b4a193819396839273ba92a892b972967263726072a062927182713270723091307130b987b187a286a086927390738073b253b872607271327032827172302130 box14882_2_gram18_run0_eq (box14882_2_gram18_run32_eq)

def box14882_2_gram18 : Tree 12 := .close 39 0xa861a821a89061802130a296a1b4a193819396839273ba92a892b972967263726072a062927182713270723091307130b987b187a286a086927390738073b253b872607271327032827172302130
private theorem box14882_2_gram18_checked : box14882_2_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram18_run (by decide +kernel)

def box14882_2_gram10 : Tree 12 := .split 1 0x6372 2 3 (49202485848895) box14882_2_gram11 box14882_2_gram18
private theorem box14882_2_gram10_checked : box14882_2_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_2_gram10_run box14882_2_gram10_left_eq box14882_2_gram10_right_eq box14882_2_gram11_checked box14882_2_gram18_checked

def box14882_2_gram2 : Tree 12 := .split 2 0x65829271 2 7 (63039195157742) box14882_2_gram3 box14882_2_gram10
private theorem box14882_2_gram2_checked : box14882_2_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram2_run box14882_2_gram2_left_eq box14882_2_gram2_right_eq box14882_2_gram3_checked box14882_2_gram10_checked

private def box14882_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_2_gram19_run0 : Option (Grid 12) := box14882_2_gram19_run0Rows.map Grid.ofRows
private theorem box14882_2_gram19_run0_eq : (box14882_2_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_2_gram19_run0 := by decide +kernel

private theorem box14882_2_gram19_run : box14882_2_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_2_gram19_run0 :=
  box14882_2_gram19_run0_eq

def box14882_2_gram19 : Tree 12 := .close 1 0x7230
private theorem box14882_2_gram19_checked : box14882_2_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram19_run (by decide +kernel)

def box14882_2_gram1 : Tree 12 := .split 2 0x61206072 2 3 (82651441773904) box14882_2_gram2 box14882_2_gram19
private theorem box14882_2_gram1_checked : box14882_2_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram1_run box14882_2_gram1_left_eq box14882_2_gram1_right_eq box14882_2_gram2_checked box14882_2_gram19_checked

private def box14882_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram0_right.bind (run row14882Orientation.signs 11 0x72b33210213032102130321092b732b7b187a276b872))).map Grid.toRows)
private def box14882_2_gram20_run0 : Option (Grid 12) := box14882_2_gram20_run0Rows.map Grid.ofRows
private theorem box14882_2_gram20_run0_eq : (box14882_2_gram0_right.bind (run row14882Orientation.signs 11 0x72b33210213032102130321092b732b7b187a276b872)) = box14882_2_gram20_run0 := by decide +kernel

private theorem box14882_2_gram20_run : box14882_2_gram0_right.bind (run row14882Orientation.signs 11 0x72b33210213032102130321092b732b7b187a276b872) = box14882_2_gram20_run0 :=
  box14882_2_gram20_run0_eq

private def box14882_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram20_run0 0 0 2 3 (76775787893433) false).map Grid.toRows)
private def box14882_2_gram20_left : Option (Grid 12) := box14882_2_gram20_leftRows.map Grid.ofRows
private theorem box14882_2_gram20_left_eq : splitChild? row14882Orientation.signs box14882_2_gram20_run0 0 0 2 3 (76775787893433) false = box14882_2_gram20_left := by decide +kernel

private def box14882_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram20_run0 0 0 2 3 (76775787893433) true).map Grid.toRows)
private def box14882_2_gram20_right : Option (Grid 12) := box14882_2_gram20_rightRows.map Grid.ofRows
private theorem box14882_2_gram20_right_eq : splitChild? row14882Orientation.signs box14882_2_gram20_run0 0 0 2 3 (76775787893433) true = box14882_2_gram20_right := by decide +kernel

private def box14882_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram20_left.bind (run row14882Orientation.signs 2 0x72b3b273))).map Grid.toRows)
private def box14882_2_gram21_run0 : Option (Grid 12) := box14882_2_gram21_run0Rows.map Grid.ofRows
private theorem box14882_2_gram21_run0_eq : (box14882_2_gram20_left.bind (run row14882Orientation.signs 2 0x72b3b273)) = box14882_2_gram21_run0 := by decide +kernel

private theorem box14882_2_gram21_run : box14882_2_gram20_left.bind (run row14882Orientation.signs 2 0x72b3b273) = box14882_2_gram21_run0 :=
  box14882_2_gram21_run0_eq

private def box14882_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram21_run0 0 0 2 3 (51312084322073) false).map Grid.toRows)
private def box14882_2_gram21_left : Option (Grid 12) := box14882_2_gram21_leftRows.map Grid.ofRows
private theorem box14882_2_gram21_left_eq : splitChild? row14882Orientation.signs box14882_2_gram21_run0 0 0 2 3 (51312084322073) false = box14882_2_gram21_left := by decide +kernel

private def box14882_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_2_gram21_run0 0 0 2 3 (51312084322073) true).map Grid.toRows)
private def box14882_2_gram21_right : Option (Grid 12) := box14882_2_gram21_rightRows.map Grid.ofRows
private theorem box14882_2_gram21_right_eq : splitChild? row14882Orientation.signs box14882_2_gram21_run0 0 0 2 3 (51312084322073) true = box14882_2_gram21_right := by decide +kernel

private def box14882_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram21_left.bind (run row14882Orientation.signs 14 0xa271a731a721a321a1b472b3ba92b972b132b2739273b37292312130))).map Grid.toRows)
private def box14882_2_gram22_run0 : Option (Grid 12) := box14882_2_gram22_run0Rows.map Grid.ofRows
private theorem box14882_2_gram22_run0_eq : (box14882_2_gram21_left.bind (run row14882Orientation.signs 14 0xa271a731a721a321a1b472b3ba92b972b132b2739273b37292312130)) = box14882_2_gram22_run0 := by decide +kernel

private theorem box14882_2_gram22_run : box14882_2_gram21_left.bind (run row14882Orientation.signs 14 0xa271a731a721a321a1b472b3ba92b972b132b2739273b37292312130) = box14882_2_gram22_run0 :=
  box14882_2_gram22_run0_eq

def box14882_2_gram22 : Tree 12 := .close 14 0xa271a731a721a321a1b472b3ba92b972b132b2739273b37292312130
private theorem box14882_2_gram22_checked : box14882_2_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box14882_2_gram22_run (by decide +kernel)

private def box14882_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram21_right.bind (run row14882Orientation.signs 31 0xa821a890a1b4a0b48073ba92a892a0627032603240b1a28192b0b297b097a1b48273ba92b97292b0b09792b372b3b273b9726372b132b0329271b0212130))).map Grid.toRows)
private def box14882_2_gram23_run0 : Option (Grid 12) := box14882_2_gram23_run0Rows.map Grid.ofRows
private theorem box14882_2_gram23_run0_eq : (box14882_2_gram21_right.bind (run row14882Orientation.signs 31 0xa821a890a1b4a0b48073ba92a892a0627032603240b1a28192b0b297b097a1b48273ba92b97292b0b09792b372b3b273b9726372b132b0329271b0212130)) = box14882_2_gram23_run0 := by decide +kernel

private theorem box14882_2_gram23_run : box14882_2_gram21_right.bind (run row14882Orientation.signs 31 0xa821a890a1b4a0b48073ba92a892a0627032603240b1a28192b0b297b097a1b48273ba92b97292b0b09792b372b3b273b9726372b132b0329271b0212130) = box14882_2_gram23_run0 :=
  box14882_2_gram23_run0_eq

def box14882_2_gram23 : Tree 12 := .close 31 0xa821a890a1b4a0b48073ba92a892a0627032603240b1a28192b0b297b097a1b48273ba92b97292b0b09792b372b3b273b9726372b132b0329271b0212130
private theorem box14882_2_gram23_checked : box14882_2_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram23_run (by decide +kernel)

def box14882_2_gram21 : Tree 12 := .split 2 0x72b3b273 2 3 (51312084322073) box14882_2_gram22 box14882_2_gram23
private theorem box14882_2_gram21_checked : box14882_2_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box14882_2_gram21_run box14882_2_gram21_left_eq box14882_2_gram21_right_eq box14882_2_gram22_checked box14882_2_gram23_checked

private def box14882_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_2_gram20_right.bind (run row14882Orientation.signs 22 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a27672b3b972b032b2719271b02172302130))).map Grid.toRows)
private def box14882_2_gram24_run0 : Option (Grid 12) := box14882_2_gram24_run0Rows.map Grid.ofRows
private theorem box14882_2_gram24_run0_eq : (box14882_2_gram20_right.bind (run row14882Orientation.signs 22 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a27672b3b972b032b2719271b02172302130)) = box14882_2_gram24_run0 := by decide +kernel

private theorem box14882_2_gram24_run : box14882_2_gram20_right.bind (run row14882Orientation.signs 22 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a27672b3b972b032b2719271b02172302130) = box14882_2_gram24_run0 :=
  box14882_2_gram24_run0_eq

def box14882_2_gram24 : Tree 12 := .close 22 0xb1a4ba92b182a182b972823192b0b2302130321092b7b097b987a27672b3b972b032b2719271b02172302130
private theorem box14882_2_gram24_checked : box14882_2_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_2_gram24_run (by decide +kernel)

def box14882_2_gram20 : Tree 12 := .split 11 0x72b33210213032102130321092b732b7b187a276b872 2 3 (76775787893433) box14882_2_gram21 box14882_2_gram24
private theorem box14882_2_gram20_checked : box14882_2_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_2_gram20_run box14882_2_gram20_left_eq box14882_2_gram20_right_eq box14882_2_gram21_checked box14882_2_gram24_checked

def box14882_2_gram0 : Tree 12 := .split 3 0x21309286b973 2 7 (110324860391599) box14882_2_gram1 box14882_2_gram20
private theorem box14882_2_gram0_checked : box14882_2_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_2_start = true :=
  Tree.checkToFrom_split_eq box14882_2_gram0_run box14882_2_gram0_left_eq box14882_2_gram0_right_eq box14882_2_gram1_checked box14882_2_gram20_checked

def box14882_2 : CoherenceTree 12 := .box box14882_2_gram0

theorem box14882_2_checked : box14882_2.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box14882_2_gram0)
    box14882_2_start_eq box14882_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
