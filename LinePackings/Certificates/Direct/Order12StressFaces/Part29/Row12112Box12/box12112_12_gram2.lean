module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260))).map Grid.toRows)
private def box12112_12_gram2_run0 : Option (Grid 12) := box12112_12_gram2_run0Rows.map Grid.ofRows
private theorem box12112_12_gram2_run0_eq : (box12112_12_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260)) = box12112_12_gram2_run0 := by decide +kernel

private theorem box12112_12_gram2_run : box12112_12_gram1_left.bind (run row12112Orientation.signs 4 0x2130326060323260) = box12112_12_gram2_run0 :=
  box12112_12_gram2_run0_eq

private def box12112_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram2_run0 0 0 2 8 (-113126662309777) false).map Grid.toRows)
private def box12112_12_gram2_left : Option (Grid 12) := box12112_12_gram2_leftRows.map Grid.ofRows
private theorem box12112_12_gram2_left_eq : splitChild? row12112Orientation.signs box12112_12_gram2_run0 0 0 2 8 (-113126662309777) false = box12112_12_gram2_left := by decide +kernel

private def box12112_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram2_run0 0 0 2 8 (-113126662309777) true).map Grid.toRows)
private def box12112_12_gram2_right : Option (Grid 12) := box12112_12_gram2_rightRows.map Grid.ofRows
private theorem box12112_12_gram2_right_eq : splitChild? row12112Orientation.signs box12112_12_gram2_run0 0 0 2 8 (-113126662309777) true = box12112_12_gram2_right := by decide +kernel

private def box12112_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram3_run0 : Option (Grid 12) := box12112_12_gram3_run0Rows.map Grid.ofRows
private theorem box12112_12_gram3_run0_eq : (box12112_12_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram3_run0 := by decide +kernel

private theorem box12112_12_gram3_run : box12112_12_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram3_run0 :=
  box12112_12_gram3_run0_eq

private def box12112_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram3_run0 0 0 3 6 (-129639194436646) false).map Grid.toRows)
private def box12112_12_gram3_left : Option (Grid 12) := box12112_12_gram3_leftRows.map Grid.ofRows
private theorem box12112_12_gram3_left_eq : splitChild? row12112Orientation.signs box12112_12_gram3_run0 0 0 3 6 (-129639194436646) false = box12112_12_gram3_left := by decide +kernel

private def box12112_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram3_run0 0 0 3 6 (-129639194436646) true).map Grid.toRows)
private def box12112_12_gram3_right : Option (Grid 12) := box12112_12_gram3_rightRows.map Grid.ofRows
private theorem box12112_12_gram3_right_eq : splitChild? row12112Orientation.signs box12112_12_gram3_run0 0 0 3 6 (-129639194436646) true = box12112_12_gram3_right := by decide +kernel

private def box12112_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram3_left.bind (run row12112Orientation.signs 11 0x92767683639872989287928693767683827372638632))).map Grid.toRows)
private def box12112_12_gram4_run0 : Option (Grid 12) := box12112_12_gram4_run0Rows.map Grid.ofRows
private theorem box12112_12_gram4_run0_eq : (box12112_12_gram3_left.bind (run row12112Orientation.signs 11 0x92767683639872989287928693767683827372638632)) = box12112_12_gram4_run0 := by decide +kernel

private theorem box12112_12_gram4_run : box12112_12_gram3_left.bind (run row12112Orientation.signs 11 0x92767683639872989287928693767683827372638632) = box12112_12_gram4_run0 :=
  box12112_12_gram4_run0_eq

def box12112_12_gram4 : Tree 12 := .close 11 0x92767683639872989287928693767683827372638632
private theorem box12112_12_gram4_checked : box12112_12_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram4_run (by decide +kernel)

private def box12112_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_12_gram5_run0 : Option (Grid 12) := box12112_12_gram5_run0Rows.map Grid.ofRows
private theorem box12112_12_gram5_run0_eq : (box12112_12_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_12_gram5_run0 := by decide +kernel

private theorem box12112_12_gram5_run : box12112_12_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_12_gram5_run0 :=
  box12112_12_gram5_run0_eq

private def box12112_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram5_run0 0 0 2 8 (-159657939421677) false).map Grid.toRows)
private def box12112_12_gram5_left : Option (Grid 12) := box12112_12_gram5_leftRows.map Grid.ofRows
private theorem box12112_12_gram5_left_eq : splitChild? row12112Orientation.signs box12112_12_gram5_run0 0 0 2 8 (-159657939421677) false = box12112_12_gram5_left := by decide +kernel

private def box12112_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram5_run0 0 0 2 8 (-159657939421677) true).map Grid.toRows)
private def box12112_12_gram5_right : Option (Grid 12) := box12112_12_gram5_rightRows.map Grid.ofRows
private theorem box12112_12_gram5_right_eq : splitChild? row12112Orientation.signs box12112_12_gram5_run0 0 0 2 8 (-159657939421677) true = box12112_12_gram5_right := by decide +kernel

private def box12112_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632))).map Grid.toRows)
private def box12112_12_gram6_run0 : Option (Grid 12) := box12112_12_gram6_run0Rows.map Grid.ofRows
private theorem box12112_12_gram6_run0_eq : (box12112_12_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632)) = box12112_12_gram6_run0 := by decide +kernel

private theorem box12112_12_gram6_run : box12112_12_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632) = box12112_12_gram6_run0 :=
  box12112_12_gram6_run0_eq

def box12112_12_gram6 : Tree 12 := .close 16 0x9763937263729762763292712130321072982197729692769285768372838632
private theorem box12112_12_gram6_checked : box12112_12_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram6_run (by decide +kernel)

private theorem box12112_12_gram7_run : box12112_12_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram5_right

private def box12112_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram5_right 0 0 2 3 (63620096941288) false).map Grid.toRows)
private def box12112_12_gram7_left : Option (Grid 12) := box12112_12_gram7_leftRows.map Grid.ofRows
private theorem box12112_12_gram7_left_eq : splitChild? row12112Orientation.signs box12112_12_gram5_right 0 0 2 3 (63620096941288) false = box12112_12_gram7_left := by decide +kernel

private def box12112_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram5_right 0 0 2 3 (63620096941288) true).map Grid.toRows)
private def box12112_12_gram7_right : Option (Grid 12) := box12112_12_gram7_rightRows.map Grid.ofRows
private theorem box12112_12_gram7_right_eq : splitChild? row12112Orientation.signs box12112_12_gram5_right 0 0 2 3 (63620096941288) true = box12112_12_gram7_right := by decide +kernel

private def box12112_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram7_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram8_run0 : Option (Grid 12) := box12112_12_gram8_run0Rows.map Grid.ofRows
private theorem box12112_12_gram8_run0_eq : (box12112_12_gram7_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram8_run0 := by decide +kernel

private theorem box12112_12_gram8_run : box12112_12_gram7_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram8_run0 :=
  box12112_12_gram8_run0_eq

private def box12112_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram8_run0 0 0 3 6 (-105651450795916) false).map Grid.toRows)
private def box12112_12_gram8_left : Option (Grid 12) := box12112_12_gram8_leftRows.map Grid.ofRows
private theorem box12112_12_gram8_left_eq : splitChild? row12112Orientation.signs box12112_12_gram8_run0 0 0 3 6 (-105651450795916) false = box12112_12_gram8_left := by decide +kernel

private def box12112_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram8_run0 0 0 3 6 (-105651450795916) true).map Grid.toRows)
private def box12112_12_gram8_right : Option (Grid 12) := box12112_12_gram8_rightRows.map Grid.ofRows
private theorem box12112_12_gram8_right_eq : splitChild? row12112Orientation.signs box12112_12_gram8_run0 0 0 3 6 (-105651450795916) true = box12112_12_gram8_right := by decide +kernel

private def box12112_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram8_left.bind (run row12112Orientation.signs 4 0x8673726386326532))).map Grid.toRows)
private def box12112_12_gram9_run0 : Option (Grid 12) := box12112_12_gram9_run0Rows.map Grid.ofRows
private theorem box12112_12_gram9_run0_eq : (box12112_12_gram8_left.bind (run row12112Orientation.signs 4 0x8673726386326532)) = box12112_12_gram9_run0 := by decide +kernel

private theorem box12112_12_gram9_run : box12112_12_gram8_left.bind (run row12112Orientation.signs 4 0x8673726386326532) = box12112_12_gram9_run0 :=
  box12112_12_gram9_run0_eq

private def box12112_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram9_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram9_left : Option (Grid 12) := box12112_12_gram9_leftRows.map Grid.ofRows
private theorem box12112_12_gram9_left_eq : splitChild? row12112Orientation.signs box12112_12_gram9_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram9_left := by decide +kernel

private def box12112_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram9_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram9_right : Option (Grid 12) := box12112_12_gram9_rightRows.map Grid.ofRows
private theorem box12112_12_gram9_right_eq : splitChild? row12112Orientation.signs box12112_12_gram9_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram9_right := by decide +kernel

private def box12112_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632))).map Grid.toRows)
private def box12112_12_gram10_run0 : Option (Grid 12) := box12112_12_gram10_run0Rows.map Grid.ofRows
private theorem box12112_12_gram10_run0_eq : (box12112_12_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632)) = box12112_12_gram10_run0 := by decide +kernel

private theorem box12112_12_gram10_run : box12112_12_gram9_left.bind (run row12112Orientation.signs 8 0x97212130729821979276768372838632) = box12112_12_gram10_run0 :=
  box12112_12_gram10_run0_eq

def box12112_12_gram10 : Tree 12 := .close 8 0x97212130729821979276768372838632
private theorem box12112_12_gram10_checked : box12112_12_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram10_run (by decide +kernel)

private def box12112_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram9_right.bind (run row12112Orientation.signs 6 0x639893659582937292866582))).map Grid.toRows)
private def box12112_12_gram11_run0 : Option (Grid 12) := box12112_12_gram11_run0Rows.map Grid.ofRows
private theorem box12112_12_gram11_run0_eq : (box12112_12_gram9_right.bind (run row12112Orientation.signs 6 0x639893659582937292866582)) = box12112_12_gram11_run0 := by decide +kernel

private theorem box12112_12_gram11_run : box12112_12_gram9_right.bind (run row12112Orientation.signs 6 0x639893659582937292866582) = box12112_12_gram11_run0 :=
  box12112_12_gram11_run0_eq

def box12112_12_gram11 : Tree 12 := .close 6 0x639893659582937292866582
private theorem box12112_12_gram11_checked : box12112_12_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram11_run (by decide +kernel)

def box12112_12_gram9 : Tree 12 := .split 4 0x8673726386326532 2 8 (-136392300865727) box12112_12_gram10 box12112_12_gram11
private theorem box12112_12_gram9_checked : box12112_12_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram9_run box12112_12_gram9_left_eq box12112_12_gram9_right_eq box12112_12_gram10_checked box12112_12_gram11_checked

private def box12112_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram8_right.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_12_gram12_run0 : Option (Grid 12) := box12112_12_gram12_run0Rows.map Grid.ofRows
private theorem box12112_12_gram12_run0_eq : (box12112_12_gram8_right.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_12_gram12_run0 := by decide +kernel

private theorem box12112_12_gram12_run : box12112_12_gram8_right.bind (run row12112Orientation.signs 2 0x86736532) = box12112_12_gram12_run0 :=
  box12112_12_gram12_run0_eq

private def box12112_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram12_run0 0 0 2 8 (-136392300865727) false).map Grid.toRows)
private def box12112_12_gram12_left : Option (Grid 12) := box12112_12_gram12_leftRows.map Grid.ofRows
private theorem box12112_12_gram12_left_eq : splitChild? row12112Orientation.signs box12112_12_gram12_run0 0 0 2 8 (-136392300865727) false = box12112_12_gram12_left := by decide +kernel

private def box12112_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram12_run0 0 0 2 8 (-136392300865727) true).map Grid.toRows)
private def box12112_12_gram12_right : Option (Grid 12) := box12112_12_gram12_rightRows.map Grid.ofRows
private theorem box12112_12_gram12_right_eq : splitChild? row12112Orientation.signs box12112_12_gram12_run0 0 0 2 8 (-136392300865727) true = box12112_12_gram12_right := by decide +kernel

private def box12112_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram12_left.bind (run row12112Orientation.signs 9 0x639886736398936595829286928565828632))).map Grid.toRows)
private def box12112_12_gram13_run0 : Option (Grid 12) := box12112_12_gram13_run0Rows.map Grid.ofRows
private theorem box12112_12_gram13_run0_eq : (box12112_12_gram12_left.bind (run row12112Orientation.signs 9 0x639886736398936595829286928565828632)) = box12112_12_gram13_run0 := by decide +kernel

private theorem box12112_12_gram13_run : box12112_12_gram12_left.bind (run row12112Orientation.signs 9 0x639886736398936595829286928565828632) = box12112_12_gram13_run0 :=
  box12112_12_gram13_run0_eq

def box12112_12_gram13 : Tree 12 := .close 9 0x639886736398936595829286928565828632
private theorem box12112_12_gram13_checked : box12112_12_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram13_run (by decide +kernel)

private theorem box12112_12_gram14_run : box12112_12_gram12_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram12_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram12_right

private def box12112_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram12_right 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram14_left : Option (Grid 12) := box12112_12_gram14_leftRows.map Grid.ofRows
private theorem box12112_12_gram14_left_eq : splitChild? row12112Orientation.signs box12112_12_gram12_right 0 0 2 3 (41842102513633) false = box12112_12_gram14_left := by decide +kernel

private def box12112_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram12_right 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram14_right : Option (Grid 12) := box12112_12_gram14_rightRows.map Grid.ofRows
private theorem box12112_12_gram14_right_eq : splitChild? row12112Orientation.signs box12112_12_gram12_right 0 0 2 3 (41842102513633) true = box12112_12_gram14_right := by decide +kernel

private def box12112_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram14_left.bind (run row12112Orientation.signs 18 0x928686959285956395826532639892868632639893628632639893629271728386322130))).map Grid.toRows)
private def box12112_12_gram15_run0 : Option (Grid 12) := box12112_12_gram15_run0Rows.map Grid.ofRows
private theorem box12112_12_gram15_run0_eq : (box12112_12_gram14_left.bind (run row12112Orientation.signs 18 0x928686959285956395826532639892868632639893628632639893629271728386322130)) = box12112_12_gram15_run0 := by decide +kernel

private theorem box12112_12_gram15_run : box12112_12_gram14_left.bind (run row12112Orientation.signs 18 0x928686959285956395826532639892868632639893628632639893629271728386322130) = box12112_12_gram15_run0 :=
  box12112_12_gram15_run0_eq

def box12112_12_gram15 : Tree 12 := .close 18 0x928686959285956395826532639892868632639893628632639893629271728386322130
private theorem box12112_12_gram15_checked : box12112_12_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram15_run (by decide +kernel)

private def box12112_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram14_right.bind (run row12112Orientation.signs 9 0x976276327296928676837283863292712130))).map Grid.toRows)
private def box12112_12_gram16_run0 : Option (Grid 12) := box12112_12_gram16_run0Rows.map Grid.ofRows
private theorem box12112_12_gram16_run0_eq : (box12112_12_gram14_right.bind (run row12112Orientation.signs 9 0x976276327296928676837283863292712130)) = box12112_12_gram16_run0 := by decide +kernel

private theorem box12112_12_gram16_run : box12112_12_gram14_right.bind (run row12112Orientation.signs 9 0x976276327296928676837283863292712130) = box12112_12_gram16_run0 :=
  box12112_12_gram16_run0_eq

def box12112_12_gram16 : Tree 12 := .close 9 0x976276327296928676837283863292712130
private theorem box12112_12_gram16_checked : box12112_12_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram16_run (by decide +kernel)

def box12112_12_gram14 : Tree 12 := .split 0 0x0 2 3 (41842102513633) box12112_12_gram15 box12112_12_gram16
private theorem box12112_12_gram14_checked : box12112_12_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram14_run box12112_12_gram14_left_eq box12112_12_gram14_right_eq box12112_12_gram15_checked box12112_12_gram16_checked

def box12112_12_gram12 : Tree 12 := .split 2 0x86736532 2 8 (-136392300865727) box12112_12_gram13 box12112_12_gram14
private theorem box12112_12_gram12_checked : box12112_12_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram12_run box12112_12_gram12_left_eq box12112_12_gram12_right_eq box12112_12_gram13_checked box12112_12_gram14_checked

def box12112_12_gram8 : Tree 12 := .split 1 0x7283 3 6 (-105651450795916) box12112_12_gram9 box12112_12_gram12
private theorem box12112_12_gram8_checked : box12112_12_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram8_run box12112_12_gram8_left_eq box12112_12_gram8_right_eq box12112_12_gram9_checked box12112_12_gram12_checked

private def box12112_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_12_gram17_run0 : Option (Grid 12) := box12112_12_gram17_run0Rows.map Grid.ofRows
private theorem box12112_12_gram17_run0_eq : (box12112_12_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_12_gram17_run0 := by decide +kernel

private theorem box12112_12_gram17_run : box12112_12_gram7_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_12_gram17_run0 :=
  box12112_12_gram17_run0_eq

def box12112_12_gram17 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_12_gram17_checked : box12112_12_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram17_run (by decide +kernel)

def box12112_12_gram7 : Tree 12 := .split 0 0x0 2 3 (63620096941288) box12112_12_gram8 box12112_12_gram17
private theorem box12112_12_gram7_checked : box12112_12_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram7_run box12112_12_gram7_left_eq box12112_12_gram7_right_eq box12112_12_gram8_checked box12112_12_gram17_checked

def box12112_12_gram5 : Tree 12 := .split 1 0x7263 2 8 (-159657939421677) box12112_12_gram6 box12112_12_gram7
private theorem box12112_12_gram5_checked : box12112_12_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram5_run box12112_12_gram5_left_eq box12112_12_gram5_right_eq box12112_12_gram6_checked box12112_12_gram7_checked

def box12112_12_gram3 : Tree 12 := .split 1 0x7283 3 6 (-129639194436646) box12112_12_gram4 box12112_12_gram5
private theorem box12112_12_gram3_checked : box12112_12_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram3_run box12112_12_gram3_left_eq box12112_12_gram3_right_eq box12112_12_gram4_checked box12112_12_gram5_checked

private theorem box12112_12_gram18_run : box12112_12_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram2_right

private def box12112_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram2_right 0 0 3 6 (-129639194436646) false).map Grid.toRows)
private def box12112_12_gram18_left : Option (Grid 12) := box12112_12_gram18_leftRows.map Grid.ofRows
private theorem box12112_12_gram18_left_eq : splitChild? row12112Orientation.signs box12112_12_gram2_right 0 0 3 6 (-129639194436646) false = box12112_12_gram18_left := by decide +kernel

private def box12112_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram2_right 0 0 3 6 (-129639194436646) true).map Grid.toRows)
private def box12112_12_gram18_right : Option (Grid 12) := box12112_12_gram18_rightRows.map Grid.ofRows
private theorem box12112_12_gram18_right_eq : splitChild? row12112Orientation.signs box12112_12_gram2_right 0 0 3 6 (-129639194436646) true = box12112_12_gram18_right := by decide +kernel

private def box12112_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram18_left.bind (run row12112Orientation.signs 32 0x639886736398867363988673639886738163936232608630613063988673603232606398867393626032326086306398936260323260863092b66173b26360323260))).map Grid.toRows)
private def box12112_12_gram19_run0 : Option (Grid 12) := box12112_12_gram19_run0Rows.map Grid.ofRows
private theorem box12112_12_gram19_run0_eq : (box12112_12_gram18_left.bind (run row12112Orientation.signs 32 0x639886736398867363988673639886738163936232608630613063988673603232606398867393626032326086306398936260323260863092b66173b26360323260)) = box12112_12_gram19_run0 := by decide +kernel

private def box12112_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram19_run0.bind (run row12112Orientation.signs 1 0x6398))).map Grid.toRows)
private def box12112_12_gram19_run32 : Option (Grid 12) := box12112_12_gram19_run32Rows.map Grid.ofRows
private theorem box12112_12_gram19_run32_eq : (box12112_12_gram19_run0.bind (run row12112Orientation.signs 1 0x6398)) = box12112_12_gram19_run32 := by decide +kernel

private theorem box12112_12_gram19_run : box12112_12_gram18_left.bind (run row12112Orientation.signs 33 0x639886736398867363988673639886738163936232608630613063988673603232606398867393626032326086306398936260323260863092b66173b26360323260) = box12112_12_gram19_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x639886736398867363988673639886738163936232608630613063988673603232606398867393626032326086306398936260323260863092b66173b26360323260 box12112_12_gram19_run0_eq (box12112_12_gram19_run32_eq)

private def box12112_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram19_run32 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram19_left : Option (Grid 12) := box12112_12_gram19_leftRows.map Grid.ofRows
private theorem box12112_12_gram19_left_eq : splitChild? row12112Orientation.signs box12112_12_gram19_run32 0 0 2 8 (-66595385197878) false = box12112_12_gram19_left := by decide +kernel

private def box12112_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram19_run32 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram19_right : Option (Grid 12) := box12112_12_gram19_rightRows.map Grid.ofRows
private theorem box12112_12_gram19_right_eq : splitChild? row12112Orientation.signs box12112_12_gram19_run32 0 0 2 8 (-66595385197878) true = box12112_12_gram19_right := by decide +kernel

private def box12112_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram19_left.bind (run row12112Orientation.signs 3 0x639886738632))).map Grid.toRows)
private def box12112_12_gram20_run0 : Option (Grid 12) := box12112_12_gram20_run0Rows.map Grid.ofRows
private theorem box12112_12_gram20_run0_eq : (box12112_12_gram19_left.bind (run row12112Orientation.signs 3 0x639886738632)) = box12112_12_gram20_run0 := by decide +kernel

private theorem box12112_12_gram20_run : box12112_12_gram19_left.bind (run row12112Orientation.signs 3 0x639886738632) = box12112_12_gram20_run0 :=
  box12112_12_gram20_run0_eq

def box12112_12_gram20 : Tree 12 := .close 3 0x639886738632
private theorem box12112_12_gram20_checked : box12112_12_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram20_run (by decide +kernel)

private def box12112_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram19_right.bind (run row12112Orientation.signs 16 0x8432428184318421432121804310421080737063403121804381428581322180))).map Grid.toRows)
private def box12112_12_gram21_run0 : Option (Grid 12) := box12112_12_gram21_run0Rows.map Grid.ofRows
private theorem box12112_12_gram21_run0_eq : (box12112_12_gram19_right.bind (run row12112Orientation.signs 16 0x8432428184318421432121804310421080737063403121804381428581322180)) = box12112_12_gram21_run0 := by decide +kernel

private theorem box12112_12_gram21_run : box12112_12_gram19_right.bind (run row12112Orientation.signs 16 0x8432428184318421432121804310421080737063403121804381428581322180) = box12112_12_gram21_run0 :=
  box12112_12_gram21_run0_eq

def box12112_12_gram21 : Tree 12 := .close 16 0x8432428184318421432121804310421080737063403121804381428581322180
private theorem box12112_12_gram21_checked : box12112_12_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram21_run (by decide +kernel)

def box12112_12_gram19 : Tree 12 := .split 33 0x639886736398867363988673639886738163936232608630613063988673603232606398867393626032326086306398936260323260863092b66173b26360323260 2 8 (-66595385197878) box12112_12_gram20 box12112_12_gram21
private theorem box12112_12_gram19_checked : box12112_12_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram19_run box12112_12_gram19_left_eq box12112_12_gram19_right_eq box12112_12_gram20_checked box12112_12_gram21_checked

private def box12112_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram18_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_12_gram22_run0 : Option (Grid 12) := box12112_12_gram22_run0Rows.map Grid.ofRows
private theorem box12112_12_gram22_run0_eq : (box12112_12_gram18_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_12_gram22_run0 := by decide +kernel

private theorem box12112_12_gram22_run : box12112_12_gram18_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_12_gram22_run0 :=
  box12112_12_gram22_run0_eq

private def box12112_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram22_run0 0 0 2 8 (-66595385197878) false).map Grid.toRows)
private def box12112_12_gram22_left : Option (Grid 12) := box12112_12_gram22_leftRows.map Grid.ofRows
private theorem box12112_12_gram22_left_eq : splitChild? row12112Orientation.signs box12112_12_gram22_run0 0 0 2 8 (-66595385197878) false = box12112_12_gram22_left := by decide +kernel

private def box12112_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram22_run0 0 0 2 8 (-66595385197878) true).map Grid.toRows)
private def box12112_12_gram22_right : Option (Grid 12) := box12112_12_gram22_rightRows.map Grid.ofRows
private theorem box12112_12_gram22_right_eq : splitChild? row12112Orientation.signs box12112_12_gram22_run0 0 0 2 8 (-66595385197878) true = box12112_12_gram22_right := by decide +kernel

private theorem box12112_12_gram23_run : box12112_12_gram22_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram22_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram22_left

private def box12112_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram22_left 0 0 2 3 (63620096941288) false).map Grid.toRows)
private def box12112_12_gram23_left : Option (Grid 12) := box12112_12_gram23_leftRows.map Grid.ofRows
private theorem box12112_12_gram23_left_eq : splitChild? row12112Orientation.signs box12112_12_gram22_left 0 0 2 3 (63620096941288) false = box12112_12_gram23_left := by decide +kernel

private def box12112_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram22_left 0 0 2 3 (63620096941288) true).map Grid.toRows)
private def box12112_12_gram23_right : Option (Grid 12) := box12112_12_gram23_rightRows.map Grid.ofRows
private theorem box12112_12_gram23_right_eq : splitChild? row12112Orientation.signs box12112_12_gram22_left 0 0 2 3 (63620096941288) true = box12112_12_gram23_right := by decide +kernel

private def box12112_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram23_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_12_gram24_run0 : Option (Grid 12) := box12112_12_gram24_run0Rows.map Grid.ofRows
private theorem box12112_12_gram24_run0_eq : (box12112_12_gram23_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_12_gram24_run0 := by decide +kernel

private theorem box12112_12_gram24_run : box12112_12_gram23_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_12_gram24_run0 :=
  box12112_12_gram24_run0_eq

private def box12112_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram24_run0 0 0 3 6 (-105651450795916) false).map Grid.toRows)
private def box12112_12_gram24_left : Option (Grid 12) := box12112_12_gram24_leftRows.map Grid.ofRows
private theorem box12112_12_gram24_left_eq : splitChild? row12112Orientation.signs box12112_12_gram24_run0 0 0 3 6 (-105651450795916) false = box12112_12_gram24_left := by decide +kernel

private def box12112_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram24_run0 0 0 3 6 (-105651450795916) true).map Grid.toRows)
private def box12112_12_gram24_right : Option (Grid 12) := box12112_12_gram24_rightRows.map Grid.ofRows
private theorem box12112_12_gram24_right_eq : splitChild? row12112Orientation.signs box12112_12_gram24_run0 0 0 3 6 (-105651450795916) true = box12112_12_gram24_right := by decide +kernel

private def box12112_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram24_left.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_12_gram25_run0 : Option (Grid 12) := box12112_12_gram25_run0Rows.map Grid.ofRows
private theorem box12112_12_gram25_run0_eq : (box12112_12_gram24_left.bind (run row12112Orientation.signs 1 0x8673)) = box12112_12_gram25_run0 := by decide +kernel

private theorem box12112_12_gram25_run : box12112_12_gram24_left.bind (run row12112Orientation.signs 1 0x8673) = box12112_12_gram25_run0 :=
  box12112_12_gram25_run0_eq

private def box12112_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram25_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram25_left : Option (Grid 12) := box12112_12_gram25_leftRows.map Grid.ofRows
private theorem box12112_12_gram25_left_eq : splitChild? row12112Orientation.signs box12112_12_gram25_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram25_left := by decide +kernel

private def box12112_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram25_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram25_right : Option (Grid 12) := box12112_12_gram25_rightRows.map Grid.ofRows
private theorem box12112_12_gram25_right_eq : splitChild? row12112Orientation.signs box12112_12_gram25_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram25_right := by decide +kernel

private def box12112_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram25_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram26_run0 : Option (Grid 12) := box12112_12_gram26_run0Rows.map Grid.ofRows
private theorem box12112_12_gram26_run0_eq : (box12112_12_gram25_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram26_run0 := by decide +kernel

private theorem box12112_12_gram26_run : box12112_12_gram25_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram26_run0 :=
  box12112_12_gram26_run0_eq

private def box12112_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram26_run0 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram26_left : Option (Grid 12) := box12112_12_gram26_leftRows.map Grid.ofRows
private theorem box12112_12_gram26_left_eq : splitChild? row12112Orientation.signs box12112_12_gram26_run0 0 0 2 3 (41842102513633) false = box12112_12_gram26_left := by decide +kernel

private def box12112_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram26_run0 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram26_right : Option (Grid 12) := box12112_12_gram26_rightRows.map Grid.ofRows
private theorem box12112_12_gram26_right_eq : splitChild? row12112Orientation.signs box12112_12_gram26_run0 0 0 2 3 (41842102513633) true = box12112_12_gram26_right := by decide +kernel

private def box12112_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram26_left.bind (run row12112Orientation.signs 6 0x639893629287928672838632))).map Grid.toRows)
private def box12112_12_gram27_run0 : Option (Grid 12) := box12112_12_gram27_run0Rows.map Grid.ofRows
private theorem box12112_12_gram27_run0_eq : (box12112_12_gram26_left.bind (run row12112Orientation.signs 6 0x639893629287928672838632)) = box12112_12_gram27_run0 := by decide +kernel

private theorem box12112_12_gram27_run : box12112_12_gram26_left.bind (run row12112Orientation.signs 6 0x639893629287928672838632) = box12112_12_gram27_run0 :=
  box12112_12_gram27_run0_eq

def box12112_12_gram27 : Tree 12 := .close 6 0x639893629287928672838632
private theorem box12112_12_gram27_checked : box12112_12_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram27_run (by decide +kernel)

private def box12112_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram26_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130))).map Grid.toRows)
private def box12112_12_gram28_run0 : Option (Grid 12) := box12112_12_gram28_run0Rows.map Grid.ofRows
private theorem box12112_12_gram28_run0_eq : (box12112_12_gram26_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130)) = box12112_12_gram28_run0 := by decide +kernel

private theorem box12112_12_gram28_run : box12112_12_gram26_right.bind (run row12112Orientation.signs 7 0x2087729692867683863292712130) = box12112_12_gram28_run0 :=
  box12112_12_gram28_run0_eq

def box12112_12_gram28 : Tree 12 := .close 7 0x2087729692867683863292712130
private theorem box12112_12_gram28_checked : box12112_12_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram28_run (by decide +kernel)

def box12112_12_gram26 : Tree 12 := .split 1 0x7283 2 3 (41842102513633) box12112_12_gram27 box12112_12_gram28
private theorem box12112_12_gram26_checked : box12112_12_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram26_run box12112_12_gram26_left_eq box12112_12_gram26_right_eq box12112_12_gram27_checked box12112_12_gram28_checked

private theorem box12112_12_gram29_run : box12112_12_gram25_right.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram25_right :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram25_right

private def box12112_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram25_right 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram29_left : Option (Grid 12) := box12112_12_gram29_leftRows.map Grid.ofRows
private theorem box12112_12_gram29_left_eq : splitChild? row12112Orientation.signs box12112_12_gram25_right 0 0 2 3 (41842102513633) false = box12112_12_gram29_left := by decide +kernel

private def box12112_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram25_right 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram29_right : Option (Grid 12) := box12112_12_gram29_rightRows.map Grid.ofRows
private theorem box12112_12_gram29_right_eq : splitChild? row12112Orientation.signs box12112_12_gram25_right 0 0 2 3 (41842102513633) true = box12112_12_gram29_right := by decide +kernel

private def box12112_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram29_left.bind (run row12112Orientation.signs 12 0x928692767683863263988296928393629287928672838632))).map Grid.toRows)
private def box12112_12_gram30_run0 : Option (Grid 12) := box12112_12_gram30_run0Rows.map Grid.ofRows
private theorem box12112_12_gram30_run0_eq : (box12112_12_gram29_left.bind (run row12112Orientation.signs 12 0x928692767683863263988296928393629287928672838632)) = box12112_12_gram30_run0 := by decide +kernel

private theorem box12112_12_gram30_run : box12112_12_gram29_left.bind (run row12112Orientation.signs 12 0x928692767683863263988296928393629287928672838632) = box12112_12_gram30_run0 :=
  box12112_12_gram30_run0_eq

def box12112_12_gram30 : Tree 12 := .close 12 0x928692767683863263988296928393629287928672838632
private theorem box12112_12_gram30_checked : box12112_12_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram30_run (by decide +kernel)

private def box12112_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram29_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130))).map Grid.toRows)
private def box12112_12_gram31_run0 : Option (Grid 12) := box12112_12_gram31_run0Rows.map Grid.ofRows
private theorem box12112_12_gram31_run0_eq : (box12112_12_gram29_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130)) = box12112_12_gram31_run0 := by decide +kernel

private theorem box12112_12_gram31_run : box12112_12_gram29_right.bind (run row12112Orientation.signs 8 0x82969283936292719286728386322130) = box12112_12_gram31_run0 :=
  box12112_12_gram31_run0_eq

def box12112_12_gram31 : Tree 12 := .close 8 0x82969283936292719286728386322130
private theorem box12112_12_gram31_checked : box12112_12_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram31_run (by decide +kernel)

def box12112_12_gram29 : Tree 12 := .split 0 0x0 2 3 (41842102513633) box12112_12_gram30 box12112_12_gram31
private theorem box12112_12_gram29_checked : box12112_12_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram29_run box12112_12_gram29_left_eq box12112_12_gram29_right_eq box12112_12_gram30_checked box12112_12_gram31_checked

def box12112_12_gram25 : Tree 12 := .split 1 0x8673 2 8 (-89861023753828) box12112_12_gram26 box12112_12_gram29
private theorem box12112_12_gram25_checked : box12112_12_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram25_run box12112_12_gram25_left_eq box12112_12_gram25_right_eq box12112_12_gram26_checked box12112_12_gram29_checked

private def box12112_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram24_right.bind (run row12112Orientation.signs 3 0x867365326130))).map Grid.toRows)
private def box12112_12_gram32_run0 : Option (Grid 12) := box12112_12_gram32_run0Rows.map Grid.ofRows
private theorem box12112_12_gram32_run0_eq : (box12112_12_gram24_right.bind (run row12112Orientation.signs 3 0x867365326130)) = box12112_12_gram32_run0 := by decide +kernel

private theorem box12112_12_gram32_run : box12112_12_gram24_right.bind (run row12112Orientation.signs 3 0x867365326130) = box12112_12_gram32_run0 :=
  box12112_12_gram32_run0_eq

private def box12112_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram32_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram32_left : Option (Grid 12) := box12112_12_gram32_leftRows.map Grid.ofRows
private theorem box12112_12_gram32_left_eq : splitChild? row12112Orientation.signs box12112_12_gram32_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram32_left := by decide +kernel

private def box12112_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram32_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram32_right : Option (Grid 12) := box12112_12_gram32_rightRows.map Grid.ofRows
private theorem box12112_12_gram32_right_eq : splitChild? row12112Orientation.signs box12112_12_gram32_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram32_right := by decide +kernel

private theorem box12112_12_gram33_run : box12112_12_gram32_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram32_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram32_left

private def box12112_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram32_left 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram33_left : Option (Grid 12) := box12112_12_gram33_leftRows.map Grid.ofRows
private theorem box12112_12_gram33_left_eq : splitChild? row12112Orientation.signs box12112_12_gram32_left 0 0 2 3 (41842102513633) false = box12112_12_gram33_left := by decide +kernel

private def box12112_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram32_left 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram33_right : Option (Grid 12) := box12112_12_gram33_rightRows.map Grid.ofRows
private theorem box12112_12_gram33_right_eq : splitChild? row12112Orientation.signs box12112_12_gram32_left 0 0 2 3 (41842102513633) true = box12112_12_gram33_right := by decide +kernel

private def box12112_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram33_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_12_gram34_run0 : Option (Grid 12) := box12112_12_gram34_run0Rows.map Grid.ofRows
private theorem box12112_12_gram34_run0_eq : (box12112_12_gram33_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_12_gram34_run0 := by decide +kernel

private theorem box12112_12_gram34_run : box12112_12_gram33_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_12_gram34_run0 :=
  box12112_12_gram34_run0_eq

private def box12112_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram34_run0 0 0 3 6 (-93657578975551) false).map Grid.toRows)
private def box12112_12_gram34_left : Option (Grid 12) := box12112_12_gram34_leftRows.map Grid.ofRows
private theorem box12112_12_gram34_left_eq : splitChild? row12112Orientation.signs box12112_12_gram34_run0 0 0 3 6 (-93657578975551) false = box12112_12_gram34_left := by decide +kernel

private def box12112_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram34_run0 0 0 3 6 (-93657578975551) true).map Grid.toRows)
private def box12112_12_gram34_right : Option (Grid 12) := box12112_12_gram34_rightRows.map Grid.ofRows
private theorem box12112_12_gram34_right_eq : splitChild? row12112Orientation.signs box12112_12_gram34_run0 0 0 3 6 (-93657578975551) true = box12112_12_gram34_right := by decide +kernel

private def box12112_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram34_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_12_gram35_run0 : Option (Grid 12) := box12112_12_gram35_run0Rows.map Grid.ofRows
private theorem box12112_12_gram35_run0_eq : (box12112_12_gram34_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_12_gram35_run0 := by decide +kernel

private theorem box12112_12_gram35_run : box12112_12_gram34_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_12_gram35_run0 :=
  box12112_12_gram35_run0_eq

def box12112_12_gram35 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_12_gram35_checked : box12112_12_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram35_run (by decide +kernel)

private def box12112_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram34_right.bind (run row12112Orientation.signs 16 0x8296928692859563958293628652659882969276928576839563936286326532))).map Grid.toRows)
private def box12112_12_gram36_run0 : Option (Grid 12) := box12112_12_gram36_run0Rows.map Grid.ofRows
private theorem box12112_12_gram36_run0_eq : (box12112_12_gram34_right.bind (run row12112Orientation.signs 16 0x8296928692859563958293628652659882969276928576839563936286326532)) = box12112_12_gram36_run0 := by decide +kernel

private theorem box12112_12_gram36_run : box12112_12_gram34_right.bind (run row12112Orientation.signs 16 0x8296928692859563958293628652659882969276928576839563936286326532) = box12112_12_gram36_run0 :=
  box12112_12_gram36_run0_eq

def box12112_12_gram36 : Tree 12 := .close 16 0x8296928692859563958293628652659882969276928576839563936286326532
private theorem box12112_12_gram36_checked : box12112_12_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram36_run (by decide +kernel)

def box12112_12_gram34 : Tree 12 := .split 3 0x928772835382 3 6 (-93657578975551) box12112_12_gram35 box12112_12_gram36
private theorem box12112_12_gram34_checked : box12112_12_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram34_run box12112_12_gram34_left_eq box12112_12_gram34_right_eq box12112_12_gram35_checked box12112_12_gram36_checked

private def box12112_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram33_right.bind (run row12112Orientation.signs 6 0x956265329271728353822130))).map Grid.toRows)
private def box12112_12_gram37_run0 : Option (Grid 12) := box12112_12_gram37_run0Rows.map Grid.ofRows
private theorem box12112_12_gram37_run0_eq : (box12112_12_gram33_right.bind (run row12112Orientation.signs 6 0x956265329271728353822130)) = box12112_12_gram37_run0 := by decide +kernel

private theorem box12112_12_gram37_run : box12112_12_gram33_right.bind (run row12112Orientation.signs 6 0x956265329271728353822130) = box12112_12_gram37_run0 :=
  box12112_12_gram37_run0_eq

private def box12112_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram37_run0 0 0 3 6 (-93657578975551) false).map Grid.toRows)
private def box12112_12_gram37_left : Option (Grid 12) := box12112_12_gram37_leftRows.map Grid.ofRows
private theorem box12112_12_gram37_left_eq : splitChild? row12112Orientation.signs box12112_12_gram37_run0 0 0 3 6 (-93657578975551) false = box12112_12_gram37_left := by decide +kernel

private def box12112_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram37_run0 0 0 3 6 (-93657578975551) true).map Grid.toRows)
private def box12112_12_gram37_right : Option (Grid 12) := box12112_12_gram37_rightRows.map Grid.ofRows
private theorem box12112_12_gram37_right_eq : splitChild? row12112Orientation.signs box12112_12_gram37_run0 0 0 3 6 (-93657578975551) true = box12112_12_gram37_right := by decide +kernel

private def box12112_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram37_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532))).map Grid.toRows)
private def box12112_12_gram38_run0 : Option (Grid 12) := box12112_12_gram38_run0Rows.map Grid.ofRows
private theorem box12112_12_gram38_run0_eq : (box12112_12_gram37_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532)) = box12112_12_gram38_run0 := by decide +kernel

private theorem box12112_12_gram38_run : box12112_12_gram37_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532) = box12112_12_gram38_run0 :=
  box12112_12_gram38_run0_eq

def box12112_12_gram38 : Tree 12 := .close 9 0x928692769285768395639562936286326532
private theorem box12112_12_gram38_checked : box12112_12_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram38_run (by decide +kernel)

private def box12112_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram37_right.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_12_gram39_run0 : Option (Grid 12) := box12112_12_gram39_run0Rows.map Grid.ofRows
private theorem box12112_12_gram39_run0_eq : (box12112_12_gram37_right.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_12_gram39_run0 := by decide +kernel

private theorem box12112_12_gram39_run : box12112_12_gram37_right.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_12_gram39_run0 :=
  box12112_12_gram39_run0_eq

def box12112_12_gram39 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_12_gram39_checked : box12112_12_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram39_run (by decide +kernel)

def box12112_12_gram37 : Tree 12 := .split 6 0x956265329271728353822130 3 6 (-93657578975551) box12112_12_gram38 box12112_12_gram39
private theorem box12112_12_gram37_checked : box12112_12_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram33_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram37_run box12112_12_gram37_left_eq box12112_12_gram37_right_eq box12112_12_gram38_checked box12112_12_gram39_checked

def box12112_12_gram33 : Tree 12 := .split 0 0x0 2 3 (41842102513633) box12112_12_gram34 box12112_12_gram37
private theorem box12112_12_gram33_checked : box12112_12_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram33_run box12112_12_gram33_left_eq box12112_12_gram33_right_eq box12112_12_gram34_checked box12112_12_gram37_checked

private def box12112_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram32_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_12_gram40_run0 : Option (Grid 12) := box12112_12_gram40_run0Rows.map Grid.ofRows
private theorem box12112_12_gram40_run0_eq : (box12112_12_gram32_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_12_gram40_run0 := by decide +kernel

private theorem box12112_12_gram40_run : box12112_12_gram32_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_12_gram40_run0 :=
  box12112_12_gram40_run0_eq

private def box12112_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram40_run0 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram40_left : Option (Grid 12) := box12112_12_gram40_leftRows.map Grid.ofRows
private theorem box12112_12_gram40_left_eq : splitChild? row12112Orientation.signs box12112_12_gram40_run0 0 0 2 3 (41842102513633) false = box12112_12_gram40_left := by decide +kernel

private def box12112_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram40_run0 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram40_right : Option (Grid 12) := box12112_12_gram40_rightRows.map Grid.ofRows
private theorem box12112_12_gram40_right_eq : splitChild? row12112Orientation.signs box12112_12_gram40_run0 0 0 2 3 (41842102513633) true = box12112_12_gram40_right := by decide +kernel

private def box12112_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram40_left.bind (run row12112Orientation.signs 27 0x864364824382846284324381428184314231648021804310421081324031218043818132815351325163512050628632653261322130))).map Grid.toRows)
private def box12112_12_gram41_run0 : Option (Grid 12) := box12112_12_gram41_run0Rows.map Grid.ofRows
private theorem box12112_12_gram41_run0_eq : (box12112_12_gram40_left.bind (run row12112Orientation.signs 27 0x864364824382846284324381428184314231648021804310421081324031218043818132815351325163512050628632653261322130)) = box12112_12_gram41_run0 := by decide +kernel

private theorem box12112_12_gram41_run : box12112_12_gram40_left.bind (run row12112Orientation.signs 27 0x864364824382846284324381428184314231648021804310421081324031218043818132815351325163512050628632653261322130) = box12112_12_gram41_run0 :=
  box12112_12_gram41_run0_eq

def box12112_12_gram41 : Tree 12 := .close 27 0x864364824382846284324381428184314231648021804310421081324031218043818132815351325163512050628632653261322130
private theorem box12112_12_gram41_checked : box12112_12_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram41_run (by decide +kernel)

private def box12112_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram40_right.bind (run row12112Orientation.signs 16 0x8621619491826480928686324031865265326132438161305382813260322130))).map Grid.toRows)
private def box12112_12_gram42_run0 : Option (Grid 12) := box12112_12_gram42_run0Rows.map Grid.ofRows
private theorem box12112_12_gram42_run0_eq : (box12112_12_gram40_right.bind (run row12112Orientation.signs 16 0x8621619491826480928686324031865265326132438161305382813260322130)) = box12112_12_gram42_run0 := by decide +kernel

private theorem box12112_12_gram42_run : box12112_12_gram40_right.bind (run row12112Orientation.signs 16 0x8621619491826480928686324031865265326132438161305382813260322130) = box12112_12_gram42_run0 :=
  box12112_12_gram42_run0_eq

def box12112_12_gram42 : Tree 12 := .close 16 0x8621619491826480928686324031865265326132438161305382813260322130
private theorem box12112_12_gram42_checked : box12112_12_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram42_run (by decide +kernel)

def box12112_12_gram40 : Tree 12 := .split 2 0x42858652 2 3 (41842102513633) box12112_12_gram41 box12112_12_gram42
private theorem box12112_12_gram40_checked : box12112_12_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram40_run box12112_12_gram40_left_eq box12112_12_gram40_right_eq box12112_12_gram41_checked box12112_12_gram42_checked

def box12112_12_gram32 : Tree 12 := .split 3 0x867365326130 2 8 (-89861023753828) box12112_12_gram33 box12112_12_gram40
private theorem box12112_12_gram32_checked : box12112_12_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram32_run box12112_12_gram32_left_eq box12112_12_gram32_right_eq box12112_12_gram33_checked box12112_12_gram40_checked

def box12112_12_gram24 : Tree 12 := .split 1 0x6032 3 6 (-105651450795916) box12112_12_gram25 box12112_12_gram32
private theorem box12112_12_gram24_checked : box12112_12_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram24_run box12112_12_gram24_left_eq box12112_12_gram24_right_eq box12112_12_gram25_checked box12112_12_gram32_checked

private def box12112_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram23_right.bind (run row12112Orientation.signs 10 0x3260213032108673726386326532603221306320))).map Grid.toRows)
private def box12112_12_gram43_run0 : Option (Grid 12) := box12112_12_gram43_run0Rows.map Grid.ofRows
private theorem box12112_12_gram43_run0_eq : (box12112_12_gram23_right.bind (run row12112Orientation.signs 10 0x3260213032108673726386326532603221306320)) = box12112_12_gram43_run0 := by decide +kernel

private theorem box12112_12_gram43_run : box12112_12_gram23_right.bind (run row12112Orientation.signs 10 0x3260213032108673726386326532603221306320) = box12112_12_gram43_run0 :=
  box12112_12_gram43_run0_eq

private def box12112_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram43_run0 0 0 2 8 (-89861023753828) false).map Grid.toRows)
private def box12112_12_gram43_left : Option (Grid 12) := box12112_12_gram43_leftRows.map Grid.ofRows
private theorem box12112_12_gram43_left_eq : splitChild? row12112Orientation.signs box12112_12_gram43_run0 0 0 2 8 (-89861023753828) false = box12112_12_gram43_left := by decide +kernel

private def box12112_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram43_run0 0 0 2 8 (-89861023753828) true).map Grid.toRows)
private def box12112_12_gram43_right : Option (Grid 12) := box12112_12_gram43_rightRows.map Grid.ofRows
private theorem box12112_12_gram43_right_eq : splitChild? row12112Orientation.signs box12112_12_gram43_run0 0 0 2 8 (-89861023753828) true = box12112_12_gram43_right := by decide +kernel

private def box12112_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram43_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632))).map Grid.toRows)
private def box12112_12_gram44_run0 : Option (Grid 12) := box12112_12_gram44_run0Rows.map Grid.ofRows
private theorem box12112_12_gram44_run0_eq : (box12112_12_gram43_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632)) = box12112_12_gram44_run0 := by decide +kernel

private theorem box12112_12_gram44_run : box12112_12_gram43_left.bind (run row12112Orientation.signs 12 0x927692859563659295829562936292719286768372838632) = box12112_12_gram44_run0 :=
  box12112_12_gram44_run0_eq

def box12112_12_gram44 : Tree 12 := .close 12 0x927692859563659295829562936292719286768372838632
private theorem box12112_12_gram44_checked : box12112_12_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram43_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram44_run (by decide +kernel)

private def box12112_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram43_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_12_gram45_run0 : Option (Grid 12) := box12112_12_gram45_run0Rows.map Grid.ofRows
private theorem box12112_12_gram45_run0_eq : (box12112_12_gram43_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_12_gram45_run0 := by decide +kernel

private theorem box12112_12_gram45_run : box12112_12_gram43_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_12_gram45_run0 :=
  box12112_12_gram45_run0_eq

private def box12112_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram45_run0 0 0 2 3 (83000137436777) false).map Grid.toRows)
private def box12112_12_gram45_left : Option (Grid 12) := box12112_12_gram45_leftRows.map Grid.ofRows
private theorem box12112_12_gram45_left_eq : splitChild? row12112Orientation.signs box12112_12_gram45_run0 0 0 2 3 (83000137436777) false = box12112_12_gram45_left := by decide +kernel

private def box12112_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram45_run0 0 0 2 3 (83000137436777) true).map Grid.toRows)
private def box12112_12_gram45_right : Option (Grid 12) := box12112_12_gram45_rightRows.map Grid.ofRows
private theorem box12112_12_gram45_right_eq : splitChild? row12112Orientation.signs box12112_12_gram45_run0 0 0 2 3 (83000137436777) true = box12112_12_gram45_right := by decide +kernel

private def box12112_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram45_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386526598829695626532927172837183918281322130))).map Grid.toRows)
private def box12112_12_gram46_run0 : Option (Grid 12) := box12112_12_gram46_run0Rows.map Grid.ofRows
private theorem box12112_12_gram46_run0_eq : (box12112_12_gram45_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386526598829695626532927172837183918281322130)) = box12112_12_gram46_run0 := by decide +kernel

private theorem box12112_12_gram46_run : box12112_12_gram45_left.bind (run row12112Orientation.signs 16 0x9286927692857683728386526598829695626532927172837183918281322130) = box12112_12_gram46_run0 :=
  box12112_12_gram46_run0_eq

def box12112_12_gram46 : Tree 12 := .close 16 0x9286927692857683728386526598829695626532927172837183918281322130
private theorem box12112_12_gram46_checked : box12112_12_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram46_run (by decide +kernel)

private def box12112_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram45_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130))).map Grid.toRows)
private def box12112_12_gram47_run0 : Option (Grid 12) := box12112_12_gram47_run0Rows.map Grid.ofRows
private theorem box12112_12_gram47_run0_eq : (box12112_12_gram45_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130)) = box12112_12_gram47_run0 := by decide +kernel

private theorem box12112_12_gram47_run : box12112_12_gram45_right.bind (run row12112Orientation.signs 10 0x9286927692857683728395628632653292712130) = box12112_12_gram47_run0 :=
  box12112_12_gram47_run0_eq

def box12112_12_gram47 : Tree 12 := .close 10 0x9286927692857683728395628632653292712130
private theorem box12112_12_gram47_checked : box12112_12_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram47_run (by decide +kernel)

def box12112_12_gram45 : Tree 12 := .split 1 0x7283 2 3 (83000137436777) box12112_12_gram46 box12112_12_gram47
private theorem box12112_12_gram45_checked : box12112_12_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram43_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram45_run box12112_12_gram45_left_eq box12112_12_gram45_right_eq box12112_12_gram46_checked box12112_12_gram47_checked

def box12112_12_gram43 : Tree 12 := .split 10 0x3260213032108673726386326532603221306320 2 8 (-89861023753828) box12112_12_gram44 box12112_12_gram45
private theorem box12112_12_gram43_checked : box12112_12_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram43_run box12112_12_gram43_left_eq box12112_12_gram43_right_eq box12112_12_gram44_checked box12112_12_gram45_checked

def box12112_12_gram23 : Tree 12 := .split 0 0x0 2 3 (63620096941288) box12112_12_gram24 box12112_12_gram43
private theorem box12112_12_gram23_checked : box12112_12_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram23_run box12112_12_gram23_left_eq box12112_12_gram23_right_eq box12112_12_gram24_checked box12112_12_gram43_checked

private def box12112_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram22_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_12_gram48_run0 : Option (Grid 12) := box12112_12_gram48_run0Rows.map Grid.ofRows
private theorem box12112_12_gram48_run0_eq : (box12112_12_gram22_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_12_gram48_run0 := by decide +kernel

private theorem box12112_12_gram48_run : box12112_12_gram22_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_12_gram48_run0 :=
  box12112_12_gram48_run0_eq

private def box12112_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram48_run0 0 0 2 3 (63620096941288) false).map Grid.toRows)
private def box12112_12_gram48_left : Option (Grid 12) := box12112_12_gram48_leftRows.map Grid.ofRows
private theorem box12112_12_gram48_left_eq : splitChild? row12112Orientation.signs box12112_12_gram48_run0 0 0 2 3 (63620096941288) false = box12112_12_gram48_left := by decide +kernel

private def box12112_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram48_run0 0 0 2 3 (63620096941288) true).map Grid.toRows)
private def box12112_12_gram48_right : Option (Grid 12) := box12112_12_gram48_rightRows.map Grid.ofRows
private theorem box12112_12_gram48_right_eq : splitChild? row12112Orientation.signs box12112_12_gram48_run0 0 0 2 3 (63620096941288) true = box12112_12_gram48_right := by decide +kernel

private def box12112_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram48_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_12_gram49_run0 : Option (Grid 12) := box12112_12_gram49_run0Rows.map Grid.ofRows
private theorem box12112_12_gram49_run0_eq : (box12112_12_gram48_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_12_gram49_run0 := by decide +kernel

private theorem box12112_12_gram49_run : box12112_12_gram48_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_12_gram49_run0 :=
  box12112_12_gram49_run0_eq

private def box12112_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram49_run0 0 0 3 6 (-105651450795916) false).map Grid.toRows)
private def box12112_12_gram49_left : Option (Grid 12) := box12112_12_gram49_leftRows.map Grid.ofRows
private theorem box12112_12_gram49_left_eq : splitChild? row12112Orientation.signs box12112_12_gram49_run0 0 0 3 6 (-105651450795916) false = box12112_12_gram49_left := by decide +kernel

private def box12112_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram49_run0 0 0 3 6 (-105651450795916) true).map Grid.toRows)
private def box12112_12_gram49_right : Option (Grid 12) := box12112_12_gram49_rightRows.map Grid.ofRows
private theorem box12112_12_gram49_right_eq : splitChild? row12112Orientation.signs box12112_12_gram49_run0 0 0 3 6 (-105651450795916) true = box12112_12_gram49_right := by decide +kernel

private theorem box12112_12_gram50_run : box12112_12_gram49_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram49_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram49_left

private def box12112_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram49_left 0 0 2 8 (-43329746641928) false).map Grid.toRows)
private def box12112_12_gram50_left : Option (Grid 12) := box12112_12_gram50_leftRows.map Grid.ofRows
private theorem box12112_12_gram50_left_eq : splitChild? row12112Orientation.signs box12112_12_gram49_left 0 0 2 8 (-43329746641928) false = box12112_12_gram50_left := by decide +kernel

private def box12112_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram49_left 0 0 2 8 (-43329746641928) true).map Grid.toRows)
private def box12112_12_gram50_right : Option (Grid 12) := box12112_12_gram50_rightRows.map Grid.ofRows
private theorem box12112_12_gram50_right_eq : splitChild? row12112Orientation.signs box12112_12_gram49_left 0 0 2 8 (-43329746641928) true = box12112_12_gram50_right := by decide +kernel

private theorem box12112_12_gram51_run : box12112_12_gram50_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram50_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram50_left

private def box12112_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram50_left 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram51_left : Option (Grid 12) := box12112_12_gram51_leftRows.map Grid.ofRows
private theorem box12112_12_gram51_left_eq : splitChild? row12112Orientation.signs box12112_12_gram50_left 0 0 2 3 (41842102513633) false = box12112_12_gram51_left := by decide +kernel

private def box12112_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram50_left 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram51_right : Option (Grid 12) := box12112_12_gram51_rightRows.map Grid.ofRows
private theorem box12112_12_gram51_right_eq : splitChild? row12112Orientation.signs box12112_12_gram50_left 0 0 2 3 (41842102513633) true = box12112_12_gram51_right := by decide +kernel

private def box12112_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram51_left.bind (run row12112Orientation.signs 12 0x843184214321429892839362927121808132803272302130))).map Grid.toRows)
private def box12112_12_gram52_run0 : Option (Grid 12) := box12112_12_gram52_run0Rows.map Grid.ofRows
private theorem box12112_12_gram52_run0_eq : (box12112_12_gram51_left.bind (run row12112Orientation.signs 12 0x843184214321429892839362927121808132803272302130)) = box12112_12_gram52_run0 := by decide +kernel

private theorem box12112_12_gram52_run : box12112_12_gram51_left.bind (run row12112Orientation.signs 12 0x843184214321429892839362927121808132803272302130) = box12112_12_gram52_run0 :=
  box12112_12_gram52_run0_eq

def box12112_12_gram52 : Tree 12 := .close 12 0x843184214321429892839362927121808132803272302130
private theorem box12112_12_gram52_checked : box12112_12_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram52_run (by decide +kernel)

private def box12112_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram51_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130))).map Grid.toRows)
private def box12112_12_gram53_run0 : Option (Grid 12) := box12112_12_gram53_run0Rows.map Grid.ofRows
private theorem box12112_12_gram53_run0_eq : (box12112_12_gram51_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130)) = box12112_12_gram53_run0 := by decide +kernel

private theorem box12112_12_gram53_run : box12112_12_gram51_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130) = box12112_12_gram53_run0 :=
  box12112_12_gram53_run0_eq

def box12112_12_gram53 : Tree 12 := .close 8 0x81949182842142109286863281322130
private theorem box12112_12_gram53_checked : box12112_12_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram53_run (by decide +kernel)

def box12112_12_gram51 : Tree 12 := .split 0 0x0 2 3 (41842102513633) box12112_12_gram52 box12112_12_gram53
private theorem box12112_12_gram51_checked : box12112_12_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram51_run box12112_12_gram51_left_eq box12112_12_gram51_right_eq box12112_12_gram52_checked box12112_12_gram53_checked

private def box12112_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram50_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132))).map Grid.toRows)
private def box12112_12_gram54_run0 : Option (Grid 12) := box12112_12_gram54_run0Rows.map Grid.ofRows
private theorem box12112_12_gram54_run0_eq : (box12112_12_gram50_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132)) = box12112_12_gram54_run0 := by decide +kernel

private theorem box12112_12_gram54_run : box12112_12_gram50_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132) = box12112_12_gram54_run0 :=
  box12112_12_gram54_run0_eq

def box12112_12_gram54 : Tree 12 := .close 7 0x8431842143214210218042858132
private theorem box12112_12_gram54_checked : box12112_12_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram54_run (by decide +kernel)

def box12112_12_gram50 : Tree 12 := .split 0 0x0 2 8 (-43329746641928) box12112_12_gram51 box12112_12_gram54
private theorem box12112_12_gram50_checked : box12112_12_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram49_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram50_run box12112_12_gram50_left_eq box12112_12_gram50_right_eq box12112_12_gram51_checked box12112_12_gram54_checked

private def box12112_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram49_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_12_gram55_run0 : Option (Grid 12) := box12112_12_gram55_run0Rows.map Grid.ofRows
private theorem box12112_12_gram55_run0_eq : (box12112_12_gram49_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_12_gram55_run0 := by decide +kernel

private theorem box12112_12_gram55_run : box12112_12_gram49_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_12_gram55_run0 :=
  box12112_12_gram55_run0_eq

private def box12112_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram55_run0 0 0 2 8 (-43329746641928) false).map Grid.toRows)
private def box12112_12_gram55_left : Option (Grid 12) := box12112_12_gram55_leftRows.map Grid.ofRows
private theorem box12112_12_gram55_left_eq : splitChild? row12112Orientation.signs box12112_12_gram55_run0 0 0 2 8 (-43329746641928) false = box12112_12_gram55_left := by decide +kernel

private def box12112_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram55_run0 0 0 2 8 (-43329746641928) true).map Grid.toRows)
private def box12112_12_gram55_right : Option (Grid 12) := box12112_12_gram55_rightRows.map Grid.ofRows
private theorem box12112_12_gram55_right_eq : splitChild? row12112Orientation.signs box12112_12_gram55_run0 0 0 2 8 (-43329746641928) true = box12112_12_gram55_right := by decide +kernel

private theorem box12112_12_gram56_run : box12112_12_gram55_left.bind (run row12112Orientation.signs 0 0x0) = box12112_12_gram55_left :=
  run_from_zero row12112Orientation.signs 0 box12112_12_gram55_left

private def box12112_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram55_left 0 0 2 3 (41842102513633) false).map Grid.toRows)
private def box12112_12_gram56_left : Option (Grid 12) := box12112_12_gram56_leftRows.map Grid.ofRows
private theorem box12112_12_gram56_left_eq : splitChild? row12112Orientation.signs box12112_12_gram55_left 0 0 2 3 (41842102513633) false = box12112_12_gram56_left := by decide +kernel

private def box12112_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram55_left 0 0 2 3 (41842102513633) true).map Grid.toRows)
private def box12112_12_gram56_right : Option (Grid 12) := box12112_12_gram56_rightRows.map Grid.ofRows
private theorem box12112_12_gram56_right_eq : splitChild? row12112Orientation.signs box12112_12_gram55_left 0 0 2 3 (41842102513633) true = box12112_12_gram56_right := by decide +kernel

private def box12112_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram56_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130))).map Grid.toRows)
private def box12112_12_gram57_run0 : Option (Grid 12) := box12112_12_gram57_run0Rows.map Grid.ofRows
private theorem box12112_12_gram57_run0_eq : (box12112_12_gram56_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130)) = box12112_12_gram57_run0 := by decide +kernel

private theorem box12112_12_gram57_run : box12112_12_gram56_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130) = box12112_12_gram57_run0 :=
  box12112_12_gram57_run0_eq

def box12112_12_gram57 : Tree 12 := .close 13 0x4321429842859283438184212180429893869286863281322130
private theorem box12112_12_gram57_checked : box12112_12_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram56_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram57_run (by decide +kernel)

private def box12112_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram56_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130))).map Grid.toRows)
private def box12112_12_gram58_run0 : Option (Grid 12) := box12112_12_gram58_run0Rows.map Grid.ofRows
private theorem box12112_12_gram58_run0_eq : (box12112_12_gram56_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130)) = box12112_12_gram58_run0 := by decide +kernel

private theorem box12112_12_gram58_run : box12112_12_gram56_right.bind (run row12112Orientation.signs 8 0x81949182842142109286863281322130) = box12112_12_gram58_run0 :=
  box12112_12_gram58_run0_eq

def box12112_12_gram58 : Tree 12 := .close 8 0x81949182842142109286863281322130
private theorem box12112_12_gram58_checked : box12112_12_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram56_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram58_run (by decide +kernel)

def box12112_12_gram56 : Tree 12 := .split 0 0x0 2 3 (41842102513633) box12112_12_gram57 box12112_12_gram58
private theorem box12112_12_gram56_checked : box12112_12_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram56_run box12112_12_gram56_left_eq box12112_12_gram56_right_eq box12112_12_gram57_checked box12112_12_gram58_checked

private def box12112_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram55_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132))).map Grid.toRows)
private def box12112_12_gram59_run0 : Option (Grid 12) := box12112_12_gram59_run0Rows.map Grid.ofRows
private theorem box12112_12_gram59_run0_eq : (box12112_12_gram55_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132)) = box12112_12_gram59_run0 := by decide +kernel

private theorem box12112_12_gram59_run : box12112_12_gram55_right.bind (run row12112Orientation.signs 7 0x8431842143214210218042858132) = box12112_12_gram59_run0 :=
  box12112_12_gram59_run0_eq

def box12112_12_gram59 : Tree 12 := .close 7 0x8431842143214210218042858132
private theorem box12112_12_gram59_checked : box12112_12_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram55_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram59_run (by decide +kernel)

def box12112_12_gram55 : Tree 12 := .split 2 0x86526532 2 8 (-43329746641928) box12112_12_gram56 box12112_12_gram59
private theorem box12112_12_gram55_checked : box12112_12_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram49_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram55_run box12112_12_gram55_left_eq box12112_12_gram55_right_eq box12112_12_gram56_checked box12112_12_gram59_checked

def box12112_12_gram49 : Tree 12 := .split 1 0x2130 3 6 (-105651450795916) box12112_12_gram50 box12112_12_gram55
private theorem box12112_12_gram49_checked : box12112_12_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram49_run box12112_12_gram49_left_eq box12112_12_gram49_right_eq box12112_12_gram50_checked box12112_12_gram55_checked

private def box12112_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram48_right.bind (run row12112Orientation.signs 22 0x2041423140314321402132602130421042856032438184213260213042108132603232602130321060322130))).map Grid.toRows)
private def box12112_12_gram60_run0 : Option (Grid 12) := box12112_12_gram60_run0Rows.map Grid.ofRows
private theorem box12112_12_gram60_run0_eq : (box12112_12_gram48_right.bind (run row12112Orientation.signs 22 0x2041423140314321402132602130421042856032438184213260213042108132603232602130321060322130)) = box12112_12_gram60_run0 := by decide +kernel

private theorem box12112_12_gram60_run : box12112_12_gram48_right.bind (run row12112Orientation.signs 22 0x2041423140314321402132602130421042856032438184213260213042108132603232602130321060322130) = box12112_12_gram60_run0 :=
  box12112_12_gram60_run0_eq

def box12112_12_gram60 : Tree 12 := .close 22 0x2041423140314321402132602130421042856032438184213260213042108132603232602130321060322130
private theorem box12112_12_gram60_checked : box12112_12_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram60_run (by decide +kernel)

def box12112_12_gram48 : Tree 12 := .split 1 0x4285 2 3 (63620096941288) box12112_12_gram49 box12112_12_gram60
private theorem box12112_12_gram48_checked : box12112_12_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram48_run box12112_12_gram48_left_eq box12112_12_gram48_right_eq box12112_12_gram49_checked box12112_12_gram60_checked

def box12112_12_gram22 : Tree 12 := .split 1 0x7263 2 8 (-66595385197878) box12112_12_gram23 box12112_12_gram48
private theorem box12112_12_gram22_checked : box12112_12_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram22_run box12112_12_gram22_left_eq box12112_12_gram22_right_eq box12112_12_gram23_checked box12112_12_gram48_checked

def box12112_12_gram18 : Tree 12 := .split 0 0x0 3 6 (-129639194436646) box12112_12_gram19 box12112_12_gram22
private theorem box12112_12_gram18_checked : box12112_12_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram18_run box12112_12_gram18_left_eq box12112_12_gram18_right_eq box12112_12_gram19_checked box12112_12_gram22_checked

def box12112_12_gram2 : Tree 12 := .split 4 0x2130326060323260 2 8 (-113126662309777) box12112_12_gram3 box12112_12_gram18
theorem box12112_12_gram2_checked : box12112_12_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram2_run box12112_12_gram2_left_eq box12112_12_gram2_right_eq box12112_12_gram3_checked box12112_12_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
