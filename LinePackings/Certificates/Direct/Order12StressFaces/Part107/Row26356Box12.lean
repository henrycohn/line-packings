module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box26356_12_start : Option (Grid 12) := box26356_12_startRows.map Grid.ofRows
private theorem box26356_12_start_eq : (some (angleStart row26356Pattern row26356Cuts (208221114021707, 208590549928640))) = box26356_12_start := by decide +kernel

private def box26356_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_start.bind (run row26356Orientation.signs 10 0x8043b16484b3549350938643b043904352618531))).map Grid.toRows)
private def box26356_12_gram0_run0 : Option (Grid 12) := box26356_12_gram0_run0Rows.map Grid.ofRows
private theorem box26356_12_gram0_run0_eq : (box26356_12_start.bind (run row26356Orientation.signs 10 0x8043b16484b3549350938643b043904352618531)) = box26356_12_gram0_run0 := by decide +kernel

private theorem box26356_12_gram0_run : box26356_12_start.bind (run row26356Orientation.signs 10 0x8043b16484b3549350938643b043904352618531) = box26356_12_gram0_run0 :=
  box26356_12_gram0_run0_eq

private def box26356_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram0_run0 0 0 0 7 (117589355706549) false).map Grid.toRows)
private def box26356_12_gram0_left : Option (Grid 12) := box26356_12_gram0_leftRows.map Grid.ofRows
private theorem box26356_12_gram0_left_eq : splitChild? row26356Orientation.signs box26356_12_gram0_run0 0 0 0 7 (117589355706549) false = box26356_12_gram0_left := by decide +kernel

private def box26356_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram0_run0 0 0 0 7 (117589355706549) true).map Grid.toRows)
private def box26356_12_gram0_right : Option (Grid 12) := box26356_12_gram0_rightRows.map Grid.ofRows
private theorem box26356_12_gram0_right_eq : splitChild? row26356Orientation.signs box26356_12_gram0_run0 0 0 0 7 (117589355706549) true = box26356_12_gram0_right := by decide +kernel

private def box26356_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram0_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_12_gram1_run0 : Option (Grid 12) := box26356_12_gram1_run0Rows.map Grid.ofRows
private theorem box26356_12_gram1_run0_eq : (box26356_12_gram0_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_12_gram1_run0 := by decide +kernel

private theorem box26356_12_gram1_run : box26356_12_gram0_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_12_gram1_run0 :=
  box26356_12_gram1_run0_eq

private def box26356_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram1_run0 0 0 4 7 (-119621583717204) false).map Grid.toRows)
private def box26356_12_gram1_left : Option (Grid 12) := box26356_12_gram1_leftRows.map Grid.ofRows
private theorem box26356_12_gram1_left_eq : splitChild? row26356Orientation.signs box26356_12_gram1_run0 0 0 4 7 (-119621583717204) false = box26356_12_gram1_left := by decide +kernel

private def box26356_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram1_run0 0 0 4 7 (-119621583717204) true).map Grid.toRows)
private def box26356_12_gram1_right : Option (Grid 12) := box26356_12_gram1_rightRows.map Grid.ofRows
private theorem box26356_12_gram1_right_eq : splitChild? row26356Orientation.signs box26356_12_gram1_run0 0 0 4 7 (-119621583717204) true = box26356_12_gram1_right := by decide +kernel

private def box26356_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram1_left.bind (run row26356Orientation.signs 21 0x709490749054507374905490537074305410709490545073504173407430541070949053543050737340))).map Grid.toRows)
private def box26356_12_gram2_run0 : Option (Grid 12) := box26356_12_gram2_run0Rows.map Grid.ofRows
private theorem box26356_12_gram2_run0_eq : (box26356_12_gram1_left.bind (run row26356Orientation.signs 21 0x709490749054507374905490537074305410709490545073504173407430541070949053543050737340)) = box26356_12_gram2_run0 := by decide +kernel

private theorem box26356_12_gram2_run : box26356_12_gram1_left.bind (run row26356Orientation.signs 21 0x709490749054507374905490537074305410709490545073504173407430541070949053543050737340) = box26356_12_gram2_run0 :=
  box26356_12_gram2_run0_eq

def box26356_12_gram2 : Tree 12 := .close 21 0x709490749054507374905490537074305410709490545073504173407430541070949053543050737340
private theorem box26356_12_gram2_checked : box26356_12_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram2_run (by decide +kernel)

private def box26356_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram1_right.bind (run row26356Orientation.signs 14 0x50745430507454305074543050745430507454305074543054975074))).map Grid.toRows)
private def box26356_12_gram3_run0 : Option (Grid 12) := box26356_12_gram3_run0Rows.map Grid.ofRows
private theorem box26356_12_gram3_run0_eq : (box26356_12_gram1_right.bind (run row26356Orientation.signs 14 0x50745430507454305074543050745430507454305074543054975074)) = box26356_12_gram3_run0 := by decide +kernel

private theorem box26356_12_gram3_run : box26356_12_gram1_right.bind (run row26356Orientation.signs 14 0x50745430507454305074543050745430507454305074543054975074) = box26356_12_gram3_run0 :=
  box26356_12_gram3_run0_eq

private def box26356_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram3_run0 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box26356_12_gram3_left : Option (Grid 12) := box26356_12_gram3_leftRows.map Grid.ofRows
private theorem box26356_12_gram3_left_eq : splitChild? row26356Orientation.signs box26356_12_gram3_run0 0 0 0 7 (72088758595503) false = box26356_12_gram3_left := by decide +kernel

private def box26356_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram3_run0 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box26356_12_gram3_right : Option (Grid 12) := box26356_12_gram3_rightRows.map Grid.ofRows
private theorem box26356_12_gram3_right_eq : splitChild? row26356Orientation.signs box26356_12_gram3_run0 0 0 0 7 (72088758595503) true = box26356_12_gram3_right := by decide +kernel

private def box26356_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram3_left.bind (run row26356Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box26356_12_gram4_run0 : Option (Grid 12) := box26356_12_gram4_run0Rows.map Grid.ofRows
private theorem box26356_12_gram4_run0_eq : (box26356_12_gram3_left.bind (run row26356Orientation.signs 2 0x50415470)) = box26356_12_gram4_run0 := by decide +kernel

private theorem box26356_12_gram4_run : box26356_12_gram3_left.bind (run row26356Orientation.signs 2 0x50415470) = box26356_12_gram4_run0 :=
  box26356_12_gram4_run0_eq

def box26356_12_gram4 : Tree 12 := .close 2 0x50415470
private theorem box26356_12_gram4_checked : box26356_12_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram4_run (by decide +kernel)

private def box26356_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram3_right.bind (run row26356Orientation.signs 10 0x7540541054977495509450745471714054307130))).map Grid.toRows)
private def box26356_12_gram5_run0 : Option (Grid 12) := box26356_12_gram5_run0Rows.map Grid.ofRows
private theorem box26356_12_gram5_run0_eq : (box26356_12_gram3_right.bind (run row26356Orientation.signs 10 0x7540541054977495509450745471714054307130)) = box26356_12_gram5_run0 := by decide +kernel

private theorem box26356_12_gram5_run : box26356_12_gram3_right.bind (run row26356Orientation.signs 10 0x7540541054977495509450745471714054307130) = box26356_12_gram5_run0 :=
  box26356_12_gram5_run0_eq

def box26356_12_gram5 : Tree 12 := .close 10 0x7540541054977495509450745471714054307130
private theorem box26356_12_gram5_checked : box26356_12_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram5_run (by decide +kernel)

def box26356_12_gram3 : Tree 12 := .split 14 0x50745430507454305074543050745430507454305074543054975074 0 7 (72088758595503) box26356_12_gram4 box26356_12_gram5
private theorem box26356_12_gram3_checked : box26356_12_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram3_run box26356_12_gram3_left_eq box26356_12_gram3_right_eq box26356_12_gram4_checked box26356_12_gram5_checked

def box26356_12_gram1 : Tree 12 := .split 1 0x7340 4 7 (-119621583717204) box26356_12_gram2 box26356_12_gram3
private theorem box26356_12_gram1_checked : box26356_12_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram1_run box26356_12_gram1_left_eq box26356_12_gram1_right_eq box26356_12_gram2_checked box26356_12_gram3_checked

private theorem box26356_12_gram6_run : box26356_12_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_12_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_12_gram0_right

private def box26356_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram0_right 0 0 4 7 (-119621583717204) false).map Grid.toRows)
private def box26356_12_gram6_left : Option (Grid 12) := box26356_12_gram6_leftRows.map Grid.ofRows
private theorem box26356_12_gram6_left_eq : splitChild? row26356Orientation.signs box26356_12_gram0_right 0 0 4 7 (-119621583717204) false = box26356_12_gram6_left := by decide +kernel

private def box26356_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram0_right 0 0 4 7 (-119621583717204) true).map Grid.toRows)
private def box26356_12_gram6_right : Option (Grid 12) := box26356_12_gram6_rightRows.map Grid.ofRows
private theorem box26356_12_gram6_right_eq : splitChild? row26356Orientation.signs box26356_12_gram0_right 0 0 4 7 (-119621583717204) true = box26356_12_gram6_right := by decide +kernel

private def box26356_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram6_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_12_gram7_run0 : Option (Grid 12) := box26356_12_gram7_run0Rows.map Grid.ofRows
private theorem box26356_12_gram7_run0_eq : (box26356_12_gram6_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_12_gram7_run0 := by decide +kernel

private theorem box26356_12_gram7_run : box26356_12_gram6_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_12_gram7_run0 :=
  box26356_12_gram7_run0_eq

private def box26356_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram7_run0 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box26356_12_gram7_left : Option (Grid 12) := box26356_12_gram7_leftRows.map Grid.ofRows
private theorem box26356_12_gram7_left_eq : splitChild? row26356Orientation.signs box26356_12_gram7_run0 0 0 0 7 (163089952817594) false = box26356_12_gram7_left := by decide +kernel

private def box26356_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram7_run0 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box26356_12_gram7_right : Option (Grid 12) := box26356_12_gram7_rightRows.map Grid.ofRows
private theorem box26356_12_gram7_right_eq : splitChild? row26356Orientation.signs box26356_12_gram7_run0 0 0 0 7 (163089952817594) true = box26356_12_gram7_right := by decide +kernel

private def box26356_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram7_left.bind (run row26356Orientation.signs 4 0xb087527332707340))).map Grid.toRows)
private def box26356_12_gram8_run0 : Option (Grid 12) := box26356_12_gram8_run0Rows.map Grid.ofRows
private theorem box26356_12_gram8_run0_eq : (box26356_12_gram7_left.bind (run row26356Orientation.signs 4 0xb087527332707340)) = box26356_12_gram8_run0 := by decide +kernel

private theorem box26356_12_gram8_run : box26356_12_gram7_left.bind (run row26356Orientation.signs 4 0xb087527332707340) = box26356_12_gram8_run0 :=
  box26356_12_gram8_run0_eq

private def box26356_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram8_run0 0 0 4 7 (-164106066822922) false).map Grid.toRows)
private def box26356_12_gram8_left : Option (Grid 12) := box26356_12_gram8_leftRows.map Grid.ofRows
private theorem box26356_12_gram8_left_eq : splitChild? row26356Orientation.signs box26356_12_gram8_run0 0 0 4 7 (-164106066822922) false = box26356_12_gram8_left := by decide +kernel

private def box26356_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram8_run0 0 0 4 7 (-164106066822922) true).map Grid.toRows)
private def box26356_12_gram8_right : Option (Grid 12) := box26356_12_gram8_rightRows.map Grid.ofRows
private theorem box26356_12_gram8_right_eq : splitChild? row26356Orientation.signs box26356_12_gram8_run0 0 0 4 7 (-164106066822922) true = box26356_12_gram8_right := by decide +kernel

private def box26356_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram8_left.bind (run row26356Orientation.signs 32 0xb195b584b1849184814384b1b481547198417431b140b1975487b187b195719471849132b17084308130213098b7b587b7847184b084857480748473927392538541847032707340))).map Grid.toRows)
private def box26356_12_gram9_run0 : Option (Grid 12) := box26356_12_gram9_run0Rows.map Grid.ofRows
private theorem box26356_12_gram9_run0_eq : (box26356_12_gram8_left.bind (run row26356Orientation.signs 32 0xb195b584b1849184814384b1b481547198417431b140b1975487b187b195719471849132b17084308130213098b7b587b7847184b084857480748473927392538541847032707340)) = box26356_12_gram9_run0 := by decide +kernel

private def box26356_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram9_run0.bind (run row26356Orientation.signs 4 0xb195b584b1849184))).map Grid.toRows)
private def box26356_12_gram9_run32 : Option (Grid 12) := box26356_12_gram9_run32Rows.map Grid.ofRows
private theorem box26356_12_gram9_run32_eq : (box26356_12_gram9_run0.bind (run row26356Orientation.signs 4 0xb195b584b1849184)) = box26356_12_gram9_run32 := by decide +kernel

private theorem box26356_12_gram9_run : box26356_12_gram8_left.bind (run row26356Orientation.signs 36 0xb195b584b1849184814384b1b481547198417431b140b1975487b187b195719471849132b17084308130213098b7b587b7847184b084857480748473927392538541847032707340) = box26356_12_gram9_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0xb195b584b1849184814384b1b481547198417431b140b1975487b187b195719471849132b17084308130213098b7b587b7847184b084857480748473927392538541847032707340 box26356_12_gram9_run0_eq (box26356_12_gram9_run32_eq)

def box26356_12_gram9 : Tree 12 := .close 36 0xb195b584b1849184814384b1b481547198417431b140b1975487b187b195719471849132b17084308130213098b7b587b7847184b084857480748473927392538541847032707340
private theorem box26356_12_gram9_checked : box26356_12_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram9_run (by decide +kernel)

private theorem box26356_12_gram10_run : box26356_12_gram8_right.bind (run row26356Orientation.signs 0 0x0) = box26356_12_gram8_right :=
  run_from_zero row26356Orientation.signs 0 box26356_12_gram8_right

private def box26356_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram8_right 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box26356_12_gram10_left : Option (Grid 12) := box26356_12_gram10_leftRows.map Grid.ofRows
private theorem box26356_12_gram10_left_eq : splitChild? row26356Orientation.signs box26356_12_gram8_right 0 0 0 7 (140339654262071) false = box26356_12_gram10_left := by decide +kernel

private def box26356_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram8_right 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box26356_12_gram10_right : Option (Grid 12) := box26356_12_gram10_rightRows.map Grid.ofRows
private theorem box26356_12_gram10_right_eq : splitChild? row26356Orientation.signs box26356_12_gram8_right 0 0 0 7 (140339654262071) true = box26356_12_gram10_right := by decide +kernel

private def box26356_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram10_left.bind (run row26356Orientation.signs 19 0x7094907490417490917491549054547171949132927392532130527350733270734071407130))).map Grid.toRows)
private def box26356_12_gram11_run0 : Option (Grid 12) := box26356_12_gram11_run0Rows.map Grid.ofRows
private theorem box26356_12_gram11_run0_eq : (box26356_12_gram10_left.bind (run row26356Orientation.signs 19 0x7094907490417490917491549054547171949132927392532130527350733270734071407130)) = box26356_12_gram11_run0 := by decide +kernel

private theorem box26356_12_gram11_run : box26356_12_gram10_left.bind (run row26356Orientation.signs 19 0x7094907490417490917491549054547171949132927392532130527350733270734071407130) = box26356_12_gram11_run0 :=
  box26356_12_gram11_run0_eq

def box26356_12_gram11 : Tree 12 := .close 19 0x7094907490417490917491549054547171949132927392532130527350733270734071407130
private theorem box26356_12_gram11_checked : box26356_12_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram11_run (by decide +kernel)

private def box26356_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram10_right.bind (run row26356Orientation.signs 7 0x9273925371302130527332707340))).map Grid.toRows)
private def box26356_12_gram12_run0 : Option (Grid 12) := box26356_12_gram12_run0Rows.map Grid.ofRows
private theorem box26356_12_gram12_run0_eq : (box26356_12_gram10_right.bind (run row26356Orientation.signs 7 0x9273925371302130527332707340)) = box26356_12_gram12_run0 := by decide +kernel

private theorem box26356_12_gram12_run : box26356_12_gram10_right.bind (run row26356Orientation.signs 7 0x9273925371302130527332707340) = box26356_12_gram12_run0 :=
  box26356_12_gram12_run0_eq

private def box26356_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram12_run0 0 0 4 7 (-141863825270063) false).map Grid.toRows)
private def box26356_12_gram12_left : Option (Grid 12) := box26356_12_gram12_leftRows.map Grid.ofRows
private theorem box26356_12_gram12_left_eq : splitChild? row26356Orientation.signs box26356_12_gram12_run0 0 0 4 7 (-141863825270063) false = box26356_12_gram12_left := by decide +kernel

private def box26356_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram12_run0 0 0 4 7 (-141863825270063) true).map Grid.toRows)
private def box26356_12_gram12_right : Option (Grid 12) := box26356_12_gram12_rightRows.map Grid.ofRows
private theorem box26356_12_gram12_right_eq : splitChild? row26356Orientation.signs box26356_12_gram12_run0 0 0 4 7 (-141863825270063) true = box26356_12_gram12_right := by decide +kernel

private def box26356_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram12_left.bind (run row26356Orientation.signs 32 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b975b998b7b087b195b574b781b041b195b571b195b1849074b57184719041b187b1957194b574917491545471546161407194b784607291323270764073407140))).map Grid.toRows)
private def box26356_12_gram13_run0 : Option (Grid 12) := box26356_12_gram13_run0Rows.map Grid.ofRows
private theorem box26356_12_gram13_run0_eq : (box26356_12_gram12_left.bind (run row26356Orientation.signs 32 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b975b998b7b087b195b574b781b041b195b571b195b1849074b57184719041b187b1957194b574917491545471546161407194b784607291323270764073407140)) = box26356_12_gram13_run0 := by decide +kernel

private def box26356_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram13_run0.bind (run row26356Orientation.signs 17 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b9))).map Grid.toRows)
private def box26356_12_gram13_run32 : Option (Grid 12) := box26356_12_gram13_run32Rows.map Grid.ofRows
private theorem box26356_12_gram13_run32_eq : (box26356_12_gram13_run0.bind (run row26356Orientation.signs 17 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b9)) = box26356_12_gram13_run32 := by decide +kernel

private theorem box26356_12_gram13_run : box26356_12_gram12_left.bind (run row26356Orientation.signs 49 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b975b998b7b087b195b574b781b041b195b571b195b1849074b57184719041b187b1957194b574917491545471546161407194b784607291323270764073407140) = box26356_12_gram13_run32 :=
  run_from_eq row26356Orientation.signs 32 17 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b975b998b7b087b195b574b781b041b195b571b195b1849074b57184719041b187b1957194b574917491545471546161407194b784607291323270764073407140 box26356_12_gram13_run0_eq (box26356_12_gram13_run32_eq)

def box26356_12_gram13 : Tree 12 := .close 49 0xb481b490b087b195847585b481b4b1845493b781b571857154715371b041b49085b975b998b7b087b195b574b781b041b195b571b195b1849074b57184719041b187b1957194b574917491545471546161407194b784607291323270764073407140
private theorem box26356_12_gram13_checked : box26356_12_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram13_run (by decide +kernel)

private def box26356_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram12_right.bind (run row26356Orientation.signs 15 0xb410b195b574b074b754b781b041b187b087b1957194b574915454717140))).map Grid.toRows)
private def box26356_12_gram14_run0 : Option (Grid 12) := box26356_12_gram14_run0Rows.map Grid.ofRows
private theorem box26356_12_gram14_run0_eq : (box26356_12_gram12_right.bind (run row26356Orientation.signs 15 0xb410b195b574b074b754b781b041b187b087b1957194b574915454717140)) = box26356_12_gram14_run0 := by decide +kernel

private theorem box26356_12_gram14_run : box26356_12_gram12_right.bind (run row26356Orientation.signs 15 0xb410b195b574b074b754b781b041b187b087b1957194b574915454717140) = box26356_12_gram14_run0 :=
  box26356_12_gram14_run0_eq

def box26356_12_gram14 : Tree 12 := .close 15 0xb410b195b574b074b754b781b041b187b087b1957194b574915454717140
private theorem box26356_12_gram14_checked : box26356_12_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram14_run (by decide +kernel)

def box26356_12_gram12 : Tree 12 := .split 7 0x9273925371302130527332707340 4 7 (-141863825270063) box26356_12_gram13 box26356_12_gram14
private theorem box26356_12_gram12_checked : box26356_12_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram12_run box26356_12_gram12_left_eq box26356_12_gram12_right_eq box26356_12_gram13_checked box26356_12_gram14_checked

def box26356_12_gram10 : Tree 12 := .split 0 0x0 0 7 (140339654262071) box26356_12_gram11 box26356_12_gram12
private theorem box26356_12_gram10_checked : box26356_12_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram10_run box26356_12_gram10_left_eq box26356_12_gram10_right_eq box26356_12_gram11_checked box26356_12_gram12_checked

def box26356_12_gram8 : Tree 12 := .split 4 0xb087527332707340 4 7 (-164106066822922) box26356_12_gram9 box26356_12_gram10
private theorem box26356_12_gram8_checked : box26356_12_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram8_run box26356_12_gram8_left_eq box26356_12_gram8_right_eq box26356_12_gram9_checked box26356_12_gram10_checked

private def box26356_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram7_right.bind (run row26356Orientation.signs 3 0x607276407320))).map Grid.toRows)
private def box26356_12_gram15_run0 : Option (Grid 12) := box26356_12_gram15_run0Rows.map Grid.ofRows
private theorem box26356_12_gram15_run0_eq : (box26356_12_gram7_right.bind (run row26356Orientation.signs 3 0x607276407320)) = box26356_12_gram15_run0 := by decide +kernel

private theorem box26356_12_gram15_run : box26356_12_gram7_right.bind (run row26356Orientation.signs 3 0x607276407320) = box26356_12_gram15_run0 :=
  box26356_12_gram15_run0_eq

private def box26356_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram15_run0 0 0 4 7 (-164106066822922) false).map Grid.toRows)
private def box26356_12_gram15_left : Option (Grid 12) := box26356_12_gram15_leftRows.map Grid.ofRows
private theorem box26356_12_gram15_left_eq : splitChild? row26356Orientation.signs box26356_12_gram15_run0 0 0 4 7 (-164106066822922) false = box26356_12_gram15_left := by decide +kernel

private def box26356_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram15_run0 0 0 4 7 (-164106066822922) true).map Grid.toRows)
private def box26356_12_gram15_right : Option (Grid 12) := box26356_12_gram15_rightRows.map Grid.ofRows
private theorem box26356_12_gram15_right_eq : splitChild? row26356Orientation.signs box26356_12_gram15_run0 0 0 4 7 (-164106066822922) true = box26356_12_gram15_right := by decide +kernel

private def box26356_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram15_left.bind (run row26356Orientation.signs 1 0x3074))).map Grid.toRows)
private def box26356_12_gram16_run0 : Option (Grid 12) := box26356_12_gram16_run0Rows.map Grid.ofRows
private theorem box26356_12_gram16_run0_eq : (box26356_12_gram15_left.bind (run row26356Orientation.signs 1 0x3074)) = box26356_12_gram16_run0 := by decide +kernel

private theorem box26356_12_gram16_run : box26356_12_gram15_left.bind (run row26356Orientation.signs 1 0x3074) = box26356_12_gram16_run0 :=
  box26356_12_gram16_run0_eq

def box26356_12_gram16 : Tree 12 := .close 1 0x3074
private theorem box26356_12_gram16_checked : box26356_12_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram16_run (by decide +kernel)

private theorem box26356_12_gram17_run : box26356_12_gram15_right.bind (run row26356Orientation.signs 0 0x0) = box26356_12_gram15_right :=
  run_from_zero row26356Orientation.signs 0 box26356_12_gram15_right

private def box26356_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram15_right 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box26356_12_gram17_left : Option (Grid 12) := box26356_12_gram17_leftRows.map Grid.ofRows
private theorem box26356_12_gram17_left_eq : splitChild? row26356Orientation.signs box26356_12_gram15_right 0 0 0 7 (185840251373117) false = box26356_12_gram17_left := by decide +kernel

private def box26356_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram15_right 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box26356_12_gram17_right : Option (Grid 12) := box26356_12_gram17_rightRows.map Grid.ofRows
private theorem box26356_12_gram17_right_eq : splitChild? row26356Orientation.signs box26356_12_gram15_right 0 0 0 7 (185840251373117) true = box26356_12_gram17_right := by decide +kernel

private def box26356_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram17_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_12_gram18_run0 : Option (Grid 12) := box26356_12_gram18_run0Rows.map Grid.ofRows
private theorem box26356_12_gram18_run0_eq : (box26356_12_gram17_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_12_gram18_run0 := by decide +kernel

private theorem box26356_12_gram18_run : box26356_12_gram17_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_12_gram18_run0 :=
  box26356_12_gram18_run0_eq

private def box26356_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram18_run0 0 0 4 7 (-141863825270063) false).map Grid.toRows)
private def box26356_12_gram18_left : Option (Grid 12) := box26356_12_gram18_leftRows.map Grid.ofRows
private theorem box26356_12_gram18_left_eq : splitChild? row26356Orientation.signs box26356_12_gram18_run0 0 0 4 7 (-141863825270063) false = box26356_12_gram18_left := by decide +kernel

private def box26356_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram18_run0 0 0 4 7 (-141863825270063) true).map Grid.toRows)
private def box26356_12_gram18_right : Option (Grid 12) := box26356_12_gram18_rightRows.map Grid.ofRows
private theorem box26356_12_gram18_right_eq : splitChild? row26356Orientation.signs box26356_12_gram18_run0 0 0 4 7 (-141863825270063) true = box26356_12_gram18_right := by decide +kernel

private def box26356_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram18_left.bind (run row26356Orientation.signs 32 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174b571547154619841b54161407620b195b1847184b0849874b57360729132b0418430813021307620b187b784b384718480749273607284713270764073407140))).map Grid.toRows)
private def box26356_12_gram19_run0 : Option (Grid 12) := box26356_12_gram19_run0Rows.map Grid.ofRows
private theorem box26356_12_gram19_run0_eq : (box26356_12_gram18_left.bind (run row26356Orientation.signs 32 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174b571547154619841b54161407620b195b1847184b0849874b57360729132b0418430813021307620b187b784b384718480749273607284713270764073407140)) = box26356_12_gram19_run0 := by decide +kernel

private def box26356_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram19_run0.bind (run row26356Orientation.signs 29 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174))).map Grid.toRows)
private def box26356_12_gram19_run32 : Option (Grid 12) := box26356_12_gram19_run32Rows.map Grid.ofRows
private theorem box26356_12_gram19_run32_eq : (box26356_12_gram19_run0.bind (run row26356Orientation.signs 29 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174)) = box26356_12_gram19_run32 := by decide +kernel

private theorem box26356_12_gram19_run : box26356_12_gram18_left.bind (run row26356Orientation.signs 61 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174b571547154619841b54161407620b195b1847184b0849874b57360729132b0418430813021307620b187b784b384718480749273607284713270764073407140) = box26356_12_gram19_run32 :=
  run_from_eq row26356Orientation.signs 32 29 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174b571547154619841b54161407620b195b1847184b0849874b57360729132b0418430813021307620b187b784b384718480749273607284713270764073407140 box26356_12_gram19_run0_eq (box26356_12_gram19_run32_eq)

def box26356_12_gram19 : Tree 12 := .close 61 0x86b5b6a586b165b1b5618561b651b5415460b64065bab195b681b5716571b0415041b6408640614085b971b8b195607254b18671b571b1959174b571547154619841b54161407620b195b1847184b0849874b57360729132b0418430813021307620b187b784b384718480749273607284713270764073407140
private theorem box26356_12_gram19_checked : box26356_12_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram19_run (by decide +kernel)

private theorem box26356_12_gram20_run : box26356_12_gram18_right.bind (run row26356Orientation.signs 0 0x0) = box26356_12_gram18_right :=
  run_from_zero row26356Orientation.signs 0 box26356_12_gram18_right

private def box26356_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram18_right 0 0 0 7 (174465102095355) false).map Grid.toRows)
private def box26356_12_gram20_left : Option (Grid 12) := box26356_12_gram20_leftRows.map Grid.ofRows
private theorem box26356_12_gram20_left_eq : splitChild? row26356Orientation.signs box26356_12_gram18_right 0 0 0 7 (174465102095355) false = box26356_12_gram20_left := by decide +kernel

private def box26356_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram18_right 0 0 0 7 (174465102095355) true).map Grid.toRows)
private def box26356_12_gram20_right : Option (Grid 12) := box26356_12_gram20_rightRows.map Grid.ofRows
private theorem box26356_12_gram20_right_eq : splitChild? row26356Orientation.signs box26356_12_gram18_right 0 0 0 7 (174465102095355) true = box26356_12_gram20_right := by decide +kernel

private def box26356_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram20_left.bind (run row26356Orientation.signs 21 0xb195b58785b9b187b7545493857198419340914098307194b57490749154905480735043547173407140))).map Grid.toRows)
private def box26356_12_gram21_run0 : Option (Grid 12) := box26356_12_gram21_run0Rows.map Grid.ofRows
private theorem box26356_12_gram21_run0_eq : (box26356_12_gram20_left.bind (run row26356Orientation.signs 21 0xb195b58785b9b187b7545493857198419340914098307194b57490749154905480735043547173407140)) = box26356_12_gram21_run0 := by decide +kernel

private theorem box26356_12_gram21_run : box26356_12_gram20_left.bind (run row26356Orientation.signs 21 0xb195b58785b9b187b7545493857198419340914098307194b57490749154905480735043547173407140) = box26356_12_gram21_run0 :=
  box26356_12_gram21_run0_eq

private def box26356_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram21_run0 0 0 4 7 (-130742704493634) false).map Grid.toRows)
private def box26356_12_gram21_left : Option (Grid 12) := box26356_12_gram21_leftRows.map Grid.ofRows
private theorem box26356_12_gram21_left_eq : splitChild? row26356Orientation.signs box26356_12_gram21_run0 0 0 4 7 (-130742704493634) false = box26356_12_gram21_left := by decide +kernel

private def box26356_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram21_run0 0 0 4 7 (-130742704493634) true).map Grid.toRows)
private def box26356_12_gram21_right : Option (Grid 12) := box26356_12_gram21_rightRows.map Grid.ofRows
private theorem box26356_12_gram21_right_eq : splitChild? row26356Orientation.signs box26356_12_gram21_run0 0 0 4 7 (-130742704493634) true = box26356_12_gram21_right := by decide +kernel

private def box26356_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram21_left.bind (run row26356Orientation.signs 10 0x754175b971b854b7b195b574b754b78154717140))).map Grid.toRows)
private def box26356_12_gram22_run0 : Option (Grid 12) := box26356_12_gram22_run0Rows.map Grid.ofRows
private theorem box26356_12_gram22_run0_eq : (box26356_12_gram21_left.bind (run row26356Orientation.signs 10 0x754175b971b854b7b195b574b754b78154717140)) = box26356_12_gram22_run0 := by decide +kernel

private theorem box26356_12_gram22_run : box26356_12_gram21_left.bind (run row26356Orientation.signs 10 0x754175b971b854b7b195b574b754b78154717140) = box26356_12_gram22_run0 :=
  box26356_12_gram22_run0_eq

def box26356_12_gram22 : Tree 12 := .close 10 0x754175b971b854b7b195b574b754b78154717140
private theorem box26356_12_gram22_checked : box26356_12_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram22_run (by decide +kernel)

private def box26356_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram21_right.bind (run row26356Orientation.signs 7 0xb17575b471b4b574b174b7817140))).map Grid.toRows)
private def box26356_12_gram23_run0 : Option (Grid 12) := box26356_12_gram23_run0Rows.map Grid.ofRows
private theorem box26356_12_gram23_run0_eq : (box26356_12_gram21_right.bind (run row26356Orientation.signs 7 0xb17575b471b4b574b174b7817140)) = box26356_12_gram23_run0 := by decide +kernel

private theorem box26356_12_gram23_run : box26356_12_gram21_right.bind (run row26356Orientation.signs 7 0xb17575b471b4b574b174b7817140) = box26356_12_gram23_run0 :=
  box26356_12_gram23_run0_eq

def box26356_12_gram23 : Tree 12 := .close 7 0xb17575b471b4b574b174b7817140
private theorem box26356_12_gram23_checked : box26356_12_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram23_run (by decide +kernel)

def box26356_12_gram21 : Tree 12 := .split 21 0xb195b58785b9b187b7545493857198419340914098307194b57490749154905480735043547173407140 4 7 (-130742704493634) box26356_12_gram22 box26356_12_gram23
private theorem box26356_12_gram21_checked : box26356_12_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram21_run box26356_12_gram21_left_eq box26356_12_gram21_right_eq box26356_12_gram22_checked box26356_12_gram23_checked

private def box26356_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram20_right.bind (run row26356Orientation.signs 26 0x7620b19560727620b58785b960729832984190418270b187b087b574917491549273807385715471327076407340714071307320))).map Grid.toRows)
private def box26356_12_gram24_run0 : Option (Grid 12) := box26356_12_gram24_run0Rows.map Grid.ofRows
private theorem box26356_12_gram24_run0_eq : (box26356_12_gram20_right.bind (run row26356Orientation.signs 26 0x7620b19560727620b58785b960729832984190418270b187b087b574917491549273807385715471327076407340714071307320)) = box26356_12_gram24_run0 := by decide +kernel

private theorem box26356_12_gram24_run : box26356_12_gram20_right.bind (run row26356Orientation.signs 26 0x7620b19560727620b58785b960729832984190418270b187b087b574917491549273807385715471327076407340714071307320) = box26356_12_gram24_run0 :=
  box26356_12_gram24_run0_eq

private def box26356_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram24_run0 0 0 4 7 (-130742704493634) false).map Grid.toRows)
private def box26356_12_gram24_left : Option (Grid 12) := box26356_12_gram24_leftRows.map Grid.ofRows
private theorem box26356_12_gram24_left_eq : splitChild? row26356Orientation.signs box26356_12_gram24_run0 0 0 4 7 (-130742704493634) false = box26356_12_gram24_left := by decide +kernel

private def box26356_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram24_run0 0 0 4 7 (-130742704493634) true).map Grid.toRows)
private def box26356_12_gram24_right : Option (Grid 12) := box26356_12_gram24_rightRows.map Grid.ofRows
private theorem box26356_12_gram24_right_eq : splitChild? row26356Orientation.signs box26356_12_gram24_run0 0 0 4 7 (-130742704493634) true = box26356_12_gram24_right := by decide +kernel

private def box26356_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram24_left.bind (run row26356Orientation.signs 32 0xb175716575b4b574b174b754b781756154606140762065bab587b1956072b6818671b5715041b690964086406140762085b9b784b184b0849874907480746072983286718571847154713270764073407140))).map Grid.toRows)
private def box26356_12_gram25_run0 : Option (Grid 12) := box26356_12_gram25_run0Rows.map Grid.ofRows
private theorem box26356_12_gram25_run0_eq : (box26356_12_gram24_left.bind (run row26356Orientation.signs 32 0xb175716575b4b574b174b754b781756154606140762065bab587b1956072b6818671b5715041b690964086406140762085b9b784b184b0849874907480746072983286718571847154713270764073407140)) = box26356_12_gram25_run0 := by decide +kernel

private def box26356_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram25_run0.bind (run row26356Orientation.signs 9 0xb175716575b4b574b174b754b78175615460))).map Grid.toRows)
private def box26356_12_gram25_run32 : Option (Grid 12) := box26356_12_gram25_run32Rows.map Grid.ofRows
private theorem box26356_12_gram25_run32_eq : (box26356_12_gram25_run0.bind (run row26356Orientation.signs 9 0xb175716575b4b574b174b754b78175615460)) = box26356_12_gram25_run32 := by decide +kernel

private theorem box26356_12_gram25_run : box26356_12_gram24_left.bind (run row26356Orientation.signs 41 0xb175716575b4b574b174b754b781756154606140762065bab587b1956072b6818671b5715041b690964086406140762085b9b784b184b0849874907480746072983286718571847154713270764073407140) = box26356_12_gram25_run32 :=
  run_from_eq row26356Orientation.signs 32 9 0xb175716575b4b574b174b754b781756154606140762065bab587b1956072b6818671b5715041b690964086406140762085b9b784b184b0849874907480746072983286718571847154713270764073407140 box26356_12_gram25_run0_eq (box26356_12_gram25_run32_eq)

def box26356_12_gram25 : Tree 12 := .close 41 0xb175716575b4b574b174b754b781756154606140762065bab587b1956072b6818671b5715041b690964086406140762085b9b784b184b0849874907480746072983286718571847154713270764073407140
private theorem box26356_12_gram25_checked : box26356_12_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram25_run (by decide +kernel)

private def box26356_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram24_right.bind (run row26356Orientation.signs 7 0xb175b174b781b195b57454717140))).map Grid.toRows)
private def box26356_12_gram26_run0 : Option (Grid 12) := box26356_12_gram26_run0Rows.map Grid.ofRows
private theorem box26356_12_gram26_run0_eq : (box26356_12_gram24_right.bind (run row26356Orientation.signs 7 0xb175b174b781b195b57454717140)) = box26356_12_gram26_run0 := by decide +kernel

private theorem box26356_12_gram26_run : box26356_12_gram24_right.bind (run row26356Orientation.signs 7 0xb175b174b781b195b57454717140) = box26356_12_gram26_run0 :=
  box26356_12_gram26_run0_eq

def box26356_12_gram26 : Tree 12 := .close 7 0xb175b174b781b195b57454717140
private theorem box26356_12_gram26_checked : box26356_12_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram26_run (by decide +kernel)

def box26356_12_gram24 : Tree 12 := .split 26 0x7620b19560727620b58785b960729832984190418270b187b087b574917491549273807385715471327076407340714071307320 4 7 (-130742704493634) box26356_12_gram25 box26356_12_gram26
private theorem box26356_12_gram24_checked : box26356_12_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram24_run box26356_12_gram24_left_eq box26356_12_gram24_right_eq box26356_12_gram25_checked box26356_12_gram26_checked

def box26356_12_gram20 : Tree 12 := .split 0 0x0 0 7 (174465102095355) box26356_12_gram21 box26356_12_gram24
private theorem box26356_12_gram20_checked : box26356_12_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram20_run box26356_12_gram20_left_eq box26356_12_gram20_right_eq box26356_12_gram21_checked box26356_12_gram24_checked

def box26356_12_gram18 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-141863825270063) box26356_12_gram19 box26356_12_gram20
private theorem box26356_12_gram18_checked : box26356_12_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram18_run box26356_12_gram18_left_eq box26356_12_gram18_right_eq box26356_12_gram19_checked box26356_12_gram20_checked

private def box26356_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram17_right.bind (run row26356Orientation.signs 22 0xb1847620b187614071307364b573607263407620b38471846072843076206310807460727640734076207320))).map Grid.toRows)
private def box26356_12_gram27_run0 : Option (Grid 12) := box26356_12_gram27_run0Rows.map Grid.ofRows
private theorem box26356_12_gram27_run0_eq : (box26356_12_gram17_right.bind (run row26356Orientation.signs 22 0xb1847620b187614071307364b573607263407620b38471846072843076206310807460727640734076207320)) = box26356_12_gram27_run0 := by decide +kernel

private theorem box26356_12_gram27_run : box26356_12_gram17_right.bind (run row26356Orientation.signs 22 0xb1847620b187614071307364b573607263407620b38471846072843076206310807460727640734076207320) = box26356_12_gram27_run0 :=
  box26356_12_gram27_run0_eq

private def box26356_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram27_run0 0 0 4 7 (-141863825270063) false).map Grid.toRows)
private def box26356_12_gram27_left : Option (Grid 12) := box26356_12_gram27_leftRows.map Grid.ofRows
private theorem box26356_12_gram27_left_eq : splitChild? row26356Orientation.signs box26356_12_gram27_run0 0 0 4 7 (-141863825270063) false = box26356_12_gram27_left := by decide +kernel

private def box26356_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram27_run0 0 0 4 7 (-141863825270063) true).map Grid.toRows)
private def box26356_12_gram27_right : Option (Grid 12) := box26356_12_gram27_rightRows.map Grid.ofRows
private theorem box26356_12_gram27_right_eq : splitChild? row26356Orientation.signs box26356_12_gram27_run0 0 0 4 7 (-141863825270063) true = box26356_12_gram27_right := by decide +kernel

private def box26356_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram27_left.bind (run row26356Orientation.signs 2 0x70627640))).map Grid.toRows)
private def box26356_12_gram28_run0 : Option (Grid 12) := box26356_12_gram28_run0Rows.map Grid.ofRows
private theorem box26356_12_gram28_run0_eq : (box26356_12_gram27_left.bind (run row26356Orientation.signs 2 0x70627640)) = box26356_12_gram28_run0 := by decide +kernel

private theorem box26356_12_gram28_run : box26356_12_gram27_left.bind (run row26356Orientation.signs 2 0x70627640) = box26356_12_gram28_run0 :=
  box26356_12_gram28_run0_eq

def box26356_12_gram28 : Tree 12 := .close 2 0x70627640
private theorem box26356_12_gram28_checked : box26356_12_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram28_run (by decide +kernel)

private def box26356_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram27_right.bind (run row26356Orientation.signs 10 0xb341b195b541b195b541b195b541b19591649674))).map Grid.toRows)
private def box26356_12_gram29_run0 : Option (Grid 12) := box26356_12_gram29_run0Rows.map Grid.ofRows
private theorem box26356_12_gram29_run0_eq : (box26356_12_gram27_right.bind (run row26356Orientation.signs 10 0xb341b195b541b195b541b195b541b19591649674)) = box26356_12_gram29_run0 := by decide +kernel

private theorem box26356_12_gram29_run : box26356_12_gram27_right.bind (run row26356Orientation.signs 10 0xb341b195b541b195b541b195b541b19591649674) = box26356_12_gram29_run0 :=
  box26356_12_gram29_run0_eq

private def box26356_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram29_run0 0 0 0 7 (197215400650878) false).map Grid.toRows)
private def box26356_12_gram29_left : Option (Grid 12) := box26356_12_gram29_leftRows.map Grid.ofRows
private theorem box26356_12_gram29_left_eq : splitChild? row26356Orientation.signs box26356_12_gram29_run0 0 0 0 7 (197215400650878) false = box26356_12_gram29_left := by decide +kernel

private def box26356_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram29_run0 0 0 0 7 (197215400650878) true).map Grid.toRows)
private def box26356_12_gram29_right : Option (Grid 12) := box26356_12_gram29_rightRows.map Grid.ofRows
private theorem box26356_12_gram29_right_eq : splitChild? row26356Orientation.signs box26356_12_gram29_run0 0 0 0 7 (197215400650878) true = box26356_12_gram29_right := by decide +kernel

private def box26356_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram29_left.bind (run row26356Orientation.signs 25 0x754175b971b854b7b175b574b7815471713075b9b1957364b783b571b34163407130b1959174b7836072b571734071307620))).map Grid.toRows)
private def box26356_12_gram30_run0 : Option (Grid 12) := box26356_12_gram30_run0Rows.map Grid.ofRows
private theorem box26356_12_gram30_run0_eq : (box26356_12_gram29_left.bind (run row26356Orientation.signs 25 0x754175b971b854b7b175b574b7815471713075b9b1957364b783b571b34163407130b1959174b7836072b571734071307620)) = box26356_12_gram30_run0 := by decide +kernel

private theorem box26356_12_gram30_run : box26356_12_gram29_left.bind (run row26356Orientation.signs 25 0x754175b971b854b7b175b574b7815471713075b9b1957364b783b571b34163407130b1959174b7836072b571734071307620) = box26356_12_gram30_run0 :=
  box26356_12_gram30_run0_eq

def box26356_12_gram30 : Tree 12 := .close 25 0x754175b971b854b7b175b574b7815471713075b9b1957364b783b571b34163407130b1959174b7836072b571734071307620
private theorem box26356_12_gram30_checked : box26356_12_gram30.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram30_run (by decide +kernel)

private def box26356_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram29_right.bind (run row26356Orientation.signs 4 0x7143734071307320))).map Grid.toRows)
private def box26356_12_gram31_run0 : Option (Grid 12) := box26356_12_gram31_run0Rows.map Grid.ofRows
private theorem box26356_12_gram31_run0_eq : (box26356_12_gram29_right.bind (run row26356Orientation.signs 4 0x7143734071307320)) = box26356_12_gram31_run0 := by decide +kernel

private theorem box26356_12_gram31_run : box26356_12_gram29_right.bind (run row26356Orientation.signs 4 0x7143734071307320) = box26356_12_gram31_run0 :=
  box26356_12_gram31_run0_eq

def box26356_12_gram31 : Tree 12 := .close 4 0x7143734071307320
private theorem box26356_12_gram31_checked : box26356_12_gram31.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram31_run (by decide +kernel)

def box26356_12_gram29 : Tree 12 := .split 10 0xb341b195b541b195b541b195b541b19591649674 0 7 (197215400650878) box26356_12_gram30 box26356_12_gram31
private theorem box26356_12_gram29_checked : box26356_12_gram29.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram27_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram29_run box26356_12_gram29_left_eq box26356_12_gram29_right_eq box26356_12_gram30_checked box26356_12_gram31_checked

def box26356_12_gram27 : Tree 12 := .split 22 0xb1847620b187614071307364b573607263407620b38471846072843076206310807460727640734076207320 4 7 (-141863825270063) box26356_12_gram28 box26356_12_gram29
private theorem box26356_12_gram27_checked : box26356_12_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram27_run box26356_12_gram27_left_eq box26356_12_gram27_right_eq box26356_12_gram28_checked box26356_12_gram29_checked

def box26356_12_gram17 : Tree 12 := .split 0 0x0 0 7 (185840251373117) box26356_12_gram18 box26356_12_gram27
private theorem box26356_12_gram17_checked : box26356_12_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram15_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram17_run box26356_12_gram17_left_eq box26356_12_gram17_right_eq box26356_12_gram18_checked box26356_12_gram27_checked

def box26356_12_gram15 : Tree 12 := .split 3 0x607276407320 4 7 (-164106066822922) box26356_12_gram16 box26356_12_gram17
private theorem box26356_12_gram15_checked : box26356_12_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram15_run box26356_12_gram15_left_eq box26356_12_gram15_right_eq box26356_12_gram16_checked box26356_12_gram17_checked

def box26356_12_gram7 : Tree 12 := .split 1 0xb784 0 7 (163089952817594) box26356_12_gram8 box26356_12_gram15
private theorem box26356_12_gram7_checked : box26356_12_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram7_run box26356_12_gram7_left_eq box26356_12_gram7_right_eq box26356_12_gram8_checked box26356_12_gram15_checked

private theorem box26356_12_gram32_run : box26356_12_gram6_right.bind (run row26356Orientation.signs 0 0x0) = box26356_12_gram6_right :=
  run_from_zero row26356Orientation.signs 0 box26356_12_gram6_right

private def box26356_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram6_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box26356_12_gram32_left : Option (Grid 12) := box26356_12_gram32_leftRows.map Grid.ofRows
private theorem box26356_12_gram32_left_eq : splitChild? row26356Orientation.signs box26356_12_gram6_right 0 0 0 7 (163089952817594) false = box26356_12_gram32_left := by decide +kernel

private def box26356_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram6_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box26356_12_gram32_right : Option (Grid 12) := box26356_12_gram32_rightRows.map Grid.ofRows
private theorem box26356_12_gram32_right_eq : splitChild? row26356Orientation.signs box26356_12_gram6_right 0 0 0 7 (163089952817594) true = box26356_12_gram32_right := by decide +kernel

private def box26356_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram32_left.bind (run row26356Orientation.signs 2 0x71307340))).map Grid.toRows)
private def box26356_12_gram33_run0 : Option (Grid 12) := box26356_12_gram33_run0Rows.map Grid.ofRows
private theorem box26356_12_gram33_run0_eq : (box26356_12_gram32_left.bind (run row26356Orientation.signs 2 0x71307340)) = box26356_12_gram33_run0 := by decide +kernel

private theorem box26356_12_gram33_run : box26356_12_gram32_left.bind (run row26356Orientation.signs 2 0x71307340) = box26356_12_gram33_run0 :=
  box26356_12_gram33_run0_eq

private def box26356_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram33_run0 0 0 4 7 (-75137100611486) false).map Grid.toRows)
private def box26356_12_gram33_left : Option (Grid 12) := box26356_12_gram33_leftRows.map Grid.ofRows
private theorem box26356_12_gram33_left_eq : splitChild? row26356Orientation.signs box26356_12_gram33_run0 0 0 4 7 (-75137100611486) false = box26356_12_gram33_left := by decide +kernel

private def box26356_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram33_run0 0 0 4 7 (-75137100611486) true).map Grid.toRows)
private def box26356_12_gram33_right : Option (Grid 12) := box26356_12_gram33_rightRows.map Grid.ofRows
private theorem box26356_12_gram33_right_eq : splitChild? row26356Orientation.signs box26356_12_gram33_run0 0 0 4 7 (-75137100611486) true = box26356_12_gram33_right := by decide +kernel

private def box26356_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram33_left.bind (run row26356Orientation.signs 21 0xb07474b1b781b04171b8b19571b4b574b1745471b741b187b1957194b574b75491545471714071307340))).map Grid.toRows)
private def box26356_12_gram34_run0 : Option (Grid 12) := box26356_12_gram34_run0Rows.map Grid.ofRows
private theorem box26356_12_gram34_run0_eq : (box26356_12_gram33_left.bind (run row26356Orientation.signs 21 0xb07474b1b781b04171b8b19571b4b574b1745471b741b187b1957194b574b75491545471714071307340)) = box26356_12_gram34_run0 := by decide +kernel

private theorem box26356_12_gram34_run : box26356_12_gram33_left.bind (run row26356Orientation.signs 21 0xb07474b1b781b04171b8b19571b4b574b1745471b741b187b1957194b574b75491545471714071307340) = box26356_12_gram34_run0 :=
  box26356_12_gram34_run0_eq

def box26356_12_gram34 : Tree 12 := .close 21 0xb07474b1b781b04171b8b19571b4b574b1745471b741b187b1957194b574b75491545471714071307340
private theorem box26356_12_gram34_checked : box26356_12_gram34.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram34_run (by decide +kernel)

private def box26356_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140))).map Grid.toRows)
private def box26356_12_gram35_run0 : Option (Grid 12) := box26356_12_gram35_run0Rows.map Grid.ofRows
private theorem box26356_12_gram35_run0_eq : (box26356_12_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140)) = box26356_12_gram35_run0 := by decide +kernel

private theorem box26356_12_gram35_run : box26356_12_gram33_right.bind (run row26356Orientation.signs 3 0x759454717140) = box26356_12_gram35_run0 :=
  box26356_12_gram35_run0_eq

def box26356_12_gram35 : Tree 12 := .close 3 0x759454717140
private theorem box26356_12_gram35_checked : box26356_12_gram35.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram35_run (by decide +kernel)

def box26356_12_gram33 : Tree 12 := .split 2 0x71307340 4 7 (-75137100611486) box26356_12_gram34 box26356_12_gram35
private theorem box26356_12_gram33_checked : box26356_12_gram33.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram33_run box26356_12_gram33_left_eq box26356_12_gram33_right_eq box26356_12_gram34_checked box26356_12_gram35_checked

private def box26356_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram32_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_12_gram36_run0 : Option (Grid 12) := box26356_12_gram36_run0Rows.map Grid.ofRows
private theorem box26356_12_gram36_run0_eq : (box26356_12_gram32_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_12_gram36_run0 := by decide +kernel

private theorem box26356_12_gram36_run : box26356_12_gram32_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_12_gram36_run0 :=
  box26356_12_gram36_run0_eq

private def box26356_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram36_run0 0 0 4 7 (-75137100611486) false).map Grid.toRows)
private def box26356_12_gram36_left : Option (Grid 12) := box26356_12_gram36_leftRows.map Grid.ofRows
private theorem box26356_12_gram36_left_eq : splitChild? row26356Orientation.signs box26356_12_gram36_run0 0 0 4 7 (-75137100611486) false = box26356_12_gram36_left := by decide +kernel

private def box26356_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram36_run0 0 0 4 7 (-75137100611486) true).map Grid.toRows)
private def box26356_12_gram36_right : Option (Grid 12) := box26356_12_gram36_rightRows.map Grid.ofRows
private theorem box26356_12_gram36_right_eq : splitChild? row26356Orientation.signs box26356_12_gram36_run0 0 0 4 7 (-75137100611486) true = box26356_12_gram36_right := by decide +kernel

private def box26356_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram36_left.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_12_gram37_run0 : Option (Grid 12) := box26356_12_gram37_run0Rows.map Grid.ofRows
private theorem box26356_12_gram37_run0_eq : (box26356_12_gram36_left.bind (run row26356Orientation.signs 1 0x5497)) = box26356_12_gram37_run0 := by decide +kernel

private theorem box26356_12_gram37_run : box26356_12_gram36_left.bind (run row26356Orientation.signs 1 0x5497) = box26356_12_gram37_run0 :=
  box26356_12_gram37_run0_eq

private def box26356_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram37_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box26356_12_gram37_left : Option (Grid 12) := box26356_12_gram37_leftRows.map Grid.ofRows
private theorem box26356_12_gram37_left_eq : splitChild? row26356Orientation.signs box26356_12_gram37_run0 0 0 0 7 (185840251373117) false = box26356_12_gram37_left := by decide +kernel

private def box26356_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram37_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box26356_12_gram37_right : Option (Grid 12) := box26356_12_gram37_rightRows.map Grid.ofRows
private theorem box26356_12_gram37_right_eq : splitChild? row26356Orientation.signs box26356_12_gram37_run0 0 0 0 7 (185840251373117) true = box26356_12_gram37_right := by decide +kernel

private def box26356_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram37_left.bind (run row26356Orientation.signs 32 0x75b47594b57474b1b781547171b8b195b574b1745471b74171b8b195b574b174b754547171b8b195b5745471b74071b8b087b740b041b187b087b195b574b7549154b05450435471714071307340))).map Grid.toRows)
private def box26356_12_gram38_run0 : Option (Grid 12) := box26356_12_gram38_run0Rows.map Grid.ofRows
private theorem box26356_12_gram38_run0_eq : (box26356_12_gram37_left.bind (run row26356Orientation.signs 32 0x75b47594b57474b1b781547171b8b195b574b1745471b74171b8b195b574b174b754547171b8b195b5745471b74071b8b087b740b041b187b087b195b574b7549154b05450435471714071307340)) = box26356_12_gram38_run0 := by decide +kernel

private def box26356_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram38_run0.bind (run row26356Orientation.signs 7 0x75b47594b57474b1b781547171b8))).map Grid.toRows)
private def box26356_12_gram38_run32 : Option (Grid 12) := box26356_12_gram38_run32Rows.map Grid.ofRows
private theorem box26356_12_gram38_run32_eq : (box26356_12_gram38_run0.bind (run row26356Orientation.signs 7 0x75b47594b57474b1b781547171b8)) = box26356_12_gram38_run32 := by decide +kernel

private theorem box26356_12_gram38_run : box26356_12_gram37_left.bind (run row26356Orientation.signs 39 0x75b47594b57474b1b781547171b8b195b574b1745471b74171b8b195b574b174b754547171b8b195b5745471b74071b8b087b740b041b187b087b195b574b7549154b05450435471714071307340) = box26356_12_gram38_run32 :=
  run_from_eq row26356Orientation.signs 32 7 0x75b47594b57474b1b781547171b8b195b574b1745471b74171b8b195b574b174b754547171b8b195b5745471b74071b8b087b740b041b187b087b195b574b7549154b05450435471714071307340 box26356_12_gram38_run0_eq (box26356_12_gram38_run32_eq)

def box26356_12_gram38 : Tree 12 := .close 39 0x75b47594b57474b1b781547171b8b195b574b1745471b74171b8b195b574b174b754547171b8b195b5745471b74071b8b087b740b041b187b087b195b574b7549154b05450435471714071307340
private theorem box26356_12_gram38_checked : box26356_12_gram38.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram38_run (by decide +kernel)

private def box26356_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320))).map Grid.toRows)
private def box26356_12_gram39_run0 : Option (Grid 12) := box26356_12_gram39_run0Rows.map Grid.ofRows
private theorem box26356_12_gram39_run0_eq : (box26356_12_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320)) = box26356_12_gram39_run0 := by decide +kernel

private theorem box26356_12_gram39_run : box26356_12_gram37_right.bind (run row26356Orientation.signs 3 0x713073407320) = box26356_12_gram39_run0 :=
  box26356_12_gram39_run0_eq

private def box26356_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram39_run0 0 0 4 7 (-97379342164345) false).map Grid.toRows)
private def box26356_12_gram39_left : Option (Grid 12) := box26356_12_gram39_leftRows.map Grid.ofRows
private theorem box26356_12_gram39_left_eq : splitChild? row26356Orientation.signs box26356_12_gram39_run0 0 0 4 7 (-97379342164345) false = box26356_12_gram39_left := by decide +kernel

private def box26356_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram39_run0 0 0 4 7 (-97379342164345) true).map Grid.toRows)
private def box26356_12_gram39_right : Option (Grid 12) := box26356_12_gram39_rightRows.map Grid.ofRows
private theorem box26356_12_gram39_right_eq : splitChild? row26356Orientation.signs box26356_12_gram39_run0 0 0 4 7 (-97379342164345) true = box26356_12_gram39_right := by decide +kernel

private def box26356_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram39_left.bind (run row26356Orientation.signs 4 0x85415497b7848471))).map Grid.toRows)
private def box26356_12_gram40_run0 : Option (Grid 12) := box26356_12_gram40_run0Rows.map Grid.ofRows
private theorem box26356_12_gram40_run0_eq : (box26356_12_gram39_left.bind (run row26356Orientation.signs 4 0x85415497b7848471)) = box26356_12_gram40_run0 := by decide +kernel

private theorem box26356_12_gram40_run : box26356_12_gram39_left.bind (run row26356Orientation.signs 4 0x85415497b7848471) = box26356_12_gram40_run0 :=
  box26356_12_gram40_run0_eq

private def box26356_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram40_run0 0 0 0 7 (197215400650878) false).map Grid.toRows)
private def box26356_12_gram40_left : Option (Grid 12) := box26356_12_gram40_leftRows.map Grid.ofRows
private theorem box26356_12_gram40_left_eq : splitChild? row26356Orientation.signs box26356_12_gram40_run0 0 0 0 7 (197215400650878) false = box26356_12_gram40_left := by decide +kernel

private def box26356_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram40_run0 0 0 0 7 (197215400650878) true).map Grid.toRows)
private def box26356_12_gram40_right : Option (Grid 12) := box26356_12_gram40_rightRows.map Grid.ofRows
private theorem box26356_12_gram40_right_eq : splitChild? row26356Orientation.signs box26356_12_gram40_run0 0 0 0 7 (197215400650878) true = box26356_12_gram40_right := by decide +kernel

private def box26356_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram40_left.bind (run row26356Orientation.signs 17 0xb781b74171b8b754b7835471b34171b8b187b195b574b75491545471734071407130))).map Grid.toRows)
private def box26356_12_gram41_run0 : Option (Grid 12) := box26356_12_gram41_run0Rows.map Grid.ofRows
private theorem box26356_12_gram41_run0_eq : (box26356_12_gram40_left.bind (run row26356Orientation.signs 17 0xb781b74171b8b754b7835471b34171b8b187b195b574b75491545471734071407130)) = box26356_12_gram41_run0 := by decide +kernel

private theorem box26356_12_gram41_run : box26356_12_gram40_left.bind (run row26356Orientation.signs 17 0xb781b74171b8b754b7835471b34171b8b187b195b574b75491545471734071407130) = box26356_12_gram41_run0 :=
  box26356_12_gram41_run0_eq

def box26356_12_gram41 : Tree 12 := .close 17 0xb781b74171b8b754b7835471b34171b8b187b195b574b75491545471734071407130
private theorem box26356_12_gram41_checked : box26356_12_gram41.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram41_run (by decide +kernel)

private def box26356_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram40_right.bind (run row26356Orientation.signs 24 0xb3959164b5879674762085b998756072762085b9b1879875b38485b99875b57460728571847154717640714071307320))).map Grid.toRows)
private def box26356_12_gram42_run0 : Option (Grid 12) := box26356_12_gram42_run0Rows.map Grid.ofRows
private theorem box26356_12_gram42_run0_eq : (box26356_12_gram40_right.bind (run row26356Orientation.signs 24 0xb3959164b5879674762085b998756072762085b9b1879875b38485b99875b57460728571847154717640714071307320)) = box26356_12_gram42_run0 := by decide +kernel

private theorem box26356_12_gram42_run : box26356_12_gram40_right.bind (run row26356Orientation.signs 24 0xb3959164b5879674762085b998756072762085b9b1879875b38485b99875b57460728571847154717640714071307320) = box26356_12_gram42_run0 :=
  box26356_12_gram42_run0_eq

private def box26356_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram42_run0 0 0 4 7 (-108500462940775) false).map Grid.toRows)
private def box26356_12_gram42_left : Option (Grid 12) := box26356_12_gram42_leftRows.map Grid.ofRows
private theorem box26356_12_gram42_left_eq : splitChild? row26356Orientation.signs box26356_12_gram42_run0 0 0 4 7 (-108500462940775) false = box26356_12_gram42_left := by decide +kernel

private def box26356_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_12_gram42_run0 0 0 4 7 (-108500462940775) true).map Grid.toRows)
private def box26356_12_gram42_right : Option (Grid 12) := box26356_12_gram42_rightRows.map Grid.ofRows
private theorem box26356_12_gram42_right_eq : splitChild? row26356Orientation.signs box26356_12_gram42_run0 0 0 4 7 (-108500462940775) true = box26356_12_gram42_right := by decide +kernel

private def box26356_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram42_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b195b5749174b754b783547173407140))).map Grid.toRows)
private def box26356_12_gram43_run0 : Option (Grid 12) := box26356_12_gram43_run0Rows.map Grid.ofRows
private theorem box26356_12_gram43_run0_eq : (box26356_12_gram42_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b195b5749174b754b783547173407140)) = box26356_12_gram43_run0 := by decide +kernel

private theorem box26356_12_gram43_run : box26356_12_gram42_left.bind (run row26356Orientation.signs 11 0xb781b74171b8b195b5749174b754b783547173407140) = box26356_12_gram43_run0 :=
  box26356_12_gram43_run0_eq

def box26356_12_gram43 : Tree 12 := .close 11 0xb781b74171b8b195b5749174b754b783547173407140
private theorem box26356_12_gram43_checked : box26356_12_gram43.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box26356_12_gram43_run (by decide +kernel)

private def box26356_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram42_right.bind (run row26356Orientation.signs 6 0x71b8b1959174b75454717140))).map Grid.toRows)
private def box26356_12_gram44_run0 : Option (Grid 12) := box26356_12_gram44_run0Rows.map Grid.ofRows
private theorem box26356_12_gram44_run0_eq : (box26356_12_gram42_right.bind (run row26356Orientation.signs 6 0x71b8b1959174b75454717140)) = box26356_12_gram44_run0 := by decide +kernel

private theorem box26356_12_gram44_run : box26356_12_gram42_right.bind (run row26356Orientation.signs 6 0x71b8b1959174b75454717140) = box26356_12_gram44_run0 :=
  box26356_12_gram44_run0_eq

def box26356_12_gram44 : Tree 12 := .close 6 0x71b8b1959174b75454717140
private theorem box26356_12_gram44_checked : box26356_12_gram44.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram44_run (by decide +kernel)

def box26356_12_gram42 : Tree 12 := .split 24 0xb3959164b5879674762085b998756072762085b9b1879875b38485b99875b57460728571847154717640714071307320 4 7 (-108500462940775) box26356_12_gram43 box26356_12_gram44
private theorem box26356_12_gram42_checked : box26356_12_gram42.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram42_run box26356_12_gram42_left_eq box26356_12_gram42_right_eq box26356_12_gram43_checked box26356_12_gram44_checked

def box26356_12_gram40 : Tree 12 := .split 4 0x85415497b7848471 0 7 (197215400650878) box26356_12_gram41 box26356_12_gram42
private theorem box26356_12_gram40_checked : box26356_12_gram40.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram40_run box26356_12_gram40_left_eq box26356_12_gram40_right_eq box26356_12_gram41_checked box26356_12_gram42_checked

private def box26356_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram39_right.bind (run row26356Orientation.signs 10 0xb781b74171b8b187b195b574b754915454717140))).map Grid.toRows)
private def box26356_12_gram45_run0 : Option (Grid 12) := box26356_12_gram45_run0Rows.map Grid.ofRows
private theorem box26356_12_gram45_run0_eq : (box26356_12_gram39_right.bind (run row26356Orientation.signs 10 0xb781b74171b8b187b195b574b754915454717140)) = box26356_12_gram45_run0 := by decide +kernel

private theorem box26356_12_gram45_run : box26356_12_gram39_right.bind (run row26356Orientation.signs 10 0xb781b74171b8b187b195b574b754915454717140) = box26356_12_gram45_run0 :=
  box26356_12_gram45_run0_eq

def box26356_12_gram45 : Tree 12 := .close 10 0xb781b74171b8b187b195b574b754915454717140
private theorem box26356_12_gram45_checked : box26356_12_gram45.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram45_run (by decide +kernel)

def box26356_12_gram39 : Tree 12 := .split 3 0x713073407320 4 7 (-97379342164345) box26356_12_gram40 box26356_12_gram45
private theorem box26356_12_gram39_checked : box26356_12_gram39.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram37_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram39_run box26356_12_gram39_left_eq box26356_12_gram39_right_eq box26356_12_gram40_checked box26356_12_gram45_checked

def box26356_12_gram37 : Tree 12 := .split 1 0x5497 0 7 (185840251373117) box26356_12_gram38 box26356_12_gram39
private theorem box26356_12_gram37_checked : box26356_12_gram37.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box26356_12_gram37_run box26356_12_gram37_left_eq box26356_12_gram37_right_eq box26356_12_gram38_checked box26356_12_gram39_checked

private def box26356_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_12_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497))).map Grid.toRows)
private def box26356_12_gram46_run0 : Option (Grid 12) := box26356_12_gram46_run0Rows.map Grid.ofRows
private theorem box26356_12_gram46_run0_eq : (box26356_12_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497)) = box26356_12_gram46_run0 := by decide +kernel

private theorem box26356_12_gram46_run : box26356_12_gram36_right.bind (run row26356Orientation.signs 9 0x507450415470745075405410507450415497) = box26356_12_gram46_run0 :=
  box26356_12_gram46_run0_eq

def box26356_12_gram46 : Tree 12 := .close 9 0x507450415470745075405410507450415497
private theorem box26356_12_gram46_checked : box26356_12_gram46.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box26356_12_gram46_run (by decide +kernel)

def box26356_12_gram36 : Tree 12 := .split 1 0x7320 4 7 (-75137100611486) box26356_12_gram37 box26356_12_gram46
private theorem box26356_12_gram36_checked : box26356_12_gram36.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram36_run box26356_12_gram36_left_eq box26356_12_gram36_right_eq box26356_12_gram37_checked box26356_12_gram46_checked

def box26356_12_gram32 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box26356_12_gram33 box26356_12_gram36
private theorem box26356_12_gram32_checked : box26356_12_gram32.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram32_run box26356_12_gram32_left_eq box26356_12_gram32_right_eq box26356_12_gram33_checked box26356_12_gram36_checked

def box26356_12_gram6 : Tree 12 := .split 0 0x0 4 7 (-119621583717204) box26356_12_gram7 box26356_12_gram32
private theorem box26356_12_gram6_checked : box26356_12_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_12_gram6_run box26356_12_gram6_left_eq box26356_12_gram6_right_eq box26356_12_gram7_checked box26356_12_gram32_checked

def box26356_12_gram0 : Tree 12 := .split 10 0x8043b16484b3549350938643b043904352618531 0 7 (117589355706549) box26356_12_gram1 box26356_12_gram6
private theorem box26356_12_gram0_checked : box26356_12_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_12_start = true :=
  Tree.checkToFrom_split_eq box26356_12_gram0_run box26356_12_gram0_left_eq box26356_12_gram0_right_eq box26356_12_gram1_checked box26356_12_gram6_checked

def box26356_12 : CoherenceTree 12 := .box box26356_12_gram0

theorem box26356_12_checked : box26356_12.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box26356_12_gram0)
    box26356_12_start_eq box26356_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
