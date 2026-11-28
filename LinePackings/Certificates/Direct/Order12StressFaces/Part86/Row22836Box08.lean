module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box22836_8_start : Option (Grid 12) := box22836_8_startRows.map Grid.ofRows
private theorem box22836_8_start_eq : (some (angleStart row22836Pattern row22836Cuts (208221114021707, 208590549928640))) = box22836_8_start := by decide +kernel

private def box22836_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_start.bind (run row22836Orientation.signs 16 0xa3b8b3a8215321303210a3b82153213032102153a06254814381735132512130))).map Grid.toRows)
private def box22836_8_gram0_run0 : Option (Grid 12) := box22836_8_gram0_run0Rows.map Grid.ofRows
private theorem box22836_8_gram0_run0_eq : (box22836_8_start.bind (run row22836Orientation.signs 16 0xa3b8b3a8215321303210a3b82153213032102153a06254814381735132512130)) = box22836_8_gram0_run0 := by decide +kernel

private theorem box22836_8_gram0_run : box22836_8_start.bind (run row22836Orientation.signs 16 0xa3b8b3a8215321303210a3b82153213032102153a06254814381735132512130) = box22836_8_gram0_run0 :=
  box22836_8_gram0_run0_eq

private def box22836_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram0_run0 0 0 3 4 (129444576057582) false).map Grid.toRows)
private def box22836_8_gram0_left : Option (Grid 12) := box22836_8_gram0_leftRows.map Grid.ofRows
private theorem box22836_8_gram0_left_eq : splitChild? row22836Orientation.signs box22836_8_gram0_run0 0 0 3 4 (129444576057582) false = box22836_8_gram0_left := by decide +kernel

private def box22836_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram0_run0 0 0 3 4 (129444576057582) true).map Grid.toRows)
private def box22836_8_gram0_right : Option (Grid 12) := box22836_8_gram0_rightRows.map Grid.ofRows
private theorem box22836_8_gram0_right_eq : splitChild? row22836Orientation.signs box22836_8_gram0_run0 0 0 3 4 (129444576057582) true = box22836_8_gram0_right := by decide +kernel

private def box22836_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210))).map Grid.toRows)
private def box22836_8_gram1_run0 : Option (Grid 12) := box22836_8_gram1_run0Rows.map Grid.ofRows
private theorem box22836_8_gram1_run0_eq : (box22836_8_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210)) = box22836_8_gram1_run0 := by decide +kernel

private theorem box22836_8_gram1_run : box22836_8_gram0_left.bind (run row22836Orientation.signs 9 0x215321303210215321303210215321303210) = box22836_8_gram1_run0 :=
  box22836_8_gram1_run0_eq

private def box22836_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram1_run0 0 0 3 10 (-90789704607015) false).map Grid.toRows)
private def box22836_8_gram1_left : Option (Grid 12) := box22836_8_gram1_leftRows.map Grid.ofRows
private theorem box22836_8_gram1_left_eq : splitChild? row22836Orientation.signs box22836_8_gram1_run0 0 0 3 10 (-90789704607015) false = box22836_8_gram1_left := by decide +kernel

private def box22836_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram1_run0 0 0 3 10 (-90789704607015) true).map Grid.toRows)
private def box22836_8_gram1_right : Option (Grid 12) := box22836_8_gram1_rightRows.map Grid.ofRows
private theorem box22836_8_gram1_right_eq : splitChild? row22836Orientation.signs box22836_8_gram1_run0 0 0 3 10 (-90789704607015) true = box22836_8_gram1_right := by decide +kernel

private def box22836_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532))).map Grid.toRows)
private def box22836_8_gram2_run0 : Option (Grid 12) := box22836_8_gram2_run0Rows.map Grid.ofRows
private theorem box22836_8_gram2_run0_eq : (box22836_8_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532)) = box22836_8_gram2_run0 := by decide +kernel

private theorem box22836_8_gram2_run : box22836_8_gram1_left.bind (run row22836Orientation.signs 5 0x53baa3b8b3a8a583a532) = box22836_8_gram2_run0 :=
  box22836_8_gram2_run0_eq

def box22836_8_gram2 : Tree 12 := .close 5 0x53baa3b8b3a8a583a532
private theorem box22836_8_gram2_checked : box22836_8_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram2_run (by decide +kernel)

private def box22836_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram1_right.bind (run row22836Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box22836_8_gram3_run0 : Option (Grid 12) := box22836_8_gram3_run0Rows.map Grid.ofRows
private theorem box22836_8_gram3_run0_eq : (box22836_8_gram1_right.bind (run row22836Orientation.signs 2 0x21303210)) = box22836_8_gram3_run0 := by decide +kernel

private theorem box22836_8_gram3_run : box22836_8_gram1_right.bind (run row22836Orientation.signs 2 0x21303210) = box22836_8_gram3_run0 :=
  box22836_8_gram3_run0_eq

private def box22836_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram3_run0 0 0 3 4 (92326705675926) false).map Grid.toRows)
private def box22836_8_gram3_left : Option (Grid 12) := box22836_8_gram3_leftRows.map Grid.ofRows
private theorem box22836_8_gram3_left_eq : splitChild? row22836Orientation.signs box22836_8_gram3_run0 0 0 3 4 (92326705675926) false = box22836_8_gram3_left := by decide +kernel

private def box22836_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram3_run0 0 0 3 4 (92326705675926) true).map Grid.toRows)
private def box22836_8_gram3_right : Option (Grid 12) := box22836_8_gram3_rightRows.map Grid.ofRows
private theorem box22836_8_gram3_right_eq : splitChild? row22836Orientation.signs box22836_8_gram3_run0 0 0 3 4 (92326705675926) true = box22836_8_gram3_right := by decide +kernel

private def box22836_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431))).map Grid.toRows)
private def box22836_8_gram4_run0 : Option (Grid 12) := box22836_8_gram4_run0Rows.map Grid.ofRows
private theorem box22836_8_gram4_run0_eq : (box22836_8_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431)) = box22836_8_gram4_run0 := by decide +kernel

private theorem box22836_8_gram4_run : box22836_8_gram3_left.bind (run row22836Orientation.signs 5 0x54838453854353415431) = box22836_8_gram4_run0 :=
  box22836_8_gram4_run0_eq

def box22836_8_gram4 : Tree 12 := .close 5 0x54838453854353415431
private theorem box22836_8_gram4_checked : box22836_8_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram4_run (by decide +kernel)

private def box22836_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram3_right.bind (run row22836Orientation.signs 6 0x7394976476a4649091434031))).map Grid.toRows)
private def box22836_8_gram5_run0 : Option (Grid 12) := box22836_8_gram5_run0Rows.map Grid.ofRows
private theorem box22836_8_gram5_run0_eq : (box22836_8_gram3_right.bind (run row22836Orientation.signs 6 0x7394976476a4649091434031)) = box22836_8_gram5_run0 := by decide +kernel

private theorem box22836_8_gram5_run : box22836_8_gram3_right.bind (run row22836Orientation.signs 6 0x7394976476a4649091434031) = box22836_8_gram5_run0 :=
  box22836_8_gram5_run0_eq

private def box22836_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram5_run0 0 0 3 10 (-58688933045737) false).map Grid.toRows)
private def box22836_8_gram5_left : Option (Grid 12) := box22836_8_gram5_leftRows.map Grid.ofRows
private theorem box22836_8_gram5_left_eq : splitChild? row22836Orientation.signs box22836_8_gram5_run0 0 0 3 10 (-58688933045737) false = box22836_8_gram5_left := by decide +kernel

private def box22836_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram5_run0 0 0 3 10 (-58688933045737) true).map Grid.toRows)
private def box22836_8_gram5_right : Option (Grid 12) := box22836_8_gram5_rightRows.map Grid.ofRows
private theorem box22836_8_gram5_right_eq : splitChild? row22836Orientation.signs box22836_8_gram5_run0 0 0 3 10 (-58688933045737) true = box22836_8_gram5_right := by decide +kernel

private def box22836_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram5_left.bind (run row22836Orientation.signs 11 0x90747052703297315031502153a873a5a5b375b3b3a8))).map Grid.toRows)
private def box22836_8_gram6_run0 : Option (Grid 12) := box22836_8_gram6_run0Rows.map Grid.ofRows
private theorem box22836_8_gram6_run0_eq : (box22836_8_gram5_left.bind (run row22836Orientation.signs 11 0x90747052703297315031502153a873a5a5b375b3b3a8)) = box22836_8_gram6_run0 := by decide +kernel

private theorem box22836_8_gram6_run : box22836_8_gram5_left.bind (run row22836Orientation.signs 11 0x90747052703297315031502153a873a5a5b375b3b3a8) = box22836_8_gram6_run0 :=
  box22836_8_gram6_run0_eq

def box22836_8_gram6 : Tree 12 := .close 11 0x90747052703297315031502153a873a5a5b375b3b3a8
private theorem box22836_8_gram6_checked : box22836_8_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram6_run (by decide +kernel)

private def box22836_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8))).map Grid.toRows)
private def box22836_8_gram7_run0 : Option (Grid 12) := box22836_8_gram7_run0Rows.map Grid.ofRows
private theorem box22836_8_gram7_run0_eq : (box22836_8_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8)) = box22836_8_gram7_run0 := by decide +kernel

private theorem box22836_8_gram7_run : box22836_8_gram5_right.bind (run row22836Orientation.signs 2 0x63a9b3a8) = box22836_8_gram7_run0 :=
  box22836_8_gram7_run0_eq

private def box22836_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram7_run0 0 0 3 4 (110885640866754) false).map Grid.toRows)
private def box22836_8_gram7_left : Option (Grid 12) := box22836_8_gram7_leftRows.map Grid.ofRows
private theorem box22836_8_gram7_left_eq : splitChild? row22836Orientation.signs box22836_8_gram7_run0 0 0 3 4 (110885640866754) false = box22836_8_gram7_left := by decide +kernel

private def box22836_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram7_run0 0 0 3 4 (110885640866754) true).map Grid.toRows)
private def box22836_8_gram7_right : Option (Grid 12) := box22836_8_gram7_rightRows.map Grid.ofRows
private theorem box22836_8_gram7_right_eq : splitChild? row22836Orientation.signs box22836_8_gram7_run0 0 0 3 4 (110885640866754) true = box22836_8_gram7_right := by decide +kernel

private def box22836_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram7_left.bind (run row22836Orientation.signs 3 0x63a464a36340))).map Grid.toRows)
private def box22836_8_gram8_run0 : Option (Grid 12) := box22836_8_gram8_run0Rows.map Grid.ofRows
private theorem box22836_8_gram8_run0_eq : (box22836_8_gram7_left.bind (run row22836Orientation.signs 3 0x63a464a36340)) = box22836_8_gram8_run0 := by decide +kernel

private theorem box22836_8_gram8_run : box22836_8_gram7_left.bind (run row22836Orientation.signs 3 0x63a464a36340) = box22836_8_gram8_run0 :=
  box22836_8_gram8_run0_eq

def box22836_8_gram8 : Tree 12 := .close 3 0x63a464a36340
private theorem box22836_8_gram8_checked : box22836_8_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram8_run (by decide +kernel)

private def box22836_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram7_right.bind (run row22836Orientation.signs 32 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a4719470949764736464a3a273a6437532537142316340324021303210a3b842a7b37576a47194976464a3a2732153753253716490634076a473a4739464a391439043423140316340))).map Grid.toRows)
private def box22836_8_gram9_run0 : Option (Grid 12) := box22836_8_gram9_run0Rows.map Grid.ofRows
private theorem box22836_8_gram9_run0_eq : (box22836_8_gram7_right.bind (run row22836Orientation.signs 32 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a4719470949764736464a3a273a6437532537142316340324021303210a3b842a7b37576a47194976464a3a2732153753253716490634076a473a4739464a391439043423140316340)) = box22836_8_gram9_run0 := by decide +kernel

private def box22836_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram9_run0.bind (run row22836Orientation.signs 28 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a47194709497647364))).map Grid.toRows)
private def box22836_8_gram9_run32 : Option (Grid 12) := box22836_8_gram9_run32Rows.map Grid.ofRows
private theorem box22836_8_gram9_run32_eq : (box22836_8_gram9_run0.bind (run row22836Orientation.signs 28 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a47194709497647364)) = box22836_8_gram9_run32 := by decide +kernel

private theorem box22836_8_gram9_run : box22836_8_gram7_right.bind (run row22836Orientation.signs 60 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a4719470949764736464a3a273a6437532537142316340324021303210a3b842a7b37576a47194976464a3a2732153753253716490634076a473a4739464a391439043423140316340) = box22836_8_gram9_run32 :=
  run_from_eq row22836Orientation.signs 32 28 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a4719470949764736464a3a273a6437532537142316340324021303210a3b842a7b37576a47194976464a3a2732153753253716490634076a473a4739464a391439043423140316340 box22836_8_gram9_run0_eq (box22836_8_gram9_run32_eq)

def box22836_8_gram9 : Tree 12 := .close 60 0x63a4a6b36490a3b8b3a8b37573a463a4736464a3a64360436072753253716340324063a9a3b8b3a842a6b37576a473a4719470949764736464a3a273a6437532537142316340324021303210a3b842a7b37576a47194976464a3a2732153753253716490634076a473a4739464a391439043423140316340
private theorem box22836_8_gram9_checked : box22836_8_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box22836_8_gram9_run (by decide +kernel)

def box22836_8_gram7 : Tree 12 := .split 2 0x63a9b3a8 3 4 (110885640866754) box22836_8_gram8 box22836_8_gram9
private theorem box22836_8_gram7_checked : box22836_8_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram7_run box22836_8_gram7_left_eq box22836_8_gram7_right_eq box22836_8_gram8_checked box22836_8_gram9_checked

def box22836_8_gram5 : Tree 12 := .split 6 0x7394976476a4649091434031 3 10 (-58688933045737) box22836_8_gram6 box22836_8_gram7
private theorem box22836_8_gram5_checked : box22836_8_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram5_run box22836_8_gram5_left_eq box22836_8_gram5_right_eq box22836_8_gram6_checked box22836_8_gram7_checked

def box22836_8_gram3 : Tree 12 := .split 2 0x21303210 3 4 (92326705675926) box22836_8_gram4 box22836_8_gram5
private theorem box22836_8_gram3_checked : box22836_8_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram3_run box22836_8_gram3_left_eq box22836_8_gram3_right_eq box22836_8_gram4_checked box22836_8_gram5_checked

def box22836_8_gram1 : Tree 12 := .split 9 0x215321303210215321303210215321303210 3 10 (-90789704607015) box22836_8_gram2 box22836_8_gram3
private theorem box22836_8_gram1_checked : box22836_8_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_8_gram1_run box22836_8_gram1_left_eq box22836_8_gram1_right_eq box22836_8_gram2_checked box22836_8_gram3_checked

private def box22836_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram0_right.bind (run row22836Orientation.signs 19 0x213032102153423121303210215321303210215321303210215321303210a394215321303210))).map Grid.toRows)
private def box22836_8_gram10_run0 : Option (Grid 12) := box22836_8_gram10_run0Rows.map Grid.ofRows
private theorem box22836_8_gram10_run0_eq : (box22836_8_gram0_right.bind (run row22836Orientation.signs 19 0x213032102153423121303210215321303210215321303210215321303210a394215321303210)) = box22836_8_gram10_run0 := by decide +kernel

private theorem box22836_8_gram10_run : box22836_8_gram0_right.bind (run row22836Orientation.signs 19 0x213032102153423121303210215321303210215321303210215321303210a394215321303210) = box22836_8_gram10_run0 :=
  box22836_8_gram10_run0_eq

private def box22836_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram10_run0 0 0 3 10 (-71985503187296) false).map Grid.toRows)
private def box22836_8_gram10_left : Option (Grid 12) := box22836_8_gram10_leftRows.map Grid.ofRows
private theorem box22836_8_gram10_left_eq : splitChild? row22836Orientation.signs box22836_8_gram10_run0 0 0 3 10 (-71985503187296) false = box22836_8_gram10_left := by decide +kernel

private def box22836_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram10_run0 0 0 3 10 (-71985503187296) true).map Grid.toRows)
private def box22836_8_gram10_right : Option (Grid 12) := box22836_8_gram10_rightRows.map Grid.ofRows
private theorem box22836_8_gram10_right_eq : splitChild? row22836Orientation.signs box22836_8_gram10_run0 0 0 3 10 (-71985503187296) true = box22836_8_gram10_right := by decide +kernel

private def box22836_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143bab3a842a7a274a243))).map Grid.toRows)
private def box22836_8_gram11_run0 : Option (Grid 12) := box22836_8_gram11_run0Rows.map Grid.ofRows
private theorem box22836_8_gram11_run0_eq : (box22836_8_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143bab3a842a7a274a243)) = box22836_8_gram11_run0 := by decide +kernel

private theorem box22836_8_gram11_run : box22836_8_gram10_left.bind (run row22836Orientation.signs 9 0xa274a2b3b253423143bab3a842a7a274a243) = box22836_8_gram11_run0 :=
  box22836_8_gram11_run0_eq

def box22836_8_gram11 : Tree 12 := .close 9 0xa274a2b3b253423143bab3a842a7a274a243
private theorem box22836_8_gram11_checked : box22836_8_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram11_run (by decide +kernel)

private def box22836_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram10_right.bind (run row22836Orientation.signs 1 0xa274))).map Grid.toRows)
private def box22836_8_gram12_run0 : Option (Grid 12) := box22836_8_gram12_run0Rows.map Grid.ofRows
private theorem box22836_8_gram12_run0_eq : (box22836_8_gram10_right.bind (run row22836Orientation.signs 1 0xa274)) = box22836_8_gram12_run0 := by decide +kernel

private theorem box22836_8_gram12_run : box22836_8_gram10_right.bind (run row22836Orientation.signs 1 0xa274) = box22836_8_gram12_run0 :=
  box22836_8_gram12_run0_eq

private def box22836_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram12_run0 0 0 3 4 (166562446439238) false).map Grid.toRows)
private def box22836_8_gram12_left : Option (Grid 12) := box22836_8_gram12_leftRows.map Grid.ofRows
private theorem box22836_8_gram12_left_eq : splitChild? row22836Orientation.signs box22836_8_gram12_run0 0 0 3 4 (166562446439238) false = box22836_8_gram12_left := by decide +kernel

private def box22836_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram12_run0 0 0 3 4 (166562446439238) true).map Grid.toRows)
private def box22836_8_gram12_right : Option (Grid 12) := box22836_8_gram12_rightRows.map Grid.ofRows
private theorem box22836_8_gram12_right_eq : splitChild? row22836Orientation.signs box22836_8_gram12_run0 0 0 3 4 (166562446439238) true = box22836_8_gram12_right := by decide +kernel

private def box22836_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram12_left.bind (run row22836Orientation.signs 5 0x42a7a27442a7a2744231))).map Grid.toRows)
private def box22836_8_gram13_run0 : Option (Grid 12) := box22836_8_gram13_run0Rows.map Grid.ofRows
private theorem box22836_8_gram13_run0_eq : (box22836_8_gram12_left.bind (run row22836Orientation.signs 5 0x42a7a27442a7a2744231)) = box22836_8_gram13_run0 := by decide +kernel

private theorem box22836_8_gram13_run : box22836_8_gram12_left.bind (run row22836Orientation.signs 5 0x42a7a27442a7a2744231) = box22836_8_gram13_run0 :=
  box22836_8_gram13_run0_eq

private def box22836_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram13_run0 0 0 3 10 (-49286832335877) false).map Grid.toRows)
private def box22836_8_gram13_left : Option (Grid 12) := box22836_8_gram13_leftRows.map Grid.ofRows
private theorem box22836_8_gram13_left_eq : splitChild? row22836Orientation.signs box22836_8_gram13_run0 0 0 3 10 (-49286832335877) false = box22836_8_gram13_left := by decide +kernel

private def box22836_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram13_run0 0 0 3 10 (-49286832335877) true).map Grid.toRows)
private def box22836_8_gram13_right : Option (Grid 12) := box22836_8_gram13_rightRows.map Grid.ofRows
private theorem box22836_8_gram13_right_eq : splitChild? row22836Orientation.signs box22836_8_gram13_run0 0 0 3 10 (-49286832335877) true = box22836_8_gram13_right := by decide +kernel

private def box22836_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram13_left.bind (run row22836Orientation.signs 7 0x32a5a274a5b3b3a842a7a274a532))).map Grid.toRows)
private def box22836_8_gram14_run0 : Option (Grid 12) := box22836_8_gram14_run0Rows.map Grid.ofRows
private theorem box22836_8_gram14_run0_eq : (box22836_8_gram13_left.bind (run row22836Orientation.signs 7 0x32a5a274a5b3b3a842a7a274a532)) = box22836_8_gram14_run0 := by decide +kernel

private theorem box22836_8_gram14_run : box22836_8_gram13_left.bind (run row22836Orientation.signs 7 0x32a5a274a5b3b3a842a7a274a532) = box22836_8_gram14_run0 :=
  box22836_8_gram14_run0_eq

def box22836_8_gram14 : Tree 12 := .close 7 0x32a5a274a5b3b3a842a7a274a532
private theorem box22836_8_gram14_checked : box22836_8_gram14.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram14_run (by decide +kernel)

private def box22836_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram13_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274))).map Grid.toRows)
private def box22836_8_gram15_run0 : Option (Grid 12) := box22836_8_gram15_run0Rows.map Grid.ofRows
private theorem box22836_8_gram15_run0_eq : (box22836_8_gram13_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274)) = box22836_8_gram15_run0 := by decide +kernel

private theorem box22836_8_gram15_run : box22836_8_gram13_right.bind (run row22836Orientation.signs 6 0x42a7a27463a9b3a842a7a274) = box22836_8_gram15_run0 :=
  box22836_8_gram15_run0_eq

private def box22836_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram15_run0 0 0 3 4 (148003511248410) false).map Grid.toRows)
private def box22836_8_gram15_left : Option (Grid 12) := box22836_8_gram15_leftRows.map Grid.ofRows
private theorem box22836_8_gram15_left_eq : splitChild? row22836Orientation.signs box22836_8_gram15_run0 0 0 3 4 (148003511248410) false = box22836_8_gram15_left := by decide +kernel

private def box22836_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_8_gram15_run0 0 0 3 4 (148003511248410) true).map Grid.toRows)
private def box22836_8_gram15_right : Option (Grid 12) := box22836_8_gram15_rightRows.map Grid.ofRows
private theorem box22836_8_gram15_right_eq : splitChild? row22836Orientation.signs box22836_8_gram15_run0 0 0 3 4 (148003511248410) true = box22836_8_gram15_right := by decide +kernel

private def box22836_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram15_left.bind (run row22836Orientation.signs 32 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a5327532423192403240213092a642a6a274736442313240213042a7a27442313240213042a7a27442313240213042a7a274324042a773a4739497646340a23076a4a0646543649090434031))).map Grid.toRows)
private def box22836_8_gram16_run0 : Option (Grid 12) := box22836_8_gram16_run0Rows.map Grid.ofRows
private theorem box22836_8_gram16_run0_eq : (box22836_8_gram15_left.bind (run row22836Orientation.signs 32 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a5327532423192403240213092a642a6a274736442313240213042a7a27442313240213042a7a27442313240213042a7a274324042a773a4739497646340a23076a4a0646543649090434031)) = box22836_8_gram16_run0 := by decide +kernel

private def box22836_8_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram16_run0.bind (run row22836Orientation.signs 19 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a53275324231924032402130))).map Grid.toRows)
private def box22836_8_gram16_run32 : Option (Grid 12) := box22836_8_gram16_run32Rows.map Grid.ofRows
private theorem box22836_8_gram16_run32_eq : (box22836_8_gram16_run0.bind (run row22836Orientation.signs 19 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a53275324231924032402130)) = box22836_8_gram16_run32 := by decide +kernel

private theorem box22836_8_gram16_run : box22836_8_gram15_left.bind (run row22836Orientation.signs 51 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a5327532423192403240213092a642a6a274736442313240213042a7a27442313240213042a7a27442313240213042a7a274324042a773a4739497646340a23076a4a0646543649090434031) = box22836_8_gram16_run32 :=
  run_from_eq row22836Orientation.signs 32 19 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a5327532423192403240213092a642a6a274736442313240213042a7a27442313240213042a7a27442313240213042a7a274324042a773a4739497646340a23076a4a0646543649090434031 box22836_8_gram16_run0_eq (box22836_8_gram16_run32_eq)

def box22836_8_gram16 : Tree 12 := .close 51 0x53bab3a8a3b6b3757394a6747364a5b364a29762635297427642a5327532423192403240213092a642a6a274736442313240213042a7a27442313240213042a7a27442313240213042a7a274324042a773a4739497646340a23076a4a0646543649090434031
private theorem box22836_8_gram16_checked : box22836_8_gram16.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box22836_8_gram16_run (by decide +kernel)

private def box22836_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram15_right.bind (run row22836Orientation.signs 32 0xb3a6b37573946394a67497646472635276427532423164903240213042a776a4a274a26464726072423132402130732042a776a473947094a27497642153654364724231324042a776a4a274649042a7a274904342314031))).map Grid.toRows)
private def box22836_8_gram17_run0 : Option (Grid 12) := box22836_8_gram17_run0Rows.map Grid.ofRows
private theorem box22836_8_gram17_run0_eq : (box22836_8_gram15_right.bind (run row22836Orientation.signs 32 0xb3a6b37573946394a67497646472635276427532423164903240213042a776a4a274a26464726072423132402130732042a776a473947094a27497642153654364724231324042a776a4a274649042a7a274904342314031)) = box22836_8_gram17_run0 := by decide +kernel

private def box22836_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram17_run0.bind (run row22836Orientation.signs 12 0xb3a6b37573946394a6749764647263527642753242316490))).map Grid.toRows)
private def box22836_8_gram17_run32 : Option (Grid 12) := box22836_8_gram17_run32Rows.map Grid.ofRows
private theorem box22836_8_gram17_run32_eq : (box22836_8_gram17_run0.bind (run row22836Orientation.signs 12 0xb3a6b37573946394a6749764647263527642753242316490)) = box22836_8_gram17_run32 := by decide +kernel

private theorem box22836_8_gram17_run : box22836_8_gram15_right.bind (run row22836Orientation.signs 44 0xb3a6b37573946394a67497646472635276427532423164903240213042a776a4a274a26464726072423132402130732042a776a473947094a27497642153654364724231324042a776a4a274649042a7a274904342314031) = box22836_8_gram17_run32 :=
  run_from_eq row22836Orientation.signs 32 12 0xb3a6b37573946394a67497646472635276427532423164903240213042a776a4a274a26464726072423132402130732042a776a473947094a27497642153654364724231324042a776a4a274649042a7a274904342314031 box22836_8_gram17_run0_eq (box22836_8_gram17_run32_eq)

def box22836_8_gram17 : Tree 12 := .close 44 0xb3a6b37573946394a67497646472635276427532423164903240213042a776a4a274a26464726072423132402130732042a776a473947094a27497642153654364724231324042a776a4a274649042a7a274904342314031
private theorem box22836_8_gram17_checked : box22836_8_gram17.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box22836_8_gram17_run (by decide +kernel)

def box22836_8_gram15 : Tree 12 := .split 6 0x42a7a27463a9b3a842a7a274 3 4 (148003511248410) box22836_8_gram16 box22836_8_gram17
private theorem box22836_8_gram15_checked : box22836_8_gram15.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram15_run box22836_8_gram15_left_eq box22836_8_gram15_right_eq box22836_8_gram16_checked box22836_8_gram17_checked

def box22836_8_gram13 : Tree 12 := .split 5 0x42a7a27442a7a2744231 3 10 (-49286832335877) box22836_8_gram14 box22836_8_gram15
private theorem box22836_8_gram13_checked : box22836_8_gram13.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box22836_8_gram13_run box22836_8_gram13_left_eq box22836_8_gram13_right_eq box22836_8_gram14_checked box22836_8_gram15_checked

private def box22836_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram12_right.bind (run row22836Orientation.signs 32 0x7042703232414231403143212130321042a773a4739470942184a27443819731843182408230813042a7a274a24380434231403142a7a2749183a2739843914343818431813042a773a4a394a24380434031))).map Grid.toRows)
private def box22836_8_gram18_run0 : Option (Grid 12) := box22836_8_gram18_run0Rows.map Grid.ofRows
private theorem box22836_8_gram18_run0_eq : (box22836_8_gram12_right.bind (run row22836Orientation.signs 32 0x7042703232414231403143212130321042a773a4739470942184a27443819731843182408230813042a7a274a24380434231403142a7a2749183a2739843914343818431813042a773a4a394a24380434031)) = box22836_8_gram18_run0 := by decide +kernel

private def box22836_8_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_8_gram18_run0.bind (run row22836Orientation.signs 9 0x7042703232414231403143212130321042a7))).map Grid.toRows)
private def box22836_8_gram18_run32 : Option (Grid 12) := box22836_8_gram18_run32Rows.map Grid.ofRows
private theorem box22836_8_gram18_run32_eq : (box22836_8_gram18_run0.bind (run row22836Orientation.signs 9 0x7042703232414231403143212130321042a7)) = box22836_8_gram18_run32 := by decide +kernel

private theorem box22836_8_gram18_run : box22836_8_gram12_right.bind (run row22836Orientation.signs 41 0x7042703232414231403143212130321042a773a4739470942184a27443819731843182408230813042a7a274a24380434231403142a7a2749183a2739843914343818431813042a773a4a394a24380434031) = box22836_8_gram18_run32 :=
  run_from_eq row22836Orientation.signs 32 9 0x7042703232414231403143212130321042a773a4739470942184a27443819731843182408230813042a7a274a24380434231403142a7a2749183a2739843914343818431813042a773a4a394a24380434031 box22836_8_gram18_run0_eq (box22836_8_gram18_run32_eq)

def box22836_8_gram18 : Tree 12 := .close 41 0x7042703232414231403143212130321042a773a4739470942184a27443819731843182408230813042a7a274a24380434231403142a7a2749183a2739843914343818431813042a773a4a394a24380434031
private theorem box22836_8_gram18_checked : box22836_8_gram18.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box22836_8_gram18_run (by decide +kernel)

def box22836_8_gram12 : Tree 12 := .split 1 0xa274 3 4 (166562446439238) box22836_8_gram13 box22836_8_gram18
private theorem box22836_8_gram12_checked : box22836_8_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram12_run box22836_8_gram12_left_eq box22836_8_gram12_right_eq box22836_8_gram13_checked box22836_8_gram18_checked

def box22836_8_gram10 : Tree 12 := .split 19 0x213032102153423121303210215321303210215321303210215321303210a394215321303210 3 10 (-71985503187296) box22836_8_gram11 box22836_8_gram12
private theorem box22836_8_gram10_checked : box22836_8_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_8_gram10_run box22836_8_gram10_left_eq box22836_8_gram10_right_eq box22836_8_gram11_checked box22836_8_gram12_checked

def box22836_8_gram0 : Tree 12 := .split 16 0xa3b8b3a8215321303210a3b82153213032102153a06254814381735132512130 3 4 (129444576057582) box22836_8_gram1 box22836_8_gram10
private theorem box22836_8_gram0_checked : box22836_8_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_8_start = true :=
  Tree.checkToFrom_split_eq box22836_8_gram0_run box22836_8_gram0_left_eq box22836_8_gram0_right_eq box22836_8_gram1_checked box22836_8_gram10_checked

def box22836_8 : CoherenceTree 12 := .box box22836_8_gram0

theorem box22836_8_checked : box22836_8.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box22836_8_gram0)
    box22836_8_start_eq box22836_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
