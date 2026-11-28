module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30308_13_start : Option (Grid 12) := box30308_13_startRows.map Grid.ofRows
private theorem box30308_13_start_eq : (some (angleStart row30308Pattern row30308Cuts (208590549928640, 208959985835573))) = box30308_13_start := by decide +kernel

private def box30308_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_start.bind (run row30308Orientation.signs 4 0xba7691a487536572))).map Grid.toRows)
private def box30308_13_gram0_run0 : Option (Grid 12) := box30308_13_gram0_run0Rows.map Grid.ofRows
private theorem box30308_13_gram0_run0_eq : (box30308_13_start.bind (run row30308Orientation.signs 4 0xba7691a487536572)) = box30308_13_gram0_run0 := by decide +kernel

private theorem box30308_13_gram0_run : box30308_13_start.bind (run row30308Orientation.signs 4 0xba7691a487536572) = box30308_13_gram0_run0 :=
  box30308_13_gram0_run0_eq

private def box30308_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram0_run0 0 0 7 11 (113807947509048) false).map Grid.toRows)
private def box30308_13_gram0_left : Option (Grid 12) := box30308_13_gram0_leftRows.map Grid.ofRows
private theorem box30308_13_gram0_left_eq : splitChild? row30308Orientation.signs box30308_13_gram0_run0 0 0 7 11 (113807947509048) false = box30308_13_gram0_left := by decide +kernel

private def box30308_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram0_run0 0 0 7 11 (113807947509048) true).map Grid.toRows)
private def box30308_13_gram0_right : Option (Grid 12) := box30308_13_gram0_rightRows.map Grid.ofRows
private theorem box30308_13_gram0_right_eq : splitChild? row30308Orientation.signs box30308_13_gram0_run0 0 0 7 11 (113807947509048) true = box30308_13_gram0_right := by decide +kernel

private theorem box30308_13_gram1_run : box30308_13_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_13_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_13_gram0_left

private def box30308_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram0_left 0 0 10 11 (117210918677219) false).map Grid.toRows)
private def box30308_13_gram1_left : Option (Grid 12) := box30308_13_gram1_leftRows.map Grid.ofRows
private theorem box30308_13_gram1_left_eq : splitChild? row30308Orientation.signs box30308_13_gram0_left 0 0 10 11 (117210918677219) false = box30308_13_gram1_left := by decide +kernel

private def box30308_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram0_left 0 0 10 11 (117210918677219) true).map Grid.toRows)
private def box30308_13_gram1_right : Option (Grid 12) := box30308_13_gram1_rightRows.map Grid.ofRows
private theorem box30308_13_gram1_right_eq : splitChild? row30308Orientation.signs box30308_13_gram0_left 0 0 10 11 (117210918677219) true = box30308_13_gram1_right := by decide +kernel

private def box30308_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_13_gram2_run0 : Option (Grid 12) := box30308_13_gram2_run0Rows.map Grid.ofRows
private theorem box30308_13_gram2_run0_eq : (box30308_13_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_13_gram2_run0 := by decide +kernel

private theorem box30308_13_gram2_run : box30308_13_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_13_gram2_run0 :=
  box30308_13_gram2_run0_eq

private def box30308_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram2_run0 0 0 7 11 (70745119805688) false).map Grid.toRows)
private def box30308_13_gram2_left : Option (Grid 12) := box30308_13_gram2_leftRows.map Grid.ofRows
private theorem box30308_13_gram2_left_eq : splitChild? row30308Orientation.signs box30308_13_gram2_run0 0 0 7 11 (70745119805688) false = box30308_13_gram2_left := by decide +kernel

private def box30308_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram2_run0 0 0 7 11 (70745119805688) true).map Grid.toRows)
private def box30308_13_gram2_right : Option (Grid 12) := box30308_13_gram2_rightRows.map Grid.ofRows
private theorem box30308_13_gram2_right_eq : splitChild? row30308Orientation.signs box30308_13_gram2_run0 0 0 7 11 (70745119805688) true = box30308_13_gram2_right := by decide +kernel

private def box30308_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276))).map Grid.toRows)
private def box30308_13_gram3_run0 : Option (Grid 12) := box30308_13_gram3_run0Rows.map Grid.ofRows
private theorem box30308_13_gram3_run0_eq : (box30308_13_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276)) = box30308_13_gram3_run0 := by decide +kernel

private theorem box30308_13_gram3_run : box30308_13_gram2_left.bind (run row30308Orientation.signs 2 0xa2b6b276) = box30308_13_gram3_run0 :=
  box30308_13_gram3_run0_eq

private def box30308_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram3_run0 0 0 10 11 (74447340409643) false).map Grid.toRows)
private def box30308_13_gram3_left : Option (Grid 12) := box30308_13_gram3_leftRows.map Grid.ofRows
private theorem box30308_13_gram3_left_eq : splitChild? row30308Orientation.signs box30308_13_gram3_run0 0 0 10 11 (74447340409643) false = box30308_13_gram3_left := by decide +kernel

private def box30308_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram3_run0 0 0 10 11 (74447340409643) true).map Grid.toRows)
private def box30308_13_gram3_right : Option (Grid 12) := box30308_13_gram3_rightRows.map Grid.ofRows
private theorem box30308_13_gram3_right_eq : splitChild? row30308Orientation.signs box30308_13_gram3_run0 0 0 10 11 (74447340409643) true = box30308_13_gram3_right := by decide +kernel

private def box30308_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7))).map Grid.toRows)
private def box30308_13_gram4_run0 : Option (Grid 12) := box30308_13_gram4_run0Rows.map Grid.ofRows
private theorem box30308_13_gram4_run0_eq : (box30308_13_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7)) = box30308_13_gram4_run0 := by decide +kernel

private theorem box30308_13_gram4_run : box30308_13_gram3_left.bind (run row30308Orientation.signs 4 0x43ba43b9b4a9a3b7) = box30308_13_gram4_run0 :=
  box30308_13_gram4_run0_eq

def box30308_13_gram4 : Tree 12 := .close 4 0x43ba43b9b4a9a3b7
private theorem box30308_13_gram4_checked : box30308_13_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram4_run (by decide +kernel)

private def box30308_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_13_gram5_run0 : Option (Grid 12) := box30308_13_gram5_run0Rows.map Grid.ofRows
private theorem box30308_13_gram5_run0_eq : (box30308_13_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_13_gram5_run0 := by decide +kernel

private theorem box30308_13_gram5_run : box30308_13_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_13_gram5_run0 :=
  box30308_13_gram5_run0_eq

private def box30308_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram5_run0 0 0 7 11 (49213705954008) false).map Grid.toRows)
private def box30308_13_gram5_left : Option (Grid 12) := box30308_13_gram5_leftRows.map Grid.ofRows
private theorem box30308_13_gram5_left_eq : splitChild? row30308Orientation.signs box30308_13_gram5_run0 0 0 7 11 (49213705954008) false = box30308_13_gram5_left := by decide +kernel

private def box30308_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram5_run0 0 0 7 11 (49213705954008) true).map Grid.toRows)
private def box30308_13_gram5_right : Option (Grid 12) := box30308_13_gram5_rightRows.map Grid.ofRows
private theorem box30308_13_gram5_right_eq : splitChild? row30308Orientation.signs box30308_13_gram5_run0 0 0 7 11 (49213705954008) true = box30308_13_gram5_right := by decide +kernel

private def box30308_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram5_left.bind (run row30308Orientation.signs 15 0xb175b1a3b17371b231b221303120321031ba21baa3b7a2b732b7b5a7b276))).map Grid.toRows)
private def box30308_13_gram6_run0 : Option (Grid 12) := box30308_13_gram6_run0Rows.map Grid.ofRows
private theorem box30308_13_gram6_run0_eq : (box30308_13_gram5_left.bind (run row30308Orientation.signs 15 0xb175b1a3b17371b231b221303120321031ba21baa3b7a2b732b7b5a7b276)) = box30308_13_gram6_run0 := by decide +kernel

private theorem box30308_13_gram6_run : box30308_13_gram5_left.bind (run row30308Orientation.signs 15 0xb175b1a3b17371b231b221303120321031ba21baa3b7a2b732b7b5a7b276) = box30308_13_gram6_run0 :=
  box30308_13_gram6_run0_eq

def box30308_13_gram6 : Tree 12 := .close 15 0xb175b1a3b17371b231b221303120321031ba21baa3b7a2b732b7b5a7b276
private theorem box30308_13_gram6_checked : box30308_13_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram6_run (by decide +kernel)

private def box30308_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram5_right.bind (run row30308Orientation.signs 6 0xb597a397957374b9a3b793b7))).map Grid.toRows)
private def box30308_13_gram7_run0 : Option (Grid 12) := box30308_13_gram7_run0Rows.map Grid.ofRows
private theorem box30308_13_gram7_run0_eq : (box30308_13_gram5_right.bind (run row30308Orientation.signs 6 0xb597a397957374b9a3b793b7)) = box30308_13_gram7_run0 := by decide +kernel

private theorem box30308_13_gram7_run : box30308_13_gram5_right.bind (run row30308Orientation.signs 6 0xb597a397957374b9a3b793b7) = box30308_13_gram7_run0 :=
  box30308_13_gram7_run0_eq

private def box30308_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram7_run0 0 0 10 11 (95829129543431) false).map Grid.toRows)
private def box30308_13_gram7_left : Option (Grid 12) := box30308_13_gram7_leftRows.map Grid.ofRows
private theorem box30308_13_gram7_left_eq : splitChild? row30308Orientation.signs box30308_13_gram7_run0 0 0 10 11 (95829129543431) false = box30308_13_gram7_left := by decide +kernel

private def box30308_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram7_run0 0 0 10 11 (95829129543431) true).map Grid.toRows)
private def box30308_13_gram7_right : Option (Grid 12) := box30308_13_gram7_rightRows.map Grid.ofRows
private theorem box30308_13_gram7_right_eq : splitChild? row30308Orientation.signs box30308_13_gram7_run0 0 0 10 11 (95829129543431) true = box30308_13_gram7_right := by decide +kernel

private def box30308_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7))).map Grid.toRows)
private def box30308_13_gram8_run0 : Option (Grid 12) := box30308_13_gram8_run0Rows.map Grid.ofRows
private theorem box30308_13_gram8_run0_eq : (box30308_13_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7)) = box30308_13_gram8_run0 := by decide +kernel

private theorem box30308_13_gram8_run : box30308_13_gram7_left.bind (run row30308Orientation.signs 1 0xb5a7) = box30308_13_gram8_run0 :=
  box30308_13_gram8_run0_eq

def box30308_13_gram8 : Tree 12 := .close 1 0xb5a7
private theorem box30308_13_gram8_checked : box30308_13_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram8_run (by decide +kernel)

private def box30308_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram7_right.bind (run row30308Orientation.signs 32 0x916491636152653264a164713120321061b721b731a76197b27671b5b1a5615265ba65b7b5a7b573b3a853a7a39763a8a3b793b721ba64b8b3a896b7a3b786ba76bab3a8a2b7))).map Grid.toRows)
private def box30308_13_gram9_run0 : Option (Grid 12) := box30308_13_gram9_run0Rows.map Grid.ofRows
private theorem box30308_13_gram9_run0_eq : (box30308_13_gram7_right.bind (run row30308Orientation.signs 32 0x916491636152653264a164713120321061b721b731a76197b27671b5b1a5615265ba65b7b5a7b573b3a853a7a39763a8a3b793b721ba64b8b3a896b7a3b786ba76bab3a8a2b7)) = box30308_13_gram9_run0 := by decide +kernel

private def box30308_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram9_run0.bind (run row30308Orientation.signs 3 0x916491636152))).map Grid.toRows)
private def box30308_13_gram9_run32 : Option (Grid 12) := box30308_13_gram9_run32Rows.map Grid.ofRows
private theorem box30308_13_gram9_run32_eq : (box30308_13_gram9_run0.bind (run row30308Orientation.signs 3 0x916491636152)) = box30308_13_gram9_run32 := by decide +kernel

private theorem box30308_13_gram9_run : box30308_13_gram7_right.bind (run row30308Orientation.signs 35 0x916491636152653264a164713120321061b721b731a76197b27671b5b1a5615265ba65b7b5a7b573b3a853a7a39763a8a3b793b721ba64b8b3a896b7a3b786ba76bab3a8a2b7) = box30308_13_gram9_run32 :=
  run_from_eq row30308Orientation.signs 32 3 0x916491636152653264a164713120321061b721b731a76197b27671b5b1a5615265ba65b7b5a7b573b3a853a7a39763a8a3b793b721ba64b8b3a896b7a3b786ba76bab3a8a2b7 box30308_13_gram9_run0_eq (box30308_13_gram9_run32_eq)

def box30308_13_gram9 : Tree 12 := .close 35 0x916491636152653264a164713120321061b721b731a76197b27671b5b1a5615265ba65b7b5a7b573b3a853a7a39763a8a3b793b721ba64b8b3a896b7a3b786ba76bab3a8a2b7
private theorem box30308_13_gram9_checked : box30308_13_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram9_run (by decide +kernel)

def box30308_13_gram7 : Tree 12 := .split 6 0xb597a397957374b9a3b793b7 10 11 (95829129543431) box30308_13_gram8 box30308_13_gram9
private theorem box30308_13_gram7_checked : box30308_13_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram7_run box30308_13_gram7_left_eq box30308_13_gram7_right_eq box30308_13_gram8_checked box30308_13_gram9_checked

def box30308_13_gram5 : Tree 12 := .split 1 0xb5a6 7 11 (49213705954008) box30308_13_gram6 box30308_13_gram7
private theorem box30308_13_gram5_checked : box30308_13_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram5_run box30308_13_gram5_left_eq box30308_13_gram5_right_eq box30308_13_gram6_checked box30308_13_gram7_checked

def box30308_13_gram3 : Tree 12 := .split 2 0xa2b6b276 10 11 (74447340409643) box30308_13_gram4 box30308_13_gram5
private theorem box30308_13_gram3_checked : box30308_13_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram3_run box30308_13_gram3_left_eq box30308_13_gram3_right_eq box30308_13_gram4_checked box30308_13_gram5_checked

private def box30308_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573))).map Grid.toRows)
private def box30308_13_gram10_run0 : Option (Grid 12) := box30308_13_gram10_run0Rows.map Grid.ofRows
private theorem box30308_13_gram10_run0_eq : (box30308_13_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573)) = box30308_13_gram10_run0 := by decide +kernel

private theorem box30308_13_gram10_run : box30308_13_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573) = box30308_13_gram10_run0 :=
  box30308_13_gram10_run0_eq

private def box30308_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram10_run0 0 0 10 11 (74447340409643) false).map Grid.toRows)
private def box30308_13_gram10_left : Option (Grid 12) := box30308_13_gram10_leftRows.map Grid.ofRows
private theorem box30308_13_gram10_left_eq : splitChild? row30308Orientation.signs box30308_13_gram10_run0 0 0 10 11 (74447340409643) false = box30308_13_gram10_left := by decide +kernel

private def box30308_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram10_run0 0 0 10 11 (74447340409643) true).map Grid.toRows)
private def box30308_13_gram10_right : Option (Grid 12) := box30308_13_gram10_rightRows.map Grid.ofRows
private theorem box30308_13_gram10_right_eq : splitChild? row30308Orientation.signs box30308_13_gram10_run0 0 0 10 11 (74447340409643) true = box30308_13_gram10_right := by decide +kernel

private def box30308_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram10_left.bind (run row30308Orientation.signs 10 0xba84a4b3b49393ba43baa4b943b9b4a9a3b8b4a8))).map Grid.toRows)
private def box30308_13_gram11_run0 : Option (Grid 12) := box30308_13_gram11_run0Rows.map Grid.ofRows
private theorem box30308_13_gram11_run0_eq : (box30308_13_gram10_left.bind (run row30308Orientation.signs 10 0xba84a4b3b49393ba43baa4b943b9b4a9a3b8b4a8)) = box30308_13_gram11_run0 := by decide +kernel

private theorem box30308_13_gram11_run : box30308_13_gram10_left.bind (run row30308Orientation.signs 10 0xba84a4b3b49393ba43baa4b943b9b4a9a3b8b4a8) = box30308_13_gram11_run0 :=
  box30308_13_gram11_run0_eq

def box30308_13_gram11 : Tree 12 := .close 10 0xba84a4b3b49393ba43baa4b943b9b4a9a3b8b4a8
private theorem box30308_13_gram11_checked : box30308_13_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram11_run (by decide +kernel)

private def box30308_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram10_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7))).map Grid.toRows)
private def box30308_13_gram12_run0 : Option (Grid 12) := box30308_13_gram12_run0Rows.map Grid.ofRows
private theorem box30308_13_gram12_run0_eq : (box30308_13_gram10_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7)) = box30308_13_gram12_run0 := by decide +kernel

private theorem box30308_13_gram12_run : box30308_13_gram10_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7) = box30308_13_gram12_run0 :=
  box30308_13_gram12_run0_eq

private def box30308_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram12_run0 0 0 7 11 (92276533657368) false).map Grid.toRows)
private def box30308_13_gram12_left : Option (Grid 12) := box30308_13_gram12_leftRows.map Grid.ofRows
private theorem box30308_13_gram12_left_eq : splitChild? row30308Orientation.signs box30308_13_gram12_run0 0 0 7 11 (92276533657368) false = box30308_13_gram12_left := by decide +kernel

private def box30308_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram12_run0 0 0 7 11 (92276533657368) true).map Grid.toRows)
private def box30308_13_gram12_right : Option (Grid 12) := box30308_13_gram12_rightRows.map Grid.ofRows
private theorem box30308_13_gram12_right_eq : splitChild? row30308Orientation.signs box30308_13_gram12_run0 0 0 7 11 (92276533657368) true = box30308_13_gram12_right := by decide +kernel

private def box30308_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram12_left.bind (run row30308Orientation.signs 12 0x42b774b942b992b7b5979276957396b793b763b7a2b6b276))).map Grid.toRows)
private def box30308_13_gram13_run0 : Option (Grid 12) := box30308_13_gram13_run0Rows.map Grid.ofRows
private theorem box30308_13_gram13_run0_eq : (box30308_13_gram12_left.bind (run row30308Orientation.signs 12 0x42b774b942b992b7b5979276957396b793b763b7a2b6b276)) = box30308_13_gram13_run0 := by decide +kernel

private theorem box30308_13_gram13_run : box30308_13_gram12_left.bind (run row30308Orientation.signs 12 0x42b774b942b992b7b5979276957396b793b763b7a2b6b276) = box30308_13_gram13_run0 :=
  box30308_13_gram13_run0_eq

private def box30308_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram13_run0 0 0 10 11 (95829129543431) false).map Grid.toRows)
private def box30308_13_gram13_left : Option (Grid 12) := box30308_13_gram13_leftRows.map Grid.ofRows
private theorem box30308_13_gram13_left_eq : splitChild? row30308Orientation.signs box30308_13_gram13_run0 0 0 10 11 (95829129543431) false = box30308_13_gram13_left := by decide +kernel

private def box30308_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram13_run0 0 0 10 11 (95829129543431) true).map Grid.toRows)
private def box30308_13_gram13_right : Option (Grid 12) := box30308_13_gram13_rightRows.map Grid.ofRows
private theorem box30308_13_gram13_right_eq : splitChild? row30308Orientation.signs box30308_13_gram13_run0 0 0 10 11 (95829129543431) true = box30308_13_gram13_right := by decide +kernel

private def box30308_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7))).map Grid.toRows)
private def box30308_13_gram14_run0 : Option (Grid 12) := box30308_13_gram14_run0Rows.map Grid.ofRows
private theorem box30308_13_gram14_run0_eq : (box30308_13_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7)) = box30308_13_gram14_run0 := by decide +kernel

private theorem box30308_13_gram14_run : box30308_13_gram13_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7) = box30308_13_gram14_run0 :=
  box30308_13_gram14_run0_eq

def box30308_13_gram14 : Tree 12 := .close 3 0x75b995b7b5a7
private theorem box30308_13_gram14_checked : box30308_13_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram14_run (by decide +kernel)

private def box30308_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram13_right.bind (run row30308Orientation.signs 6 0x63a865b386ba21bab3a8a3b7))).map Grid.toRows)
private def box30308_13_gram15_run0 : Option (Grid 12) := box30308_13_gram15_run0Rows.map Grid.ofRows
private theorem box30308_13_gram15_run0_eq : (box30308_13_gram13_right.bind (run row30308Orientation.signs 6 0x63a865b386ba21bab3a8a3b7)) = box30308_13_gram15_run0 := by decide +kernel

private theorem box30308_13_gram15_run : box30308_13_gram13_right.bind (run row30308Orientation.signs 6 0x63a865b386ba21bab3a8a3b7) = box30308_13_gram15_run0 :=
  box30308_13_gram15_run0_eq

private def box30308_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram15_run0 0 0 7 11 (81510826731528) false).map Grid.toRows)
private def box30308_13_gram15_left : Option (Grid 12) := box30308_13_gram15_leftRows.map Grid.ofRows
private theorem box30308_13_gram15_left_eq : splitChild? row30308Orientation.signs box30308_13_gram15_run0 0 0 7 11 (81510826731528) false = box30308_13_gram15_left := by decide +kernel

private def box30308_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram15_run0 0 0 7 11 (81510826731528) true).map Grid.toRows)
private def box30308_13_gram15_right : Option (Grid 12) := box30308_13_gram15_rightRows.map Grid.ofRows
private theorem box30308_13_gram15_right_eq : splitChild? row30308Orientation.signs box30308_13_gram15_run0 0 0 7 11 (81510826731528) true = box30308_13_gram15_right := by decide +kernel

private def box30308_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram15_left.bind (run row30308Orientation.signs 32 0x932121303120321031b993b791b721b7b1a632b571b5b1a57195b19461946193b5739163647261524251312074b921a964b8b3a895b754b793b7b487a2b532b5a375b57365ba96b753b792b7b597a2b6b276))).map Grid.toRows)
private def box30308_13_gram16_run0 : Option (Grid 12) := box30308_13_gram16_run0Rows.map Grid.ofRows
private theorem box30308_13_gram16_run0_eq : (box30308_13_gram15_left.bind (run row30308Orientation.signs 32 0x932121303120321031b993b791b721b7b1a632b571b5b1a57195b19461946193b5739163647261524251312074b921a964b8b3a895b754b793b7b487a2b532b5a375b57365ba96b753b792b7b597a2b6b276)) = box30308_13_gram16_run0 := by decide +kernel

private def box30308_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram16_run0.bind (run row30308Orientation.signs 9 0x932121303120321031b993b791b721b7b1a6))).map Grid.toRows)
private def box30308_13_gram16_run32 : Option (Grid 12) := box30308_13_gram16_run32Rows.map Grid.ofRows
private theorem box30308_13_gram16_run32_eq : (box30308_13_gram16_run0.bind (run row30308Orientation.signs 9 0x932121303120321031b993b791b721b7b1a6)) = box30308_13_gram16_run32 := by decide +kernel

private theorem box30308_13_gram16_run : box30308_13_gram15_left.bind (run row30308Orientation.signs 41 0x932121303120321031b993b791b721b7b1a632b571b5b1a57195b19461946193b5739163647261524251312074b921a964b8b3a895b754b793b7b487a2b532b5a375b57365ba96b753b792b7b597a2b6b276) = box30308_13_gram16_run32 :=
  run_from_eq row30308Orientation.signs 32 9 0x932121303120321031b993b791b721b7b1a632b571b5b1a57195b19461946193b5739163647261524251312074b921a964b8b3a895b754b793b7b487a2b532b5a375b57365ba96b753b792b7b597a2b6b276 box30308_13_gram16_run0_eq (box30308_13_gram16_run32_eq)

def box30308_13_gram16 : Tree 12 := .close 41 0x932121303120321031b993b791b721b7b1a632b571b5b1a57195b19461946193b5739163647261524251312074b921a964b8b3a895b754b793b7b487a2b532b5a375b57365ba96b753b792b7b597a2b6b276
private theorem box30308_13_gram16_checked : box30308_13_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram16_run (by decide +kernel)

private def box30308_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram15_right.bind (run row30308Orientation.signs 21 0x724174b921b7b197b4874276b1a571959175b5738753425174b964b8b3a895b754b7a3b753b7b487b573))).map Grid.toRows)
private def box30308_13_gram17_run0 : Option (Grid 12) := box30308_13_gram17_run0Rows.map Grid.ofRows
private theorem box30308_13_gram17_run0_eq : (box30308_13_gram15_right.bind (run row30308Orientation.signs 21 0x724174b921b7b197b4874276b1a571959175b5738753425174b964b8b3a895b754b7a3b753b7b487b573)) = box30308_13_gram17_run0 := by decide +kernel

private theorem box30308_13_gram17_run : box30308_13_gram15_right.bind (run row30308Orientation.signs 21 0x724174b921b7b197b4874276b1a571959175b5738753425174b964b8b3a895b754b7a3b753b7b487b573) = box30308_13_gram17_run0 :=
  box30308_13_gram17_run0_eq

def box30308_13_gram17 : Tree 12 := .close 21 0x724174b921b7b197b4874276b1a571959175b5738753425174b964b8b3a895b754b7a3b753b7b487b573
private theorem box30308_13_gram17_checked : box30308_13_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram17_run (by decide +kernel)

def box30308_13_gram15 : Tree 12 := .split 6 0x63a865b386ba21bab3a8a3b7 7 11 (81510826731528) box30308_13_gram16 box30308_13_gram17
private theorem box30308_13_gram15_checked : box30308_13_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram15_run box30308_13_gram15_left_eq box30308_13_gram15_right_eq box30308_13_gram16_checked box30308_13_gram17_checked

def box30308_13_gram13 : Tree 12 := .split 12 0x42b774b942b992b7b5979276957396b793b763b7a2b6b276 10 11 (95829129543431) box30308_13_gram14 box30308_13_gram15
private theorem box30308_13_gram13_checked : box30308_13_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram13_run box30308_13_gram13_left_eq box30308_13_gram13_right_eq box30308_13_gram14_checked box30308_13_gram15_checked

private def box30308_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram12_right.bind (run row30308Orientation.signs 32 0x76424271425174b964a964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573))).map Grid.toRows)
private def box30308_13_gram18_run0 : Option (Grid 12) := box30308_13_gram18_run0Rows.map Grid.ofRows
private theorem box30308_13_gram18_run0_eq : (box30308_13_gram12_right.bind (run row30308Orientation.signs 32 0x76424271425174b964a964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573)) = box30308_13_gram18_run0 := by decide +kernel

private theorem box30308_13_gram18_run : box30308_13_gram12_right.bind (run row30308Orientation.signs 32 0x76424271425174b964a964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573) = box30308_13_gram18_run0 :=
  box30308_13_gram18_run0_eq

def box30308_13_gram18 : Tree 12 := .close 32 0x76424271425174b964a964b842b721b754a74297b487b276927671b5b1a5b1a4b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573
private theorem box30308_13_gram18_checked : box30308_13_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram12_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram18_run (by decide +kernel)

def box30308_13_gram12 : Tree 12 := .split 3 0x63a886baa3b7 7 11 (92276533657368) box30308_13_gram13 box30308_13_gram18
private theorem box30308_13_gram12_checked : box30308_13_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram12_run box30308_13_gram12_left_eq box30308_13_gram12_right_eq box30308_13_gram13_checked box30308_13_gram18_checked

def box30308_13_gram10 : Tree 12 := .split 4 0xb597957393b7b573 10 11 (74447340409643) box30308_13_gram11 box30308_13_gram12
private theorem box30308_13_gram10_checked : box30308_13_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram10_run box30308_13_gram10_left_eq box30308_13_gram10_right_eq box30308_13_gram11_checked box30308_13_gram12_checked

def box30308_13_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (70745119805688) box30308_13_gram3 box30308_13_gram10
private theorem box30308_13_gram2_checked : box30308_13_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram2_run box30308_13_gram2_left_eq box30308_13_gram2_right_eq box30308_13_gram3_checked box30308_13_gram10_checked

private def box30308_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6))).map Grid.toRows)
private def box30308_13_gram19_run0 : Option (Grid 12) := box30308_13_gram19_run0Rows.map Grid.ofRows
private theorem box30308_13_gram19_run0_eq : (box30308_13_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6)) = box30308_13_gram19_run0 := by decide +kernel

private theorem box30308_13_gram19_run : box30308_13_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6) = box30308_13_gram19_run0 :=
  box30308_13_gram19_run0_eq

private def box30308_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram19_run0 0 0 7 11 (70745119805688) false).map Grid.toRows)
private def box30308_13_gram19_left : Option (Grid 12) := box30308_13_gram19_leftRows.map Grid.ofRows
private theorem box30308_13_gram19_left_eq : splitChild? row30308Orientation.signs box30308_13_gram19_run0 0 0 7 11 (70745119805688) false = box30308_13_gram19_left := by decide +kernel

private def box30308_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram19_run0 0 0 7 11 (70745119805688) true).map Grid.toRows)
private def box30308_13_gram19_right : Option (Grid 12) := box30308_13_gram19_rightRows.map Grid.ofRows
private theorem box30308_13_gram19_right_eq : splitChild? row30308Orientation.signs box30308_13_gram19_run0 0 0 7 11 (70745119805688) true = box30308_13_gram19_right := by decide +kernel

private def box30308_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram19_left.bind (run row30308Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30308_13_gram20_run0 : Option (Grid 12) := box30308_13_gram20_run0Rows.map Grid.ofRows
private theorem box30308_13_gram20_run0_eq : (box30308_13_gram19_left.bind (run row30308Orientation.signs 1 0xb276)) = box30308_13_gram20_run0 := by decide +kernel

private theorem box30308_13_gram20_run : box30308_13_gram19_left.bind (run row30308Orientation.signs 1 0xb276) = box30308_13_gram20_run0 :=
  box30308_13_gram20_run0_eq

private def box30308_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram20_run0 0 0 10 11 (159974496944795) false).map Grid.toRows)
private def box30308_13_gram20_left : Option (Grid 12) := box30308_13_gram20_leftRows.map Grid.ofRows
private theorem box30308_13_gram20_left_eq : splitChild? row30308Orientation.signs box30308_13_gram20_run0 0 0 10 11 (159974496944795) false = box30308_13_gram20_left := by decide +kernel

private def box30308_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram20_run0 0 0 10 11 (159974496944795) true).map Grid.toRows)
private def box30308_13_gram20_right : Option (Grid 12) := box30308_13_gram20_rightRows.map Grid.ofRows
private theorem box30308_13_gram20_right_eq : splitChild? row30308Orientation.signs box30308_13_gram20_run0 0 0 10 11 (159974496944795) true = box30308_13_gram20_right := by decide +kernel

private def box30308_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8))).map Grid.toRows)
private def box30308_13_gram21_run0 : Option (Grid 12) := box30308_13_gram21_run0Rows.map Grid.ofRows
private theorem box30308_13_gram21_run0_eq : (box30308_13_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8)) = box30308_13_gram21_run0 := by decide +kernel

private theorem box30308_13_gram21_run : box30308_13_gram20_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8) = box30308_13_gram21_run0 :=
  box30308_13_gram21_run0_eq

private def box30308_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram21_run0 0 0 7 11 (49213705954008) false).map Grid.toRows)
private def box30308_13_gram21_left : Option (Grid 12) := box30308_13_gram21_leftRows.map Grid.ofRows
private theorem box30308_13_gram21_left_eq : splitChild? row30308Orientation.signs box30308_13_gram21_run0 0 0 7 11 (49213705954008) false = box30308_13_gram21_left := by decide +kernel

private def box30308_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram21_run0 0 0 7 11 (49213705954008) true).map Grid.toRows)
private def box30308_13_gram21_right : Option (Grid 12) := box30308_13_gram21_rightRows.map Grid.ofRows
private theorem box30308_13_gram21_right_eq : splitChild? row30308Orientation.signs box30308_13_gram21_run0 0 0 7 11 (49213705954008) true = box30308_13_gram21_right := by decide +kernel

private def box30308_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram21_left.bind (run row30308Orientation.signs 5 0x3270b3a8a3b763b7b276))).map Grid.toRows)
private def box30308_13_gram22_run0 : Option (Grid 12) := box30308_13_gram22_run0Rows.map Grid.ofRows
private theorem box30308_13_gram22_run0_eq : (box30308_13_gram21_left.bind (run row30308Orientation.signs 5 0x3270b3a8a3b763b7b276)) = box30308_13_gram22_run0 := by decide +kernel

private theorem box30308_13_gram22_run : box30308_13_gram21_left.bind (run row30308Orientation.signs 5 0x3270b3a8a3b763b7b276) = box30308_13_gram22_run0 :=
  box30308_13_gram22_run0_eq

private def box30308_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram22_run0 0 0 10 11 (138592707811007) false).map Grid.toRows)
private def box30308_13_gram22_left : Option (Grid 12) := box30308_13_gram22_leftRows.map Grid.ofRows
private theorem box30308_13_gram22_left_eq : splitChild? row30308Orientation.signs box30308_13_gram22_run0 0 0 10 11 (138592707811007) false = box30308_13_gram22_left := by decide +kernel

private def box30308_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram22_run0 0 0 10 11 (138592707811007) true).map Grid.toRows)
private def box30308_13_gram22_right : Option (Grid 12) := box30308_13_gram22_rightRows.map Grid.ofRows
private theorem box30308_13_gram22_right_eq : splitChild? row30308Orientation.signs box30308_13_gram22_run0 0 0 10 11 (138592707811007) true = box30308_13_gram22_right := by decide +kernel

private def box30308_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram22_left.bind (run row30308Orientation.signs 9 0x213032b721b731a771b5b1a5a3b7b5a7b5a6))).map Grid.toRows)
private def box30308_13_gram23_run0 : Option (Grid 12) := box30308_13_gram23_run0Rows.map Grid.ofRows
private theorem box30308_13_gram23_run0_eq : (box30308_13_gram22_left.bind (run row30308Orientation.signs 9 0x213032b721b731a771b5b1a5a3b7b5a7b5a6)) = box30308_13_gram23_run0 := by decide +kernel

private theorem box30308_13_gram23_run : box30308_13_gram22_left.bind (run row30308Orientation.signs 9 0x213032b721b731a771b5b1a5a3b7b5a7b5a6) = box30308_13_gram23_run0 :=
  box30308_13_gram23_run0_eq

def box30308_13_gram23 : Tree 12 := .close 9 0x213032b721b731a771b5b1a5a3b7b5a7b5a6
private theorem box30308_13_gram23_checked : box30308_13_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram23_run (by decide +kernel)

private def box30308_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram22_right.bind (run row30308Orientation.signs 32 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a465b3b07321bab4a9b1a9a4b8b3a8a3b7b5a7b5a6))).map Grid.toRows)
private def box30308_13_gram24_run0 : Option (Grid 12) := box30308_13_gram24_run0Rows.map Grid.ofRows
private theorem box30308_13_gram24_run0_eq : (box30308_13_gram22_right.bind (run row30308Orientation.signs 32 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a465b3b07321bab4a9b1a9a4b8b3a8a3b7b5a7b5a6)) = box30308_13_gram24_run0 := by decide +kernel

private theorem box30308_13_gram24_run : box30308_13_gram22_right.bind (run row30308Orientation.signs 32 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a465b3b07321bab4a9b1a9a4b8b3a8a3b7b5a7b5a6) = box30308_13_gram24_run0 :=
  box30308_13_gram24_run0_eq

def box30308_13_gram24 : Tree 12 := .close 32 0xb193b15331b2b1323270b1203120b5a691a4b19465b321b370b3b06360323120a4b893b763b732b7b5a691a465b3b07321bab4a9b1a9a4b8b3a8a3b7b5a7b5a6
private theorem box30308_13_gram24_checked : box30308_13_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram24_run (by decide +kernel)

def box30308_13_gram22 : Tree 12 := .split 5 0x3270b3a8a3b763b7b276 10 11 (138592707811007) box30308_13_gram23 box30308_13_gram24
private theorem box30308_13_gram22_checked : box30308_13_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram22_run box30308_13_gram22_left_eq box30308_13_gram22_right_eq box30308_13_gram23_checked box30308_13_gram24_checked

private def box30308_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram21_right.bind (run row30308Orientation.signs 12 0x327065b3b597957393b79276b573b3a896b7a3b763b792b7))).map Grid.toRows)
private def box30308_13_gram25_run0 : Option (Grid 12) := box30308_13_gram25_run0Rows.map Grid.ofRows
private theorem box30308_13_gram25_run0_eq : (box30308_13_gram21_right.bind (run row30308Orientation.signs 12 0x327065b3b597957393b79276b573b3a896b7a3b763b792b7)) = box30308_13_gram25_run0 := by decide +kernel

private theorem box30308_13_gram25_run : box30308_13_gram21_right.bind (run row30308Orientation.signs 12 0x327065b3b597957393b79276b573b3a896b7a3b763b792b7) = box30308_13_gram25_run0 :=
  box30308_13_gram25_run0_eq

private def box30308_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram25_run0 0 0 10 11 (138592707811007) false).map Grid.toRows)
private def box30308_13_gram25_left : Option (Grid 12) := box30308_13_gram25_leftRows.map Grid.ofRows
private theorem box30308_13_gram25_left_eq : splitChild? row30308Orientation.signs box30308_13_gram25_run0 0 0 10 11 (138592707811007) false = box30308_13_gram25_left := by decide +kernel

private def box30308_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram25_run0 0 0 10 11 (138592707811007) true).map Grid.toRows)
private def box30308_13_gram25_right : Option (Grid 12) := box30308_13_gram25_rightRows.map Grid.ofRows
private theorem box30308_13_gram25_right_eq : splitChild? row30308Orientation.signs box30308_13_gram25_run0 0 0 10 11 (138592707811007) true = box30308_13_gram25_right := by decide +kernel

private def box30308_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram25_left.bind (run row30308Orientation.signs 6 0x3270706363a8b1a586baa2b6))).map Grid.toRows)
private def box30308_13_gram26_run0 : Option (Grid 12) := box30308_13_gram26_run0Rows.map Grid.ofRows
private theorem box30308_13_gram26_run0_eq : (box30308_13_gram25_left.bind (run row30308Orientation.signs 6 0x3270706363a8b1a586baa2b6)) = box30308_13_gram26_run0 := by decide +kernel

private theorem box30308_13_gram26_run : box30308_13_gram25_left.bind (run row30308Orientation.signs 6 0x3270706363a8b1a586baa2b6) = box30308_13_gram26_run0 :=
  box30308_13_gram26_run0_eq

private def box30308_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram26_run0 0 0 7 11 (59979412879848) false).map Grid.toRows)
private def box30308_13_gram26_left : Option (Grid 12) := box30308_13_gram26_leftRows.map Grid.ofRows
private theorem box30308_13_gram26_left_eq : splitChild? row30308Orientation.signs box30308_13_gram26_run0 0 0 7 11 (59979412879848) false = box30308_13_gram26_left := by decide +kernel

private def box30308_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram26_run0 0 0 7 11 (59979412879848) true).map Grid.toRows)
private def box30308_13_gram26_right : Option (Grid 12) := box30308_13_gram26_rightRows.map Grid.ofRows
private theorem box30308_13_gram26_right_eq : splitChild? row30308Orientation.signs box30308_13_gram26_run0 0 0 7 11 (59979412879848) true = box30308_13_gram26_right := by decide +kernel

private def box30308_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram26_left.bind (run row30308Orientation.signs 31 0x319771b631b6b1a6b1946193916371b26152312021a992b7b19465b392b391636152312021bab3a896b765b7a3b793b763b732b7b5976197a2b6b27671b3))).map Grid.toRows)
private def box30308_13_gram27_run0 : Option (Grid 12) := box30308_13_gram27_run0Rows.map Grid.ofRows
private theorem box30308_13_gram27_run0_eq : (box30308_13_gram26_left.bind (run row30308Orientation.signs 31 0x319771b631b6b1a6b1946193916371b26152312021a992b7b19465b392b391636152312021bab3a896b765b7a3b793b763b732b7b5976197a2b6b27671b3)) = box30308_13_gram27_run0 := by decide +kernel

private theorem box30308_13_gram27_run : box30308_13_gram26_left.bind (run row30308Orientation.signs 31 0x319771b631b6b1a6b1946193916371b26152312021a992b7b19465b392b391636152312021bab3a896b765b7a3b793b763b732b7b5976197a2b6b27671b3) = box30308_13_gram27_run0 :=
  box30308_13_gram27_run0_eq

def box30308_13_gram27 : Tree 12 := .close 31 0x319771b631b6b1a6b1946193916371b26152312021a992b7b19465b392b391636152312021bab3a896b765b7a3b793b763b732b7b5976197a2b6b27671b3
private theorem box30308_13_gram27_checked : box30308_13_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram27_run (by decide +kernel)

private def box30308_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram26_right.bind (run row30308Orientation.signs 23 0x21b771b6b1a67195b194619391636152312021a995b792b732b565b392b3b5739573b3a896b7a3b793b763b7b597))).map Grid.toRows)
private def box30308_13_gram28_run0 : Option (Grid 12) := box30308_13_gram28_run0Rows.map Grid.ofRows
private theorem box30308_13_gram28_run0_eq : (box30308_13_gram26_right.bind (run row30308Orientation.signs 23 0x21b771b6b1a67195b194619391636152312021a995b792b732b565b392b3b5739573b3a896b7a3b793b763b7b597)) = box30308_13_gram28_run0 := by decide +kernel

private theorem box30308_13_gram28_run : box30308_13_gram26_right.bind (run row30308Orientation.signs 23 0x21b771b6b1a67195b194619391636152312021a995b792b732b565b392b3b5739573b3a896b7a3b793b763b7b597) = box30308_13_gram28_run0 :=
  box30308_13_gram28_run0_eq

def box30308_13_gram28 : Tree 12 := .close 23 0x21b771b6b1a67195b194619391636152312021a995b792b732b565b392b3b5739573b3a896b7a3b793b763b7b597
private theorem box30308_13_gram28_checked : box30308_13_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram28_run (by decide +kernel)

def box30308_13_gram26 : Tree 12 := .split 6 0x3270706363a8b1a586baa2b6 7 11 (59979412879848) box30308_13_gram27 box30308_13_gram28
private theorem box30308_13_gram26_checked : box30308_13_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram26_run box30308_13_gram26_left_eq box30308_13_gram26_right_eq box30308_13_gram27_checked box30308_13_gram28_checked

private def box30308_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram25_right.bind (run row30308Orientation.signs 18 0xb193b13221303120321031a921a993b732b5b1a591a492b3b573a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_13_gram29_run0 : Option (Grid 12) := box30308_13_gram29_run0Rows.map Grid.ofRows
private theorem box30308_13_gram29_run0_eq : (box30308_13_gram25_right.bind (run row30308Orientation.signs 18 0xb193b13221303120321031a921a993b732b5b1a591a492b3b573a4b8b3a8a3b7b5a7a2b6)) = box30308_13_gram29_run0 := by decide +kernel

private theorem box30308_13_gram29_run : box30308_13_gram25_right.bind (run row30308Orientation.signs 18 0xb193b13221303120321031a921a993b732b5b1a591a492b3b573a4b8b3a8a3b7b5a7a2b6) = box30308_13_gram29_run0 :=
  box30308_13_gram29_run0_eq

def box30308_13_gram29 : Tree 12 := .close 18 0xb193b13221303120321031a921a993b732b5b1a591a492b3b573a4b8b3a8a3b7b5a7a2b6
private theorem box30308_13_gram29_checked : box30308_13_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram29_run (by decide +kernel)

def box30308_13_gram25 : Tree 12 := .split 12 0x327065b3b597957393b79276b573b3a896b7a3b763b792b7 10 11 (138592707811007) box30308_13_gram26 box30308_13_gram29
private theorem box30308_13_gram25_checked : box30308_13_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram25_run box30308_13_gram25_left_eq box30308_13_gram25_right_eq box30308_13_gram26_checked box30308_13_gram29_checked

def box30308_13_gram21 : Tree 12 := .split 3 0xb19491a4a4b8 7 11 (49213705954008) box30308_13_gram22 box30308_13_gram25
private theorem box30308_13_gram21_checked : box30308_13_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram21_run box30308_13_gram21_left_eq box30308_13_gram21_right_eq box30308_13_gram22_checked box30308_13_gram25_checked

private def box30308_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram20_right.bind (run row30308Orientation.signs 10 0xb1943270b1a991a4a4b8b573b4a9b3a8a9b7a3b7))).map Grid.toRows)
private def box30308_13_gram30_run0 : Option (Grid 12) := box30308_13_gram30_run0Rows.map Grid.ofRows
private theorem box30308_13_gram30_run0_eq : (box30308_13_gram20_right.bind (run row30308Orientation.signs 10 0xb1943270b1a991a4a4b8b573b4a9b3a8a9b7a3b7)) = box30308_13_gram30_run0 := by decide +kernel

private theorem box30308_13_gram30_run : box30308_13_gram20_right.bind (run row30308Orientation.signs 10 0xb1943270b1a991a4a4b8b573b4a9b3a8a9b7a3b7) = box30308_13_gram30_run0 :=
  box30308_13_gram30_run0_eq

private def box30308_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram30_run0 0 0 7 11 (49213705954008) false).map Grid.toRows)
private def box30308_13_gram30_left : Option (Grid 12) := box30308_13_gram30_leftRows.map Grid.ofRows
private theorem box30308_13_gram30_left_eq : splitChild? row30308Orientation.signs box30308_13_gram30_run0 0 0 7 11 (49213705954008) false = box30308_13_gram30_left := by decide +kernel

private def box30308_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram30_run0 0 0 7 11 (49213705954008) true).map Grid.toRows)
private def box30308_13_gram30_right : Option (Grid 12) := box30308_13_gram30_rightRows.map Grid.ofRows
private theorem box30308_13_gram30_right_eq : splitChild? row30308Orientation.signs box30308_13_gram30_run0 0 0 7 11 (49213705954008) true = box30308_13_gram30_right := by decide +kernel

private def box30308_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram30_left.bind (run row30308Orientation.signs 32 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b391636152b531312032b565b321b3b531312021b3b13232703120b19421b3706360323270312032b591a421b370633120b1a9a9b796b793b763b732b721b7b5a7b276))).map Grid.toRows)
private def box30308_13_gram31_run0 : Option (Grid 12) := box30308_13_gram31_run0Rows.map Grid.ofRows
private theorem box30308_13_gram31_run0_eq : (box30308_13_gram30_left.bind (run row30308Orientation.signs 32 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b391636152b531312032b565b321b3b531312021b3b13232703120b19421b3706360323270312032b591a421b370633120b1a9a9b796b793b763b732b721b7b5a7b276)) = box30308_13_gram31_run0 := by decide +kernel

private def box30308_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram31_run0.bind (run row30308Orientation.signs 12 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b39163))).map Grid.toRows)
private def box30308_13_gram31_run32 : Option (Grid 12) := box30308_13_gram31_run32Rows.map Grid.ofRows
private theorem box30308_13_gram31_run32_eq : (box30308_13_gram31_run0.bind (run row30308Orientation.signs 12 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b39163)) = box30308_13_gram31_run32 := by decide +kernel

private theorem box30308_13_gram31_run : box30308_13_gram30_left.bind (run row30308Orientation.signs 44 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b391636152b531312032b565b321b3b531312021b3b13232703120b19421b3706360323270312032b591a421b370633120b1a9a9b796b793b763b732b721b7b5a7b276) = box30308_13_gram31_run32 :=
  run_from_eq row30308Orientation.signs 32 12 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b391636152b531312032b565b321b3b531312021b3b13232703120b19421b3706360323270312032b591a421b370633120b1a9a9b796b793b763b732b721b7b5a7b276 box30308_13_gram31_run0_eq (box30308_13_gram31_run32_eq)

def box30308_13_gram31 : Tree 12 := .close 44 0x52b1b251b5313120b5a6b1a632b521b5b19465b361b391636152b531312032b565b321b3b531312021b3b13232703120b19421b3706360323270312032b591a421b370633120b1a9a9b796b793b763b732b721b7b5a7b276
private theorem box30308_13_gram31_checked : box30308_13_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram31_run (by decide +kernel)

private def box30308_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_13_gram32_run0 : Option (Grid 12) := box30308_13_gram32_run0Rows.map Grid.ofRows
private theorem box30308_13_gram32_run0_eq : (box30308_13_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_13_gram32_run0 := by decide +kernel

private theorem box30308_13_gram32_run : box30308_13_gram30_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_13_gram32_run0 :=
  box30308_13_gram32_run0_eq

def box30308_13_gram32 : Tree 12 := .close 1 0xb0a7
private theorem box30308_13_gram32_checked : box30308_13_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram30_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram32_run (by decide +kernel)

def box30308_13_gram30 : Tree 12 := .split 10 0xb1943270b1a991a4a4b8b573b4a9b3a8a9b7a3b7 7 11 (49213705954008) box30308_13_gram31 box30308_13_gram32
private theorem box30308_13_gram30_checked : box30308_13_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram30_run box30308_13_gram30_left_eq box30308_13_gram30_right_eq box30308_13_gram31_checked box30308_13_gram32_checked

def box30308_13_gram20 : Tree 12 := .split 1 0xb276 10 11 (159974496944795) box30308_13_gram21 box30308_13_gram30
private theorem box30308_13_gram20_checked : box30308_13_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram20_run box30308_13_gram20_left_eq box30308_13_gram20_right_eq box30308_13_gram21_checked box30308_13_gram30_checked

private def box30308_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram19_right.bind (run row30308Orientation.signs 14 0x91a4b194a4b8b4878753215353a791a474b9a4b8a3b763b7b5a7ba76))).map Grid.toRows)
private def box30308_13_gram33_run0 : Option (Grid 12) := box30308_13_gram33_run0Rows.map Grid.ofRows
private theorem box30308_13_gram33_run0_eq : (box30308_13_gram19_right.bind (run row30308Orientation.signs 14 0x91a4b194a4b8b4878753215353a791a474b9a4b8a3b763b7b5a7ba76)) = box30308_13_gram33_run0 := by decide +kernel

private theorem box30308_13_gram33_run : box30308_13_gram19_right.bind (run row30308Orientation.signs 14 0x91a4b194a4b8b4878753215353a791a474b9a4b8a3b763b7b5a7ba76) = box30308_13_gram33_run0 :=
  box30308_13_gram33_run0_eq

private def box30308_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram33_run0 0 0 10 11 (140561862734824) false).map Grid.toRows)
private def box30308_13_gram33_left : Option (Grid 12) := box30308_13_gram33_leftRows.map Grid.ofRows
private theorem box30308_13_gram33_left_eq : splitChild? row30308Orientation.signs box30308_13_gram33_run0 0 0 10 11 (140561862734824) false = box30308_13_gram33_left := by decide +kernel

private def box30308_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram33_run0 0 0 10 11 (140561862734824) true).map Grid.toRows)
private def box30308_13_gram33_right : Option (Grid 12) := box30308_13_gram33_rightRows.map Grid.ofRows
private theorem box30308_13_gram33_right_eq : splitChild? row30308Orientation.signs box30308_13_gram33_run0 0 0 10 11 (140561862734824) true = box30308_13_gram33_right := by decide +kernel

private def box30308_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram33_left.bind (run row30308Orientation.signs 11 0x927696b395b365b364b863a893b7b1a5b57386bab3a8))).map Grid.toRows)
private def box30308_13_gram34_run0 : Option (Grid 12) := box30308_13_gram34_run0Rows.map Grid.ofRows
private theorem box30308_13_gram34_run0_eq : (box30308_13_gram33_left.bind (run row30308Orientation.signs 11 0x927696b395b365b364b863a893b7b1a5b57386bab3a8)) = box30308_13_gram34_run0 := by decide +kernel

private theorem box30308_13_gram34_run : box30308_13_gram33_left.bind (run row30308Orientation.signs 11 0x927696b395b365b364b863a893b7b1a5b57386bab3a8) = box30308_13_gram34_run0 :=
  box30308_13_gram34_run0_eq

private def box30308_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram34_run0 0 0 7 11 (92276533657368) false).map Grid.toRows)
private def box30308_13_gram34_left : Option (Grid 12) := box30308_13_gram34_leftRows.map Grid.ofRows
private theorem box30308_13_gram34_left_eq : splitChild? row30308Orientation.signs box30308_13_gram34_run0 0 0 7 11 (92276533657368) false = box30308_13_gram34_left := by decide +kernel

private def box30308_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_13_gram34_run0 0 0 7 11 (92276533657368) true).map Grid.toRows)
private def box30308_13_gram34_right : Option (Grid 12) := box30308_13_gram34_rightRows.map Grid.ofRows
private theorem box30308_13_gram34_right_eq : splitChild? row30308Orientation.signs box30308_13_gram34_run0 0 0 7 11 (92276533657368) true = box30308_13_gram34_right := by decide +kernel

private def box30308_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram34_left.bind (run row30308Orientation.signs 20 0x917591646172716264a1647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276))).map Grid.toRows)
private def box30308_13_gram35_run0 : Option (Grid 12) := box30308_13_gram35_run0Rows.map Grid.ofRows
private theorem box30308_13_gram35_run0_eq : (box30308_13_gram34_left.bind (run row30308Orientation.signs 20 0x917591646172716264a1647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276)) = box30308_13_gram35_run0 := by decide +kernel

private theorem box30308_13_gram35_run : box30308_13_gram34_left.bind (run row30308Orientation.signs 20 0x917591646172716264a1647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276) = box30308_13_gram35_run0 :=
  box30308_13_gram35_run0_eq

def box30308_13_gram35 : Tree 12 := .close 20 0x917591646172716264a1647161a921b7619771b5719596b3615221a995b793b763b792b7b597b276
private theorem box30308_13_gram35_checked : box30308_13_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box30308_13_gram35_run (by decide +kernel)

private def box30308_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_13_gram36_run0 : Option (Grid 12) := box30308_13_gram36_run0Rows.map Grid.ofRows
private theorem box30308_13_gram36_run0_eq : (box30308_13_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_13_gram36_run0 := by decide +kernel

private theorem box30308_13_gram36_run : box30308_13_gram34_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_13_gram36_run0 :=
  box30308_13_gram36_run0_eq

def box30308_13_gram36 : Tree 12 := .close 1 0xb0a7
private theorem box30308_13_gram36_checked : box30308_13_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram36_run (by decide +kernel)

def box30308_13_gram34 : Tree 12 := .split 11 0x927696b395b365b364b863a893b7b1a5b57386bab3a8 7 11 (92276533657368) box30308_13_gram35 box30308_13_gram36
private theorem box30308_13_gram34_checked : box30308_13_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram33_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram34_run box30308_13_gram34_left_eq box30308_13_gram34_right_eq box30308_13_gram35_checked box30308_13_gram36_checked

private def box30308_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_13_gram37_run0 : Option (Grid 12) := box30308_13_gram37_run0Rows.map Grid.ofRows
private theorem box30308_13_gram37_run0_eq : (box30308_13_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_13_gram37_run0 := by decide +kernel

private theorem box30308_13_gram37_run : box30308_13_gram33_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_13_gram37_run0 :=
  box30308_13_gram37_run0_eq

def box30308_13_gram37 : Tree 12 := .close 1 0xb0a7
private theorem box30308_13_gram37_checked : box30308_13_gram37.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram37_run (by decide +kernel)

def box30308_13_gram33 : Tree 12 := .split 14 0x91a4b194a4b8b4878753215353a791a474b9a4b8a3b763b7b5a7ba76 10 11 (140561862734824) box30308_13_gram34 box30308_13_gram37
private theorem box30308_13_gram33_checked : box30308_13_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram33_run box30308_13_gram33_left_eq box30308_13_gram33_right_eq box30308_13_gram34_checked box30308_13_gram37_checked

def box30308_13_gram19 : Tree 12 := .split 2 0xb4a9a2b6 7 11 (70745119805688) box30308_13_gram20 box30308_13_gram33
private theorem box30308_13_gram19_checked : box30308_13_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_13_gram19_run box30308_13_gram19_left_eq box30308_13_gram19_right_eq box30308_13_gram20_checked box30308_13_gram33_checked

def box30308_13_gram1 : Tree 12 := .split 0 0x0 10 11 (117210918677219) box30308_13_gram2 box30308_13_gram19
private theorem box30308_13_gram1_checked : box30308_13_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_13_gram1_run box30308_13_gram1_left_eq box30308_13_gram1_right_eq box30308_13_gram2_checked box30308_13_gram19_checked

private def box30308_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_13_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_13_gram38_run0 : Option (Grid 12) := box30308_13_gram38_run0Rows.map Grid.ofRows
private theorem box30308_13_gram38_run0_eq : (box30308_13_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_13_gram38_run0 := by decide +kernel

private theorem box30308_13_gram38_run : box30308_13_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_13_gram38_run0 :=
  box30308_13_gram38_run0_eq

def box30308_13_gram38 : Tree 12 := .close 1 0xb397
private theorem box30308_13_gram38_checked : box30308_13_gram38.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_13_gram38_run (by decide +kernel)

def box30308_13_gram0 : Tree 12 := .split 4 0xba7691a487536572 7 11 (113807947509048) box30308_13_gram1 box30308_13_gram38
private theorem box30308_13_gram0_checked : box30308_13_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_13_start = true :=
  Tree.checkToFrom_split_eq box30308_13_gram0_run box30308_13_gram0_left_eq box30308_13_gram0_right_eq box30308_13_gram1_checked box30308_13_gram38_checked

def box30308_13 : CoherenceTree 12 := .box box30308_13_gram0

theorem box30308_13_checked : box30308_13.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30308_13_gram0)
    box30308_13_start_eq box30308_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
