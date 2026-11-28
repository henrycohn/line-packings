module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26376_2_start : Option (Grid 12) := box26376_2_startRows.map Grid.ofRows
private theorem box26376_2_start_eq : (some (angleStart row26376Pattern row26376Cuts (204526754952379, 204896190859312))) = box26376_2_start := by decide +kernel

private def box26376_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_start.bind (run row26376Orientation.signs 6 0x321091b5b16521609043a651))).map Grid.toRows)
private def box26376_2_gram0_run0 : Option (Grid 12) := box26376_2_gram0_run0Rows.map Grid.ofRows
private theorem box26376_2_gram0_run0_eq : (box26376_2_start.bind (run row26376Orientation.signs 6 0x321091b5b16521609043a651)) = box26376_2_gram0_run0 := by decide +kernel

private theorem box26376_2_gram0_run : box26376_2_start.bind (run row26376Orientation.signs 6 0x321091b5b16521609043a651) = box26376_2_gram0_run0 :=
  box26376_2_gram0_run0_eq

private def box26376_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram0_run0 0 0 3 11 (-103149350956436) false).map Grid.toRows)
private def box26376_2_gram0_left : Option (Grid 12) := box26376_2_gram0_leftRows.map Grid.ofRows
private theorem box26376_2_gram0_left_eq : splitChild? row26376Orientation.signs box26376_2_gram0_run0 0 0 3 11 (-103149350956436) false = box26376_2_gram0_left := by decide +kernel

private def box26376_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram0_run0 0 0 3 11 (-103149350956436) true).map Grid.toRows)
private def box26376_2_gram0_right : Option (Grid 12) := box26376_2_gram0_rightRows.map Grid.ofRows
private theorem box26376_2_gram0_right_eq : splitChild? row26376Orientation.signs box26376_2_gram0_run0 0 0 3 11 (-103149350956436) true = box26376_2_gram0_right := by decide +kernel

private def box26376_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_2_gram1_run0 : Option (Grid 12) := box26376_2_gram1_run0Rows.map Grid.ofRows
private theorem box26376_2_gram1_run0_eq : (box26376_2_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_2_gram1_run0 := by decide +kernel

private theorem box26376_2_gram1_run : box26376_2_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_2_gram1_run0 :=
  box26376_2_gram1_run0_eq

private def box26376_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram1_run0 0 0 1 11 (81025793345986) false).map Grid.toRows)
private def box26376_2_gram1_left : Option (Grid 12) := box26376_2_gram1_leftRows.map Grid.ofRows
private theorem box26376_2_gram1_left_eq : splitChild? row26376Orientation.signs box26376_2_gram1_run0 0 0 1 11 (81025793345986) false = box26376_2_gram1_left := by decide +kernel

private def box26376_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram1_run0 0 0 1 11 (81025793345986) true).map Grid.toRows)
private def box26376_2_gram1_right : Option (Grid 12) := box26376_2_gram1_rightRows.map Grid.ofRows
private theorem box26376_2_gram1_right_eq : splitChild? row26376Orientation.signs box26376_2_gram1_run0 0 0 1 11 (81025793345986) true = box26376_2_gram1_right := by decide +kernel

private def box26376_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_2_gram2_run0 : Option (Grid 12) := box26376_2_gram2_run0Rows.map Grid.ofRows
private theorem box26376_2_gram2_run0_eq : (box26376_2_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_2_gram2_run0 := by decide +kernel

private theorem box26376_2_gram2_run : box26376_2_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_2_gram2_run0 :=
  box26376_2_gram2_run0_eq

def box26376_2_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_2_gram2_checked : box26376_2_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram2_run (by decide +kernel)

private theorem box26376_2_gram3_run : box26376_2_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_2_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_2_gram1_right

private def box26376_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram1_right 0 0 3 11 (-142967438601902) false).map Grid.toRows)
private def box26376_2_gram3_left : Option (Grid 12) := box26376_2_gram3_leftRows.map Grid.ofRows
private theorem box26376_2_gram3_left_eq : splitChild? row26376Orientation.signs box26376_2_gram1_right 0 0 3 11 (-142967438601902) false = box26376_2_gram3_left := by decide +kernel

private def box26376_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram1_right 0 0 3 11 (-142967438601902) true).map Grid.toRows)
private def box26376_2_gram3_right : Option (Grid 12) := box26376_2_gram3_rightRows.map Grid.ofRows
private theorem box26376_2_gram3_right_eq : splitChild? row26376Orientation.signs box26376_2_gram1_right 0 0 3 11 (-142967438601902) true = box26376_2_gram3_right := by decide +kernel

private def box26376_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_2_gram4_run0 : Option (Grid 12) := box26376_2_gram4_run0Rows.map Grid.ofRows
private theorem box26376_2_gram4_run0_eq : (box26376_2_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_2_gram4_run0 := by decide +kernel

private theorem box26376_2_gram4_run : box26376_2_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_2_gram4_run0 :=
  box26376_2_gram4_run0_eq

def box26376_2_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_2_gram4_checked : box26376_2_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram4_run (by decide +kernel)

private def box26376_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_2_gram5_run0 : Option (Grid 12) := box26376_2_gram5_run0Rows.map Grid.ofRows
private theorem box26376_2_gram5_run0_eq : (box26376_2_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_2_gram5_run0 := by decide +kernel

private theorem box26376_2_gram5_run : box26376_2_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_2_gram5_run0 :=
  box26376_2_gram5_run0_eq

def box26376_2_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_2_gram5_checked : box26376_2_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram5_run (by decide +kernel)

def box26376_2_gram3 : Tree 12 := .split 0 0x0 3 11 (-142967438601902) box26376_2_gram4 box26376_2_gram5
private theorem box26376_2_gram3_checked : box26376_2_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram3_run box26376_2_gram3_left_eq box26376_2_gram3_right_eq box26376_2_gram4_checked box26376_2_gram5_checked

def box26376_2_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (81025793345986) box26376_2_gram2 box26376_2_gram3
private theorem box26376_2_gram1_checked : box26376_2_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_2_gram1_run box26376_2_gram1_left_eq box26376_2_gram1_right_eq box26376_2_gram2_checked box26376_2_gram3_checked

private theorem box26376_2_gram6_run : box26376_2_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_2_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_2_gram0_right

private def box26376_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram0_right 0 0 1 11 (81850186793530) false).map Grid.toRows)
private def box26376_2_gram6_left : Option (Grid 12) := box26376_2_gram6_leftRows.map Grid.ofRows
private theorem box26376_2_gram6_left_eq : splitChild? row26376Orientation.signs box26376_2_gram0_right 0 0 1 11 (81850186793530) false = box26376_2_gram6_left := by decide +kernel

private def box26376_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram0_right 0 0 1 11 (81850186793530) true).map Grid.toRows)
private def box26376_2_gram6_right : Option (Grid 12) := box26376_2_gram6_rightRows.map Grid.ofRows
private theorem box26376_2_gram6_right_eq : splitChild? row26376Orientation.signs box26376_2_gram0_right 0 0 1 11 (81850186793530) true = box26376_2_gram6_right := by decide +kernel

private def box26376_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram6_left.bind (run row26376Orientation.signs 32 0x329032404230321042b632b6b29363b193419041b4312160b3a892a7a297b9a591a563b46094b49396b1ba51a9519041b431603191bab3a892a7a297a1b5b1a5a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_2_gram7_run0 : Option (Grid 12) := box26376_2_gram7_run0Rows.map Grid.ofRows
private theorem box26376_2_gram7_run0_eq : (box26376_2_gram6_left.bind (run row26376Orientation.signs 32 0x329032404230321042b632b6b29363b193419041b4312160b3a892a7a297b9a591a563b46094b49396b1ba51a9519041b431603191bab3a892a7a297a1b5b1a5a395a9b1ba81ba51)) = box26376_2_gram7_run0 := by decide +kernel

private def box26376_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram7_run0.bind (run row26376Orientation.signs 4 0x3290324042303210))).map Grid.toRows)
private def box26376_2_gram7_run32 : Option (Grid 12) := box26376_2_gram7_run32Rows.map Grid.ofRows
private theorem box26376_2_gram7_run32_eq : (box26376_2_gram7_run0.bind (run row26376Orientation.signs 4 0x3290324042303210)) = box26376_2_gram7_run32 := by decide +kernel

private theorem box26376_2_gram7_run : box26376_2_gram6_left.bind (run row26376Orientation.signs 36 0x329032404230321042b632b6b29363b193419041b4312160b3a892a7a297b9a591a563b46094b49396b1ba51a9519041b431603191bab3a892a7a297a1b5b1a5a395a9b1ba81ba51) = box26376_2_gram7_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x329032404230321042b632b6b29363b193419041b4312160b3a892a7a297b9a591a563b46094b49396b1ba51a9519041b431603191bab3a892a7a297a1b5b1a5a395a9b1ba81ba51 box26376_2_gram7_run0_eq (box26376_2_gram7_run32_eq)

def box26376_2_gram7 : Tree 12 := .close 36 0x329032404230321042b632b6b29363b193419041b4312160b3a892a7a297b9a591a563b46094b49396b1ba51a9519041b431603191bab3a892a7a297a1b5b1a5a395a9b1ba81ba51
private theorem box26376_2_gram7_checked : box26376_2_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram7_run (by decide +kernel)

private def box26376_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_2_gram8_run0 : Option (Grid 12) := box26376_2_gram8_run0Rows.map Grid.ofRows
private theorem box26376_2_gram8_run0_eq : (box26376_2_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_2_gram8_run0 := by decide +kernel

private theorem box26376_2_gram8_run : box26376_2_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_2_gram8_run0 :=
  box26376_2_gram8_run0_eq

private def box26376_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram8_run0 0 0 3 11 (-59451440440161) false).map Grid.toRows)
private def box26376_2_gram8_left : Option (Grid 12) := box26376_2_gram8_leftRows.map Grid.ofRows
private theorem box26376_2_gram8_left_eq : splitChild? row26376Orientation.signs box26376_2_gram8_run0 0 0 3 11 (-59451440440161) false = box26376_2_gram8_left := by decide +kernel

private def box26376_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram8_run0 0 0 3 11 (-59451440440161) true).map Grid.toRows)
private def box26376_2_gram8_right : Option (Grid 12) := box26376_2_gram8_rightRows.map Grid.ofRows
private theorem box26376_2_gram8_right_eq : splitChild? row26376Orientation.signs box26376_2_gram8_run0 0 0 3 11 (-59451440440161) true = box26376_2_gram8_right := by decide +kernel

private def box26376_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_2_gram9_run0 : Option (Grid 12) := box26376_2_gram9_run0Rows.map Grid.ofRows
private theorem box26376_2_gram9_run0_eq : (box26376_2_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_2_gram9_run0 := by decide +kernel

private theorem box26376_2_gram9_run : box26376_2_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_2_gram9_run0 :=
  box26376_2_gram9_run0_eq

private def box26376_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram9_run0 0 0 1 11 (110465578225891) false).map Grid.toRows)
private def box26376_2_gram9_left : Option (Grid 12) := box26376_2_gram9_leftRows.map Grid.ofRows
private theorem box26376_2_gram9_left_eq : splitChild? row26376Orientation.signs box26376_2_gram9_run0 0 0 1 11 (110465578225891) false = box26376_2_gram9_left := by decide +kernel

private def box26376_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram9_run0 0 0 1 11 (110465578225891) true).map Grid.toRows)
private def box26376_2_gram9_right : Option (Grid 12) := box26376_2_gram9_rightRows.map Grid.ofRows
private theorem box26376_2_gram9_right_eq : splitChild? row26376Orientation.signs box26376_2_gram9_run0 0 0 1 11 (110465578225891) true = box26376_2_gram9_right := by decide +kernel

private def box26376_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram9_left.bind (run row26376Orientation.signs 8 0xb9a3ba83a3b8b3a8ba53a395a9b3ba81))).map Grid.toRows)
private def box26376_2_gram10_run0 : Option (Grid 12) := box26376_2_gram10_run0Rows.map Grid.ofRows
private theorem box26376_2_gram10_run0_eq : (box26376_2_gram9_left.bind (run row26376Orientation.signs 8 0xb9a3ba83a3b8b3a8ba53a395a9b3ba81)) = box26376_2_gram10_run0 := by decide +kernel

private theorem box26376_2_gram10_run : box26376_2_gram9_left.bind (run row26376Orientation.signs 8 0xb9a3ba83a3b8b3a8ba53a395a9b3ba81) = box26376_2_gram10_run0 :=
  box26376_2_gram10_run0_eq

def box26376_2_gram10 : Tree 12 := .close 8 0xb9a3ba83a3b8b3a8ba53a395a9b3ba81
private theorem box26376_2_gram10_checked : box26376_2_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram10_run (by decide +kernel)

private def box26376_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram9_right.bind (run row26376Orientation.signs 32 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a395b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395a9b3ba81))).map Grid.toRows)
private def box26376_2_gram11_run0 : Option (Grid 12) := box26376_2_gram11_run0Rows.map Grid.ofRows
private theorem box26376_2_gram11_run0_eq : (box26376_2_gram9_right.bind (run row26376Orientation.signs 32 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a395b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395a9b3ba81)) = box26376_2_gram11_run0 := by decide +kernel

private def box26376_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram11_run0.bind (run row26376Orientation.signs 2 0xba9898a5))).map Grid.toRows)
private def box26376_2_gram11_run32 : Option (Grid 12) := box26376_2_gram11_run32Rows.map Grid.ofRows
private theorem box26376_2_gram11_run32_eq : (box26376_2_gram11_run0.bind (run row26376Orientation.signs 2 0xba9898a5)) = box26376_2_gram11_run32 := by decide +kernel

private theorem box26376_2_gram11_run : box26376_2_gram9_right.bind (run row26376Orientation.signs 34 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a395b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395a9b3ba81) = box26376_2_gram11_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a395b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395a9b3ba81 box26376_2_gram11_run0_eq (box26376_2_gram11_run32_eq)

def box26376_2_gram11 : Tree 12 := .close 34 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a395b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395a9b3ba81
private theorem box26376_2_gram11_checked : box26376_2_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram11_run (by decide +kernel)

def box26376_2_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (110465578225891) box26376_2_gram10 box26376_2_gram11
private theorem box26376_2_gram9_checked : box26376_2_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_2_gram9_run box26376_2_gram9_left_eq box26376_2_gram9_right_eq box26376_2_gram10_checked box26376_2_gram11_checked

private theorem box26376_2_gram12_run : box26376_2_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_2_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_2_gram8_right

private def box26376_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram8_right 0 0 1 11 (110465578225891) false).map Grid.toRows)
private def box26376_2_gram12_left : Option (Grid 12) := box26376_2_gram12_leftRows.map Grid.ofRows
private theorem box26376_2_gram12_left_eq : splitChild? row26376Orientation.signs box26376_2_gram8_right 0 0 1 11 (110465578225891) false = box26376_2_gram12_left := by decide +kernel

private def box26376_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram8_right 0 0 1 11 (110465578225891) true).map Grid.toRows)
private def box26376_2_gram12_right : Option (Grid 12) := box26376_2_gram12_rightRows.map Grid.ofRows
private theorem box26376_2_gram12_right_eq : splitChild? row26376Orientation.signs box26376_2_gram8_right 0 0 1 11 (110465578225891) true = box26376_2_gram12_right := by decide +kernel

private def box26376_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram12_left.bind (run row26376Orientation.signs 1 0xba81))).map Grid.toRows)
private def box26376_2_gram13_run0 : Option (Grid 12) := box26376_2_gram13_run0Rows.map Grid.ofRows
private theorem box26376_2_gram13_run0_eq : (box26376_2_gram12_left.bind (run row26376Orientation.signs 1 0xba81)) = box26376_2_gram13_run0 := by decide +kernel

private theorem box26376_2_gram13_run : box26376_2_gram12_left.bind (run row26376Orientation.signs 1 0xba81) = box26376_2_gram13_run0 :=
  box26376_2_gram13_run0_eq

private def box26376_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram13_run0 0 0 3 11 (-37602485182024) false).map Grid.toRows)
private def box26376_2_gram13_left : Option (Grid 12) := box26376_2_gram13_leftRows.map Grid.ofRows
private theorem box26376_2_gram13_left_eq : splitChild? row26376Orientation.signs box26376_2_gram13_run0 0 0 3 11 (-37602485182024) false = box26376_2_gram13_left := by decide +kernel

private def box26376_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram13_run0 0 0 3 11 (-37602485182024) true).map Grid.toRows)
private def box26376_2_gram13_right : Option (Grid 12) := box26376_2_gram13_rightRows.map Grid.ofRows
private theorem box26376_2_gram13_right_eq : splitChild? row26376Orientation.signs box26376_2_gram13_run0 0 0 3 11 (-37602485182024) true = box26376_2_gram13_right := by decide +kernel

private def box26376_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram13_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_2_gram14_run0 : Option (Grid 12) := box26376_2_gram14_run0Rows.map Grid.ofRows
private theorem box26376_2_gram14_run0_eq : (box26376_2_gram13_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_2_gram14_run0 := by decide +kernel

private theorem box26376_2_gram14_run : box26376_2_gram13_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_2_gram14_run0 :=
  box26376_2_gram14_run0_eq

private def box26376_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram14_run0 0 0 1 11 (96157882509710) false).map Grid.toRows)
private def box26376_2_gram14_left : Option (Grid 12) := box26376_2_gram14_leftRows.map Grid.ofRows
private theorem box26376_2_gram14_left_eq : splitChild? row26376Orientation.signs box26376_2_gram14_run0 0 0 1 11 (96157882509710) false = box26376_2_gram14_left := by decide +kernel

private def box26376_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram14_run0 0 0 1 11 (96157882509710) true).map Grid.toRows)
private def box26376_2_gram14_right : Option (Grid 12) := box26376_2_gram14_rightRows.map Grid.ofRows
private theorem box26376_2_gram14_right_eq : splitChild? row26376Orientation.signs box26376_2_gram14_run0 0 0 1 11 (96157882509710) true = box26376_2_gram14_right := by decide +kernel

private def box26376_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram14_left.bind (run row26376Orientation.signs 18 0xa297a9b3a2b192b1ba81b26121b0b210a3b892a791b381b3b953a9b153b1ba81ba51b031))).map Grid.toRows)
private def box26376_2_gram15_run0 : Option (Grid 12) := box26376_2_gram15_run0Rows.map Grid.ofRows
private theorem box26376_2_gram15_run0_eq : (box26376_2_gram14_left.bind (run row26376Orientation.signs 18 0xa297a9b3a2b192b1ba81b26121b0b210a3b892a791b381b3b953a9b153b1ba81ba51b031)) = box26376_2_gram15_run0 := by decide +kernel

private theorem box26376_2_gram15_run : box26376_2_gram14_left.bind (run row26376Orientation.signs 18 0xa297a9b3a2b192b1ba81b26121b0b210a3b892a791b381b3b953a9b153b1ba81ba51b031) = box26376_2_gram15_run0 :=
  box26376_2_gram15_run0_eq

def box26376_2_gram15 : Tree 12 := .close 18 0xa297a9b3a2b192b1ba81b26121b0b210a3b892a791b381b3b953a9b153b1ba81ba51b031
private theorem box26376_2_gram15_checked : box26376_2_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram15_run (by decide +kernel)

private def box26376_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram14_right.bind (run row26376Orientation.signs 24 0x321032b921b992a7a297a9b3b261a26121b0a3b8a6b565b3ba53ba81b26121b0a39563b4a9b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_2_gram16_run0 : Option (Grid 12) := box26376_2_gram16_run0Rows.map Grid.ofRows
private theorem box26376_2_gram16_run0_eq : (box26376_2_gram14_right.bind (run row26376Orientation.signs 24 0x321032b921b992a7a297a9b3b261a26121b0a3b8a6b565b3ba53ba81b26121b0a39563b4a9b381b3b95353b1b431b031)) = box26376_2_gram16_run0 := by decide +kernel

private theorem box26376_2_gram16_run : box26376_2_gram14_right.bind (run row26376Orientation.signs 24 0x321032b921b992a7a297a9b3b261a26121b0a3b8a6b565b3ba53ba81b26121b0a39563b4a9b381b3b95353b1b431b031) = box26376_2_gram16_run0 :=
  box26376_2_gram16_run0_eq

def box26376_2_gram16 : Tree 12 := .close 24 0x321032b921b992a7a297a9b3b261a26121b0a3b8a6b565b3ba53ba81b26121b0a39563b4a9b381b3b95353b1b431b031
private theorem box26376_2_gram16_checked : box26376_2_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram16_run (by decide +kernel)

def box26376_2_gram14 : Tree 12 := .split 1 0xa3b8 1 11 (96157882509710) box26376_2_gram15 box26376_2_gram16
private theorem box26376_2_gram14_checked : box26376_2_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_2_gram14_run box26376_2_gram14_left_eq box26376_2_gram14_right_eq box26376_2_gram15_checked box26376_2_gram16_checked

private def box26376_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram13_right.bind (run row26376Orientation.signs 21 0xa29792b3a2b1b26121402130321092a742b632b6a9b121b0b21063b491b3b493b093b95353b1b431b031))).map Grid.toRows)
private def box26376_2_gram17_run0 : Option (Grid 12) := box26376_2_gram17_run0Rows.map Grid.ofRows
private theorem box26376_2_gram17_run0_eq : (box26376_2_gram13_right.bind (run row26376Orientation.signs 21 0xa29792b3a2b1b26121402130321092a742b632b6a9b121b0b21063b491b3b493b093b95353b1b431b031)) = box26376_2_gram17_run0 := by decide +kernel

private theorem box26376_2_gram17_run : box26376_2_gram13_right.bind (run row26376Orientation.signs 21 0xa29792b3a2b1b26121402130321092a742b632b6a9b121b0b21063b491b3b493b093b95353b1b431b031) = box26376_2_gram17_run0 :=
  box26376_2_gram17_run0_eq

def box26376_2_gram17 : Tree 12 := .close 21 0xa29792b3a2b1b26121402130321092a742b632b6a9b121b0b21063b491b3b493b093b95353b1b431b031
private theorem box26376_2_gram17_checked : box26376_2_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram17_run (by decide +kernel)

def box26376_2_gram13 : Tree 12 := .split 1 0xba81 3 11 (-37602485182024) box26376_2_gram14 box26376_2_gram17
private theorem box26376_2_gram13_checked : box26376_2_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_2_gram13_run box26376_2_gram13_left_eq box26376_2_gram13_right_eq box26376_2_gram14_checked box26376_2_gram17_checked

private def box26376_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b165b1))).map Grid.toRows)
private def box26376_2_gram18_run0 : Option (Grid 12) := box26376_2_gram18_run0Rows.map Grid.ofRows
private theorem box26376_2_gram18_run0_eq : (box26376_2_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b165b1)) = box26376_2_gram18_run0 := by decide +kernel

private theorem box26376_2_gram18_run : box26376_2_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b165b1) = box26376_2_gram18_run0 :=
  box26376_2_gram18_run0_eq

private def box26376_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram18_run0 0 0 3 11 (-37602485182024) false).map Grid.toRows)
private def box26376_2_gram18_left : Option (Grid 12) := box26376_2_gram18_leftRows.map Grid.ofRows
private theorem box26376_2_gram18_left_eq : splitChild? row26376Orientation.signs box26376_2_gram18_run0 0 0 3 11 (-37602485182024) false = box26376_2_gram18_left := by decide +kernel

private def box26376_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram18_run0 0 0 3 11 (-37602485182024) true).map Grid.toRows)
private def box26376_2_gram18_right : Option (Grid 12) := box26376_2_gram18_rightRows.map Grid.ofRows
private theorem box26376_2_gram18_right_eq : splitChild? row26376Orientation.signs box26376_2_gram18_run0 0 0 3 11 (-37602485182024) true = box26376_2_gram18_right := by decide +kernel

private def box26376_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram18_left.bind (run row26376Orientation.signs 2 0xa3b891b3))).map Grid.toRows)
private def box26376_2_gram19_run0 : Option (Grid 12) := box26376_2_gram19_run0Rows.map Grid.ofRows
private theorem box26376_2_gram19_run0_eq : (box26376_2_gram18_left.bind (run row26376Orientation.signs 2 0xa3b891b3)) = box26376_2_gram19_run0 := by decide +kernel

private theorem box26376_2_gram19_run : box26376_2_gram18_left.bind (run row26376Orientation.signs 2 0xa3b891b3) = box26376_2_gram19_run0 :=
  box26376_2_gram19_run0_eq

private def box26376_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram19_run0 0 0 1 11 (122362266755700) false).map Grid.toRows)
private def box26376_2_gram19_left : Option (Grid 12) := box26376_2_gram19_leftRows.map Grid.ofRows
private theorem box26376_2_gram19_left_eq : splitChild? row26376Orientation.signs box26376_2_gram19_run0 0 0 1 11 (122362266755700) false = box26376_2_gram19_left := by decide +kernel

private def box26376_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram19_run0 0 0 1 11 (122362266755700) true).map Grid.toRows)
private def box26376_2_gram19_right : Option (Grid 12) := box26376_2_gram19_rightRows.map Grid.ofRows
private theorem box26376_2_gram19_right_eq : splitChild? row26376Orientation.signs box26376_2_gram19_run0 0 0 1 11 (122362266755700) true = box26376_2_gram19_right := by decide +kernel

private def box26376_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram19_left.bind (run row26376Orientation.signs 25 0x321032b921b992a7a297a9b3ba839253b261a261526121b0a3b8a6b5ba83ba53b26121b0a395b953a9b165b153b1ba81b031))).map Grid.toRows)
private def box26376_2_gram20_run0 : Option (Grid 12) := box26376_2_gram20_run0Rows.map Grid.ofRows
private theorem box26376_2_gram20_run0_eq : (box26376_2_gram19_left.bind (run row26376Orientation.signs 25 0x321032b921b992a7a297a9b3ba839253b261a261526121b0a3b8a6b5ba83ba53b26121b0a395b953a9b165b153b1ba81b031)) = box26376_2_gram20_run0 := by decide +kernel

private theorem box26376_2_gram20_run : box26376_2_gram19_left.bind (run row26376Orientation.signs 25 0x321032b921b992a7a297a9b3ba839253b261a261526121b0a3b8a6b5ba83ba53b26121b0a395b953a9b165b153b1ba81b031) = box26376_2_gram20_run0 :=
  box26376_2_gram20_run0_eq

def box26376_2_gram20 : Tree 12 := .close 25 0x321032b921b992a7a297a9b3ba839253b261a261526121b0a3b8a6b5ba83ba53b26121b0a395b953a9b165b153b1ba81b031
private theorem box26376_2_gram20_checked : box26376_2_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram20_run (by decide +kernel)

private def box26376_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram19_right.bind (run row26376Orientation.signs 32 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681634160416031a3b861b5b16586b165b163b1ba81))).map Grid.toRows)
private def box26376_2_gram21_run0 : Option (Grid 12) := box26376_2_gram21_run0Rows.map Grid.ofRows
private theorem box26376_2_gram21_run0_eq : (box26376_2_gram19_right.bind (run row26376Orientation.signs 32 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681634160416031a3b861b5b16586b165b163b1ba81)) = box26376_2_gram21_run0 := by decide +kernel

private def box26376_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram21_run0.bind (run row26376Orientation.signs 3 0xa62121303210))).map Grid.toRows)
private def box26376_2_gram21_run32 : Option (Grid 12) := box26376_2_gram21_run32Rows.map Grid.ofRows
private theorem box26376_2_gram21_run32_eq : (box26376_2_gram21_run0.bind (run row26376Orientation.signs 3 0xa62121303210)) = box26376_2_gram21_run32 := by decide +kernel

private theorem box26376_2_gram21_run : box26376_2_gram19_right.bind (run row26376Orientation.signs 35 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681634160416031a3b861b5b16586b165b163b1ba81) = box26376_2_gram21_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681634160416031a3b861b5b16586b165b163b1ba81 box26376_2_gram21_run0_eq (box26376_2_gram21_run32_eq)

def box26376_2_gram21 : Tree 12 := .close 35 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681634160416031a3b861b5b16586b165b163b1ba81
private theorem box26376_2_gram21_checked : box26376_2_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram21_run (by decide +kernel)

def box26376_2_gram19 : Tree 12 := .split 2 0xa3b891b3 1 11 (122362266755700) box26376_2_gram20 box26376_2_gram21
private theorem box26376_2_gram19_checked : box26376_2_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram18_left = true :=
  Tree.checkToFrom_split_eq box26376_2_gram19_run box26376_2_gram19_left_eq box26376_2_gram19_right_eq box26376_2_gram20_checked box26376_2_gram21_checked

private theorem box26376_2_gram22_run : box26376_2_gram18_right.bind (run row26376Orientation.signs 0 0x0) = box26376_2_gram18_right :=
  run_from_zero row26376Orientation.signs 0 box26376_2_gram18_right

private def box26376_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram18_right 0 0 1 11 (122362266755700) false).map Grid.toRows)
private def box26376_2_gram22_left : Option (Grid 12) := box26376_2_gram22_leftRows.map Grid.ofRows
private theorem box26376_2_gram22_left_eq : splitChild? row26376Orientation.signs box26376_2_gram18_right 0 0 1 11 (122362266755700) false = box26376_2_gram22_left := by decide +kernel

private def box26376_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_2_gram18_right 0 0 1 11 (122362266755700) true).map Grid.toRows)
private def box26376_2_gram22_right : Option (Grid 12) := box26376_2_gram22_rightRows.map Grid.ofRows
private theorem box26376_2_gram22_right_eq : splitChild? row26376Orientation.signs box26376_2_gram18_right 0 0 1 11 (122362266755700) true = box26376_2_gram22_right := by decide +kernel

private def box26376_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram22_left.bind (run row26376Orientation.signs 19 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b153b1ba81b261b031))).map Grid.toRows)
private def box26376_2_gram23_run0 : Option (Grid 12) := box26376_2_gram23_run0Rows.map Grid.ofRows
private theorem box26376_2_gram23_run0_eq : (box26376_2_gram22_left.bind (run row26376Orientation.signs 19 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b153b1ba81b261b031)) = box26376_2_gram23_run0 := by decide +kernel

private theorem box26376_2_gram23_run : box26376_2_gram22_left.bind (run row26376Orientation.signs 19 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b153b1ba81b261b031) = box26376_2_gram23_run0 :=
  box26376_2_gram23_run0_eq

def box26376_2_gram23 : Tree 12 := .close 19 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b153b1ba81b261b031
private theorem box26376_2_gram23_checked : box26376_2_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_2_gram23_run (by decide +kernel)

private def box26376_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram22_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a16592b3b953a9b165b15361b261a2618261a62121b03210a297b16592b3b953a9b165b163b153b1b261a26121b082b661b563b491b3b261b431b031))).map Grid.toRows)
private def box26376_2_gram24_run0 : Option (Grid 12) := box26376_2_gram24_run0Rows.map Grid.ofRows
private theorem box26376_2_gram24_run0_eq : (box26376_2_gram22_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a16592b3b953a9b165b15361b261a2618261a62121b03210a297b16592b3b953a9b165b163b153b1b261a26121b082b661b563b491b3b261b431b031)) = box26376_2_gram24_run0 := by decide +kernel

private def box26376_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_2_gram24_run0.bind (run row26376Orientation.signs 3 0x321032b921a8))).map Grid.toRows)
private def box26376_2_gram24_run32 : Option (Grid 12) := box26376_2_gram24_run32Rows.map Grid.ofRows
private theorem box26376_2_gram24_run32_eq : (box26376_2_gram24_run0.bind (run row26376Orientation.signs 3 0x321032b921a8)) = box26376_2_gram24_run32 := by decide +kernel

private theorem box26376_2_gram24_run : box26376_2_gram22_right.bind (run row26376Orientation.signs 35 0x321032b921a892a7a297a16592b3b953a9b165b15361b261a2618261a62121b03210a297b16592b3b953a9b165b163b153b1b261a26121b082b661b563b491b3b261b431b031) = box26376_2_gram24_run32 :=
  run_from_eq row26376Orientation.signs 32 3 0x321032b921a892a7a297a16592b3b953a9b165b15361b261a2618261a62121b03210a297b16592b3b953a9b165b163b153b1b261a26121b082b661b563b491b3b261b431b031 box26376_2_gram24_run0_eq (box26376_2_gram24_run32_eq)

def box26376_2_gram24 : Tree 12 := .close 35 0x321032b921a892a7a297a16592b3b953a9b165b15361b261a2618261a62121b03210a297b16592b3b953a9b165b163b153b1b261a26121b082b661b563b491b3b261b431b031
private theorem box26376_2_gram24_checked : box26376_2_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box26376_2_gram24_run (by decide +kernel)

def box26376_2_gram22 : Tree 12 := .split 0 0x0 1 11 (122362266755700) box26376_2_gram23 box26376_2_gram24
private theorem box26376_2_gram22_checked : box26376_2_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram22_run box26376_2_gram22_left_eq box26376_2_gram22_right_eq box26376_2_gram23_checked box26376_2_gram24_checked

def box26376_2_gram18 : Tree 12 := .split 9 0xb16565b1a681a651a6b861b5b16586b165b1 3 11 (-37602485182024) box26376_2_gram19 box26376_2_gram22
private theorem box26376_2_gram18_checked : box26376_2_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram18_run box26376_2_gram18_left_eq box26376_2_gram18_right_eq box26376_2_gram19_checked box26376_2_gram22_checked

def box26376_2_gram12 : Tree 12 := .split 0 0x0 1 11 (110465578225891) box26376_2_gram13 box26376_2_gram18
private theorem box26376_2_gram12_checked : box26376_2_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram12_run box26376_2_gram12_left_eq box26376_2_gram12_right_eq box26376_2_gram13_checked box26376_2_gram18_checked

def box26376_2_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-59451440440161) box26376_2_gram9 box26376_2_gram12
private theorem box26376_2_gram8_checked : box26376_2_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram8_run box26376_2_gram8_left_eq box26376_2_gram8_right_eq box26376_2_gram9_checked box26376_2_gram12_checked

def box26376_2_gram6 : Tree 12 := .split 0 0x0 1 11 (81850186793530) box26376_2_gram7 box26376_2_gram8
private theorem box26376_2_gram6_checked : box26376_2_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_2_gram6_run box26376_2_gram6_left_eq box26376_2_gram6_right_eq box26376_2_gram7_checked box26376_2_gram8_checked

def box26376_2_gram0 : Tree 12 := .split 6 0x321091b5b16521609043a651 3 11 (-103149350956436) box26376_2_gram1 box26376_2_gram6
private theorem box26376_2_gram0_checked : box26376_2_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_2_start = true :=
  Tree.checkToFrom_split_eq box26376_2_gram0_run box26376_2_gram0_left_eq box26376_2_gram0_right_eq box26376_2_gram1_checked box26376_2_gram6_checked

def box26376_2 : CoherenceTree 12 := .box box26376_2_gram0

theorem box26376_2_checked : box26376_2.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26376_2_gram0)
    box26376_2_start_eq box26376_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
