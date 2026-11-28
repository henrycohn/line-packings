module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26376_3_start : Option (Grid 12) := box26376_3_startRows.map Grid.ofRows
private theorem box26376_3_start_eq : (some (angleStart row26376Pattern row26376Cuts (204896190859312, 205265626766245))) = box26376_3_start := by decide +kernel

private def box26376_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_start.bind (run row26376Orientation.signs 2 0x90432160))).map Grid.toRows)
private def box26376_3_gram0_run0 : Option (Grid 12) := box26376_3_gram0_run0Rows.map Grid.ofRows
private theorem box26376_3_gram0_run0_eq : (box26376_3_start.bind (run row26376Orientation.signs 2 0x90432160)) = box26376_3_gram0_run0 := by decide +kernel

private theorem box26376_3_gram0_run : box26376_3_start.bind (run row26376Orientation.signs 2 0x90432160) = box26376_3_gram0_run0 :=
  box26376_3_gram0_run0_eq

private def box26376_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram0_run0 0 0 3 11 (-103273755954985) false).map Grid.toRows)
private def box26376_3_gram0_left : Option (Grid 12) := box26376_3_gram0_leftRows.map Grid.ofRows
private theorem box26376_3_gram0_left_eq : splitChild? row26376Orientation.signs box26376_3_gram0_run0 0 0 3 11 (-103273755954985) false = box26376_3_gram0_left := by decide +kernel

private def box26376_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram0_run0 0 0 3 11 (-103273755954985) true).map Grid.toRows)
private def box26376_3_gram0_right : Option (Grid 12) := box26376_3_gram0_rightRows.map Grid.ofRows
private theorem box26376_3_gram0_right_eq : splitChild? row26376Orientation.signs box26376_3_gram0_run0 0 0 3 11 (-103273755954985) true = box26376_3_gram0_right := by decide +kernel

private def box26376_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_3_gram1_run0 : Option (Grid 12) := box26376_3_gram1_run0Rows.map Grid.ofRows
private theorem box26376_3_gram1_run0_eq : (box26376_3_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_3_gram1_run0 := by decide +kernel

private theorem box26376_3_gram1_run : box26376_3_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_3_gram1_run0 :=
  box26376_3_gram1_run0_eq

private def box26376_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram1_run0 0 0 1 11 (80943084489594) false).map Grid.toRows)
private def box26376_3_gram1_left : Option (Grid 12) := box26376_3_gram1_leftRows.map Grid.ofRows
private theorem box26376_3_gram1_left_eq : splitChild? row26376Orientation.signs box26376_3_gram1_run0 0 0 1 11 (80943084489594) false = box26376_3_gram1_left := by decide +kernel

private def box26376_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram1_run0 0 0 1 11 (80943084489594) true).map Grid.toRows)
private def box26376_3_gram1_right : Option (Grid 12) := box26376_3_gram1_rightRows.map Grid.ofRows
private theorem box26376_3_gram1_right_eq : splitChild? row26376Orientation.signs box26376_3_gram1_run0 0 0 1 11 (80943084489594) true = box26376_3_gram1_right := by decide +kernel

private def box26376_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_3_gram2_run0 : Option (Grid 12) := box26376_3_gram2_run0Rows.map Grid.ofRows
private theorem box26376_3_gram2_run0_eq : (box26376_3_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_3_gram2_run0 := by decide +kernel

private theorem box26376_3_gram2_run : box26376_3_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_3_gram2_run0 :=
  box26376_3_gram2_run0_eq

def box26376_3_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_3_gram2_checked : box26376_3_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram2_run (by decide +kernel)

private theorem box26376_3_gram3_run : box26376_3_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_3_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_3_gram1_right

private def box26376_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram1_right 0 0 3 11 (-143021594158673) false).map Grid.toRows)
private def box26376_3_gram3_left : Option (Grid 12) := box26376_3_gram3_leftRows.map Grid.ofRows
private theorem box26376_3_gram3_left_eq : splitChild? row26376Orientation.signs box26376_3_gram1_right 0 0 3 11 (-143021594158673) false = box26376_3_gram3_left := by decide +kernel

private def box26376_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram1_right 0 0 3 11 (-143021594158673) true).map Grid.toRows)
private def box26376_3_gram3_right : Option (Grid 12) := box26376_3_gram3_rightRows.map Grid.ofRows
private theorem box26376_3_gram3_right_eq : splitChild? row26376Orientation.signs box26376_3_gram1_right 0 0 3 11 (-143021594158673) true = box26376_3_gram3_right := by decide +kernel

private def box26376_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_3_gram4_run0 : Option (Grid 12) := box26376_3_gram4_run0Rows.map Grid.ofRows
private theorem box26376_3_gram4_run0_eq : (box26376_3_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_3_gram4_run0 := by decide +kernel

private theorem box26376_3_gram4_run : box26376_3_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_3_gram4_run0 :=
  box26376_3_gram4_run0_eq

def box26376_3_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_3_gram4_checked : box26376_3_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram4_run (by decide +kernel)

private def box26376_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_3_gram5_run0 : Option (Grid 12) := box26376_3_gram5_run0Rows.map Grid.ofRows
private theorem box26376_3_gram5_run0_eq : (box26376_3_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_3_gram5_run0 := by decide +kernel

private theorem box26376_3_gram5_run : box26376_3_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_3_gram5_run0 :=
  box26376_3_gram5_run0_eq

def box26376_3_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_3_gram5_checked : box26376_3_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram5_run (by decide +kernel)

def box26376_3_gram3 : Tree 12 := .split 0 0x0 3 11 (-143021594158673) box26376_3_gram4 box26376_3_gram5
private theorem box26376_3_gram3_checked : box26376_3_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram3_run box26376_3_gram3_left_eq box26376_3_gram3_right_eq box26376_3_gram4_checked box26376_3_gram5_checked

def box26376_3_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (80943084489594) box26376_3_gram2 box26376_3_gram3
private theorem box26376_3_gram1_checked : box26376_3_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_3_gram1_run box26376_3_gram1_left_eq box26376_3_gram1_right_eq box26376_3_gram2_checked box26376_3_gram3_checked

private theorem box26376_3_gram6_run : box26376_3_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_3_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_3_gram0_right

private def box26376_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram0_right 0 0 1 11 (82390306424414) false).map Grid.toRows)
private def box26376_3_gram6_left : Option (Grid 12) := box26376_3_gram6_leftRows.map Grid.ofRows
private theorem box26376_3_gram6_left_eq : splitChild? row26376Orientation.signs box26376_3_gram0_right 0 0 1 11 (82390306424414) false = box26376_3_gram6_left := by decide +kernel

private def box26376_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram0_right 0 0 1 11 (82390306424414) true).map Grid.toRows)
private def box26376_3_gram6_right : Option (Grid 12) := box26376_3_gram6_rightRows.map Grid.ofRows
private theorem box26376_3_gram6_right_eq : splitChild? row26376Orientation.signs box26376_3_gram0_right 0 0 1 11 (82390306424414) true = box26376_3_gram6_right := by decide +kernel

private def box26376_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram6_left.bind (run row26376Orientation.signs 32 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094b09396b1a0b1a95193419041b431b031a0b975a9b3a892a7a297b9a598a591a5b093a083a6b1ba51a951b041904185ba91baa6b8a1b5b1a5a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_3_gram7_run0 : Option (Grid 12) := box26376_3_gram7_run0Rows.map Grid.ofRows
private theorem box26376_3_gram7_run0_eq : (box26376_3_gram6_left.bind (run row26376Orientation.signs 32 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094b09396b1a0b1a95193419041b431b031a0b975a9b3a892a7a297b9a598a591a5b093a083a6b1ba51a951b041904185ba91baa6b8a1b5b1a5a395a9b1ba81ba51)) = box26376_3_gram7_run0 := by decide +kernel

private def box26376_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram7_run0.bind (run row26376Orientation.signs 23 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094))).map Grid.toRows)
private def box26376_3_gram7_run32 : Option (Grid 12) := box26376_3_gram7_run32Rows.map Grid.ofRows
private theorem box26376_3_gram7_run32_eq : (box26376_3_gram7_run0.bind (run row26376Orientation.signs 23 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094)) = box26376_3_gram7_run32 := by decide +kernel

private theorem box26376_3_gram7_run : box26376_3_gram6_left.bind (run row26376Orientation.signs 55 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094b09396b1a0b1a95193419041b431b031a0b975a9b3a892a7a297b9a598a591a5b093a083a6b1ba51a951b041904185ba91baa6b8a1b5b1a5a395a9b1ba81ba51) = box26376_3_gram7_run32 :=
  run_from_eq row26376Orientation.signs 32 23 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094b09396b1a0b1a95193419041b431b031a0b975a9b3a892a7a297b9a598a591a5b093a083a6b1ba51a951b041904185ba91baa6b8a1b5b1a5a395a9b1ba81ba51 box26376_3_gram7_run0_eq (box26376_3_gram7_run32_eq)

def box26376_3_gram7 : Tree 12 := .close 55 0x906496b390726072706263b192b176a1b26121b0b290b21071b9b7a970a9b79892a7a297b9a571a5b79563b46094b09396b1a0b1a95193419041b431b031a0b975a9b3a892a7a297b9a598a591a5b093a083a6b1ba51a951b041904185ba91baa6b8a1b5b1a5a395a9b1ba81ba51
private theorem box26376_3_gram7_checked : box26376_3_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram7_run (by decide +kernel)

private def box26376_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_3_gram8_run0 : Option (Grid 12) := box26376_3_gram8_run0Rows.map Grid.ofRows
private theorem box26376_3_gram8_run0_eq : (box26376_3_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_3_gram8_run0 := by decide +kernel

private theorem box26376_3_gram8_run : box26376_3_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_3_gram8_run0 :=
  box26376_3_gram8_run0_eq

private def box26376_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram8_run0 0 0 3 11 (-60051010555814) false).map Grid.toRows)
private def box26376_3_gram8_left : Option (Grid 12) := box26376_3_gram8_leftRows.map Grid.ofRows
private theorem box26376_3_gram8_left_eq : splitChild? row26376Orientation.signs box26376_3_gram8_run0 0 0 3 11 (-60051010555814) false = box26376_3_gram8_left := by decide +kernel

private def box26376_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram8_run0 0 0 3 11 (-60051010555814) true).map Grid.toRows)
private def box26376_3_gram8_right : Option (Grid 12) := box26376_3_gram8_rightRows.map Grid.ofRows
private theorem box26376_3_gram8_right_eq : splitChild? row26376Orientation.signs box26376_3_gram8_run0 0 0 3 11 (-60051010555814) true = box26376_3_gram8_right := by decide +kernel

private def box26376_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_3_gram9_run0 : Option (Grid 12) := box26376_3_gram9_run0Rows.map Grid.ofRows
private theorem box26376_3_gram9_run0_eq : (box26376_3_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_3_gram9_run0 := by decide +kernel

private theorem box26376_3_gram9_run : box26376_3_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_3_gram9_run0 :=
  box26376_3_gram9_run0_eq

private def box26376_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram9_run0 0 0 1 11 (110804222032967) false).map Grid.toRows)
private def box26376_3_gram9_left : Option (Grid 12) := box26376_3_gram9_leftRows.map Grid.ofRows
private theorem box26376_3_gram9_left_eq : splitChild? row26376Orientation.signs box26376_3_gram9_run0 0 0 1 11 (110804222032967) false = box26376_3_gram9_left := by decide +kernel

private def box26376_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram9_run0 0 0 1 11 (110804222032967) true).map Grid.toRows)
private def box26376_3_gram9_right : Option (Grid 12) := box26376_3_gram9_rightRows.map Grid.ofRows
private theorem box26376_3_gram9_right_eq : splitChild? row26376Orientation.signs box26376_3_gram9_run0 0 0 1 11 (110804222032967) true = box26376_3_gram9_right := by decide +kernel

private def box26376_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram9_left.bind (run row26376Orientation.signs 14 0xb3a8ba93a95393baa3b8b3a8a9b3ba83ba53a3b8a395a9b3ba81ba51))).map Grid.toRows)
private def box26376_3_gram10_run0 : Option (Grid 12) := box26376_3_gram10_run0Rows.map Grid.ofRows
private theorem box26376_3_gram10_run0_eq : (box26376_3_gram9_left.bind (run row26376Orientation.signs 14 0xb3a8ba93a95393baa3b8b3a8a9b3ba83ba53a3b8a395a9b3ba81ba51)) = box26376_3_gram10_run0 := by decide +kernel

private theorem box26376_3_gram10_run : box26376_3_gram9_left.bind (run row26376Orientation.signs 14 0xb3a8ba93a95393baa3b8b3a8a9b3ba83ba53a3b8a395a9b3ba81ba51) = box26376_3_gram10_run0 :=
  box26376_3_gram10_run0_eq

def box26376_3_gram10 : Tree 12 := .close 14 0xb3a8ba93a95393baa3b8b3a8a9b3ba83ba53a3b8a395a9b3ba81ba51
private theorem box26376_3_gram10_checked : box26376_3_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram10_run (by decide +kernel)

private def box26376_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram9_right.bind (run row26376Orientation.signs 32 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a9b384b3ba83ba538561b431b3a8a395a9b3ba8365b1a3b861b5a395b165a9b3ba81))).map Grid.toRows)
private def box26376_3_gram11_run0 : Option (Grid 12) := box26376_3_gram11_run0Rows.map Grid.ofRows
private theorem box26376_3_gram11_run0_eq : (box26376_3_gram9_right.bind (run row26376Orientation.signs 32 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a9b384b3ba83ba538561b431b3a8a395a9b3ba8365b1a3b861b5a395b165a9b3ba81)) = box26376_3_gram11_run0 := by decide +kernel

private def box26376_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram11_run0.bind (run row26376Orientation.signs 2 0xba9898a5))).map Grid.toRows)
private def box26376_3_gram11_run32 : Option (Grid 12) := box26376_3_gram11_run32Rows.map Grid.ofRows
private theorem box26376_3_gram11_run32_eq : (box26376_3_gram11_run0.bind (run row26376Orientation.signs 2 0xba9898a5)) = box26376_3_gram11_run32 := by decide +kernel

private theorem box26376_3_gram11_run : box26376_3_gram9_right.bind (run row26376Orientation.signs 34 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a9b384b3ba83ba538561b431b3a8a395a9b3ba8365b1a3b861b5a395b165a9b3ba81) = box26376_3_gram11_run32 :=
  run_from_eq row26376Orientation.signs 32 2 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a9b384b3ba83ba538561b431b3a8a395a9b3ba8365b1a3b861b5a395b165a9b3ba81 box26376_3_gram11_run0_eq (box26376_3_gram11_run32_eq)

def box26376_3_gram11 : Tree 12 := .close 34 0xba9898a5a9b398b385b3b9a3ba93ba83a953984185ba93ba91baa3b8b3a8b9a598a5a9b384b3ba83ba538561b431b3a8a395a9b3ba8365b1a3b861b5a395b165a9b3ba81
private theorem box26376_3_gram11_checked : box26376_3_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram11_run (by decide +kernel)

def box26376_3_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (110804222032967) box26376_3_gram10 box26376_3_gram11
private theorem box26376_3_gram9_checked : box26376_3_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_3_gram9_run box26376_3_gram9_left_eq box26376_3_gram9_right_eq box26376_3_gram10_checked box26376_3_gram11_checked

private theorem box26376_3_gram12_run : box26376_3_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_3_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_3_gram8_right

private def box26376_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram8_right 0 0 1 11 (110804222032967) false).map Grid.toRows)
private def box26376_3_gram12_left : Option (Grid 12) := box26376_3_gram12_leftRows.map Grid.ofRows
private theorem box26376_3_gram12_left_eq : splitChild? row26376Orientation.signs box26376_3_gram8_right 0 0 1 11 (110804222032967) false = box26376_3_gram12_left := by decide +kernel

private def box26376_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram8_right 0 0 1 11 (110804222032967) true).map Grid.toRows)
private def box26376_3_gram12_right : Option (Grid 12) := box26376_3_gram12_rightRows.map Grid.ofRows
private theorem box26376_3_gram12_right_eq : splitChild? row26376Orientation.signs box26376_3_gram8_right 0 0 1 11 (110804222032967) true = box26376_3_gram12_right := by decide +kernel

private def box26376_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram12_left.bind (run row26376Orientation.signs 7 0xb093a083a9b186b1a3b1ba81ba51))).map Grid.toRows)
private def box26376_3_gram13_run0 : Option (Grid 12) := box26376_3_gram13_run0Rows.map Grid.ofRows
private theorem box26376_3_gram13_run0_eq : (box26376_3_gram12_left.bind (run row26376Orientation.signs 7 0xb093a083a9b186b1a3b1ba81ba51)) = box26376_3_gram13_run0 := by decide +kernel

private theorem box26376_3_gram13_run : box26376_3_gram12_left.bind (run row26376Orientation.signs 7 0xb093a083a9b186b1a3b1ba81ba51) = box26376_3_gram13_run0 :=
  box26376_3_gram13_run0_eq

private def box26376_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram13_run0 0 0 3 11 (-38439637856228) false).map Grid.toRows)
private def box26376_3_gram13_left : Option (Grid 12) := box26376_3_gram13_leftRows.map Grid.ofRows
private theorem box26376_3_gram13_left_eq : splitChild? row26376Orientation.signs box26376_3_gram13_run0 0 0 3 11 (-38439637856228) false = box26376_3_gram13_left := by decide +kernel

private def box26376_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram13_run0 0 0 3 11 (-38439637856228) true).map Grid.toRows)
private def box26376_3_gram13_right : Option (Grid 12) := box26376_3_gram13_rightRows.map Grid.ofRows
private theorem box26376_3_gram13_right_eq : splitChild? row26376Orientation.signs box26376_3_gram13_run0 0 0 3 11 (-38439637856228) true = box26376_3_gram13_right := by decide +kernel

private def box26376_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram13_left.bind (run row26376Orientation.signs 4 0xa3b8ba53a39553b1))).map Grid.toRows)
private def box26376_3_gram14_run0 : Option (Grid 12) := box26376_3_gram14_run0Rows.map Grid.ofRows
private theorem box26376_3_gram14_run0_eq : (box26376_3_gram13_left.bind (run row26376Orientation.signs 4 0xa3b8ba53a39553b1)) = box26376_3_gram14_run0 := by decide +kernel

private theorem box26376_3_gram14_run : box26376_3_gram13_left.bind (run row26376Orientation.signs 4 0xa3b8ba53a39553b1) = box26376_3_gram14_run0 :=
  box26376_3_gram14_run0_eq

private def box26376_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram14_run0 0 0 1 11 (96597264228690) false).map Grid.toRows)
private def box26376_3_gram14_left : Option (Grid 12) := box26376_3_gram14_leftRows.map Grid.ofRows
private theorem box26376_3_gram14_left_eq : splitChild? row26376Orientation.signs box26376_3_gram14_run0 0 0 1 11 (96597264228690) false = box26376_3_gram14_left := by decide +kernel

private def box26376_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram14_run0 0 0 1 11 (96597264228690) true).map Grid.toRows)
private def box26376_3_gram14_right : Option (Grid 12) := box26376_3_gram14_rightRows.map Grid.ofRows
private theorem box26376_3_gram14_right_eq : splitChild? row26376Orientation.signs box26376_3_gram14_run0 0 0 1 11 (96597264228690) true = box26376_3_gram14_right := by decide +kernel

private def box26376_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram14_left.bind (run row26376Orientation.signs 21 0x21bab2a992a7a297a9b3a2b192b1ba81b261ba5121b0b21092a7a297a9b391b381b3b95353b1ba81b031))).map Grid.toRows)
private def box26376_3_gram15_run0 : Option (Grid 12) := box26376_3_gram15_run0Rows.map Grid.ofRows
private theorem box26376_3_gram15_run0_eq : (box26376_3_gram14_left.bind (run row26376Orientation.signs 21 0x21bab2a992a7a297a9b3a2b192b1ba81b261ba5121b0b21092a7a297a9b391b381b3b95353b1ba81b031)) = box26376_3_gram15_run0 := by decide +kernel

private theorem box26376_3_gram15_run : box26376_3_gram14_left.bind (run row26376Orientation.signs 21 0x21bab2a992a7a297a9b3a2b192b1ba81b261ba5121b0b21092a7a297a9b391b381b3b95353b1ba81b031) = box26376_3_gram15_run0 :=
  box26376_3_gram15_run0_eq

def box26376_3_gram15 : Tree 12 := .close 21 0x21bab2a992a7a297a9b3a2b192b1ba81b261ba5121b0b21092a7a297a9b391b381b3b95353b1ba81b031
private theorem box26376_3_gram15_checked : box26376_3_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram15_run (by decide +kernel)

private def box26376_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram14_right.bind (run row26376Orientation.signs 32 0x8261824021404230213082b642b632b6b2a182a182a0a297a9b3ba839253a0b152613210a3b892a7a297a1b5a9b386b365b3ba83ba53804321b0a39563b484b381b3b95353b1b431b031))).map Grid.toRows)
private def box26376_3_gram16_run0 : Option (Grid 12) := box26376_3_gram16_run0Rows.map Grid.ofRows
private theorem box26376_3_gram16_run0_eq : (box26376_3_gram14_right.bind (run row26376Orientation.signs 32 0x8261824021404230213082b642b632b6b2a182a182a0a297a9b3ba839253a0b152613210a3b892a7a297a1b5a9b386b365b3ba83ba53804321b0a39563b484b381b3b95353b1b431b031)) = box26376_3_gram16_run0 := by decide +kernel

private def box26376_3_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram16_run0.bind (run row26376Orientation.signs 5 0x82618240214042302130))).map Grid.toRows)
private def box26376_3_gram16_run32 : Option (Grid 12) := box26376_3_gram16_run32Rows.map Grid.ofRows
private theorem box26376_3_gram16_run32_eq : (box26376_3_gram16_run0.bind (run row26376Orientation.signs 5 0x82618240214042302130)) = box26376_3_gram16_run32 := by decide +kernel

private theorem box26376_3_gram16_run : box26376_3_gram14_right.bind (run row26376Orientation.signs 37 0x8261824021404230213082b642b632b6b2a182a182a0a297a9b3ba839253a0b152613210a3b892a7a297a1b5a9b386b365b3ba83ba53804321b0a39563b484b381b3b95353b1b431b031) = box26376_3_gram16_run32 :=
  run_from_eq row26376Orientation.signs 32 5 0x8261824021404230213082b642b632b6b2a182a182a0a297a9b3ba839253a0b152613210a3b892a7a297a1b5a9b386b365b3ba83ba53804321b0a39563b484b381b3b95353b1b431b031 box26376_3_gram16_run0_eq (box26376_3_gram16_run32_eq)

def box26376_3_gram16 : Tree 12 := .close 37 0x8261824021404230213082b642b632b6b2a182a182a0a297a9b3ba839253a0b152613210a3b892a7a297a1b5a9b386b365b3ba83ba53804321b0a39563b484b381b3b95353b1b431b031
private theorem box26376_3_gram16_checked : box26376_3_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram16_run (by decide +kernel)

def box26376_3_gram14 : Tree 12 := .split 4 0xa3b8ba53a39553b1 1 11 (96597264228690) box26376_3_gram15 box26376_3_gram16
private theorem box26376_3_gram14_checked : box26376_3_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_3_gram14_run box26376_3_gram14_left_eq box26376_3_gram14_right_eq box26376_3_gram15_checked box26376_3_gram16_checked

private def box26376_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram13_right.bind (run row26376Orientation.signs 32 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b261826121303210a29782b692b382b3b26121303210a0812130321032b686b3a4838043a9b121b0b210a3b5a39563b490b484b391b380b3b493b95353b1a0b1b431b031))).map Grid.toRows)
private def box26376_3_gram17_run0 : Option (Grid 12) := box26376_3_gram17_run0Rows.map Grid.ofRows
private theorem box26376_3_gram17_run0_eq : (box26376_3_gram13_right.bind (run row26376Orientation.signs 32 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b261826121303210a29782b692b382b3b26121303210a0812130321032b686b3a4838043a9b121b0b210a3b5a39563b490b484b391b380b3b493b95353b1a0b1b431b031)) = box26376_3_gram17_run0 := by decide +kernel

private def box26376_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram17_run0.bind (run row26376Orientation.signs 26 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b2618261))).map Grid.toRows)
private def box26376_3_gram17_run32 : Option (Grid 12) := box26376_3_gram17_run32Rows.map Grid.ofRows
private theorem box26376_3_gram17_run32_eq : (box26376_3_gram17_run0.bind (run row26376Orientation.signs 26 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b2618261)) = box26376_3_gram17_run32 := by decide +kernel

private theorem box26376_3_gram17_run : box26376_3_gram13_right.bind (run row26376Orientation.signs 58 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b261826121303210a29782b692b382b3b26121303210a0812130321032b686b3a4838043a9b121b0b210a3b5a39563b490b484b391b380b3b493b95353b1a0b1b431b031) = box26376_3_gram17_run32 :=
  run_from_eq row26376Orientation.signs 32 26 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b261826121303210a29782b692b382b3b26121303210a0812130321032b686b3a4838043a9b121b0b210a3b5a39563b490b484b391b380b3b493b95353b1a0b1b431b031 box26376_3_gram17_run0_eq (box26376_3_gram17_run32_eq)

def box26376_3_gram17 : Tree 12 := .close 58 0xa092a972a042a28182619241a041a4214280214092a7a29742b692b3b2a182a1a281b261826142802180a29792b382a1b261826121303210a29782b692b382b3b26121303210a0812130321032b686b3a4838043a9b121b0b210a3b5a39563b490b484b391b380b3b493b95353b1a0b1b431b031
private theorem box26376_3_gram17_checked : box26376_3_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram17_run (by decide +kernel)

def box26376_3_gram13 : Tree 12 := .split 7 0xb093a083a9b186b1a3b1ba81ba51 3 11 (-38439637856228) box26376_3_gram14 box26376_3_gram17
private theorem box26376_3_gram13_checked : box26376_3_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_3_gram13_run box26376_3_gram13_left_eq box26376_3_gram13_right_eq box26376_3_gram14_checked box26376_3_gram17_checked

private def box26376_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram12_right.bind (run row26376Orientation.signs 11 0xb16565b1b16565b1a6b861b5b165b04386b1ba81b431))).map Grid.toRows)
private def box26376_3_gram18_run0 : Option (Grid 12) := box26376_3_gram18_run0Rows.map Grid.ofRows
private theorem box26376_3_gram18_run0_eq : (box26376_3_gram12_right.bind (run row26376Orientation.signs 11 0xb16565b1b16565b1a6b861b5b165b04386b1ba81b431)) = box26376_3_gram18_run0 := by decide +kernel

private theorem box26376_3_gram18_run : box26376_3_gram12_right.bind (run row26376Orientation.signs 11 0xb16565b1b16565b1a6b861b5b165b04386b1ba81b431) = box26376_3_gram18_run0 :=
  box26376_3_gram18_run0_eq

private def box26376_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram18_run0 0 0 3 11 (-38439637856228) false).map Grid.toRows)
private def box26376_3_gram18_left : Option (Grid 12) := box26376_3_gram18_leftRows.map Grid.ofRows
private theorem box26376_3_gram18_left_eq : splitChild? row26376Orientation.signs box26376_3_gram18_run0 0 0 3 11 (-38439637856228) false = box26376_3_gram18_left := by decide +kernel

private def box26376_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram18_run0 0 0 3 11 (-38439637856228) true).map Grid.toRows)
private def box26376_3_gram18_right : Option (Grid 12) := box26376_3_gram18_rightRows.map Grid.ofRows
private theorem box26376_3_gram18_right_eq : splitChild? row26376Orientation.signs box26376_3_gram18_run0 0 0 3 11 (-38439637856228) true = box26376_3_gram18_right := by decide +kernel

private def box26376_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram18_left.bind (run row26376Orientation.signs 2 0x3210a3b8))).map Grid.toRows)
private def box26376_3_gram19_run0 : Option (Grid 12) := box26376_3_gram19_run0Rows.map Grid.ofRows
private theorem box26376_3_gram19_run0_eq : (box26376_3_gram18_left.bind (run row26376Orientation.signs 2 0x3210a3b8)) = box26376_3_gram19_run0 := by decide +kernel

private theorem box26376_3_gram19_run : box26376_3_gram18_left.bind (run row26376Orientation.signs 2 0x3210a3b8) = box26376_3_gram19_run0 :=
  box26376_3_gram19_run0_eq

private def box26376_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram19_run0 0 0 1 11 (122215668520746) false).map Grid.toRows)
private def box26376_3_gram19_left : Option (Grid 12) := box26376_3_gram19_leftRows.map Grid.ofRows
private theorem box26376_3_gram19_left_eq : splitChild? row26376Orientation.signs box26376_3_gram19_run0 0 0 1 11 (122215668520746) false = box26376_3_gram19_left := by decide +kernel

private def box26376_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram19_run0 0 0 1 11 (122215668520746) true).map Grid.toRows)
private def box26376_3_gram19_right : Option (Grid 12) := box26376_3_gram19_rightRows.map Grid.ofRows
private theorem box26376_3_gram19_right_eq : splitChild? row26376Orientation.signs box26376_3_gram19_run0 0 0 1 11 (122215668520746) true = box26376_3_gram19_right := by decide +kernel

private def box26376_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram19_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b0321086b1b26121b082b681b38143b26121b084b353b1b431b031))).map Grid.toRows)
private def box26376_3_gram20_run0 : Option (Grid 12) := box26376_3_gram20_run0Rows.map Grid.ofRows
private theorem box26376_3_gram20_run0_eq : (box26376_3_gram19_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b0321086b1b26121b082b681b38143b26121b084b353b1b431b031)) = box26376_3_gram20_run0 := by decide +kernel

private theorem box26376_3_gram20_run : box26376_3_gram19_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b0321086b1b26121b082b681b38143b26121b084b353b1b431b031) = box26376_3_gram20_run0 :=
  box26376_3_gram20_run0_eq

def box26376_3_gram20 : Tree 12 := .close 26 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b0321086b1b26121b082b681b38143b26121b084b353b1b431b031
private theorem box26376_3_gram20_checked : box26376_3_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram20_run (by decide +kernel)

private def box26376_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram19_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a261826152612160325082b6a395b165a9b386b384b3ba8365b163b153b150b1a681526163416041b431b0316031a3b861b5a395b165a9b3b95386b165b163b153b1ba81b261))).map Grid.toRows)
private def box26376_3_gram21_run0 : Option (Grid 12) := box26376_3_gram21_run0Rows.map Grid.ofRows
private theorem box26376_3_gram21_run0_eq : (box26376_3_gram19_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a261826152612160325082b6a395b165a9b386b384b3ba8365b163b153b150b1a681526163416041b431b0316031a3b861b5a395b165a9b3b95386b165b163b153b1ba81b261)) = box26376_3_gram21_run0 := by decide +kernel

private def box26376_3_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram21_run0.bind (run row26376Orientation.signs 15 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a26182615261))).map Grid.toRows)
private def box26376_3_gram21_run32 : Option (Grid 12) := box26376_3_gram21_run32Rows.map Grid.ofRows
private theorem box26376_3_gram21_run32_eq : (box26376_3_gram21_run0.bind (run row26376Orientation.signs 15 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a26182615261)) = box26376_3_gram21_run32 := by decide +kernel

private theorem box26376_3_gram21_run : box26376_3_gram19_right.bind (run row26376Orientation.signs 47 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a261826152612160325082b6a395b165a9b386b384b3ba8365b163b153b150b1a681526163416041b431b0316031a3b861b5a395b165a9b3b95386b165b163b153b1ba81b261) = box26376_3_gram21_run32 :=
  run_from_eq row26376Orientation.signs 32 15 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a261826152612160325082b6a395b165a9b386b384b3ba8365b163b153b150b1a681526163416041b431b0316031a3b861b5a395b165a9b3b95386b165b163b153b1ba81b261 box26376_3_gram21_run0_eq (box26376_3_gram21_run32_eq)

def box26376_3_gram21 : Tree 12 := .close 47 0x321032b921a892a7a297a9b3ba83b9539253814353b1b261a261826152612160325082b6a395b165a9b386b384b3ba8365b163b153b150b1a681526163416041b431b0316031a3b861b5a395b165a9b3b95386b165b163b153b1ba81b261
private theorem box26376_3_gram21_checked : box26376_3_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram21_run (by decide +kernel)

def box26376_3_gram19 : Tree 12 := .split 2 0x3210a3b8 1 11 (122215668520746) box26376_3_gram20 box26376_3_gram21
private theorem box26376_3_gram19_checked : box26376_3_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram18_left = true :=
  Tree.checkToFrom_split_eq box26376_3_gram19_run box26376_3_gram19_left_eq box26376_3_gram19_right_eq box26376_3_gram20_checked box26376_3_gram21_checked

private def box26376_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram18_right.bind (run row26376Orientation.signs 2 0x3210b031))).map Grid.toRows)
private def box26376_3_gram22_run0 : Option (Grid 12) := box26376_3_gram22_run0Rows.map Grid.ofRows
private theorem box26376_3_gram22_run0_eq : (box26376_3_gram18_right.bind (run row26376Orientation.signs 2 0x3210b031)) = box26376_3_gram22_run0 := by decide +kernel

private theorem box26376_3_gram22_run : box26376_3_gram18_right.bind (run row26376Orientation.signs 2 0x3210b031) = box26376_3_gram22_run0 :=
  box26376_3_gram22_run0_eq

private def box26376_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram22_run0 0 0 1 11 (122215668520746) false).map Grid.toRows)
private def box26376_3_gram22_left : Option (Grid 12) := box26376_3_gram22_leftRows.map Grid.ofRows
private theorem box26376_3_gram22_left_eq : splitChild? row26376Orientation.signs box26376_3_gram22_run0 0 0 1 11 (122215668520746) false = box26376_3_gram22_left := by decide +kernel

private def box26376_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_3_gram22_run0 0 0 1 11 (122215668520746) true).map Grid.toRows)
private def box26376_3_gram22_right : Option (Grid 12) := box26376_3_gram22_rightRows.map Grid.ofRows
private theorem box26376_3_gram22_right_eq : splitChild? row26376Orientation.signs box26376_3_gram22_run0 0 0 1 11 (122215668520746) true = box26376_3_gram22_right := by decide +kernel

private def box26376_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram22_left.bind (run row26376Orientation.signs 29 0x21a8a29782b6a16592b3a972b261a261a62121b03210a29765b392b3a9b1a681b26121b0b210321063b491b3b95386b153b1b261b431b03121b0))).map Grid.toRows)
private def box26376_3_gram23_run0 : Option (Grid 12) := box26376_3_gram23_run0Rows.map Grid.ofRows
private theorem box26376_3_gram23_run0_eq : (box26376_3_gram22_left.bind (run row26376Orientation.signs 29 0x21a8a29782b6a16592b3a972b261a261a62121b03210a29765b392b3a9b1a681b26121b0b210321063b491b3b95386b153b1b261b431b03121b0)) = box26376_3_gram23_run0 := by decide +kernel

private theorem box26376_3_gram23_run : box26376_3_gram22_left.bind (run row26376Orientation.signs 29 0x21a8a29782b6a16592b3a972b261a261a62121b03210a29765b392b3a9b1a681b26121b0b210321063b491b3b95386b153b1b261b431b03121b0) = box26376_3_gram23_run0 :=
  box26376_3_gram23_run0_eq

def box26376_3_gram23 : Tree 12 := .close 29 0x21a8a29782b6a16592b3a972b261a261a62121b03210a29765b392b3a9b1a681b26121b0b210321063b491b3b95386b153b1b261b431b03121b0
private theorem box26376_3_gram23_checked : box26376_3_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_3_gram23_run (by decide +kernel)

private def box26376_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_3_gram22_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a16592b3b261a2618261a62121b03210a297b16592b3b953a9b165b153b1a681b261b03121b082b661b5b16591b386b165b1b261b031))).map Grid.toRows)
private def box26376_3_gram24_run0 : Option (Grid 12) := box26376_3_gram24_run0Rows.map Grid.ofRows
private theorem box26376_3_gram24_run0_eq : (box26376_3_gram22_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a16592b3b261a2618261a62121b03210a297b16592b3b953a9b165b153b1a681b261b03121b082b661b5b16591b386b165b1b261b031)) = box26376_3_gram24_run0 := by decide +kernel

private theorem box26376_3_gram24_run : box26376_3_gram22_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a297a16592b3b261a2618261a62121b03210a297b16592b3b953a9b165b153b1a681b261b03121b082b661b5b16591b386b165b1b261b031) = box26376_3_gram24_run0 :=
  box26376_3_gram24_run0_eq

def box26376_3_gram24 : Tree 12 := .close 32 0x321032b921a892a7a297a16592b3b261a2618261a62121b03210a297b16592b3b953a9b165b153b1a681b261b03121b082b661b5b16591b386b165b1b261b031
private theorem box26376_3_gram24_checked : box26376_3_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box26376_3_gram24_run (by decide +kernel)

def box26376_3_gram22 : Tree 12 := .split 2 0x3210b031 1 11 (122215668520746) box26376_3_gram23 box26376_3_gram24
private theorem box26376_3_gram22_checked : box26376_3_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram22_run box26376_3_gram22_left_eq box26376_3_gram22_right_eq box26376_3_gram23_checked box26376_3_gram24_checked

def box26376_3_gram18 : Tree 12 := .split 11 0xb16565b1b16565b1a6b861b5b165b04386b1ba81b431 3 11 (-38439637856228) box26376_3_gram19 box26376_3_gram22
private theorem box26376_3_gram18_checked : box26376_3_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram18_run box26376_3_gram18_left_eq box26376_3_gram18_right_eq box26376_3_gram19_checked box26376_3_gram22_checked

def box26376_3_gram12 : Tree 12 := .split 0 0x0 1 11 (110804222032967) box26376_3_gram13 box26376_3_gram18
private theorem box26376_3_gram12_checked : box26376_3_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram12_run box26376_3_gram12_left_eq box26376_3_gram12_right_eq box26376_3_gram13_checked box26376_3_gram18_checked

def box26376_3_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-60051010555814) box26376_3_gram9 box26376_3_gram12
private theorem box26376_3_gram8_checked : box26376_3_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram8_run box26376_3_gram8_left_eq box26376_3_gram8_right_eq box26376_3_gram9_checked box26376_3_gram12_checked

def box26376_3_gram6 : Tree 12 := .split 0 0x0 1 11 (82390306424414) box26376_3_gram7 box26376_3_gram8
private theorem box26376_3_gram6_checked : box26376_3_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_3_gram6_run box26376_3_gram6_left_eq box26376_3_gram6_right_eq box26376_3_gram7_checked box26376_3_gram8_checked

def box26376_3_gram0 : Tree 12 := .split 2 0x90432160 3 11 (-103273755954985) box26376_3_gram1 box26376_3_gram6
private theorem box26376_3_gram0_checked : box26376_3_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_3_start = true :=
  Tree.checkToFrom_split_eq box26376_3_gram0_run box26376_3_gram0_left_eq box26376_3_gram0_right_eq box26376_3_gram1_checked box26376_3_gram6_checked

def box26376_3 : CoherenceTree 12 := .box box26376_3_gram0

theorem box26376_3_checked : box26376_3.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26376_3_gram0)
    box26376_3_start_eq box26376_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
