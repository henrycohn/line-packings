module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box26376_1_start : Option (Grid 12) := box26376_1_startRows.map Grid.ofRows
private theorem box26376_1_start_eq : (some (angleStart row26376Pattern row26376Cuts (204157319045446, 204526754952379))) = box26376_1_start := by decide +kernel

private def box26376_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_start.bind (run row26376Orientation.signs 2 0x9043a651))).map Grid.toRows)
private def box26376_1_gram0_run0 : Option (Grid 12) := box26376_1_gram0_run0Rows.map Grid.ofRows
private theorem box26376_1_gram0_run0_eq : (box26376_1_start.bind (run row26376Orientation.signs 2 0x9043a651)) = box26376_1_gram0_run0 := by decide +kernel

private theorem box26376_1_gram0_run : box26376_1_start.bind (run row26376Orientation.signs 2 0x9043a651) = box26376_1_gram0_run0 :=
  box26376_1_gram0_run0_eq

private def box26376_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram0_run0 0 0 3 11 (-103020038755019) false).map Grid.toRows)
private def box26376_1_gram0_left : Option (Grid 12) := box26376_1_gram0_leftRows.map Grid.ofRows
private theorem box26376_1_gram0_left_eq : splitChild? row26376Orientation.signs box26376_1_gram0_run0 0 0 3 11 (-103020038755019) false = box26376_1_gram0_left := by decide +kernel

private def box26376_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram0_run0 0 0 3 11 (-103020038755019) true).map Grid.toRows)
private def box26376_1_gram0_right : Option (Grid 12) := box26376_1_gram0_rightRows.map Grid.ofRows
private theorem box26376_1_gram0_right_eq : splitChild? row26376Orientation.signs box26376_1_gram0_run0 0 0 3 11 (-103020038755019) true = box26376_1_gram0_right := by decide +kernel

private def box26376_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_1_gram1_run0 : Option (Grid 12) := box26376_1_gram1_run0Rows.map Grid.ofRows
private theorem box26376_1_gram1_run0_eq : (box26376_1_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_1_gram1_run0 := by decide +kernel

private theorem box26376_1_gram1_run : box26376_1_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_1_gram1_run0 :=
  box26376_1_gram1_run0_eq

private def box26376_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram1_run0 0 0 1 11 (81108184469689) false).map Grid.toRows)
private def box26376_1_gram1_left : Option (Grid 12) := box26376_1_gram1_leftRows.map Grid.ofRows
private theorem box26376_1_gram1_left_eq : splitChild? row26376Orientation.signs box26376_1_gram1_run0 0 0 1 11 (81108184469689) false = box26376_1_gram1_left := by decide +kernel

private def box26376_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram1_run0 0 0 1 11 (81108184469689) true).map Grid.toRows)
private def box26376_1_gram1_right : Option (Grid 12) := box26376_1_gram1_rightRows.map Grid.ofRows
private theorem box26376_1_gram1_right_eq : splitChild? row26376Orientation.signs box26376_1_gram1_run0 0 0 1 11 (81108184469689) true = box26376_1_gram1_right := by decide +kernel

private def box26376_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_1_gram2_run0 : Option (Grid 12) := box26376_1_gram2_run0Rows.map Grid.ofRows
private theorem box26376_1_gram2_run0_eq : (box26376_1_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_1_gram2_run0 := by decide +kernel

private theorem box26376_1_gram2_run : box26376_1_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_1_gram2_run0 :=
  box26376_1_gram2_run0_eq

def box26376_1_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_1_gram2_checked : box26376_1_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram2_run (by decide +kernel)

private theorem box26376_1_gram3_run : box26376_1_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_1_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_1_gram1_right

private def box26376_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram1_right 0 0 3 11 (-142827429931035) false).map Grid.toRows)
private def box26376_1_gram3_left : Option (Grid 12) := box26376_1_gram3_leftRows.map Grid.ofRows
private theorem box26376_1_gram3_left_eq : splitChild? row26376Orientation.signs box26376_1_gram1_right 0 0 3 11 (-142827429931035) false = box26376_1_gram3_left := by decide +kernel

private def box26376_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram1_right 0 0 3 11 (-142827429931035) true).map Grid.toRows)
private def box26376_1_gram3_right : Option (Grid 12) := box26376_1_gram3_rightRows.map Grid.ofRows
private theorem box26376_1_gram3_right_eq : splitChild? row26376Orientation.signs box26376_1_gram1_right 0 0 3 11 (-142827429931035) true = box26376_1_gram3_right := by decide +kernel

private def box26376_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_1_gram4_run0 : Option (Grid 12) := box26376_1_gram4_run0Rows.map Grid.ofRows
private theorem box26376_1_gram4_run0_eq : (box26376_1_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_1_gram4_run0 := by decide +kernel

private theorem box26376_1_gram4_run : box26376_1_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_1_gram4_run0 :=
  box26376_1_gram4_run0_eq

def box26376_1_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_1_gram4_checked : box26376_1_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram4_run (by decide +kernel)

private def box26376_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_1_gram5_run0 : Option (Grid 12) := box26376_1_gram5_run0Rows.map Grid.ofRows
private theorem box26376_1_gram5_run0_eq : (box26376_1_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_1_gram5_run0 := by decide +kernel

private theorem box26376_1_gram5_run : box26376_1_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_1_gram5_run0 :=
  box26376_1_gram5_run0_eq

def box26376_1_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_1_gram5_checked : box26376_1_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram5_run (by decide +kernel)

def box26376_1_gram3 : Tree 12 := .split 0 0x0 3 11 (-142827429931035) box26376_1_gram4 box26376_1_gram5
private theorem box26376_1_gram3_checked : box26376_1_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram3_run box26376_1_gram3_left_eq box26376_1_gram3_right_eq box26376_1_gram4_checked box26376_1_gram5_checked

def box26376_1_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (81108184469689) box26376_1_gram2 box26376_1_gram3
private theorem box26376_1_gram1_checked : box26376_1_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_1_gram1_run box26376_1_gram1_left_eq box26376_1_gram1_right_eq box26376_1_gram2_checked box26376_1_gram3_checked

private theorem box26376_1_gram6_run : box26376_1_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_1_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_1_gram0_right

private def box26376_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram0_right 0 0 1 11 (81307309872646) false).map Grid.toRows)
private def box26376_1_gram6_left : Option (Grid 12) := box26376_1_gram6_leftRows.map Grid.ofRows
private theorem box26376_1_gram6_left_eq : splitChild? row26376Orientation.signs box26376_1_gram0_right 0 0 1 11 (81307309872646) false = box26376_1_gram6_left := by decide +kernel

private def box26376_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram0_right 0 0 1 11 (81307309872646) true).map Grid.toRows)
private def box26376_1_gram6_right : Option (Grid 12) := box26376_1_gram6_rightRows.map Grid.ofRows
private theorem box26376_1_gram6_right_eq : splitChild? row26376Orientation.signs box26376_1_gram0_right 0 0 1 11 (81307309872646) true = box26376_1_gram6_right := by decide +kernel

private def box26376_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram6_left.bind (run row26376Orientation.signs 27 0x312032b621a663b1b2a12160b3a8a29763b46094a6b196b1ba51a9519041b43191baa6b8b3a892a7a297a1b5b1a5a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_1_gram7_run0 : Option (Grid 12) := box26376_1_gram7_run0Rows.map Grid.ofRows
private theorem box26376_1_gram7_run0_eq : (box26376_1_gram6_left.bind (run row26376Orientation.signs 27 0x312032b621a663b1b2a12160b3a8a29763b46094a6b196b1ba51a9519041b43191baa6b8b3a892a7a297a1b5b1a5a395a9b1ba81ba51)) = box26376_1_gram7_run0 := by decide +kernel

private theorem box26376_1_gram7_run : box26376_1_gram6_left.bind (run row26376Orientation.signs 27 0x312032b621a663b1b2a12160b3a8a29763b46094a6b196b1ba51a9519041b43191baa6b8b3a892a7a297a1b5b1a5a395a9b1ba81ba51) = box26376_1_gram7_run0 :=
  box26376_1_gram7_run0_eq

def box26376_1_gram7 : Tree 12 := .close 27 0x312032b621a663b1b2a12160b3a8a29763b46094a6b196b1ba51a9519041b43191baa6b8b3a892a7a297a1b5b1a5a395a9b1ba81ba51
private theorem box26376_1_gram7_checked : box26376_1_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram7_run (by decide +kernel)

private def box26376_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_1_gram8_run0 : Option (Grid 12) := box26376_1_gram8_run0Rows.map Grid.ofRows
private theorem box26376_1_gram8_run0_eq : (box26376_1_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_1_gram8_run0 := by decide +kernel

private theorem box26376_1_gram8_run : box26376_1_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_1_gram8_run0 :=
  box26376_1_gram8_run0_eq

private def box26376_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram8_run0 0 0 3 11 (-58850386492330) false).map Grid.toRows)
private def box26376_1_gram8_left : Option (Grid 12) := box26376_1_gram8_leftRows.map Grid.ofRows
private theorem box26376_1_gram8_left_eq : splitChild? row26376Orientation.signs box26376_1_gram8_run0 0 0 3 11 (-58850386492330) false = box26376_1_gram8_left := by decide +kernel

private def box26376_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram8_run0 0 0 3 11 (-58850386492330) true).map Grid.toRows)
private def box26376_1_gram8_right : Option (Grid 12) := box26376_1_gram8_rightRows.map Grid.ofRows
private theorem box26376_1_gram8_right_eq : splitChild? row26376Orientation.signs box26376_1_gram8_run0 0 0 3 11 (-58850386492330) true = box26376_1_gram8_right := by decide +kernel

private def box26376_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_1_gram9_run0 : Option (Grid 12) := box26376_1_gram9_run0Rows.map Grid.ofRows
private theorem box26376_1_gram9_run0_eq : (box26376_1_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_1_gram9_run0 := by decide +kernel

private theorem box26376_1_gram9_run : box26376_1_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_1_gram9_run0 :=
  box26376_1_gram9_run0_eq

private def box26376_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram9_run0 0 0 1 11 (110197591692386) false).map Grid.toRows)
private def box26376_1_gram9_left : Option (Grid 12) := box26376_1_gram9_leftRows.map Grid.ofRows
private theorem box26376_1_gram9_left_eq : splitChild? row26376Orientation.signs box26376_1_gram9_run0 0 0 1 11 (110197591692386) false = box26376_1_gram9_left := by decide +kernel

private def box26376_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram9_run0 0 0 1 11 (110197591692386) true).map Grid.toRows)
private def box26376_1_gram9_right : Option (Grid 12) := box26376_1_gram9_rightRows.map Grid.ofRows
private theorem box26376_1_gram9_right_eq : splitChild? row26376Orientation.signs box26376_1_gram9_run0 0 0 1 11 (110197591692386) true = box26376_1_gram9_right := by decide +kernel

private def box26376_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram9_left.bind (run row26376Orientation.signs 13 0xba93ba83b3a9a3b8b3a8a9b3ba83ba53a3b8a395a9b1ba81ba51))).map Grid.toRows)
private def box26376_1_gram10_run0 : Option (Grid 12) := box26376_1_gram10_run0Rows.map Grid.ofRows
private theorem box26376_1_gram10_run0_eq : (box26376_1_gram9_left.bind (run row26376Orientation.signs 13 0xba93ba83b3a9a3b8b3a8a9b3ba83ba53a3b8a395a9b1ba81ba51)) = box26376_1_gram10_run0 := by decide +kernel

private theorem box26376_1_gram10_run : box26376_1_gram9_left.bind (run row26376Orientation.signs 13 0xba93ba83b3a9a3b8b3a8a9b3ba83ba53a3b8a395a9b1ba81ba51) = box26376_1_gram10_run0 :=
  box26376_1_gram10_run0_eq

def box26376_1_gram10 : Tree 12 := .close 13 0xba93ba83b3a9a3b8b3a8a9b3ba83ba53a3b8a395a9b1ba81ba51
private theorem box26376_1_gram10_checked : box26376_1_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram10_run (by decide +kernel)

private def box26376_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram9_right.bind (run row26376Orientation.signs 32 0xb9a898b3b9a3ba93ba83984191baa3b8b3a8a1b598a5a395b165a9b384b3ba83ba5365b18561b431a395b165a9b3ba8365b1a3b861b5a395b165a9b386b1ba81))).map Grid.toRows)
private def box26376_1_gram11_run0 : Option (Grid 12) := box26376_1_gram11_run0Rows.map Grid.ofRows
private theorem box26376_1_gram11_run0_eq : (box26376_1_gram9_right.bind (run row26376Orientation.signs 32 0xb9a898b3b9a3ba93ba83984191baa3b8b3a8a1b598a5a395b165a9b384b3ba83ba5365b18561b431a395b165a9b3ba8365b1a3b861b5a395b165a9b386b1ba81)) = box26376_1_gram11_run0 := by decide +kernel

private theorem box26376_1_gram11_run : box26376_1_gram9_right.bind (run row26376Orientation.signs 32 0xb9a898b3b9a3ba93ba83984191baa3b8b3a8a1b598a5a395b165a9b384b3ba83ba5365b18561b431a395b165a9b3ba8365b1a3b861b5a395b165a9b386b1ba81) = box26376_1_gram11_run0 :=
  box26376_1_gram11_run0_eq

def box26376_1_gram11 : Tree 12 := .close 32 0xb9a898b3b9a3ba93ba83984191baa3b8b3a8a1b598a5a395b165a9b384b3ba83ba5365b18561b431a395b165a9b3ba8365b1a3b861b5a395b165a9b386b1ba81
private theorem box26376_1_gram11_checked : box26376_1_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram11_run (by decide +kernel)

def box26376_1_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (110197591692386) box26376_1_gram10 box26376_1_gram11
private theorem box26376_1_gram9_checked : box26376_1_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_1_gram9_run box26376_1_gram9_left_eq box26376_1_gram9_right_eq box26376_1_gram10_checked box26376_1_gram11_checked

private theorem box26376_1_gram12_run : box26376_1_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_1_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_1_gram8_right

private def box26376_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram8_right 0 0 1 11 (110197591692386) false).map Grid.toRows)
private def box26376_1_gram12_left : Option (Grid 12) := box26376_1_gram12_leftRows.map Grid.ofRows
private theorem box26376_1_gram12_left_eq : splitChild? row26376Orientation.signs box26376_1_gram8_right 0 0 1 11 (110197591692386) false = box26376_1_gram12_left := by decide +kernel

private def box26376_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram8_right 0 0 1 11 (110197591692386) true).map Grid.toRows)
private def box26376_1_gram12_right : Option (Grid 12) := box26376_1_gram12_rightRows.map Grid.ofRows
private theorem box26376_1_gram12_right_eq : splitChild? row26376Orientation.signs box26376_1_gram8_right 0 0 1 11 (110197591692386) true = box26376_1_gram12_right := by decide +kernel

private def box26376_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram12_left.bind (run row26376Orientation.signs 4 0xa6b5a9b165b1ba81))).map Grid.toRows)
private def box26376_1_gram13_run0 : Option (Grid 12) := box26376_1_gram13_run0Rows.map Grid.ofRows
private theorem box26376_1_gram13_run0_eq : (box26376_1_gram12_left.bind (run row26376Orientation.signs 4 0xa6b5a9b165b1ba81)) = box26376_1_gram13_run0 := by decide +kernel

private theorem box26376_1_gram13_run : box26376_1_gram12_left.bind (run row26376Orientation.signs 4 0xa6b5a9b165b1ba81) = box26376_1_gram13_run0 :=
  box26376_1_gram13_run0_eq

private def box26376_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram13_run0 0 0 3 11 (-36765560360985) false).map Grid.toRows)
private def box26376_1_gram13_left : Option (Grid 12) := box26376_1_gram13_leftRows.map Grid.ofRows
private theorem box26376_1_gram13_left_eq : splitChild? row26376Orientation.signs box26376_1_gram13_run0 0 0 3 11 (-36765560360985) false = box26376_1_gram13_left := by decide +kernel

private def box26376_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram13_run0 0 0 3 11 (-36765560360985) true).map Grid.toRows)
private def box26376_1_gram13_right : Option (Grid 12) := box26376_1_gram13_rightRows.map Grid.ofRows
private theorem box26376_1_gram13_right_eq : splitChild? row26376Orientation.signs box26376_1_gram13_run0 0 0 3 11 (-36765560360985) true = box26376_1_gram13_right := by decide +kernel

private def box26376_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram13_left.bind (run row26376Orientation.signs 13 0x92a7a681a3b8a1b5a9b3ba5386b1ba81a3b5a39581b3b093b031))).map Grid.toRows)
private def box26376_1_gram14_run0 : Option (Grid 12) := box26376_1_gram14_run0Rows.map Grid.ofRows
private theorem box26376_1_gram14_run0_eq : (box26376_1_gram13_left.bind (run row26376Orientation.signs 13 0x92a7a681a3b8a1b5a9b3ba5386b1ba81a3b5a39581b3b093b031)) = box26376_1_gram14_run0 := by decide +kernel

private theorem box26376_1_gram14_run : box26376_1_gram13_left.bind (run row26376Orientation.signs 13 0x92a7a681a3b8a1b5a9b3ba5386b1ba81a3b5a39581b3b093b031) = box26376_1_gram14_run0 :=
  box26376_1_gram14_run0_eq

private def box26376_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram14_run0 0 0 1 11 (95752450782516) false).map Grid.toRows)
private def box26376_1_gram14_left : Option (Grid 12) := box26376_1_gram14_leftRows.map Grid.ofRows
private theorem box26376_1_gram14_left_eq : splitChild? row26376Orientation.signs box26376_1_gram14_run0 0 0 1 11 (95752450782516) false = box26376_1_gram14_left := by decide +kernel

private def box26376_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram14_run0 0 0 1 11 (95752450782516) true).map Grid.toRows)
private def box26376_1_gram14_right : Option (Grid 12) := box26376_1_gram14_rightRows.map Grid.ofRows
private theorem box26376_1_gram14_right_eq : splitChild? row26376Orientation.signs box26376_1_gram14_run0 0 0 1 11 (95752450782516) true = box26376_1_gram14_right := by decide +kernel

private def box26376_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram14_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b192b1ba81b26121b0b21092a7a297a1b5a9b391b381b3b95353b1a2b1ba81b261ba51b03121b0b210))).map Grid.toRows)
private def box26376_1_gram15_run0 : Option (Grid 12) := box26376_1_gram15_run0Rows.map Grid.ofRows
private theorem box26376_1_gram15_run0_eq : (box26376_1_gram14_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b192b1ba81b26121b0b21092a7a297a1b5a9b391b381b3b95353b1a2b1ba81b261ba51b03121b0b210)) = box26376_1_gram15_run0 := by decide +kernel

private theorem box26376_1_gram15_run : box26376_1_gram14_left.bind (run row26376Orientation.signs 23 0xa972a9b1a2b192b1ba81b26121b0b21092a7a297a1b5a9b391b381b3b95353b1a2b1ba81b261ba51b03121b0b210) = box26376_1_gram15_run0 :=
  box26376_1_gram15_run0_eq

def box26376_1_gram15 : Tree 12 := .close 23 0xa972a9b1a2b192b1ba81b26121b0b21092a7a297a1b5a9b391b381b3b95353b1a2b1ba81b261ba51b03121b0b210
private theorem box26376_1_gram15_checked : box26376_1_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram15_run (by decide +kernel)

private def box26376_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram14_right.bind (run row26376Orientation.signs 14 0x312032b921b992a7a297a9b3ba83b261a26121b0a395b95353b1b031))).map Grid.toRows)
private def box26376_1_gram16_run0 : Option (Grid 12) := box26376_1_gram16_run0Rows.map Grid.ofRows
private theorem box26376_1_gram16_run0_eq : (box26376_1_gram14_right.bind (run row26376Orientation.signs 14 0x312032b921b992a7a297a9b3ba83b261a26121b0a395b95353b1b031)) = box26376_1_gram16_run0 := by decide +kernel

private theorem box26376_1_gram16_run : box26376_1_gram14_right.bind (run row26376Orientation.signs 14 0x312032b921b992a7a297a9b3ba83b261a26121b0a395b95353b1b031) = box26376_1_gram16_run0 :=
  box26376_1_gram16_run0_eq

def box26376_1_gram16 : Tree 12 := .close 14 0x312032b921b992a7a297a9b3ba83b261a26121b0a395b95353b1b031
private theorem box26376_1_gram16_checked : box26376_1_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram16_run (by decide +kernel)

def box26376_1_gram14 : Tree 12 := .split 13 0x92a7a681a3b8a1b5a9b3ba5386b1ba81a3b5a39581b3b093b031 1 11 (95752450782516) box26376_1_gram15 box26376_1_gram16
private theorem box26376_1_gram14_checked : box26376_1_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_1_gram14_run box26376_1_gram14_left_eq box26376_1_gram14_right_eq box26376_1_gram15_checked box26376_1_gram16_checked

private def box26376_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram13_right.bind (run row26376Orientation.signs 17 0xa29792b3a2b1b26121402130321042b632b663b121b0b21063b4b093b953b431b031))).map Grid.toRows)
private def box26376_1_gram17_run0 : Option (Grid 12) := box26376_1_gram17_run0Rows.map Grid.ofRows
private theorem box26376_1_gram17_run0_eq : (box26376_1_gram13_right.bind (run row26376Orientation.signs 17 0xa29792b3a2b1b26121402130321042b632b663b121b0b21063b4b093b953b431b031)) = box26376_1_gram17_run0 := by decide +kernel

private theorem box26376_1_gram17_run : box26376_1_gram13_right.bind (run row26376Orientation.signs 17 0xa29792b3a2b1b26121402130321042b632b663b121b0b21063b4b093b953b431b031) = box26376_1_gram17_run0 :=
  box26376_1_gram17_run0_eq

def box26376_1_gram17 : Tree 12 := .close 17 0xa29792b3a2b1b26121402130321042b632b663b121b0b21063b4b093b953b431b031
private theorem box26376_1_gram17_checked : box26376_1_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram17_run (by decide +kernel)

def box26376_1_gram13 : Tree 12 := .split 4 0xa6b5a9b165b1ba81 3 11 (-36765560360985) box26376_1_gram14 box26376_1_gram17
private theorem box26376_1_gram13_checked : box26376_1_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_1_gram13_run box26376_1_gram13_left_eq box26376_1_gram13_right_eq box26376_1_gram14_checked box26376_1_gram17_checked

private def box26376_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b1ba81))).map Grid.toRows)
private def box26376_1_gram18_run0 : Option (Grid 12) := box26376_1_gram18_run0Rows.map Grid.ofRows
private theorem box26376_1_gram18_run0_eq : (box26376_1_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b1ba81)) = box26376_1_gram18_run0 := by decide +kernel

private theorem box26376_1_gram18_run : box26376_1_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1a681a651a6b861b5b16586b1ba81) = box26376_1_gram18_run0 :=
  box26376_1_gram18_run0_eq

private def box26376_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram18_run0 0 0 3 11 (-36765560360985) false).map Grid.toRows)
private def box26376_1_gram18_left : Option (Grid 12) := box26376_1_gram18_leftRows.map Grid.ofRows
private theorem box26376_1_gram18_left_eq : splitChild? row26376Orientation.signs box26376_1_gram18_run0 0 0 3 11 (-36765560360985) false = box26376_1_gram18_left := by decide +kernel

private def box26376_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram18_run0 0 0 3 11 (-36765560360985) true).map Grid.toRows)
private def box26376_1_gram18_right : Option (Grid 12) := box26376_1_gram18_rightRows.map Grid.ofRows
private theorem box26376_1_gram18_right_eq : splitChild? row26376Orientation.signs box26376_1_gram18_run0 0 0 3 11 (-36765560360985) true = box26376_1_gram18_right := by decide +kernel

private def box26376_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram18_left.bind (run row26376Orientation.signs 4 0x321021606031a3b8))).map Grid.toRows)
private def box26376_1_gram19_run0 : Option (Grid 12) := box26376_1_gram19_run0Rows.map Grid.ofRows
private theorem box26376_1_gram19_run0_eq : (box26376_1_gram18_left.bind (run row26376Orientation.signs 4 0x321021606031a3b8)) = box26376_1_gram19_run0 := by decide +kernel

private theorem box26376_1_gram19_run : box26376_1_gram18_left.bind (run row26376Orientation.signs 4 0x321021606031a3b8) = box26376_1_gram19_run0 :=
  box26376_1_gram19_run0_eq

private def box26376_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram19_run0 0 0 1 11 (122525418287996) false).map Grid.toRows)
private def box26376_1_gram19_left : Option (Grid 12) := box26376_1_gram19_leftRows.map Grid.ofRows
private theorem box26376_1_gram19_left_eq : splitChild? row26376Orientation.signs box26376_1_gram19_run0 0 0 1 11 (122525418287996) false = box26376_1_gram19_left := by decide +kernel

private def box26376_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram19_run0 0 0 1 11 (122525418287996) true).map Grid.toRows)
private def box26376_1_gram19_right : Option (Grid 12) := box26376_1_gram19_rightRows.map Grid.ofRows
private theorem box26376_1_gram19_right_eq : splitChild? row26376Orientation.signs box26376_1_gram19_run0 0 0 1 11 (122525418287996) true = box26376_1_gram19_right := by decide +kernel

private def box26376_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram19_left.bind (run row26376Orientation.signs 32 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b598a5a9b386b385b381b3ba83ba539253814385b163b18561b261526121b092a7a39563b4a9b384b391b3b95365b153b1ba81b431b031))).map Grid.toRows)
private def box26376_1_gram20_run0 : Option (Grid 12) := box26376_1_gram20_run0Rows.map Grid.ofRows
private theorem box26376_1_gram20_run0_eq : (box26376_1_gram19_left.bind (run row26376Orientation.signs 32 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b598a5a9b386b385b381b3ba83ba539253814385b163b18561b261526121b092a7a39563b4a9b384b391b3b95365b153b1ba81b431b031)) = box26376_1_gram20_run0 := by decide +kernel

private def box26376_1_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram20_run0.bind (run row26376Orientation.signs 21 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b8))).map Grid.toRows)
private def box26376_1_gram20_run32 : Option (Grid 12) := box26376_1_gram20_run32Rows.map Grid.ofRows
private theorem box26376_1_gram20_run32_eq : (box26376_1_gram20_run0.bind (run row26376Orientation.signs 21 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b8)) = box26376_1_gram20_run32 := by decide +kernel

private theorem box26376_1_gram20_run : box26376_1_gram19_left.bind (run row26376Orientation.signs 53 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b598a5a9b386b385b381b3ba83ba539253814385b163b18561b261526121b092a7a39563b4a9b384b391b3b95365b153b1ba81b431b031) = box26376_1_gram20_run32 :=
  run_from_eq row26376Orientation.signs 32 21 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b598a5a9b386b385b381b3ba83ba539253814385b163b18561b261526121b092a7a39563b4a9b384b391b3b95365b153b1ba81b431b031 box26376_1_gram20_run0_eq (box26376_1_gram20_run32_eq)

def box26376_1_gram20 : Tree 12 := .close 53 0x21a8a297928782b698a5a9b398b3925387a298b186b185b1b2a182a1b261a2618261526121b03210a3b892a7a29782b6a6b5a1b598a5a9b386b385b381b3ba83ba539253814385b163b18561b261526121b092a7a39563b4a9b384b391b3b95365b153b1ba81b431b031
private theorem box26376_1_gram20_checked : box26376_1_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram20_run (by decide +kernel)

private def box26376_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram19_right.bind (run row26376Orientation.signs 32 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681a651634160416031a3b861b563b1ba81))).map Grid.toRows)
private def box26376_1_gram21_run0 : Option (Grid 12) := box26376_1_gram21_run0Rows.map Grid.ofRows
private theorem box26376_1_gram21_run0_eq : (box26376_1_gram19_right.bind (run row26376Orientation.signs 32 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681a651634160416031a3b861b563b1ba81)) = box26376_1_gram21_run0 := by decide +kernel

private def box26376_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram21_run0.bind (run row26376Orientation.signs 1 0xa621))).map Grid.toRows)
private def box26376_1_gram21_run32 : Option (Grid 12) := box26376_1_gram21_run32Rows.map Grid.ofRows
private theorem box26376_1_gram21_run32_eq : (box26376_1_gram21_run0.bind (run row26376Orientation.signs 1 0xa621)) = box26376_1_gram21_run32 := by decide +kernel

private theorem box26376_1_gram21_run : box26376_1_gram19_right.bind (run row26376Orientation.signs 33 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681a651634160416031a3b861b563b1ba81) = box26376_1_gram21_run32 :=
  run_from_eq row26376Orientation.signs 32 1 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681a651634160416031a3b861b563b1ba81 box26376_1_gram21_run0_eq (box26376_1_gram21_run32_eq)

def box26376_1_gram21 : Tree 12 := .close 33 0xa6212130321032b992a7a297a9b3ba83b953925353b1a681b261a26152612160a395b165a9b386b3b95365b163b153b1a681a651634160416031a3b861b563b1ba81
private theorem box26376_1_gram21_checked : box26376_1_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram21_run (by decide +kernel)

def box26376_1_gram19 : Tree 12 := .split 4 0x321021606031a3b8 1 11 (122525418287996) box26376_1_gram20 box26376_1_gram21
private theorem box26376_1_gram19_checked : box26376_1_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram18_left = true :=
  Tree.checkToFrom_split_eq box26376_1_gram19_run box26376_1_gram19_left_eq box26376_1_gram19_right_eq box26376_1_gram20_checked box26376_1_gram21_checked

private def box26376_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram18_right.bind (run row26376Orientation.signs 2 0x32102160))).map Grid.toRows)
private def box26376_1_gram22_run0 : Option (Grid 12) := box26376_1_gram22_run0Rows.map Grid.ofRows
private theorem box26376_1_gram22_run0_eq : (box26376_1_gram18_right.bind (run row26376Orientation.signs 2 0x32102160)) = box26376_1_gram22_run0 := by decide +kernel

private theorem box26376_1_gram22_run : box26376_1_gram18_right.bind (run row26376Orientation.signs 2 0x32102160) = box26376_1_gram22_run0 :=
  box26376_1_gram22_run0_eq

private def box26376_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram22_run0 0 0 1 11 (122525418287996) false).map Grid.toRows)
private def box26376_1_gram22_left : Option (Grid 12) := box26376_1_gram22_leftRows.map Grid.ofRows
private theorem box26376_1_gram22_left_eq : splitChild? row26376Orientation.signs box26376_1_gram22_run0 0 0 1 11 (122525418287996) false = box26376_1_gram22_left := by decide +kernel

private def box26376_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_1_gram22_run0 0 0 1 11 (122525418287996) true).map Grid.toRows)
private def box26376_1_gram22_right : Option (Grid 12) := box26376_1_gram22_rightRows.map Grid.ofRows
private theorem box26376_1_gram22_right_eq : splitChild? row26376Orientation.signs box26376_1_gram22_run0 0 0 1 11 (122525418287996) true = box26376_1_gram22_right := by decide +kernel

private def box26376_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram22_left.bind (run row26376Orientation.signs 18 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b1ba81b261b031))).map Grid.toRows)
private def box26376_1_gram23_run0 : Option (Grid 12) := box26376_1_gram23_run0Rows.map Grid.ofRows
private theorem box26376_1_gram23_run0_eq : (box26376_1_gram22_left.bind (run row26376Orientation.signs 18 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b1ba81b261b031)) = box26376_1_gram23_run0 := by decide +kernel

private theorem box26376_1_gram23_run : box26376_1_gram22_left.bind (run row26376Orientation.signs 18 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b1ba81b261b031) = box26376_1_gram23_run0 :=
  box26376_1_gram23_run0_eq

def box26376_1_gram23 : Tree 12 := .close 18 0x321032b921a892a7a29792b3a9b1b261a261826121b082b691b3b95386b1ba81b261b031
private theorem box26376_1_gram23_checked : box26376_1_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box26376_1_gram23_run (by decide +kernel)

private def box26376_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_1_gram22_right.bind (run row26376Orientation.signs 30 0x321032b921a892a7a297a16592b3a9b165b1b261a2618261a62121b03210a297b16592b3b953a9b165b153b1b261a26121b082b661b591b3b261b031))).map Grid.toRows)
private def box26376_1_gram24_run0 : Option (Grid 12) := box26376_1_gram24_run0Rows.map Grid.ofRows
private theorem box26376_1_gram24_run0_eq : (box26376_1_gram22_right.bind (run row26376Orientation.signs 30 0x321032b921a892a7a297a16592b3a9b165b1b261a2618261a62121b03210a297b16592b3b953a9b165b153b1b261a26121b082b661b591b3b261b031)) = box26376_1_gram24_run0 := by decide +kernel

private theorem box26376_1_gram24_run : box26376_1_gram22_right.bind (run row26376Orientation.signs 30 0x321032b921a892a7a297a16592b3a9b165b1b261a2618261a62121b03210a297b16592b3b953a9b165b153b1b261a26121b082b661b591b3b261b031) = box26376_1_gram24_run0 :=
  box26376_1_gram24_run0_eq

def box26376_1_gram24 : Tree 12 := .close 30 0x321032b921a892a7a297a16592b3a9b165b1b261a2618261a62121b03210a297b16592b3b953a9b165b153b1b261a26121b082b661b591b3b261b031
private theorem box26376_1_gram24_checked : box26376_1_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box26376_1_gram24_run (by decide +kernel)

def box26376_1_gram22 : Tree 12 := .split 2 0x32102160 1 11 (122525418287996) box26376_1_gram23 box26376_1_gram24
private theorem box26376_1_gram22_checked : box26376_1_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram22_run box26376_1_gram22_left_eq box26376_1_gram22_right_eq box26376_1_gram23_checked box26376_1_gram24_checked

def box26376_1_gram18 : Tree 12 := .split 9 0xb16565b1a681a651a6b861b5b16586b1ba81 3 11 (-36765560360985) box26376_1_gram19 box26376_1_gram22
private theorem box26376_1_gram18_checked : box26376_1_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram18_run box26376_1_gram18_left_eq box26376_1_gram18_right_eq box26376_1_gram19_checked box26376_1_gram22_checked

def box26376_1_gram12 : Tree 12 := .split 0 0x0 1 11 (110197591692386) box26376_1_gram13 box26376_1_gram18
private theorem box26376_1_gram12_checked : box26376_1_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram12_run box26376_1_gram12_left_eq box26376_1_gram12_right_eq box26376_1_gram13_checked box26376_1_gram18_checked

def box26376_1_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-58850386492330) box26376_1_gram9 box26376_1_gram12
private theorem box26376_1_gram8_checked : box26376_1_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram8_run box26376_1_gram8_left_eq box26376_1_gram8_right_eq box26376_1_gram9_checked box26376_1_gram12_checked

def box26376_1_gram6 : Tree 12 := .split 0 0x0 1 11 (81307309872646) box26376_1_gram7 box26376_1_gram8
private theorem box26376_1_gram6_checked : box26376_1_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_1_gram6_run box26376_1_gram6_left_eq box26376_1_gram6_right_eq box26376_1_gram7_checked box26376_1_gram8_checked

def box26376_1_gram0 : Tree 12 := .split 2 0x9043a651 3 11 (-103020038755019) box26376_1_gram1 box26376_1_gram6
private theorem box26376_1_gram0_checked : box26376_1_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_1_start = true :=
  Tree.checkToFrom_split_eq box26376_1_gram0_run box26376_1_gram0_left_eq box26376_1_gram0_right_eq box26376_1_gram1_checked box26376_1_gram6_checked

def box26376_1 : CoherenceTree 12 := .box box26376_1_gram0

theorem box26376_1_checked : box26376_1.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26376_1_gram0)
    box26376_1_start_eq box26376_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
