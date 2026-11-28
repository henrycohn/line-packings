module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26376_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box26376_4_start : Option (Grid 12) := box26376_4_startRows.map Grid.ofRows
private theorem box26376_4_start_eq : (some (angleStart row26376Pattern row26376Cuts (205265626766245, 205635062673177))) = box26376_4_start := by decide +kernel

private def box26376_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_start.bind (run row26376Orientation.signs 2 0x90432160))).map Grid.toRows)
private def box26376_4_gram0_run0 : Option (Grid 12) := box26376_4_gram0_run0Rows.map Grid.ofRows
private theorem box26376_4_gram0_run0_eq : (box26376_4_start.bind (run row26376Orientation.signs 2 0x90432160)) = box26376_4_gram0_run0 := by decide +kernel

private theorem box26376_4_gram0_run : box26376_4_start.bind (run row26376Orientation.signs 2 0x90432160) = box26376_4_gram0_run0 :=
  box26376_4_gram0_run0_eq

private def box26376_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram0_run0 0 0 3 11 (-103393239753495) false).map Grid.toRows)
private def box26376_4_gram0_left : Option (Grid 12) := box26376_4_gram0_leftRows.map Grid.ofRows
private theorem box26376_4_gram0_left_eq : splitChild? row26376Orientation.signs box26376_4_gram0_run0 0 0 3 11 (-103393239753495) false = box26376_4_gram0_left := by decide +kernel

private def box26376_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram0_run0 0 0 3 11 (-103393239753495) true).map Grid.toRows)
private def box26376_4_gram0_right : Option (Grid 12) := box26376_4_gram0_rightRows.map Grid.ofRows
private theorem box26376_4_gram0_right_eq : splitChild? row26376Orientation.signs box26376_4_gram0_run0 0 0 3 11 (-103393239753495) true = box26376_4_gram0_right := by decide +kernel

private def box26376_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53))).map Grid.toRows)
private def box26376_4_gram1_run0 : Option (Grid 12) := box26376_4_gram1_run0Rows.map Grid.ofRows
private theorem box26376_4_gram1_run0_eq : (box26376_4_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53)) = box26376_4_gram1_run0 := by decide +kernel

private theorem box26376_4_gram1_run : box26376_4_gram0_left.bind (run row26376Orientation.signs 2 0xa3b8ba53) = box26376_4_gram1_run0 :=
  box26376_4_gram1_run0_eq

private def box26376_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram1_run0 0 0 1 11 (80860046259966) false).map Grid.toRows)
private def box26376_4_gram1_left : Option (Grid 12) := box26376_4_gram1_leftRows.map Grid.ofRows
private theorem box26376_4_gram1_left_eq : splitChild? row26376Orientation.signs box26376_4_gram1_run0 0 0 1 11 (80860046259966) false = box26376_4_gram1_left := by decide +kernel

private def box26376_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram1_run0 0 0 1 11 (80860046259966) true).map Grid.toRows)
private def box26376_4_gram1_right : Option (Grid 12) := box26376_4_gram1_rightRows.map Grid.ofRows
private theorem box26376_4_gram1_right_eq : splitChild? row26376Orientation.signs box26376_4_gram1_run0 0 0 1 11 (80860046259966) true = box26376_4_gram1_right := by decide +kernel

private def box26376_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51))).map Grid.toRows)
private def box26376_4_gram2_run0 : Option (Grid 12) := box26376_4_gram2_run0Rows.map Grid.ofRows
private theorem box26376_4_gram2_run0_eq : (box26376_4_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51)) = box26376_4_gram2_run0 := by decide +kernel

private theorem box26376_4_gram2_run : box26376_4_gram1_left.bind (run row26376Orientation.signs 4 0xb3a8a395a9b1ba51) = box26376_4_gram2_run0 :=
  box26376_4_gram2_run0_eq

def box26376_4_gram2 : Tree 12 := .close 4 0xb3a8a395a9b1ba51
private theorem box26376_4_gram2_checked : box26376_4_gram2.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram2_run (by decide +kernel)

private theorem box26376_4_gram3_run : box26376_4_gram1_right.bind (run row26376Orientation.signs 0 0x0) = box26376_4_gram1_right :=
  run_from_zero row26376Orientation.signs 0 box26376_4_gram1_right

private def box26376_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram1_right 0 0 3 11 (-143067630530373) false).map Grid.toRows)
private def box26376_4_gram3_left : Option (Grid 12) := box26376_4_gram3_leftRows.map Grid.ofRows
private theorem box26376_4_gram3_left_eq : splitChild? row26376Orientation.signs box26376_4_gram1_right 0 0 3 11 (-143067630530373) false = box26376_4_gram3_left := by decide +kernel

private def box26376_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram1_right 0 0 3 11 (-143067630530373) true).map Grid.toRows)
private def box26376_4_gram3_right : Option (Grid 12) := box26376_4_gram3_rightRows.map Grid.ofRows
private theorem box26376_4_gram3_right_eq : splitChild? row26376Orientation.signs box26376_4_gram1_right 0 0 3 11 (-143067630530373) true = box26376_4_gram3_right := by decide +kernel

private def box26376_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram3_left.bind (run row26376Orientation.signs 1 0xb031))).map Grid.toRows)
private def box26376_4_gram4_run0 : Option (Grid 12) := box26376_4_gram4_run0Rows.map Grid.ofRows
private theorem box26376_4_gram4_run0_eq : (box26376_4_gram3_left.bind (run row26376Orientation.signs 1 0xb031)) = box26376_4_gram4_run0 := by decide +kernel

private theorem box26376_4_gram4_run : box26376_4_gram3_left.bind (run row26376Orientation.signs 1 0xb031) = box26376_4_gram4_run0 :=
  box26376_4_gram4_run0_eq

def box26376_4_gram4 : Tree 12 := .close 1 0xb031
private theorem box26376_4_gram4_checked : box26376_4_gram4.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram4_run (by decide +kernel)

private def box26376_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93))).map Grid.toRows)
private def box26376_4_gram5_run0 : Option (Grid 12) := box26376_4_gram5_run0Rows.map Grid.ofRows
private theorem box26376_4_gram5_run0_eq : (box26376_4_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93)) = box26376_4_gram5_run0 := by decide +kernel

private theorem box26376_4_gram5_run : box26376_4_gram3_right.bind (run row26376Orientation.signs 4 0xb3a8a395a9b3ba93) = box26376_4_gram5_run0 :=
  box26376_4_gram5_run0_eq

def box26376_4_gram5 : Tree 12 := .close 4 0xb3a8a395a9b3ba93
private theorem box26376_4_gram5_checked : box26376_4_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram5_run (by decide +kernel)

def box26376_4_gram3 : Tree 12 := .split 0 0x0 3 11 (-143067630530373) box26376_4_gram4 box26376_4_gram5
private theorem box26376_4_gram3_checked : box26376_4_gram3.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram3_run box26376_4_gram3_left_eq box26376_4_gram3_right_eq box26376_4_gram4_checked box26376_4_gram5_checked

def box26376_4_gram1 : Tree 12 := .split 2 0xa3b8ba53 1 11 (80860046259966) box26376_4_gram2 box26376_4_gram3
private theorem box26376_4_gram1_checked : box26376_4_gram1.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box26376_4_gram1_run box26376_4_gram1_left_eq box26376_4_gram1_right_eq box26376_4_gram2_checked box26376_4_gram3_checked

private theorem box26376_4_gram6_run : box26376_4_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_4_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_4_gram0_right

private def box26376_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram0_right 0 0 1 11 (82927533390818) false).map Grid.toRows)
private def box26376_4_gram6_left : Option (Grid 12) := box26376_4_gram6_leftRows.map Grid.ofRows
private theorem box26376_4_gram6_left_eq : splitChild? row26376Orientation.signs box26376_4_gram0_right 0 0 1 11 (82927533390818) false = box26376_4_gram6_left := by decide +kernel

private def box26376_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram0_right 0 0 1 11 (82927533390818) true).map Grid.toRows)
private def box26376_4_gram6_right : Option (Grid 12) := box26376_4_gram6_rightRows.map Grid.ofRows
private theorem box26376_4_gram6_right_eq : splitChild? row26376Orientation.signs box26376_4_gram0_right 0 0 1 11 (82927533390818) true = box26376_4_gram6_right := by decide +kernel

private def box26376_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram6_left.bind (run row26376Orientation.signs 32 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a598a5b7a571a5609498b196b1a951b05190415041b43198ba85ba54b975a9b3a8b9a591a5a043a6b1ba51a95191baa6b8a1b5b1a5a495a395a9b1ba81ba51b431))).map Grid.toRows)
private def box26376_4_gram7_run0 : Option (Grid 12) := box26376_4_gram7_run0Rows.map Grid.ofRows
private theorem box26376_4_gram7_run0_eq : (box26376_4_gram6_left.bind (run row26376Orientation.signs 32 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a598a5b7a571a5609498b196b1a951b05190415041b43198ba85ba54b975a9b3a8b9a591a5a043a6b1ba51a95191baa6b8a1b5b1a5a495a395a9b1ba81ba51b431)) = box26376_4_gram7_run0 := by decide +kernel

private def box26376_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram7_run0.bind (run row26376Orientation.signs 11 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a5))).map Grid.toRows)
private def box26376_4_gram7_run32 : Option (Grid 12) := box26376_4_gram7_run32Rows.map Grid.ofRows
private theorem box26376_4_gram7_run32_eq : (box26376_4_gram7_run0.bind (run row26376Orientation.signs 11 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a5)) = box26376_4_gram7_run32 := by decide +kernel

private theorem box26376_4_gram7_run : box26376_4_gram6_left.bind (run row26376Orientation.signs 43 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a598a5b7a571a5609498b196b1a951b05190415041b43198ba85ba54b975a9b3a8b9a591a5a043a6b1ba51a95191baa6b8a1b5b1a5a495a395a9b1ba81ba51b431) = box26376_4_gram7_run32 :=
  run_from_eq row26376Orientation.signs 32 11 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a598a5b7a571a5609498b196b1a951b05190415041b43198ba85ba54b975a9b3a8b9a591a5a043a6b1ba51a95191baa6b8a1b5b1a5a495a395a9b1ba81ba51b431 box26376_4_gram7_run0_eq (box26376_4_gram7_run32_eq)

def box26376_4_gram7 : Tree 12 := .close 43 0xa09770947062a0b176a1b03174b971b9b7a9b798b9a598a5b7a571a5609498b196b1a951b05190415041b43198ba85ba54b975a9b3a8b9a591a5a043a6b1ba51a95191baa6b8a1b5b1a5a495a395a9b1ba81ba51b431
private theorem box26376_4_gram7_checked : box26376_4_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram7_run (by decide +kernel)

private def box26376_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box26376_4_gram8_run0 : Option (Grid 12) := box26376_4_gram8_run0Rows.map Grid.ofRows
private theorem box26376_4_gram8_run0_eq : (box26376_4_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041)) = box26376_4_gram8_run0 := by decide +kernel

private theorem box26376_4_gram8_run : box26376_4_gram6_right.bind (run row26376Orientation.signs 2 0xba81b041) = box26376_4_gram8_run0 :=
  box26376_4_gram8_run0_eq

private def box26376_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram8_run0 0 0 3 11 (-60649089840703) false).map Grid.toRows)
private def box26376_4_gram8_left : Option (Grid 12) := box26376_4_gram8_leftRows.map Grid.ofRows
private theorem box26376_4_gram8_left_eq : splitChild? row26376Orientation.signs box26376_4_gram8_run0 0 0 3 11 (-60649089840703) false = box26376_4_gram8_left := by decide +kernel

private def box26376_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram8_run0 0 0 3 11 (-60649089840703) true).map Grid.toRows)
private def box26376_4_gram8_right : Option (Grid 12) := box26376_4_gram8_rightRows.map Grid.ofRows
private theorem box26376_4_gram8_right_eq : splitChild? row26376Orientation.signs box26376_4_gram8_run0 0 0 3 11 (-60649089840703) true = box26376_4_gram8_right := by decide +kernel

private def box26376_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box26376_4_gram9_run0 : Option (Grid 12) := box26376_4_gram9_run0Rows.map Grid.ofRows
private theorem box26376_4_gram9_run0_eq : (box26376_4_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8)) = box26376_4_gram9_run0 := by decide +kernel

private theorem box26376_4_gram9_run : box26376_4_gram8_left.bind (run row26376Orientation.signs 1 0xa3b8) = box26376_4_gram9_run0 :=
  box26376_4_gram9_run0_eq

private def box26376_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram9_run0 0 0 1 11 (111292409579330) false).map Grid.toRows)
private def box26376_4_gram9_left : Option (Grid 12) := box26376_4_gram9_leftRows.map Grid.ofRows
private theorem box26376_4_gram9_left_eq : splitChild? row26376Orientation.signs box26376_4_gram9_run0 0 0 1 11 (111292409579330) false = box26376_4_gram9_left := by decide +kernel

private def box26376_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram9_run0 0 0 1 11 (111292409579330) true).map Grid.toRows)
private def box26376_4_gram9_right : Option (Grid 12) := box26376_4_gram9_rightRows.map Grid.ofRows
private theorem box26376_4_gram9_right_eq : splitChild? row26376Orientation.signs box26376_4_gram9_run0 0 0 1 11 (111292409579330) true = box26376_4_gram9_right := by decide +kernel

private def box26376_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram9_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8a9b3ba93ba83a3b8b3a8ba53a395a9b3ba81))).map Grid.toRows)
private def box26376_4_gram10_run0 : Option (Grid 12) := box26376_4_gram10_run0Rows.map Grid.ofRows
private theorem box26376_4_gram10_run0_eq : (box26376_4_gram9_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8a9b3ba93ba83a3b8b3a8ba53a395a9b3ba81)) = box26376_4_gram10_run0 := by decide +kernel

private theorem box26376_4_gram10_run : box26376_4_gram9_left.bind (run row26376Orientation.signs 11 0xb3a9a3b8a9b3ba93ba83a3b8b3a8ba53a395a9b3ba81) = box26376_4_gram10_run0 :=
  box26376_4_gram10_run0_eq

def box26376_4_gram10 : Tree 12 := .close 11 0xb3a9a3b8a9b3ba93ba83a3b8b3a8ba53a395a9b3ba81
private theorem box26376_4_gram10_checked : box26376_4_gram10.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram10_run (by decide +kernel)

private def box26376_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram9_right.bind (run row26376Orientation.signs 30 0xb9a898a598b3b9a3ba93ba83a953984185ba91baa3b8b3a898a5b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395b165a9b3ba81))).map Grid.toRows)
private def box26376_4_gram11_run0 : Option (Grid 12) := box26376_4_gram11_run0Rows.map Grid.ofRows
private theorem box26376_4_gram11_run0_eq : (box26376_4_gram9_right.bind (run row26376Orientation.signs 30 0xb9a898a598b3b9a3ba93ba83a953984185ba91baa3b8b3a898a5b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395b165a9b3ba81)) = box26376_4_gram11_run0 := by decide +kernel

private theorem box26376_4_gram11_run : box26376_4_gram9_right.bind (run row26376Orientation.signs 30 0xb9a898a598b3b9a3ba93ba83a953984185ba91baa3b8b3a898a5b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395b165a9b3ba81) = box26376_4_gram11_run0 :=
  box26376_4_gram11_run0_eq

def box26376_4_gram11 : Tree 12 := .close 30 0xb9a898a598b3b9a3ba93ba83a953984185ba91baa3b8b3a898a5b165a9b384b3ba83ba538561b431a395a9b3ba8365b1a3b861b5a395b165a9b3ba81
private theorem box26376_4_gram11_checked : box26376_4_gram11.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram11_run (by decide +kernel)

def box26376_4_gram9 : Tree 12 := .split 1 0xa3b8 1 11 (111292409579330) box26376_4_gram10 box26376_4_gram11
private theorem box26376_4_gram9_checked : box26376_4_gram9.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box26376_4_gram9_run box26376_4_gram9_left_eq box26376_4_gram9_right_eq box26376_4_gram10_checked box26376_4_gram11_checked

private theorem box26376_4_gram12_run : box26376_4_gram8_right.bind (run row26376Orientation.signs 0 0x0) = box26376_4_gram8_right :=
  run_from_zero row26376Orientation.signs 0 box26376_4_gram8_right

private def box26376_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram8_right 0 0 1 11 (111292409579330) false).map Grid.toRows)
private def box26376_4_gram12_left : Option (Grid 12) := box26376_4_gram12_leftRows.map Grid.ofRows
private theorem box26376_4_gram12_left_eq : splitChild? row26376Orientation.signs box26376_4_gram8_right 0 0 1 11 (111292409579330) false = box26376_4_gram12_left := by decide +kernel

private def box26376_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram8_right 0 0 1 11 (111292409579330) true).map Grid.toRows)
private def box26376_4_gram12_right : Option (Grid 12) := box26376_4_gram12_rightRows.map Grid.ofRows
private theorem box26376_4_gram12_right_eq : splitChild? row26376Orientation.signs box26376_4_gram8_right 0 0 1 11 (111292409579330) true = box26376_4_gram12_right := by decide +kernel

private def box26376_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram12_left.bind (run row26376Orientation.signs 3 0x904191b3ba81))).map Grid.toRows)
private def box26376_4_gram13_run0 : Option (Grid 12) := box26376_4_gram13_run0Rows.map Grid.ofRows
private theorem box26376_4_gram13_run0_eq : (box26376_4_gram12_left.bind (run row26376Orientation.signs 3 0x904191b3ba81)) = box26376_4_gram13_run0 := by decide +kernel

private theorem box26376_4_gram13_run : box26376_4_gram12_left.bind (run row26376Orientation.signs 3 0x904191b3ba81) = box26376_4_gram13_run0 :=
  box26376_4_gram13_run0_eq

private def box26376_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram13_run0 0 0 3 11 (-39277014884307) false).map Grid.toRows)
private def box26376_4_gram13_left : Option (Grid 12) := box26376_4_gram13_leftRows.map Grid.ofRows
private theorem box26376_4_gram13_left_eq : splitChild? row26376Orientation.signs box26376_4_gram13_run0 0 0 3 11 (-39277014884307) false = box26376_4_gram13_left := by decide +kernel

private def box26376_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram13_run0 0 0 3 11 (-39277014884307) true).map Grid.toRows)
private def box26376_4_gram13_right : Option (Grid 12) := box26376_4_gram13_rightRows.map Grid.ofRows
private theorem box26376_4_gram13_right_eq : splitChild? row26376Orientation.signs box26376_4_gram13_run0 0 0 3 11 (-39277014884307) true = box26376_4_gram13_right := by decide +kernel

private def box26376_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram13_left.bind (run row26376Orientation.signs 1 0xa9b1))).map Grid.toRows)
private def box26376_4_gram14_run0 : Option (Grid 12) := box26376_4_gram14_run0Rows.map Grid.ofRows
private theorem box26376_4_gram14_run0_eq : (box26376_4_gram13_left.bind (run row26376Orientation.signs 1 0xa9b1)) = box26376_4_gram14_run0 := by decide +kernel

private theorem box26376_4_gram14_run : box26376_4_gram13_left.bind (run row26376Orientation.signs 1 0xa9b1) = box26376_4_gram14_run0 :=
  box26376_4_gram14_run0_eq

private def box26376_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram14_run0 0 0 1 11 (97109971485074) false).map Grid.toRows)
private def box26376_4_gram14_left : Option (Grid 12) := box26376_4_gram14_leftRows.map Grid.ofRows
private theorem box26376_4_gram14_left_eq : splitChild? row26376Orientation.signs box26376_4_gram14_run0 0 0 1 11 (97109971485074) false = box26376_4_gram14_left := by decide +kernel

private def box26376_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram14_run0 0 0 1 11 (97109971485074) true).map Grid.toRows)
private def box26376_4_gram14_right : Option (Grid 12) := box26376_4_gram14_rightRows.map Grid.ofRows
private theorem box26376_4_gram14_right_eq : splitChild? row26376Orientation.signs box26376_4_gram14_run0 0 0 1 11 (97109971485074) true = box26376_4_gram14_right := by decide +kernel

private def box26376_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram14_left.bind (run row26376Orientation.signs 13 0x321032b921b992a7a297a9b1a2b1ba81b26121b0b21081b3b031))).map Grid.toRows)
private def box26376_4_gram15_run0 : Option (Grid 12) := box26376_4_gram15_run0Rows.map Grid.ofRows
private theorem box26376_4_gram15_run0_eq : (box26376_4_gram14_left.bind (run row26376Orientation.signs 13 0x321032b921b992a7a297a9b1a2b1ba81b26121b0b21081b3b031)) = box26376_4_gram15_run0 := by decide +kernel

private theorem box26376_4_gram15_run : box26376_4_gram14_left.bind (run row26376Orientation.signs 13 0x321032b921b992a7a297a9b1a2b1ba81b26121b0b21081b3b031) = box26376_4_gram15_run0 :=
  box26376_4_gram15_run0_eq

def box26376_4_gram15 : Tree 12 := .close 13 0x321032b921b992a7a297a9b1a2b1ba81b26121b0b21081b3b031
private theorem box26376_4_gram15_checked : box26376_4_gram15.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram15_run (by decide +kernel)

private def box26376_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram14_right.bind (run row26376Orientation.signs 17 0x92a7a29792a7a9b3ba833210a3b8ba53804321b0a39563b484b3b95353b1b431b031))).map Grid.toRows)
private def box26376_4_gram16_run0 : Option (Grid 12) := box26376_4_gram16_run0Rows.map Grid.ofRows
private theorem box26376_4_gram16_run0_eq : (box26376_4_gram14_right.bind (run row26376Orientation.signs 17 0x92a7a29792a7a9b3ba833210a3b8ba53804321b0a39563b484b3b95353b1b431b031)) = box26376_4_gram16_run0 := by decide +kernel

private theorem box26376_4_gram16_run : box26376_4_gram14_right.bind (run row26376Orientation.signs 17 0x92a7a29792a7a9b3ba833210a3b8ba53804321b0a39563b484b3b95353b1b431b031) = box26376_4_gram16_run0 :=
  box26376_4_gram16_run0_eq

private def box26376_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram16_run0 0 0 3 11 (-49963052362505) false).map Grid.toRows)
private def box26376_4_gram16_left : Option (Grid 12) := box26376_4_gram16_leftRows.map Grid.ofRows
private theorem box26376_4_gram16_left_eq : splitChild? row26376Orientation.signs box26376_4_gram16_run0 0 0 3 11 (-49963052362505) false = box26376_4_gram16_left := by decide +kernel

private def box26376_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram16_run0 0 0 3 11 (-49963052362505) true).map Grid.toRows)
private def box26376_4_gram16_right : Option (Grid 12) := box26376_4_gram16_rightRows.map Grid.ofRows
private theorem box26376_4_gram16_right_eq : splitChild? row26376Orientation.signs box26376_4_gram16_run0 0 0 3 11 (-49963052362505) true = box26376_4_gram16_right := by decide +kernel

private def box26376_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram16_left.bind (run row26376Orientation.signs 22 0xa97292b1b2a1b261a261213091ba92a7a29732b6a6b5a1b563b4a9b365b3b293ba83b953a65363b153b1b431))).map Grid.toRows)
private def box26376_4_gram17_run0 : Option (Grid 12) := box26376_4_gram17_run0Rows.map Grid.ofRows
private theorem box26376_4_gram17_run0_eq : (box26376_4_gram16_left.bind (run row26376Orientation.signs 22 0xa97292b1b2a1b261a261213091ba92a7a29732b6a6b5a1b563b4a9b365b3b293ba83b953a65363b153b1b431)) = box26376_4_gram17_run0 := by decide +kernel

private theorem box26376_4_gram17_run : box26376_4_gram16_left.bind (run row26376Orientation.signs 22 0xa97292b1b2a1b261a261213091ba92a7a29732b6a6b5a1b563b4a9b365b3b293ba83b953a65363b153b1b431) = box26376_4_gram17_run0 :=
  box26376_4_gram17_run0_eq

def box26376_4_gram17 : Tree 12 := .close 22 0xa97292b1b2a1b261a261213091ba92a7a29732b6a6b5a1b563b4a9b365b3b293ba83b953a65363b153b1b431
private theorem box26376_4_gram17_checked : box26376_4_gram17.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram17_run (by decide +kernel)

private def box26376_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram16_right.bind (run row26376Orientation.signs 18 0x82a18240823042302130a29742b632b663b484b382b381b380b3b293b95353b1b431b031))).map Grid.toRows)
private def box26376_4_gram18_run0 : Option (Grid 12) := box26376_4_gram18_run0Rows.map Grid.ofRows
private theorem box26376_4_gram18_run0_eq : (box26376_4_gram16_right.bind (run row26376Orientation.signs 18 0x82a18240823042302130a29742b632b663b484b382b381b380b3b293b95353b1b431b031)) = box26376_4_gram18_run0 := by decide +kernel

private theorem box26376_4_gram18_run : box26376_4_gram16_right.bind (run row26376Orientation.signs 18 0x82a18240823042302130a29742b632b663b484b382b381b380b3b293b95353b1b431b031) = box26376_4_gram18_run0 :=
  box26376_4_gram18_run0_eq

def box26376_4_gram18 : Tree 12 := .close 18 0x82a18240823042302130a29742b632b663b484b382b381b380b3b293b95353b1b431b031
private theorem box26376_4_gram18_checked : box26376_4_gram18.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram18_run (by decide +kernel)

def box26376_4_gram16 : Tree 12 := .split 17 0x92a7a29792a7a9b3ba833210a3b8ba53804321b0a39563b484b3b95353b1b431b031 3 11 (-49963052362505) box26376_4_gram17 box26376_4_gram18
private theorem box26376_4_gram16_checked : box26376_4_gram16.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram16_run box26376_4_gram16_left_eq box26376_4_gram16_right_eq box26376_4_gram17_checked box26376_4_gram18_checked

def box26376_4_gram14 : Tree 12 := .split 1 0xa9b1 1 11 (97109971485074) box26376_4_gram15 box26376_4_gram16
private theorem box26376_4_gram14_checked : box26376_4_gram14.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box26376_4_gram14_run box26376_4_gram14_left_eq box26376_4_gram14_right_eq box26376_4_gram15_checked box26376_4_gram16_checked

private def box26376_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram13_right.bind (run row26376Orientation.signs 15 0x321092a78043a9b121b0b21063b484b380b3b493b093b95353b1b431b031))).map Grid.toRows)
private def box26376_4_gram19_run0 : Option (Grid 12) := box26376_4_gram19_run0Rows.map Grid.ofRows
private theorem box26376_4_gram19_run0_eq : (box26376_4_gram13_right.bind (run row26376Orientation.signs 15 0x321092a78043a9b121b0b21063b484b380b3b493b093b95353b1b431b031)) = box26376_4_gram19_run0 := by decide +kernel

private theorem box26376_4_gram19_run : box26376_4_gram13_right.bind (run row26376Orientation.signs 15 0x321092a78043a9b121b0b21063b484b380b3b493b093b95353b1b431b031) = box26376_4_gram19_run0 :=
  box26376_4_gram19_run0_eq

private def box26376_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram19_run0 0 0 1 11 (97109971485074) false).map Grid.toRows)
private def box26376_4_gram19_left : Option (Grid 12) := box26376_4_gram19_leftRows.map Grid.ofRows
private theorem box26376_4_gram19_left_eq : splitChild? row26376Orientation.signs box26376_4_gram19_run0 0 0 1 11 (97109971485074) false = box26376_4_gram19_left := by decide +kernel

private def box26376_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram19_run0 0 0 1 11 (97109971485074) true).map Grid.toRows)
private def box26376_4_gram19_right : Option (Grid 12) := box26376_4_gram19_rightRows.map Grid.ofRows
private theorem box26376_4_gram19_right_eq : splitChild? row26376Orientation.signs box26376_4_gram19_run0 0 0 1 11 (97109971485074) true = box26376_4_gram19_right := by decide +kernel

private def box26376_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram19_left.bind (run row26376Orientation.signs 22 0x82a1a28182402140823042303210a29742b632b684b392b3b953a9b163b153b1ba81b261ba51b43121b0b210))).map Grid.toRows)
private def box26376_4_gram20_run0 : Option (Grid 12) := box26376_4_gram20_run0Rows.map Grid.ofRows
private theorem box26376_4_gram20_run0_eq : (box26376_4_gram19_left.bind (run row26376Orientation.signs 22 0x82a1a28182402140823042303210a29742b632b684b392b3b953a9b163b153b1ba81b261ba51b43121b0b210)) = box26376_4_gram20_run0 := by decide +kernel

private theorem box26376_4_gram20_run : box26376_4_gram19_left.bind (run row26376Orientation.signs 22 0x82a1a28182402140823042303210a29742b632b684b392b3b953a9b163b153b1ba81b261ba51b43121b0b210) = box26376_4_gram20_run0 :=
  box26376_4_gram20_run0_eq

def box26376_4_gram20 : Tree 12 := .close 22 0x82a1a28182402140823042303210a29742b632b684b392b3b953a9b163b153b1ba81b261ba51b43121b0b210
private theorem box26376_4_gram20_checked : box26376_4_gram20.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram20_run (by decide +kernel)

private def box26376_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram19_right.bind (run row26376Orientation.signs 23 0x321032b921b992a7b261a261a65121402130b210321042b632b6a6b561b563b465b3b953a9b153b1b431b03121b0))).map Grid.toRows)
private def box26376_4_gram21_run0 : Option (Grid 12) := box26376_4_gram21_run0Rows.map Grid.ofRows
private theorem box26376_4_gram21_run0_eq : (box26376_4_gram19_right.bind (run row26376Orientation.signs 23 0x321032b921b992a7b261a261a65121402130b210321042b632b6a6b561b563b465b3b953a9b153b1b431b03121b0)) = box26376_4_gram21_run0 := by decide +kernel

private theorem box26376_4_gram21_run : box26376_4_gram19_right.bind (run row26376Orientation.signs 23 0x321032b921b992a7b261a261a65121402130b210321042b632b6a6b561b563b465b3b953a9b153b1b431b03121b0) = box26376_4_gram21_run0 :=
  box26376_4_gram21_run0_eq

def box26376_4_gram21 : Tree 12 := .close 23 0x321032b921b992a7b261a261a65121402130b210321042b632b6a6b561b563b465b3b953a9b153b1b431b03121b0
private theorem box26376_4_gram21_checked : box26376_4_gram21.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram21_run (by decide +kernel)

def box26376_4_gram19 : Tree 12 := .split 15 0x321092a78043a9b121b0b21063b484b380b3b493b093b95353b1b431b031 1 11 (97109971485074) box26376_4_gram20 box26376_4_gram21
private theorem box26376_4_gram19_checked : box26376_4_gram19.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram13_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram19_run box26376_4_gram19_left_eq box26376_4_gram19_right_eq box26376_4_gram20_checked box26376_4_gram21_checked

def box26376_4_gram13 : Tree 12 := .split 3 0x904191b3ba81 3 11 (-39277014884307) box26376_4_gram14 box26376_4_gram19
private theorem box26376_4_gram13_checked : box26376_4_gram13.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box26376_4_gram13_run box26376_4_gram13_left_eq box26376_4_gram13_right_eq box26376_4_gram14_checked box26376_4_gram19_checked

private def box26376_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1b16565b1a6b861b5b16586b1ba81))).map Grid.toRows)
private def box26376_4_gram22_run0 : Option (Grid 12) := box26376_4_gram22_run0Rows.map Grid.ofRows
private theorem box26376_4_gram22_run0_eq : (box26376_4_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1b16565b1a6b861b5b16586b1ba81)) = box26376_4_gram22_run0 := by decide +kernel

private theorem box26376_4_gram22_run : box26376_4_gram12_right.bind (run row26376Orientation.signs 9 0xb16565b1b16565b1a6b861b5b16586b1ba81) = box26376_4_gram22_run0 :=
  box26376_4_gram22_run0_eq

private def box26376_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram22_run0 0 0 3 11 (-39277014884307) false).map Grid.toRows)
private def box26376_4_gram22_left : Option (Grid 12) := box26376_4_gram22_leftRows.map Grid.ofRows
private theorem box26376_4_gram22_left_eq : splitChild? row26376Orientation.signs box26376_4_gram22_run0 0 0 3 11 (-39277014884307) false = box26376_4_gram22_left := by decide +kernel

private def box26376_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram22_run0 0 0 3 11 (-39277014884307) true).map Grid.toRows)
private def box26376_4_gram22_right : Option (Grid 12) := box26376_4_gram22_rightRows.map Grid.ofRows
private theorem box26376_4_gram22_right_eq : splitChild? row26376Orientation.signs box26376_4_gram22_run0 0 0 3 11 (-39277014884307) true = box26376_4_gram22_right := by decide +kernel

private def box26376_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram22_left.bind (run row26376Orientation.signs 2 0x3210a3b8))).map Grid.toRows)
private def box26376_4_gram23_run0 : Option (Grid 12) := box26376_4_gram23_run0Rows.map Grid.ofRows
private theorem box26376_4_gram23_run0_eq : (box26376_4_gram22_left.bind (run row26376Orientation.signs 2 0x3210a3b8)) = box26376_4_gram23_run0 := by decide +kernel

private theorem box26376_4_gram23_run : box26376_4_gram22_left.bind (run row26376Orientation.signs 2 0x3210a3b8) = box26376_4_gram23_run0 :=
  box26376_4_gram23_run0_eq

private def box26376_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram23_run0 0 0 1 11 (122113395203675) false).map Grid.toRows)
private def box26376_4_gram23_left : Option (Grid 12) := box26376_4_gram23_leftRows.map Grid.ofRows
private theorem box26376_4_gram23_left_eq : splitChild? row26376Orientation.signs box26376_4_gram23_run0 0 0 1 11 (122113395203675) false = box26376_4_gram23_left := by decide +kernel

private def box26376_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram23_run0 0 0 1 11 (122113395203675) true).map Grid.toRows)
private def box26376_4_gram23_right : Option (Grid 12) := box26376_4_gram23_rightRows.map Grid.ofRows
private theorem box26376_4_gram23_right_eq : splitChild? row26376Orientation.signs box26376_4_gram23_run0 0 0 1 11 (122113395203675) true = box26376_4_gram23_right := by decide +kernel

private def box26376_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram23_left.bind (run row26376Orientation.signs 28 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b086b1b26121b0321082b681b38143b26121b084b3b95365b153b1b431b031))).map Grid.toRows)
private def box26376_4_gram24_run0 : Option (Grid 12) := box26376_4_gram24_run0Rows.map Grid.ofRows
private theorem box26376_4_gram24_run0_eq : (box26376_4_gram23_left.bind (run row26376Orientation.signs 28 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b086b1b26121b0321082b681b38143b26121b084b3b95365b153b1b431b031)) = box26376_4_gram24_run0 := by decide +kernel

private theorem box26376_4_gram24_run : box26376_4_gram23_left.bind (run row26376Orientation.signs 28 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b086b1b26121b0321082b681b38143b26121b084b3b95365b153b1b431b031) = box26376_4_gram24_run0 :=
  box26376_4_gram24_run0_eq

def box26376_4_gram24 : Tree 12 := .close 28 0x321032b921a892a7a297a9b39253ba81a281b2618261526121b086b1b26121b0321082b681b38143b26121b084b3b95365b153b1b431b031
private theorem box26376_4_gram24_checked : box26376_4_gram24.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram24_run (by decide +kernel)

private def box26376_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram23_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a9b386b3ba83b9539253814363b153b1b261a26152612160a395b165a9b384b3b95365b153b1a68163416041b4316031a3b8a1b561b586b163b1ba81))).map Grid.toRows)
private def box26376_4_gram25_run0 : Option (Grid 12) := box26376_4_gram25_run0Rows.map Grid.ofRows
private theorem box26376_4_gram25_run0_eq : (box26376_4_gram23_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a9b386b3ba83b9539253814363b153b1b261a26152612160a395b165a9b384b3b95365b153b1a68163416041b4316031a3b8a1b561b586b163b1ba81)) = box26376_4_gram25_run0 := by decide +kernel

private def box26376_4_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram25_run0.bind (run row26376Orientation.signs 4 0x321032b921a892a7))).map Grid.toRows)
private def box26376_4_gram25_run32 : Option (Grid 12) := box26376_4_gram25_run32Rows.map Grid.ofRows
private theorem box26376_4_gram25_run32_eq : (box26376_4_gram25_run0.bind (run row26376Orientation.signs 4 0x321032b921a892a7)) = box26376_4_gram25_run32 := by decide +kernel

private theorem box26376_4_gram25_run : box26376_4_gram23_right.bind (run row26376Orientation.signs 36 0x321032b921a892a7a29782b6a9b386b3ba83b9539253814363b153b1b261a26152612160a395b165a9b384b3b95365b153b1a68163416041b4316031a3b8a1b561b586b163b1ba81) = box26376_4_gram25_run32 :=
  run_from_eq row26376Orientation.signs 32 4 0x321032b921a892a7a29782b6a9b386b3ba83b9539253814363b153b1b261a26152612160a395b165a9b384b3b95365b153b1a68163416041b4316031a3b8a1b561b586b163b1ba81 box26376_4_gram25_run0_eq (box26376_4_gram25_run32_eq)

def box26376_4_gram25 : Tree 12 := .close 36 0x321032b921a892a7a29782b6a9b386b3ba83b9539253814363b153b1b261a26152612160a395b165a9b384b3b95365b153b1a68163416041b4316031a3b8a1b561b586b163b1ba81
private theorem box26376_4_gram25_checked : box26376_4_gram25.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram25_run (by decide +kernel)

def box26376_4_gram23 : Tree 12 := .split 2 0x3210a3b8 1 11 (122113395203675) box26376_4_gram24 box26376_4_gram25
private theorem box26376_4_gram23_checked : box26376_4_gram23.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box26376_4_gram23_run box26376_4_gram23_left_eq box26376_4_gram23_right_eq box26376_4_gram24_checked box26376_4_gram25_checked

private def box26376_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram22_right.bind (run row26376Orientation.signs 1 0x3210))).map Grid.toRows)
private def box26376_4_gram26_run0 : Option (Grid 12) := box26376_4_gram26_run0Rows.map Grid.ofRows
private theorem box26376_4_gram26_run0_eq : (box26376_4_gram22_right.bind (run row26376Orientation.signs 1 0x3210)) = box26376_4_gram26_run0 := by decide +kernel

private theorem box26376_4_gram26_run : box26376_4_gram22_right.bind (run row26376Orientation.signs 1 0x3210) = box26376_4_gram26_run0 :=
  box26376_4_gram26_run0_eq

private def box26376_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram26_run0 0 0 1 11 (122113395203675) false).map Grid.toRows)
private def box26376_4_gram26_left : Option (Grid 12) := box26376_4_gram26_leftRows.map Grid.ofRows
private theorem box26376_4_gram26_left_eq : splitChild? row26376Orientation.signs box26376_4_gram26_run0 0 0 1 11 (122113395203675) false = box26376_4_gram26_left := by decide +kernel

private def box26376_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_4_gram26_run0 0 0 1 11 (122113395203675) true).map Grid.toRows)
private def box26376_4_gram26_right : Option (Grid 12) := box26376_4_gram26_rightRows.map Grid.ofRows
private theorem box26376_4_gram26_right_eq : splitChild? row26376Orientation.signs box26376_4_gram26_run0 0 0 1 11 (122113395203675) true = box26376_4_gram26_right := by decide +kernel

private def box26376_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram26_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b692b3b261a261a62121b03210a2979253a9b1a681b261526121b0b21091b3b95386b165b153b1b031))).map Grid.toRows)
private def box26376_4_gram27_run0 : Option (Grid 12) := box26376_4_gram27_run0Rows.map Grid.ofRows
private theorem box26376_4_gram27_run0_eq : (box26376_4_gram26_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b692b3b261a261a62121b03210a2979253a9b1a681b261526121b0b21091b3b95386b165b153b1b031)) = box26376_4_gram27_run0 := by decide +kernel

private theorem box26376_4_gram27_run : box26376_4_gram26_left.bind (run row26376Orientation.signs 26 0x321032b921a892a7a29782b692b3b261a261a62121b03210a2979253a9b1a681b261526121b0b21091b3b95386b165b153b1b031) = box26376_4_gram27_run0 :=
  box26376_4_gram27_run0_eq

def box26376_4_gram27 : Tree 12 := .close 26 0x321032b921a892a7a29782b692b3b261a261a62121b03210a2979253a9b1a681b261526121b0b21091b3b95386b165b153b1b031
private theorem box26376_4_gram27_checked : box26376_4_gram27.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box26376_4_gram27_run (by decide +kernel)

private def box26376_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram26_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3b953a9b165b15361b261a261a62121b03210a297b16592b391b3b953a9b165b163b153b1a681b261a6516341b03121b061b5b16591b365b1b031))).map Grid.toRows)
private def box26376_4_gram28_run0 : Option (Grid 12) := box26376_4_gram28_run0Rows.map Grid.ofRows
private theorem box26376_4_gram28_run0_eq : (box26376_4_gram26_right.bind (run row26376Orientation.signs 32 0x321032b921a892a7a29782b6a16592b3b953a9b165b15361b261a261a62121b03210a297b16592b391b3b953a9b165b163b153b1a681b261a6516341b03121b061b5b16591b365b1b031)) = box26376_4_gram28_run0 := by decide +kernel

private def box26376_4_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_4_gram28_run0.bind (run row26376Orientation.signs 5 0x321032b921a892a7a297))).map Grid.toRows)
private def box26376_4_gram28_run32 : Option (Grid 12) := box26376_4_gram28_run32Rows.map Grid.ofRows
private theorem box26376_4_gram28_run32_eq : (box26376_4_gram28_run0.bind (run row26376Orientation.signs 5 0x321032b921a892a7a297)) = box26376_4_gram28_run32 := by decide +kernel

private theorem box26376_4_gram28_run : box26376_4_gram26_right.bind (run row26376Orientation.signs 37 0x321032b921a892a7a29782b6a16592b3b953a9b165b15361b261a261a62121b03210a297b16592b391b3b953a9b165b163b153b1a681b261a6516341b03121b061b5b16591b365b1b031) = box26376_4_gram28_run32 :=
  run_from_eq row26376Orientation.signs 32 5 0x321032b921a892a7a29782b6a16592b3b953a9b165b15361b261a261a62121b03210a297b16592b391b3b953a9b165b163b153b1a681b261a6516341b03121b061b5b16591b365b1b031 box26376_4_gram28_run0_eq (box26376_4_gram28_run32_eq)

def box26376_4_gram28 : Tree 12 := .close 37 0x321032b921a892a7a29782b6a16592b3b953a9b165b15361b261a261a62121b03210a297b16592b391b3b953a9b165b163b153b1a681b261a6516341b03121b061b5b16591b365b1b031
private theorem box26376_4_gram28_checked : box26376_4_gram28.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box26376_4_gram28_run (by decide +kernel)

def box26376_4_gram26 : Tree 12 := .split 1 0x3210 1 11 (122113395203675) box26376_4_gram27 box26376_4_gram28
private theorem box26376_4_gram26_checked : box26376_4_gram26.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram26_run box26376_4_gram26_left_eq box26376_4_gram26_right_eq box26376_4_gram27_checked box26376_4_gram28_checked

def box26376_4_gram22 : Tree 12 := .split 9 0xb16565b1b16565b1a6b861b5b16586b1ba81 3 11 (-39277014884307) box26376_4_gram23 box26376_4_gram26
private theorem box26376_4_gram22_checked : box26376_4_gram22.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram22_run box26376_4_gram22_left_eq box26376_4_gram22_right_eq box26376_4_gram23_checked box26376_4_gram26_checked

def box26376_4_gram12 : Tree 12 := .split 0 0x0 1 11 (111292409579330) box26376_4_gram13 box26376_4_gram22
private theorem box26376_4_gram12_checked : box26376_4_gram12.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram12_run box26376_4_gram12_left_eq box26376_4_gram12_right_eq box26376_4_gram13_checked box26376_4_gram22_checked

def box26376_4_gram8 : Tree 12 := .split 2 0xba81b041 3 11 (-60649089840703) box26376_4_gram9 box26376_4_gram12
private theorem box26376_4_gram8_checked : box26376_4_gram8.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram8_run box26376_4_gram8_left_eq box26376_4_gram8_right_eq box26376_4_gram9_checked box26376_4_gram12_checked

def box26376_4_gram6 : Tree 12 := .split 0 0x0 1 11 (82927533390818) box26376_4_gram7 box26376_4_gram8
private theorem box26376_4_gram6_checked : box26376_4_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box26376_4_gram6_run box26376_4_gram6_left_eq box26376_4_gram6_right_eq box26376_4_gram7_checked box26376_4_gram8_checked

def box26376_4_gram0 : Tree 12 := .split 2 0x90432160 3 11 (-103393239753495) box26376_4_gram1 box26376_4_gram6
private theorem box26376_4_gram0_checked : box26376_4_gram0.checkToFrom row26376Orientation.signs (fun _ => false) box26376_4_start = true :=
  Tree.checkToFrom_split_eq box26376_4_gram0_run box26376_4_gram0_left_eq box26376_4_gram0_right_eq box26376_4_gram1_checked box26376_4_gram6_checked

def box26376_4 : CoherenceTree 12 := .box box26376_4_gram0

theorem box26376_4_checked : box26376_4.withAngles row26376Pattern row26376Orientation.signs row26376Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26376Pattern) (s := row26376Orientation.signs) (cuts := row26376Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box26376_4_gram0)
    box26376_4_start_eq box26376_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
