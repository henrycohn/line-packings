module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11391_4_start : Option (Grid 12) := box11391_4_startRows.map Grid.ofRows
private theorem box11391_4_start_eq : (some (angleStart row11391Pattern row11391Cuts (205265626766245, 205635062673177))) = box11391_4_start := by decide +kernel

private def box11391_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_start.bind (run row11391Orientation.signs 9 0x81432130a2b6b276a384a184b37243813270))).map Grid.toRows)
private def box11391_4_gram0_run0 : Option (Grid 12) := box11391_4_gram0_run0Rows.map Grid.ofRows
private theorem box11391_4_gram0_run0_eq : (box11391_4_start.bind (run row11391Orientation.signs 9 0x81432130a2b6b276a384a184b37243813270)) = box11391_4_gram0_run0 := by decide +kernel

private theorem box11391_4_gram0_run : box11391_4_start.bind (run row11391Orientation.signs 9 0x81432130a2b6b276a384a184b37243813270) = box11391_4_gram0_run0 :=
  box11391_4_gram0_run0_eq

private def box11391_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_run0 0 0 5 10 (111770001300543) false).map Grid.toRows)
private def box11391_4_gram0_left : Option (Grid 12) := box11391_4_gram0_leftRows.map Grid.ofRows
private theorem box11391_4_gram0_left_eq : splitChild? row11391Orientation.signs box11391_4_gram0_run0 0 0 5 10 (111770001300543) false = box11391_4_gram0_left := by decide +kernel

private def box11391_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_run0 0 0 5 10 (111770001300543) true).map Grid.toRows)
private def box11391_4_gram0_right : Option (Grid 12) := box11391_4_gram0_rightRows.map Grid.ofRows
private theorem box11391_4_gram0_right_eq : splitChild? row11391Orientation.signs box11391_4_gram0_run0 0 0 5 10 (111770001300543) true = box11391_4_gram0_right := by decide +kernel

private theorem box11391_4_gram1_run : box11391_4_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram0_left

private def box11391_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_left 0 0 5 11 (-108958233930069) false).map Grid.toRows)
private def box11391_4_gram1_left : Option (Grid 12) := box11391_4_gram1_leftRows.map Grid.ofRows
private theorem box11391_4_gram1_left_eq : splitChild? row11391Orientation.signs box11391_4_gram0_left 0 0 5 11 (-108958233930069) false = box11391_4_gram1_left := by decide +kernel

private def box11391_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_left 0 0 5 11 (-108958233930069) true).map Grid.toRows)
private def box11391_4_gram1_right : Option (Grid 12) := box11391_4_gram1_rightRows.map Grid.ofRows
private theorem box11391_4_gram1_right_eq : splitChild? row11391Orientation.signs box11391_4_gram0_left 0 0 5 11 (-108958233930069) true = box11391_4_gram1_right := by decide +kernel

private theorem box11391_4_gram2_run : box11391_4_gram1_left.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram1_left :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram1_left

private def box11391_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram1_left 0 0 5 10 (64837470614226) false).map Grid.toRows)
private def box11391_4_gram2_left : Option (Grid 12) := box11391_4_gram2_leftRows.map Grid.ofRows
private theorem box11391_4_gram2_left_eq : splitChild? row11391Orientation.signs box11391_4_gram1_left 0 0 5 10 (64837470614226) false = box11391_4_gram2_left := by decide +kernel

private def box11391_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram1_left 0 0 5 10 (64837470614226) true).map Grid.toRows)
private def box11391_4_gram2_right : Option (Grid 12) := box11391_4_gram2_rightRows.map Grid.ofRows
private theorem box11391_4_gram2_right_eq : splitChild? row11391Orientation.signs box11391_4_gram1_left 0 0 5 10 (64837470614226) true = box11391_4_gram2_right := by decide +kernel

private def box11391_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram2_left.bind (run row11391Orientation.signs 17 0x86a998a686a998a686a998a686a9b4a998a695a6b4a686a5a465875365ba53b7b5a6))).map Grid.toRows)
private def box11391_4_gram3_run0 : Option (Grid 12) := box11391_4_gram3_run0Rows.map Grid.ofRows
private theorem box11391_4_gram3_run0_eq : (box11391_4_gram2_left.bind (run row11391Orientation.signs 17 0x86a998a686a998a686a998a686a9b4a998a695a6b4a686a5a465875365ba53b7b5a6)) = box11391_4_gram3_run0 := by decide +kernel

private theorem box11391_4_gram3_run : box11391_4_gram2_left.bind (run row11391Orientation.signs 17 0x86a998a686a998a686a998a686a9b4a998a695a6b4a686a5a465875365ba53b7b5a6) = box11391_4_gram3_run0 :=
  box11391_4_gram3_run0_eq

private def box11391_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram3_run0 0 0 5 11 (-139206692946347) false).map Grid.toRows)
private def box11391_4_gram3_left : Option (Grid 12) := box11391_4_gram3_leftRows.map Grid.ofRows
private theorem box11391_4_gram3_left_eq : splitChild? row11391Orientation.signs box11391_4_gram3_run0 0 0 5 11 (-139206692946347) false = box11391_4_gram3_left := by decide +kernel

private def box11391_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram3_run0 0 0 5 11 (-139206692946347) true).map Grid.toRows)
private def box11391_4_gram3_right : Option (Grid 12) := box11391_4_gram3_rightRows.map Grid.ofRows
private theorem box11391_4_gram3_right_eq : splitChild? row11391Orientation.signs box11391_4_gram3_run0 0 0 5 11 (-139206692946347) true = box11391_4_gram3_right := by decide +kernel

private def box11391_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b5a785a794875397b253b7a5b6a4b697b574b5b275b465))).map Grid.toRows)
private def box11391_4_gram4_run0 : Option (Grid 12) := box11391_4_gram4_run0Rows.map Grid.ofRows
private theorem box11391_4_gram4_run0_eq : (box11391_4_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b5a785a794875397b253b7a5b6a4b697b574b5b275b465)) = box11391_4_gram4_run0 := by decide +kernel

private theorem box11391_4_gram4_run : box11391_4_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b5a785a794875397b253b7a5b6a4b697b574b5b275b465) = box11391_4_gram4_run0 :=
  box11391_4_gram4_run0_eq

def box11391_4_gram4 : Tree 12 := .close 13 0xb5a7a7b5a785a794875397b253b7a5b6a4b697b574b5b275b465
private theorem box11391_4_gram4_checked : box11391_4_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram4_run (by decide +kernel)

private def box11391_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a9b87587b4b86498ba86a9b4a9a49898a674b586b4b86486a998ba98a686b486a998a6b8a5b875))).map Grid.toRows)
private def box11391_4_gram5_run0 : Option (Grid 12) := box11391_4_gram5_run0Rows.map Grid.ofRows
private theorem box11391_4_gram5_run0_eq : (box11391_4_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a9b87587b4b86498ba86a9b4a9a49898a674b586b4b86486a998ba98a686b486a998a6b8a5b875)) = box11391_4_gram5_run0 := by decide +kernel

private theorem box11391_4_gram5_run : box11391_4_gram3_right.bind (run row11391Orientation.signs 22 0x86ba86b986a9b87587b4b86498ba86a9b4a9a49898a674b586b4b86486a998ba98a686b486a998a6b8a5b875) = box11391_4_gram5_run0 :=
  box11391_4_gram5_run0_eq

def box11391_4_gram5 : Tree 12 := .close 22 0x86ba86b986a9b87587b4b86498ba86a9b4a9a49898a674b586b4b86486a998ba98a686b486a998a6b8a5b875
private theorem box11391_4_gram5_checked : box11391_4_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram5_run (by decide +kernel)

def box11391_4_gram3 : Tree 12 := .split 17 0x86a998a686a998a686a998a686a9b4a998a695a6b4a686a5a465875365ba53b7b5a6 5 11 (-139206692946347) box11391_4_gram4 box11391_4_gram5
private theorem box11391_4_gram3_checked : box11391_4_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram3_run box11391_4_gram3_left_eq box11391_4_gram3_right_eq box11391_4_gram4_checked box11391_4_gram5_checked

private def box11391_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_4_gram6_run0 : Option (Grid 12) := box11391_4_gram6_run0Rows.map Grid.ofRows
private theorem box11391_4_gram6_run0_eq : (box11391_4_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_4_gram6_run0 := by decide +kernel

private theorem box11391_4_gram6_run : box11391_4_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_4_gram6_run0 :=
  box11391_4_gram6_run0_eq

private def box11391_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram6_run0 0 0 5 11 (-152631049518336) false).map Grid.toRows)
private def box11391_4_gram6_left : Option (Grid 12) := box11391_4_gram6_leftRows.map Grid.ofRows
private theorem box11391_4_gram6_left_eq : splitChild? row11391Orientation.signs box11391_4_gram6_run0 0 0 5 11 (-152631049518336) false = box11391_4_gram6_left := by decide +kernel

private def box11391_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram6_run0 0 0 5 11 (-152631049518336) true).map Grid.toRows)
private def box11391_4_gram6_right : Option (Grid 12) := box11391_4_gram6_rightRows.map Grid.ofRows
private theorem box11391_4_gram6_right_eq : splitChild? row11391Orientation.signs box11391_4_gram6_run0 0 0 5 11 (-152631049518336) true = box11391_4_gram6_right := by decide +kernel

private def box11391_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram6_left.bind (run row11391Orientation.signs 13 0xb2a7a297a7b6a796a7b976b976a9a785875397b253b797b5b275))).map Grid.toRows)
private def box11391_4_gram7_run0 : Option (Grid 12) := box11391_4_gram7_run0Rows.map Grid.ofRows
private theorem box11391_4_gram7_run0_eq : (box11391_4_gram6_left.bind (run row11391Orientation.signs 13 0xb2a7a297a7b6a796a7b976b976a9a785875397b253b797b5b275)) = box11391_4_gram7_run0 := by decide +kernel

private theorem box11391_4_gram7_run : box11391_4_gram6_left.bind (run row11391Orientation.signs 13 0xb2a7a297a7b6a796a7b976b976a9a785875397b253b797b5b275) = box11391_4_gram7_run0 :=
  box11391_4_gram7_run0_eq

def box11391_4_gram7 : Tree 12 := .close 13 0xb2a7a297a7b6a796a7b976b976a9a785875397b253b797b5b275
private theorem box11391_4_gram7_checked : box11391_4_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram7_run (by decide +kernel)

private def box11391_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram6_right.bind (run row11391Orientation.signs 3 0xb875875353b7))).map Grid.toRows)
private def box11391_4_gram8_run0 : Option (Grid 12) := box11391_4_gram8_run0Rows.map Grid.ofRows
private theorem box11391_4_gram8_run0_eq : (box11391_4_gram6_right.bind (run row11391Orientation.signs 3 0xb875875353b7)) = box11391_4_gram8_run0 := by decide +kernel

private theorem box11391_4_gram8_run : box11391_4_gram6_right.bind (run row11391Orientation.signs 3 0xb875875353b7) = box11391_4_gram8_run0 :=
  box11391_4_gram8_run0_eq

private def box11391_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram8_run0 0 0 5 10 (88303735957384) false).map Grid.toRows)
private def box11391_4_gram8_left : Option (Grid 12) := box11391_4_gram8_leftRows.map Grid.ofRows
private theorem box11391_4_gram8_left_eq : splitChild? row11391Orientation.signs box11391_4_gram8_run0 0 0 5 10 (88303735957384) false = box11391_4_gram8_left := by decide +kernel

private def box11391_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram8_run0 0 0 5 10 (88303735957384) true).map Grid.toRows)
private def box11391_4_gram8_right : Option (Grid 12) := box11391_4_gram8_rightRows.map Grid.ofRows
private theorem box11391_4_gram8_right_eq : splitChild? row11391Orientation.signs box11391_4_gram8_run0 0 0 5 10 (88303735957384) true = box11391_4_gram8_right := by decide +kernel

private def box11391_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram8_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_4_gram9_run0 : Option (Grid 12) := box11391_4_gram9_run0Rows.map Grid.ofRows
private theorem box11391_4_gram9_run0_eq : (box11391_4_gram8_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_4_gram9_run0 := by decide +kernel

private theorem box11391_4_gram9_run : box11391_4_gram8_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_4_gram9_run0 :=
  box11391_4_gram9_run0_eq

def box11391_4_gram9 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_4_gram9_checked : box11391_4_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram9_run (by decide +kernel)

private def box11391_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_4_gram10_run0 : Option (Grid 12) := box11391_4_gram10_run0Rows.map Grid.ofRows
private theorem box11391_4_gram10_run0_eq : (box11391_4_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_4_gram10_run0 := by decide +kernel

private theorem box11391_4_gram10_run : box11391_4_gram8_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_4_gram10_run0 :=
  box11391_4_gram10_run0_eq

def box11391_4_gram10 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_4_gram10_checked : box11391_4_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram10_run (by decide +kernel)

def box11391_4_gram8 : Tree 12 := .split 3 0xb875875353b7 5 10 (88303735957384) box11391_4_gram9 box11391_4_gram10
private theorem box11391_4_gram8_checked : box11391_4_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram6_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram8_run box11391_4_gram8_left_eq box11391_4_gram8_right_eq box11391_4_gram9_checked box11391_4_gram10_checked

def box11391_4_gram6 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-152631049518336) box11391_4_gram7 box11391_4_gram8
private theorem box11391_4_gram6_checked : box11391_4_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram6_run box11391_4_gram6_left_eq box11391_4_gram6_right_eq box11391_4_gram7_checked box11391_4_gram8_checked

def box11391_4_gram2 : Tree 12 := .split 0 0x0 5 10 (64837470614226) box11391_4_gram3 box11391_4_gram6
private theorem box11391_4_gram2_checked : box11391_4_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram2_run box11391_4_gram2_left_eq box11391_4_gram2_right_eq box11391_4_gram3_checked box11391_4_gram6_checked

private theorem box11391_4_gram11_run : box11391_4_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram1_right

private def box11391_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram1_right 0 0 5 10 (64837470614226) false).map Grid.toRows)
private def box11391_4_gram11_left : Option (Grid 12) := box11391_4_gram11_leftRows.map Grid.ofRows
private theorem box11391_4_gram11_left_eq : splitChild? row11391Orientation.signs box11391_4_gram1_right 0 0 5 10 (64837470614226) false = box11391_4_gram11_left := by decide +kernel

private def box11391_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram1_right 0 0 5 10 (64837470614226) true).map Grid.toRows)
private def box11391_4_gram11_right : Option (Grid 12) := box11391_4_gram11_rightRows.map Grid.ofRows
private theorem box11391_4_gram11_right_eq : splitChild? row11391Orientation.signs box11391_4_gram1_right 0 0 5 10 (64837470614226) true = box11391_4_gram11_right := by decide +kernel

private def box11391_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram11_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_4_gram12_run0 : Option (Grid 12) := box11391_4_gram12_run0Rows.map Grid.ofRows
private theorem box11391_4_gram12_run0_eq : (box11391_4_gram11_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_4_gram12_run0 := by decide +kernel

private theorem box11391_4_gram12_run : box11391_4_gram11_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_4_gram12_run0 :=
  box11391_4_gram12_run0_eq

private def box11391_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram12_run0 0 0 5 11 (-63431586928990) false).map Grid.toRows)
private def box11391_4_gram12_left : Option (Grid 12) := box11391_4_gram12_leftRows.map Grid.ofRows
private theorem box11391_4_gram12_left_eq : splitChild? row11391Orientation.signs box11391_4_gram12_run0 0 0 5 11 (-63431586928990) false = box11391_4_gram12_left := by decide +kernel

private def box11391_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram12_run0 0 0 5 11 (-63431586928990) true).map Grid.toRows)
private def box11391_4_gram12_right : Option (Grid 12) := box11391_4_gram12_rightRows.map Grid.ofRows
private theorem box11391_4_gram12_right_eq : splitChild? row11391Orientation.signs box11391_4_gram12_run0 0 0 5 11 (-63431586928990) true = box11391_4_gram12_right := by decide +kernel

private def box11391_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram12_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba))).map Grid.toRows)
private def box11391_4_gram13_run0 : Option (Grid 12) := box11391_4_gram13_run0Rows.map Grid.ofRows
private theorem box11391_4_gram13_run0_eq : (box11391_4_gram12_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba)) = box11391_4_gram13_run0 := by decide +kernel

private theorem box11391_4_gram13_run : box11391_4_gram12_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba) = box11391_4_gram13_run0 :=
  box11391_4_gram13_run0_eq

private def box11391_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram13_run0 0 0 5 10 (41371205271068) false).map Grid.toRows)
private def box11391_4_gram13_left : Option (Grid 12) := box11391_4_gram13_leftRows.map Grid.ofRows
private theorem box11391_4_gram13_left_eq : splitChild? row11391Orientation.signs box11391_4_gram13_run0 0 0 5 10 (41371205271068) false = box11391_4_gram13_left := by decide +kernel

private def box11391_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram13_run0 0 0 5 10 (41371205271068) true).map Grid.toRows)
private def box11391_4_gram13_right : Option (Grid 12) := box11391_4_gram13_rightRows.map Grid.ofRows
private theorem box11391_4_gram13_right_eq : splitChild? row11391Orientation.signs box11391_4_gram13_run0 0 0 5 10 (41371205271068) true = box11391_4_gram13_right := by decide +kernel

private def box11391_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_4_gram14_run0 : Option (Grid 12) := box11391_4_gram14_run0Rows.map Grid.ofRows
private theorem box11391_4_gram14_run0_eq : (box11391_4_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5)) = box11391_4_gram14_run0 := by decide +kernel

private theorem box11391_4_gram14_run : box11391_4_gram13_left.bind (run row11391Orientation.signs 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5) = box11391_4_gram14_run0 :=
  box11391_4_gram14_run0_eq

def box11391_4_gram14 : Tree 12 := .close 13 0x86ba86a998a6b89686a5b875873265bab8a986a998a686a582a5
private theorem box11391_4_gram14_checked : box11391_4_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram14_run (by decide +kernel)

private def box11391_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram13_right.bind (run row11391Orientation.signs 24 0xb5a8b87587b4b86486a9b4a964a9a49898a6a4b574b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_4_gram15_run0 : Option (Grid 12) := box11391_4_gram15_run0Rows.map Grid.ofRows
private theorem box11391_4_gram15_run0_eq : (box11391_4_gram13_right.bind (run row11391Orientation.signs 24 0xb5a8b87587b4b86486a9b4a964a9a49898a6a4b574b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5)) = box11391_4_gram15_run0 := by decide +kernel

private theorem box11391_4_gram15_run : box11391_4_gram13_right.bind (run row11391Orientation.signs 24 0xb5a8b87587b4b86486a9b4a964a9a49898a6a4b574b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5) = box11391_4_gram15_run0 :=
  box11391_4_gram15_run0_eq

def box11391_4_gram15 : Tree 12 := .close 24 0xb5a8b87587b4b86486a9b4a964a9a49898a6a4b574b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5
private theorem box11391_4_gram15_checked : box11391_4_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram15_run (by decide +kernel)

def box11391_4_gram13 : Tree 12 := .split 8 0x86a998a686a998a686a998a686a565ba 5 10 (41371205271068) box11391_4_gram14 box11391_4_gram15
private theorem box11391_4_gram13_checked : box11391_4_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram13_run box11391_4_gram13_left_eq box11391_4_gram13_right_eq box11391_4_gram14_checked box11391_4_gram15_checked

private def box11391_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram12_right.bind (run row11391Orientation.signs 21 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b6b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5))).map Grid.toRows)
private def box11391_4_gram16_run0 : Option (Grid 12) := box11391_4_gram16_run0Rows.map Grid.ofRows
private theorem box11391_4_gram16_run0_eq : (box11391_4_gram12_right.bind (run row11391Orientation.signs 21 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b6b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5)) = box11391_4_gram16_run0 := by decide +kernel

private theorem box11391_4_gram16_run : box11391_4_gram12_right.bind (run row11391Orientation.signs 21 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b6b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5) = box11391_4_gram16_run0 :=
  box11391_4_gram16_run0_eq

def box11391_4_gram16 : Tree 12 := .close 21 0xb2a6a2b5b2a5b5a2a2b6b276b2a576b997b6a2b6b2a576b997b6a2b697b5b2a5a26595ba65ba76b997b5
private theorem box11391_4_gram16_checked : box11391_4_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram12_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram16_run (by decide +kernel)

def box11391_4_gram12 : Tree 12 := .split 1 0x95ba 5 11 (-63431586928990) box11391_4_gram13 box11391_4_gram16
private theorem box11391_4_gram12_checked : box11391_4_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram12_run box11391_4_gram12_left_eq box11391_4_gram12_right_eq box11391_4_gram13_checked box11391_4_gram16_checked

private theorem box11391_4_gram17_run : box11391_4_gram11_right.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram11_right :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram11_right

private def box11391_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram11_right 0 0 5 11 (-63431586928990) false).map Grid.toRows)
private def box11391_4_gram17_left : Option (Grid 12) := box11391_4_gram17_leftRows.map Grid.ofRows
private theorem box11391_4_gram17_left_eq : splitChild? row11391Orientation.signs box11391_4_gram11_right 0 0 5 11 (-63431586928990) false = box11391_4_gram17_left := by decide +kernel

private def box11391_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram11_right 0 0 5 11 (-63431586928990) true).map Grid.toRows)
private def box11391_4_gram17_right : Option (Grid 12) := box11391_4_gram17_rightRows.map Grid.ofRows
private theorem box11391_4_gram17_right_eq : splitChild? row11391Orientation.signs box11391_4_gram11_right 0 0 5 11 (-63431586928990) true = box11391_4_gram17_right := by decide +kernel

private theorem box11391_4_gram18_run : box11391_4_gram17_left.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram17_left :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram17_left

private def box11391_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram17_left 0 0 5 10 (88303735957384) false).map Grid.toRows)
private def box11391_4_gram18_left : Option (Grid 12) := box11391_4_gram18_leftRows.map Grid.ofRows
private theorem box11391_4_gram18_left_eq : splitChild? row11391Orientation.signs box11391_4_gram17_left 0 0 5 10 (88303735957384) false = box11391_4_gram18_left := by decide +kernel

private def box11391_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram17_left 0 0 5 10 (88303735957384) true).map Grid.toRows)
private def box11391_4_gram18_right : Option (Grid 12) := box11391_4_gram18_rightRows.map Grid.ofRows
private theorem box11391_4_gram18_right_eq : splitChild? row11391Orientation.signs box11391_4_gram17_left 0 0 5 10 (88303735957384) true = box11391_4_gram18_right := by decide +kernel

private def box11391_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram18_left.bind (run row11391Orientation.signs 12 0xb5a8b896b8758792b8a998a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_4_gram19_run0 : Option (Grid 12) := box11391_4_gram19_run0Rows.map Grid.ofRows
private theorem box11391_4_gram19_run0_eq : (box11391_4_gram18_left.bind (run row11391Orientation.signs 12 0xb5a8b896b8758792b8a998a697b586a582a5a26595ba65ba)) = box11391_4_gram19_run0 := by decide +kernel

private theorem box11391_4_gram19_run : box11391_4_gram18_left.bind (run row11391Orientation.signs 12 0xb5a8b896b8758792b8a998a697b586a582a5a26595ba65ba) = box11391_4_gram19_run0 :=
  box11391_4_gram19_run0_eq

def box11391_4_gram19 : Tree 12 := .close 12 0xb5a8b896b8758792b8a998a697b586a582a5a26595ba65ba
private theorem box11391_4_gram19_checked : box11391_4_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram19_run (by decide +kernel)

private def box11391_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_4_gram20_run0 : Option (Grid 12) := box11391_4_gram20_run0Rows.map Grid.ofRows
private theorem box11391_4_gram20_run0_eq : (box11391_4_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba)) = box11391_4_gram20_run0 := by decide +kernel

private theorem box11391_4_gram20_run : box11391_4_gram18_right.bind (run row11391Orientation.signs 9 0x8792b8a698a697b586a582a5a26595ba65ba) = box11391_4_gram20_run0 :=
  box11391_4_gram20_run0_eq

private def box11391_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram20_run0 0 0 5 11 (-86194910429530) false).map Grid.toRows)
private def box11391_4_gram20_left : Option (Grid 12) := box11391_4_gram20_leftRows.map Grid.ofRows
private theorem box11391_4_gram20_left_eq : splitChild? row11391Orientation.signs box11391_4_gram20_run0 0 0 5 11 (-86194910429530) false = box11391_4_gram20_left := by decide +kernel

private def box11391_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram20_run0 0 0 5 11 (-86194910429530) true).map Grid.toRows)
private def box11391_4_gram20_right : Option (Grid 12) := box11391_4_gram20_rightRows.map Grid.ofRows
private theorem box11391_4_gram20_right_eq : splitChild? row11391Orientation.signs box11391_4_gram20_run0 0 0 5 11 (-86194910429530) true = box11391_4_gram20_right := by decide +kernel

private def box11391_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875))).map Grid.toRows)
private def box11391_4_gram21_run0 : Option (Grid 12) := box11391_4_gram21_run0Rows.map Grid.ofRows
private theorem box11391_4_gram21_run0_eq : (box11391_4_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875)) = box11391_4_gram21_run0 := by decide +kernel

private theorem box11391_4_gram21_run : box11391_4_gram20_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875) = box11391_4_gram21_run0 :=
  box11391_4_gram21_run0_eq

def box11391_4_gram21 : Tree 12 := .close 4 0xb98686b5b8a5b875
private theorem box11391_4_gram21_checked : box11391_4_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram20_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram21_run (by decide +kernel)

private def box11391_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_4_gram22_run0 : Option (Grid 12) := box11391_4_gram22_run0Rows.map Grid.ofRows
private theorem box11391_4_gram22_run0_eq : (box11391_4_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_4_gram22_run0 := by decide +kernel

private theorem box11391_4_gram22_run : box11391_4_gram20_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_4_gram22_run0 :=
  box11391_4_gram22_run0_eq

def box11391_4_gram22 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_4_gram22_checked : box11391_4_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram20_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram22_run (by decide +kernel)

def box11391_4_gram20 : Tree 12 := .split 9 0x8792b8a698a697b586a582a5a26595ba65ba 5 11 (-86194910429530) box11391_4_gram21 box11391_4_gram22
private theorem box11391_4_gram20_checked : box11391_4_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram18_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram20_run box11391_4_gram20_left_eq box11391_4_gram20_right_eq box11391_4_gram21_checked box11391_4_gram22_checked

def box11391_4_gram18 : Tree 12 := .split 0 0x0 5 10 (88303735957384) box11391_4_gram19 box11391_4_gram20
private theorem box11391_4_gram18_checked : box11391_4_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram18_run box11391_4_gram18_left_eq box11391_4_gram18_right_eq box11391_4_gram19_checked box11391_4_gram20_checked

private def box11391_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram17_right.bind (run row11391Orientation.signs 32 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a997b6a2b692b6b276a7b5b2a598a2985276b997b6a2b692b6b276b2a582a576b997b6a2b6b276b2a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba))).map Grid.toRows)
private def box11391_4_gram23_run0 : Option (Grid 12) := box11391_4_gram23_run0Rows.map Grid.ofRows
private theorem box11391_4_gram23_run0_eq : (box11391_4_gram17_right.bind (run row11391Orientation.signs 32 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a997b6a2b692b6b276a7b5b2a598a2985276b997b6a2b692b6b276b2a582a576b997b6a2b6b276b2a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba)) = box11391_4_gram23_run0 := by decide +kernel

private def box11391_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram23_run0.bind (run row11391Orientation.signs 19 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a9))).map Grid.toRows)
private def box11391_4_gram23_run32 : Option (Grid 12) := box11391_4_gram23_run32Rows.map Grid.ofRows
private theorem box11391_4_gram23_run32_eq : (box11391_4_gram23_run0.bind (run row11391Orientation.signs 19 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a9)) = box11391_4_gram23_run32 := by decide +kernel

private theorem box11391_4_gram23_run : box11391_4_gram17_right.bind (run row11391Orientation.signs 51 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a997b6a2b692b6b276a7b5b2a598a2985276b997b6a2b692b6b276b2a582a576b997b6a2b6b276b2a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba) = box11391_4_gram23_run32 :=
  run_from_eq row11391Orientation.signs 32 19 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a997b6a2b692b6b276a7b5b2a598a2985276b997b6a2b692b6b276b2a582a576b997b6a2b6b276b2a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba box11391_4_gram23_run0_eq (box11391_4_gram23_run32_eq)

def box11391_4_gram23 : Tree 12 := .close 51 0x92a797b6a2b6b2a572a5a785978298ba76ba82ba72baa5b8a785b875b8a2b5a2a7928792b8a997b6a2b692b6b276a7b5b2a598a2985276b997b6a2b692b6b276b2a582a576b997b6a2b6b276b2a576b997b6a2b6b276b2a576b9a2b697b5b2a5a26595ba65ba
private theorem box11391_4_gram23_checked : box11391_4_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram23_run (by decide +kernel)

def box11391_4_gram17 : Tree 12 := .split 0 0x0 5 11 (-63431586928990) box11391_4_gram18 box11391_4_gram23
private theorem box11391_4_gram17_checked : box11391_4_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram17_run box11391_4_gram17_left_eq box11391_4_gram17_right_eq box11391_4_gram18_checked box11391_4_gram23_checked

def box11391_4_gram11 : Tree 12 := .split 0 0x0 5 10 (64837470614226) box11391_4_gram12 box11391_4_gram17
private theorem box11391_4_gram11_checked : box11391_4_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram11_run box11391_4_gram11_left_eq box11391_4_gram11_right_eq box11391_4_gram12_checked box11391_4_gram17_checked

def box11391_4_gram1 : Tree 12 := .split 0 0x0 5 11 (-108958233930069) box11391_4_gram2 box11391_4_gram11
private theorem box11391_4_gram1_checked : box11391_4_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram1_run box11391_4_gram1_left_eq box11391_4_gram1_right_eq box11391_4_gram2_checked box11391_4_gram11_checked

private theorem box11391_4_gram24_run : box11391_4_gram0_right.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram0_right :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram0_right

private def box11391_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_right 0 0 5 11 (-111770001300544) false).map Grid.toRows)
private def box11391_4_gram24_left : Option (Grid 12) := box11391_4_gram24_leftRows.map Grid.ofRows
private theorem box11391_4_gram24_left_eq : splitChild? row11391Orientation.signs box11391_4_gram0_right 0 0 5 11 (-111770001300544) false = box11391_4_gram24_left := by decide +kernel

private def box11391_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram0_right 0 0 5 11 (-111770001300544) true).map Grid.toRows)
private def box11391_4_gram24_right : Option (Grid 12) := box11391_4_gram24_rightRows.map Grid.ofRows
private theorem box11391_4_gram24_right_eq : splitChild? row11391Orientation.signs box11391_4_gram0_right 0 0 5 11 (-111770001300544) true = box11391_4_gram24_right := by decide +kernel

private theorem box11391_4_gram25_run : box11391_4_gram24_left.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram24_left :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram24_left

private def box11391_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram24_left 0 0 5 10 (158702531986860) false).map Grid.toRows)
private def box11391_4_gram25_left : Option (Grid 12) := box11391_4_gram25_leftRows.map Grid.ofRows
private theorem box11391_4_gram25_left_eq : splitChild? row11391Orientation.signs box11391_4_gram24_left 0 0 5 10 (158702531986860) false = box11391_4_gram25_left := by decide +kernel

private def box11391_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram24_left 0 0 5 10 (158702531986860) true).map Grid.toRows)
private def box11391_4_gram25_right : Option (Grid 12) := box11391_4_gram25_rightRows.map Grid.ofRows
private theorem box11391_4_gram25_right_eq : splitChild? row11391Orientation.signs box11391_4_gram24_left 0 0 5 10 (158702531986860) true = box11391_4_gram25_right := by decide +kernel

private def box11391_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5))).map Grid.toRows)
private def box11391_4_gram26_run0 : Option (Grid 12) := box11391_4_gram26_run0Rows.map Grid.ofRows
private theorem box11391_4_gram26_run0_eq : (box11391_4_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5)) = box11391_4_gram26_run0 := by decide +kernel

private theorem box11391_4_gram26_run : box11391_4_gram25_left.bind (run row11391Orientation.signs 5 0xa785875365ba53a882a5) = box11391_4_gram26_run0 :=
  box11391_4_gram26_run0_eq

private def box11391_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram26_run0 0 0 5 11 (-158702531986861) false).map Grid.toRows)
private def box11391_4_gram26_left : Option (Grid 12) := box11391_4_gram26_leftRows.map Grid.ofRows
private theorem box11391_4_gram26_left_eq : splitChild? row11391Orientation.signs box11391_4_gram26_run0 0 0 5 11 (-158702531986861) false = box11391_4_gram26_left := by decide +kernel

private def box11391_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram26_run0 0 0 5 11 (-158702531986861) true).map Grid.toRows)
private def box11391_4_gram26_right : Option (Grid 12) := box11391_4_gram26_rightRows.map Grid.ofRows
private theorem box11391_4_gram26_right_eq : splitChild? row11391Orientation.signs box11391_4_gram26_run0 0 0 5 11 (-158702531986861) true = box11391_4_gram26_right := by decide +kernel

private def box11391_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465))).map Grid.toRows)
private def box11391_4_gram27_run0 : Option (Grid 12) := box11391_4_gram27_run0Rows.map Grid.ofRows
private theorem box11391_4_gram27_run0_eq : (box11391_4_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465)) = box11391_4_gram27_run0 := by decide +kernel

private theorem box11391_4_gram27_run : box11391_4_gram26_left.bind (run row11391Orientation.signs 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465) = box11391_4_gram27_run0 :=
  box11391_4_gram27_run0_eq

def box11391_4_gram27 : Tree 12 := .close 16 0x74baa7b9a4b9b4a9a4b8b4a8a785b875a475875397b2b85253b774b5b275b465
private theorem box11391_4_gram27_checked : box11391_4_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram27_run (by decide +kernel)

private def box11391_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram26_right.bind (run row11391Orientation.signs 4 0x97b595ba74b5b875))).map Grid.toRows)
private def box11391_4_gram28_run0 : Option (Grid 12) := box11391_4_gram28_run0Rows.map Grid.ofRows
private theorem box11391_4_gram28_run0_eq : (box11391_4_gram26_right.bind (run row11391Orientation.signs 4 0x97b595ba74b5b875)) = box11391_4_gram28_run0 := by decide +kernel

private theorem box11391_4_gram28_run : box11391_4_gram26_right.bind (run row11391Orientation.signs 4 0x97b595ba74b5b875) = box11391_4_gram28_run0 :=
  box11391_4_gram28_run0_eq

private def box11391_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram28_run0 0 0 5 10 (135236266643701) false).map Grid.toRows)
private def box11391_4_gram28_left : Option (Grid 12) := box11391_4_gram28_leftRows.map Grid.ofRows
private theorem box11391_4_gram28_left_eq : splitChild? row11391Orientation.signs box11391_4_gram28_run0 0 0 5 10 (135236266643701) false = box11391_4_gram28_left := by decide +kernel

private def box11391_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram28_run0 0 0 5 10 (135236266643701) true).map Grid.toRows)
private def box11391_4_gram28_right : Option (Grid 12) := box11391_4_gram28_rightRows.map Grid.ofRows
private theorem box11391_4_gram28_right_eq : splitChild? row11391Orientation.signs box11391_4_gram28_run0 0 0 5 10 (135236266643701) true = box11391_4_gram28_right := by decide +kernel

private def box11391_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram28_left.bind (run row11391Orientation.signs 14 0x82b9b8a9b2a9a2b8a29798b6b8a698a6a7b582b5b8a586a582a5a785))).map Grid.toRows)
private def box11391_4_gram29_run0 : Option (Grid 12) := box11391_4_gram29_run0Rows.map Grid.ofRows
private theorem box11391_4_gram29_run0_eq : (box11391_4_gram28_left.bind (run row11391Orientation.signs 14 0x82b9b8a9b2a9a2b8a29798b6b8a698a6a7b582b5b8a586a582a5a785)) = box11391_4_gram29_run0 := by decide +kernel

private theorem box11391_4_gram29_run : box11391_4_gram28_left.bind (run row11391Orientation.signs 14 0x82b9b8a9b2a9a2b8a29798b6b8a698a6a7b582b5b8a586a582a5a785) = box11391_4_gram29_run0 :=
  box11391_4_gram29_run0_eq

def box11391_4_gram29 : Tree 12 := .close 14 0x82b9b8a9b2a9a2b8a29798b6b8a698a6a7b582b5b8a586a582a5a785
private theorem box11391_4_gram29_checked : box11391_4_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram29_run (by decide +kernel)

private def box11391_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram28_right.bind (run row11391Orientation.signs 12 0xa4b7b4a7b486a7b5b8a586a574a5a785b875875353a8a485))).map Grid.toRows)
private def box11391_4_gram30_run0 : Option (Grid 12) := box11391_4_gram30_run0Rows.map Grid.ofRows
private theorem box11391_4_gram30_run0_eq : (box11391_4_gram28_right.bind (run row11391Orientation.signs 12 0xa4b7b4a7b486a7b5b8a586a574a5a785b875875353a8a485)) = box11391_4_gram30_run0 := by decide +kernel

private theorem box11391_4_gram30_run : box11391_4_gram28_right.bind (run row11391Orientation.signs 12 0xa4b7b4a7b486a7b5b8a586a574a5a785b875875353a8a485) = box11391_4_gram30_run0 :=
  box11391_4_gram30_run0_eq

def box11391_4_gram30 : Tree 12 := .close 12 0xa4b7b4a7b486a7b5b8a586a574a5a785b875875353a8a485
private theorem box11391_4_gram30_checked : box11391_4_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram30_run (by decide +kernel)

def box11391_4_gram28 : Tree 12 := .split 4 0x97b595ba74b5b875 5 10 (135236266643701) box11391_4_gram29 box11391_4_gram30
private theorem box11391_4_gram28_checked : box11391_4_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram26_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram28_run box11391_4_gram28_left_eq box11391_4_gram28_right_eq box11391_4_gram29_checked box11391_4_gram30_checked

def box11391_4_gram26 : Tree 12 := .split 5 0xa785875365ba53a882a5 5 11 (-158702531986861) box11391_4_gram27 box11391_4_gram28
private theorem box11391_4_gram26_checked : box11391_4_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram25_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram26_run box11391_4_gram26_left_eq box11391_4_gram26_right_eq box11391_4_gram27_checked box11391_4_gram28_checked

private def box11391_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram25_right.bind (run row11391Orientation.signs 18 0x74bab4a9a4b8b4a8a7b4b8a4a4b9b4a8b89674a5a785b87598a486a48753b4a953a8a485))).map Grid.toRows)
private def box11391_4_gram31_run0 : Option (Grid 12) := box11391_4_gram31_run0Rows.map Grid.ofRows
private theorem box11391_4_gram31_run0_eq : (box11391_4_gram25_right.bind (run row11391Orientation.signs 18 0x74bab4a9a4b8b4a8a7b4b8a4a4b9b4a8b89674a5a785b87598a486a48753b4a953a8a485)) = box11391_4_gram31_run0 := by decide +kernel

private theorem box11391_4_gram31_run : box11391_4_gram25_right.bind (run row11391Orientation.signs 18 0x74bab4a9a4b8b4a8a7b4b8a4a4b9b4a8b89674a5a785b87598a486a48753b4a953a8a485) = box11391_4_gram31_run0 :=
  box11391_4_gram31_run0_eq

def box11391_4_gram31 : Tree 12 := .close 18 0x74bab4a9a4b8b4a8a7b4b8a4a4b9b4a8b89674a5a785b87598a486a48753b4a953a8a485
private theorem box11391_4_gram31_checked : box11391_4_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram31_run (by decide +kernel)

def box11391_4_gram25 : Tree 12 := .split 0 0x0 5 10 (158702531986860) box11391_4_gram26 box11391_4_gram31
private theorem box11391_4_gram25_checked : box11391_4_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram25_run box11391_4_gram25_left_eq box11391_4_gram25_right_eq box11391_4_gram26_checked box11391_4_gram31_checked

private def box11391_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram24_right.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_4_gram32_run0 : Option (Grid 12) := box11391_4_gram32_run0Rows.map Grid.ofRows
private theorem box11391_4_gram32_run0_eq : (box11391_4_gram24_right.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_4_gram32_run0 := by decide +kernel

private theorem box11391_4_gram32_run : box11391_4_gram24_right.bind (run row11391Orientation.signs 1 0x95ba) = box11391_4_gram32_run0 :=
  box11391_4_gram32_run0_eq

private def box11391_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram32_run0 0 0 5 11 (-64837470614227) false).map Grid.toRows)
private def box11391_4_gram32_left : Option (Grid 12) := box11391_4_gram32_leftRows.map Grid.ofRows
private theorem box11391_4_gram32_left_eq : splitChild? row11391Orientation.signs box11391_4_gram32_run0 0 0 5 11 (-64837470614227) false = box11391_4_gram32_left := by decide +kernel

private def box11391_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram32_run0 0 0 5 11 (-64837470614227) true).map Grid.toRows)
private def box11391_4_gram32_right : Option (Grid 12) := box11391_4_gram32_rightRows.map Grid.ofRows
private theorem box11391_4_gram32_right_eq : splitChild? row11391Orientation.signs box11391_4_gram32_run0 0 0 5 11 (-64837470614227) true = box11391_4_gram32_right := by decide +kernel

private theorem box11391_4_gram33_run : box11391_4_gram32_left.bind (run row11391Orientation.signs 0 0x0) = box11391_4_gram32_left :=
  run_from_zero row11391Orientation.signs 0 box11391_4_gram32_left

private def box11391_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram32_left 0 0 5 10 (154036933203573) false).map Grid.toRows)
private def box11391_4_gram33_left : Option (Grid 12) := box11391_4_gram33_leftRows.map Grid.ofRows
private theorem box11391_4_gram33_left_eq : splitChild? row11391Orientation.signs box11391_4_gram32_left 0 0 5 10 (154036933203573) false = box11391_4_gram33_left := by decide +kernel

private def box11391_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram32_left 0 0 5 10 (154036933203573) true).map Grid.toRows)
private def box11391_4_gram33_right : Option (Grid 12) := box11391_4_gram33_rightRows.map Grid.ofRows
private theorem box11391_4_gram33_right_eq : splitChild? row11391Orientation.signs box11391_4_gram32_left 0 0 5 10 (154036933203573) true = box11391_4_gram33_right := by decide +kernel

private def box11391_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram33_left.bind (run row11391Orientation.signs 5 0x86a5a785875365ba53a8))).map Grid.toRows)
private def box11391_4_gram34_run0 : Option (Grid 12) := box11391_4_gram34_run0Rows.map Grid.ofRows
private theorem box11391_4_gram34_run0_eq : (box11391_4_gram33_left.bind (run row11391Orientation.signs 5 0x86a5a785875365ba53a8)) = box11391_4_gram34_run0 := by decide +kernel

private theorem box11391_4_gram34_run : box11391_4_gram33_left.bind (run row11391Orientation.signs 5 0x86a5a785875365ba53a8) = box11391_4_gram34_run0 :=
  box11391_4_gram34_run0_eq

private def box11391_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram34_run0 0 0 5 11 (-88303735957386) false).map Grid.toRows)
private def box11391_4_gram34_left : Option (Grid 12) := box11391_4_gram34_leftRows.map Grid.ofRows
private theorem box11391_4_gram34_left_eq : splitChild? row11391Orientation.signs box11391_4_gram34_run0 0 0 5 11 (-88303735957386) false = box11391_4_gram34_left := by decide +kernel

private def box11391_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_4_gram34_run0 0 0 5 11 (-88303735957386) true).map Grid.toRows)
private def box11391_4_gram34_right : Option (Grid 12) := box11391_4_gram34_rightRows.map Grid.ofRows
private theorem box11391_4_gram34_right_eq : splitChild? row11391Orientation.signs box11391_4_gram34_run0 0 0 5 11 (-88303735957386) true = box11391_4_gram34_right := by decide +kernel

private def box11391_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_4_gram35_run0 : Option (Grid 12) := box11391_4_gram35_run0Rows.map Grid.ofRows
private theorem box11391_4_gram35_run0_eq : (box11391_4_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875)) = box11391_4_gram35_run0 := by decide +kernel

private theorem box11391_4_gram35_run : box11391_4_gram34_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875) = box11391_4_gram35_run0 :=
  box11391_4_gram35_run0_eq

def box11391_4_gram35 : Tree 12 := .close 7 0x86ba86b9b8a998a686b5b8a5b875
private theorem box11391_4_gram35_checked : box11391_4_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_4_gram35_run (by decide +kernel)

private def box11391_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875))).map Grid.toRows)
private def box11391_4_gram36_run0 : Option (Grid 12) := box11391_4_gram36_run0Rows.map Grid.ofRows
private theorem box11391_4_gram36_run0_eq : (box11391_4_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875)) = box11391_4_gram36_run0 := by decide +kernel

private theorem box11391_4_gram36_run : box11391_4_gram34_right.bind (run row11391Orientation.signs 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875) = box11391_4_gram36_run0 :=
  box11391_4_gram36_run0_eq

def box11391_4_gram36 : Tree 12 := .close 12 0x865265ba82ba82b9b8a9a29798a6a7b597b586b5b8a5b875
private theorem box11391_4_gram36_checked : box11391_4_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram36_run (by decide +kernel)

def box11391_4_gram34 : Tree 12 := .split 5 0x86a5a785875365ba53a8 5 11 (-88303735957386) box11391_4_gram35 box11391_4_gram36
private theorem box11391_4_gram34_checked : box11391_4_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram34_run box11391_4_gram34_left_eq box11391_4_gram34_right_eq box11391_4_gram35_checked box11391_4_gram36_checked

private def box11391_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485))).map Grid.toRows)
private def box11391_4_gram37_run0 : Option (Grid 12) := box11391_4_gram37_run0Rows.map Grid.ofRows
private theorem box11391_4_gram37_run0_eq : (box11391_4_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485)) = box11391_4_gram37_run0 := by decide +kernel

private theorem box11391_4_gram37_run : box11391_4_gram33_right.bind (run row11391Orientation.signs 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485) = box11391_4_gram37_run0 :=
  box11391_4_gram37_run0_eq

def box11391_4_gram37 : Tree 12 := .close 10 0x84a9a4b8b4a898b6b8a6b87586a4875353a8a485
private theorem box11391_4_gram37_checked : box11391_4_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram37_run (by decide +kernel)

def box11391_4_gram33 : Tree 12 := .split 0 0x0 5 10 (154036933203573) box11391_4_gram34 box11391_4_gram37
private theorem box11391_4_gram33_checked : box11391_4_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box11391_4_gram33_run box11391_4_gram33_left_eq box11391_4_gram33_right_eq box11391_4_gram34_checked box11391_4_gram37_checked

private def box11391_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram32_right.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b692b6b27682a5b29597a281729852827176b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba65ba76b9a5b965b997b5))).map Grid.toRows)
private def box11391_4_gram38_run0 : Option (Grid 12) := box11391_4_gram38_run0Rows.map Grid.ofRows
private theorem box11391_4_gram38_run0_eq : (box11391_4_gram32_right.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b692b6b27682a5b29597a281729852827176b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba65ba76b9a5b965b997b5)) = box11391_4_gram38_run0 := by decide +kernel

private def box11391_4_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram38_run0.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b6))).map Grid.toRows)
private def box11391_4_gram38_run32 : Option (Grid 12) := box11391_4_gram38_run32Rows.map Grid.ofRows
private theorem box11391_4_gram38_run32_eq : (box11391_4_gram38_run0.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b6)) = box11391_4_gram38_run32 := by decide +kernel

private def box11391_4_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram38_run32.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792))).map Grid.toRows)
private def box11391_4_gram38_run64 : Option (Grid 12) := box11391_4_gram38_run64Rows.map Grid.ofRows
private theorem box11391_4_gram38_run64_eq : (box11391_4_gram38_run32.bind (run row11391Orientation.signs 32 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792)) = box11391_4_gram38_run64 := by decide +kernel

private def box11391_4_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_4_gram38_run64.bind (run row11391Orientation.signs 12 0x876286528732728182718721218021308210321076ba72ba))).map Grid.toRows)
private def box11391_4_gram38_run96 : Option (Grid 12) := box11391_4_gram38_run96Rows.map Grid.ofRows
private theorem box11391_4_gram38_run96_eq : (box11391_4_gram38_run64.bind (run row11391Orientation.signs 12 0x876286528732728182718721218021308210321076ba72ba)) = box11391_4_gram38_run96 := by decide +kernel

private theorem box11391_4_gram38_run : box11391_4_gram32_right.bind (run row11391Orientation.signs 108 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b692b6b27682a5b29597a281729852827176b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba65ba76b9a5b965b997b5) = box11391_4_gram38_run96 :=
  run_from_eq row11391Orientation.signs 32 76 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b692b6b27682a5b29597a281729852827176b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba65ba76b9a5b965b997b5 box11391_4_gram38_run0_eq (run_from_eq row11391Orientation.signs 32 44 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b6 box11391_4_gram38_run32_eq (run_from_eq row11391Orientation.signs 32 12 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792 box11391_4_gram38_run64_eq (box11391_4_gram38_run96_eq)))

def box11391_4_gram38 : Tree 12 := .close 108 0x876286528732728182718721218021308210321076ba72baa7b986a9b2a721a797b6a2b6b27682a5a785814398a297a287a2a792a1728172438182712130321076b9b2a721a797b6a2b692b6b27682a5a785814397a2a792879281724381213076ba76b9b2a797b6a2b692b6b27682a5b295a78598a297a2a7928792327076b997b6a2b692b6b27682a5b29598a297a2708176b997b6a2b692b6b27682a5b29597a281729852827176b997b6a2b692b6b27682a5b295a785875376b953a897b6a2b692b6b276a7b597b5b29595ba65ba76b9a5b965b997b5
private theorem box11391_4_gram38_checked : box11391_4_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram32_right = true :=
  Tree.checkToFrom_close_eq box11391_4_gram38_run (by decide +kernel)

def box11391_4_gram32 : Tree 12 := .split 1 0x95ba 5 11 (-64837470614227) box11391_4_gram33 box11391_4_gram38
private theorem box11391_4_gram32_checked : box11391_4_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram32_run box11391_4_gram32_left_eq box11391_4_gram32_right_eq box11391_4_gram33_checked box11391_4_gram38_checked

def box11391_4_gram24 : Tree 12 := .split 0 0x0 5 11 (-111770001300544) box11391_4_gram25 box11391_4_gram32
private theorem box11391_4_gram24_checked : box11391_4_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_4_gram24_run box11391_4_gram24_left_eq box11391_4_gram24_right_eq box11391_4_gram25_checked box11391_4_gram32_checked

def box11391_4_gram0 : Tree 12 := .split 9 0x81432130a2b6b276a384a184b37243813270 5 10 (111770001300543) box11391_4_gram1 box11391_4_gram24
private theorem box11391_4_gram0_checked : box11391_4_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_4_start = true :=
  Tree.checkToFrom_split_eq box11391_4_gram0_run box11391_4_gram0_left_eq box11391_4_gram0_right_eq box11391_4_gram1_checked box11391_4_gram24_checked

def box11391_4 : CoherenceTree 12 := .box box11391_4_gram0

theorem box11391_4_checked : box11391_4.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11391_4_gram0)
    box11391_4_start_eq box11391_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
