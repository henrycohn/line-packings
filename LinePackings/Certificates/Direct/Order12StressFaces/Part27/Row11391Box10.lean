module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box11391_10_start : Option (Grid 12) := box11391_10_startRows.map Grid.ofRows
private theorem box11391_10_start_eq : (some (angleStart row11391Pattern row11391Cuts (207482242207841, 207851678114774))) = box11391_10_start := by decide +kernel

private def box11391_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_start.bind (run row11391Orientation.signs 5 0xa384a1848143b3724381))).map Grid.toRows)
private def box11391_10_gram0_run0 : Option (Grid 12) := box11391_10_gram0_run0Rows.map Grid.ofRows
private theorem box11391_10_gram0_run0_eq : (box11391_10_start.bind (run row11391Orientation.signs 5 0xa384a1848143b3724381)) = box11391_10_gram0_run0 := by decide +kernel

private theorem box11391_10_gram0_run : box11391_10_start.bind (run row11391Orientation.signs 5 0xa384a1848143b3724381) = box11391_10_gram0_run0 :=
  box11391_10_gram0_run0_eq

private def box11391_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram0_run0 0 0 5 10 (116128698489512) false).map Grid.toRows)
private def box11391_10_gram0_left : Option (Grid 12) := box11391_10_gram0_leftRows.map Grid.ofRows
private theorem box11391_10_gram0_left_eq : splitChild? row11391Orientation.signs box11391_10_gram0_run0 0 0 5 10 (116128698489512) false = box11391_10_gram0_left := by decide +kernel

private def box11391_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram0_run0 0 0 5 10 (116128698489512) true).map Grid.toRows)
private def box11391_10_gram0_right : Option (Grid 12) := box11391_10_gram0_rightRows.map Grid.ofRows
private theorem box11391_10_gram0_right_eq : splitChild? row11391Orientation.signs box11391_10_gram0_run0 0 0 5 10 (116128698489512) true = box11391_10_gram0_right := by decide +kernel

private theorem box11391_10_gram1_run : box11391_10_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram0_left

private def box11391_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram0_left 0 0 5 11 (-108672282277018) false).map Grid.toRows)
private def box11391_10_gram1_left : Option (Grid 12) := box11391_10_gram1_leftRows.map Grid.ofRows
private theorem box11391_10_gram1_left_eq : splitChild? row11391Orientation.signs box11391_10_gram0_left 0 0 5 11 (-108672282277018) false = box11391_10_gram1_left := by decide +kernel

private def box11391_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram0_left 0 0 5 11 (-108672282277018) true).map Grid.toRows)
private def box11391_10_gram1_right : Option (Grid 12) := box11391_10_gram1_rightRows.map Grid.ofRows
private theorem box11391_10_gram1_right_eq : splitChild? row11391Orientation.signs box11391_10_gram0_left 0 0 5 11 (-108672282277018) true = box11391_10_gram1_right := by decide +kernel

private def box11391_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7))).map Grid.toRows)
private def box11391_10_gram2_run0 : Option (Grid 12) := box11391_10_gram2_run0Rows.map Grid.ofRows
private theorem box11391_10_gram2_run0_eq : (box11391_10_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7)) = box11391_10_gram2_run0 := by decide +kernel

private theorem box11391_10_gram2_run : box11391_10_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7) = box11391_10_gram2_run0 :=
  box11391_10_gram2_run0_eq

private def box11391_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram2_run0 0 0 5 10 (70267208676881) false).map Grid.toRows)
private def box11391_10_gram2_left : Option (Grid 12) := box11391_10_gram2_leftRows.map Grid.ofRows
private theorem box11391_10_gram2_left_eq : splitChild? row11391Orientation.signs box11391_10_gram2_run0 0 0 5 10 (70267208676881) false = box11391_10_gram2_left := by decide +kernel

private def box11391_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram2_run0 0 0 5 10 (70267208676881) true).map Grid.toRows)
private def box11391_10_gram2_right : Option (Grid 12) := box11391_10_gram2_rightRows.map Grid.ofRows
private theorem box11391_10_gram2_right_eq : splitChild? row11391Orientation.signs box11391_10_gram2_run0 0 0 5 10 (70267208676881) true = box11391_10_gram2_right := by decide +kernel

private def box11391_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6))).map Grid.toRows)
private def box11391_10_gram3_run0 : Option (Grid 12) := box11391_10_gram3_run0Rows.map Grid.ofRows
private theorem box11391_10_gram3_run0_eq : (box11391_10_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6)) = box11391_10_gram3_run0 := by decide +kernel

private theorem box11391_10_gram3_run : box11391_10_gram2_left.bind (run row11391Orientation.signs 4 0x86a5a46565bab5a6) = box11391_10_gram3_run0 :=
  box11391_10_gram3_run0_eq

private def box11391_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram3_run0 0 0 5 11 (-135972534749660) false).map Grid.toRows)
private def box11391_10_gram3_left : Option (Grid 12) := box11391_10_gram3_leftRows.map Grid.ofRows
private theorem box11391_10_gram3_left_eq : splitChild? row11391Orientation.signs box11391_10_gram3_run0 0 0 5 11 (-135972534749660) false = box11391_10_gram3_left := by decide +kernel

private def box11391_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram3_run0 0 0 5 11 (-135972534749660) true).map Grid.toRows)
private def box11391_10_gram3_right : Option (Grid 12) := box11391_10_gram3_rightRows.map Grid.ofRows
private theorem box11391_10_gram3_right_eq : splitChild? row11391Orientation.signs box11391_10_gram3_run0 0 0 5 11 (-135972534749660) true = box11391_10_gram3_right := by decide +kernel

private def box11391_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6))).map Grid.toRows)
private def box11391_10_gram4_run0 : Option (Grid 12) := box11391_10_gram4_run0Rows.map Grid.ofRows
private theorem box11391_10_gram4_run0_eq : (box11391_10_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6)) = box11391_10_gram4_run0 := by decide +kernel

private theorem box11391_10_gram4_run : box11391_10_gram3_left.bind (run row11391Orientation.signs 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6) = box11391_10_gram4_run0 :=
  box11391_10_gram4_run0_eq

def box11391_10_gram4 : Tree 12 := .close 15 0xb5a7a7b4a794a4b9b4a997b574b5b495a785b465a465746595ba65baa5b6
private theorem box11391_10_gram4_checked : box11391_10_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram4_run (by decide +kernel)

private def box11391_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram3_right.bind (run row11391Orientation.signs 11 0x98a686a998a686a9b4a998a6b49595ba86a998a6b875))).map Grid.toRows)
private def box11391_10_gram5_run0 : Option (Grid 12) := box11391_10_gram5_run0Rows.map Grid.ofRows
private theorem box11391_10_gram5_run0_eq : (box11391_10_gram3_right.bind (run row11391Orientation.signs 11 0x98a686a998a686a9b4a998a6b49595ba86a998a6b875)) = box11391_10_gram5_run0 := by decide +kernel

private theorem box11391_10_gram5_run : box11391_10_gram3_right.bind (run row11391Orientation.signs 11 0x98a686a998a686a9b4a998a6b49595ba86a998a6b875) = box11391_10_gram5_run0 :=
  box11391_10_gram5_run0_eq

private def box11391_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram5_run0 0 0 5 10 (47336463770565) false).map Grid.toRows)
private def box11391_10_gram5_left : Option (Grid 12) := box11391_10_gram5_leftRows.map Grid.ofRows
private theorem box11391_10_gram5_left_eq : splitChild? row11391Orientation.signs box11391_10_gram5_run0 0 0 5 10 (47336463770565) false = box11391_10_gram5_left := by decide +kernel

private def box11391_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram5_run0 0 0 5 10 (47336463770565) true).map Grid.toRows)
private def box11391_10_gram5_right : Option (Grid 12) := box11391_10_gram5_rightRows.map Grid.ofRows
private theorem box11391_10_gram5_right_eq : splitChild? row11391Orientation.signs box11391_10_gram5_run0 0 0 5 10 (47336463770565) true = box11391_10_gram5_right := by decide +kernel

private def box11391_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram5_left.bind (run row11391Orientation.signs 11 0x86ba86a9b8a698a686a5b86465ba86a998a6b8a586a5))).map Grid.toRows)
private def box11391_10_gram6_run0 : Option (Grid 12) := box11391_10_gram6_run0Rows.map Grid.ofRows
private theorem box11391_10_gram6_run0_eq : (box11391_10_gram5_left.bind (run row11391Orientation.signs 11 0x86ba86a9b8a698a686a5b86465ba86a998a6b8a586a5)) = box11391_10_gram6_run0 := by decide +kernel

private theorem box11391_10_gram6_run : box11391_10_gram5_left.bind (run row11391Orientation.signs 11 0x86ba86a9b8a698a686a5b86465ba86a998a6b8a586a5) = box11391_10_gram6_run0 :=
  box11391_10_gram6_run0_eq

def box11391_10_gram6 : Tree 12 := .close 11 0x86ba86a9b8a698a686a5b86465ba86a998a6b8a586a5
private theorem box11391_10_gram6_checked : box11391_10_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram6_run (by decide +kernel)

private def box11391_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5))).map Grid.toRows)
private def box11391_10_gram7_run0 : Option (Grid 12) := box11391_10_gram7_run0Rows.map Grid.ofRows
private theorem box11391_10_gram7_run0_eq : (box11391_10_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5)) = box11391_10_gram7_run0 := by decide +kernel

private theorem box11391_10_gram7_run : box11391_10_gram5_right.bind (run row11391Orientation.signs 5 0x84b6b896b486b8a586a5) = box11391_10_gram7_run0 :=
  box11391_10_gram7_run0_eq

def box11391_10_gram7 : Tree 12 := .close 5 0x84b6b896b486b8a586a5
private theorem box11391_10_gram7_checked : box11391_10_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram7_run (by decide +kernel)

def box11391_10_gram5 : Tree 12 := .split 11 0x98a686a998a686a9b4a998a6b49595ba86a998a6b875 5 10 (47336463770565) box11391_10_gram6 box11391_10_gram7
private theorem box11391_10_gram5_checked : box11391_10_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram5_run box11391_10_gram5_left_eq box11391_10_gram5_right_eq box11391_10_gram6_checked box11391_10_gram7_checked

def box11391_10_gram3 : Tree 12 := .split 4 0x86a5a46565bab5a6 5 11 (-135972534749660) box11391_10_gram4 box11391_10_gram5
private theorem box11391_10_gram3_checked : box11391_10_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram3_run box11391_10_gram3_left_eq box11391_10_gram3_right_eq box11391_10_gram4_checked box11391_10_gram5_checked

private def box11391_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_10_gram8_run0 : Option (Grid 12) := box11391_10_gram8_run0Rows.map Grid.ofRows
private theorem box11391_10_gram8_run0_eq : (box11391_10_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_10_gram8_run0 := by decide +kernel

private theorem box11391_10_gram8_run : box11391_10_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_10_gram8_run0 :=
  box11391_10_gram8_run0_eq

private def box11391_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram8_run0 0 0 5 11 (-148741276624354) false).map Grid.toRows)
private def box11391_10_gram8_left : Option (Grid 12) := box11391_10_gram8_leftRows.map Grid.ofRows
private theorem box11391_10_gram8_left_eq : splitChild? row11391Orientation.signs box11391_10_gram8_run0 0 0 5 11 (-148741276624354) false = box11391_10_gram8_left := by decide +kernel

private def box11391_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram8_run0 0 0 5 11 (-148741276624354) true).map Grid.toRows)
private def box11391_10_gram8_right : Option (Grid 12) := box11391_10_gram8_rightRows.map Grid.ofRows
private theorem box11391_10_gram8_right_eq : splitChild? row11391Orientation.signs box11391_10_gram8_run0 0 0 5 11 (-148741276624354) true = box11391_10_gram8_right := by decide +kernel

private def box11391_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram8_left.bind (run row11391Orientation.signs 17 0x812082baa2b7b2a7a796a285b87576a9a785875397b276b253b797b582b5b875b275))).map Grid.toRows)
private def box11391_10_gram9_run0 : Option (Grid 12) := box11391_10_gram9_run0Rows.map Grid.ofRows
private theorem box11391_10_gram9_run0_eq : (box11391_10_gram8_left.bind (run row11391Orientation.signs 17 0x812082baa2b7b2a7a796a285b87576a9a785875397b276b253b797b582b5b875b275)) = box11391_10_gram9_run0 := by decide +kernel

private theorem box11391_10_gram9_run : box11391_10_gram8_left.bind (run row11391Orientation.signs 17 0x812082baa2b7b2a7a796a285b87576a9a785875397b276b253b797b582b5b875b275) = box11391_10_gram9_run0 :=
  box11391_10_gram9_run0_eq

def box11391_10_gram9 : Tree 12 := .close 17 0x812082baa2b7b2a7a796a285b87576a9a785875397b276b253b797b582b5b875b275
private theorem box11391_10_gram9_checked : box11391_10_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram9_run (by decide +kernel)

private def box11391_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_10_gram10_run0 : Option (Grid 12) := box11391_10_gram10_run0Rows.map Grid.ofRows
private theorem box11391_10_gram10_run0_eq : (box11391_10_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_10_gram10_run0 := by decide +kernel

private theorem box11391_10_gram10_run : box11391_10_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_10_gram10_run0 :=
  box11391_10_gram10_run0_eq

private def box11391_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram10_run0 0 0 5 10 (93197953583196) false).map Grid.toRows)
private def box11391_10_gram10_left : Option (Grid 12) := box11391_10_gram10_leftRows.map Grid.ofRows
private theorem box11391_10_gram10_left_eq : splitChild? row11391Orientation.signs box11391_10_gram10_run0 0 0 5 10 (93197953583196) false = box11391_10_gram10_left := by decide +kernel

private def box11391_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram10_run0 0 0 5 10 (93197953583196) true).map Grid.toRows)
private def box11391_10_gram10_right : Option (Grid 12) := box11391_10_gram10_rightRows.map Grid.ofRows
private theorem box11391_10_gram10_right_eq : splitChild? row11391Orientation.signs box11391_10_gram10_run0 0 0 5 10 (93197953583196) true = box11391_10_gram10_right := by decide +kernel

private def box11391_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_10_gram11_run0 : Option (Grid 12) := box11391_10_gram11_run0Rows.map Grid.ofRows
private theorem box11391_10_gram11_run0_eq : (box11391_10_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_10_gram11_run0 := by decide +kernel

private theorem box11391_10_gram11_run : box11391_10_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_10_gram11_run0 :=
  box11391_10_gram11_run0_eq

def box11391_10_gram11 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_10_gram11_checked : box11391_10_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram11_run (by decide +kernel)

private def box11391_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_10_gram12_run0 : Option (Grid 12) := box11391_10_gram12_run0Rows.map Grid.ofRows
private theorem box11391_10_gram12_run0_eq : (box11391_10_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_10_gram12_run0 := by decide +kernel

private theorem box11391_10_gram12_run : box11391_10_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_10_gram12_run0 :=
  box11391_10_gram12_run0_eq

def box11391_10_gram12 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_10_gram12_checked : box11391_10_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram12_run (by decide +kernel)

def box11391_10_gram10 : Tree 12 := .split 1 0xb875 5 10 (93197953583196) box11391_10_gram11 box11391_10_gram12
private theorem box11391_10_gram10_checked : box11391_10_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram10_run box11391_10_gram10_left_eq box11391_10_gram10_right_eq box11391_10_gram11_checked box11391_10_gram12_checked

def box11391_10_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-148741276624354) box11391_10_gram9 box11391_10_gram10
private theorem box11391_10_gram8_checked : box11391_10_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram8_run box11391_10_gram8_left_eq box11391_10_gram8_right_eq box11391_10_gram9_checked box11391_10_gram10_checked

def box11391_10_gram2 : Tree 12 := .split 2 0x875353b7 5 10 (70267208676881) box11391_10_gram3 box11391_10_gram8
private theorem box11391_10_gram2_checked : box11391_10_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram2_run box11391_10_gram2_left_eq box11391_10_gram2_right_eq box11391_10_gram3_checked box11391_10_gram8_checked

private theorem box11391_10_gram13_run : box11391_10_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram1_right

private def box11391_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram1_right 0 0 5 10 (70267208676881) false).map Grid.toRows)
private def box11391_10_gram13_left : Option (Grid 12) := box11391_10_gram13_leftRows.map Grid.ofRows
private theorem box11391_10_gram13_left_eq : splitChild? row11391Orientation.signs box11391_10_gram1_right 0 0 5 10 (70267208676881) false = box11391_10_gram13_left := by decide +kernel

private def box11391_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram1_right 0 0 5 10 (70267208676881) true).map Grid.toRows)
private def box11391_10_gram13_right : Option (Grid 12) := box11391_10_gram13_rightRows.map Grid.ofRows
private theorem box11391_10_gram13_right_eq : splitChild? row11391Orientation.signs box11391_10_gram1_right 0 0 5 10 (70267208676881) true = box11391_10_gram13_right := by decide +kernel

private theorem box11391_10_gram14_run : box11391_10_gram13_left.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram13_left :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram13_left

private def box11391_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram13_left 0 0 5 11 (-66539000570634) false).map Grid.toRows)
private def box11391_10_gram14_left : Option (Grid 12) := box11391_10_gram14_leftRows.map Grid.ofRows
private theorem box11391_10_gram14_left_eq : splitChild? row11391Orientation.signs box11391_10_gram13_left 0 0 5 11 (-66539000570634) false = box11391_10_gram14_left := by decide +kernel

private def box11391_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram13_left 0 0 5 11 (-66539000570634) true).map Grid.toRows)
private def box11391_10_gram14_right : Option (Grid 12) := box11391_10_gram14_rightRows.map Grid.ofRows
private theorem box11391_10_gram14_right_eq : splitChild? row11391Orientation.signs box11391_10_gram13_left 0 0 5 11 (-66539000570634) true = box11391_10_gram14_right := by decide +kernel

private def box11391_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba))).map Grid.toRows)
private def box11391_10_gram15_run0 : Option (Grid 12) := box11391_10_gram15_run0Rows.map Grid.ofRows
private theorem box11391_10_gram15_run0_eq : (box11391_10_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba)) = box11391_10_gram15_run0 := by decide +kernel

private theorem box11391_10_gram15_run : box11391_10_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba) = box11391_10_gram15_run0 :=
  box11391_10_gram15_run0_eq

private def box11391_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram15_run0 0 0 5 10 (47336463770565) false).map Grid.toRows)
private def box11391_10_gram15_left : Option (Grid 12) := box11391_10_gram15_leftRows.map Grid.ofRows
private theorem box11391_10_gram15_left_eq : splitChild? row11391Orientation.signs box11391_10_gram15_run0 0 0 5 10 (47336463770565) false = box11391_10_gram15_left := by decide +kernel

private def box11391_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram15_run0 0 0 5 10 (47336463770565) true).map Grid.toRows)
private def box11391_10_gram15_right : Option (Grid 12) := box11391_10_gram15_rightRows.map Grid.ofRows
private theorem box11391_10_gram15_right_eq : splitChild? row11391Orientation.signs box11391_10_gram15_run0 0 0 5 10 (47336463770565) true = box11391_10_gram15_right := by decide +kernel

private def box11391_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram15_left.bind (run row11391Orientation.signs 12 0x96a898a686bab8a6b896b875873286a998a6b8a586a582a5))).map Grid.toRows)
private def box11391_10_gram16_run0 : Option (Grid 12) := box11391_10_gram16_run0Rows.map Grid.ofRows
private theorem box11391_10_gram16_run0_eq : (box11391_10_gram15_left.bind (run row11391Orientation.signs 12 0x96a898a686bab8a6b896b875873286a998a6b8a586a582a5)) = box11391_10_gram16_run0 := by decide +kernel

private theorem box11391_10_gram16_run : box11391_10_gram15_left.bind (run row11391Orientation.signs 12 0x96a898a686bab8a6b896b875873286a998a6b8a586a582a5) = box11391_10_gram16_run0 :=
  box11391_10_gram16_run0_eq

def box11391_10_gram16 : Tree 12 := .close 12 0x96a898a686bab8a6b896b875873286a998a6b8a586a582a5
private theorem box11391_10_gram16_checked : box11391_10_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram16_run (by decide +kernel)

private def box11391_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram15_right.bind (run row11391Orientation.signs 32 0xb685b875879298ba86ba65ba86a9a5b8b5a8b8a5b875879298bab5a8b8a6b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_10_gram17_run0 : Option (Grid 12) := box11391_10_gram17_run0Rows.map Grid.ofRows
private theorem box11391_10_gram17_run0_eq : (box11391_10_gram15_right.bind (run row11391Orientation.signs 32 0xb685b875879298ba86ba65ba86a9a5b8b5a8b8a5b875879298bab5a8b8a6b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5)) = box11391_10_gram17_run0 := by decide +kernel

private def box11391_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram17_run0.bind (run row11391Orientation.signs 7 0xb685b875879298ba86ba65ba86a9))).map Grid.toRows)
private def box11391_10_gram17_run32 : Option (Grid 12) := box11391_10_gram17_run32Rows.map Grid.ofRows
private theorem box11391_10_gram17_run32_eq : (box11391_10_gram17_run0.bind (run row11391Orientation.signs 7 0xb685b875879298ba86ba65ba86a9)) = box11391_10_gram17_run32 := by decide +kernel

private theorem box11391_10_gram17_run : box11391_10_gram15_right.bind (run row11391Orientation.signs 39 0xb685b875879298ba86ba65ba86a9a5b8b5a8b8a5b875879298bab5a8b8a6b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5) = box11391_10_gram17_run32 :=
  run_from_eq row11391Orientation.signs 32 7 0xb685b875879298ba86ba65ba86a9a5b8b5a8b8a5b875879298bab5a8b8a6b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5 box11391_10_gram17_run0_eq (box11391_10_gram17_run32_eq)

def box11391_10_gram17 : Tree 12 := .close 39 0xb685b875879298ba86ba65ba86a9a5b8b5a8b8a5b875879298bab5a8b8a6b896b875873298ba86a9b89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5
private theorem box11391_10_gram17_checked : box11391_10_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram17_run (by decide +kernel)

def box11391_10_gram15 : Tree 12 := .split 3 0xa2b6b27665ba 5 10 (47336463770565) box11391_10_gram16 box11391_10_gram17
private theorem box11391_10_gram15_checked : box11391_10_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram15_run box11391_10_gram15_left_eq box11391_10_gram15_right_eq box11391_10_gram16_checked box11391_10_gram17_checked

private def box11391_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram14_right.bind (run row11391Orientation.signs 32 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b9b8a986a9a7b697b698a676b986a998a697b586a595ba65ba))).map Grid.toRows)
private def box11391_10_gram18_run0 : Option (Grid 12) := box11391_10_gram18_run0Rows.map Grid.ofRows
private theorem box11391_10_gram18_run0_eq : (box11391_10_gram14_right.bind (run row11391Orientation.signs 32 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b9b8a986a9a7b697b698a676b986a998a697b586a595ba65ba)) = box11391_10_gram18_run0 := by decide +kernel

private def box11391_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram18_run0.bind (run row11391Orientation.signs 22 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a9))).map Grid.toRows)
private def box11391_10_gram18_run32 : Option (Grid 12) := box11391_10_gram18_run32Rows.map Grid.ofRows
private theorem box11391_10_gram18_run32_eq : (box11391_10_gram18_run0.bind (run row11391Orientation.signs 22 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a9)) = box11391_10_gram18_run32 := by decide +kernel

private theorem box11391_10_gram18_run : box11391_10_gram14_right.bind (run row11391Orientation.signs 54 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b9b8a986a9a7b697b698a676b986a998a697b586a595ba65ba) = box11391_10_gram18_run32 :=
  run_from_eq row11391Orientation.signs 32 22 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b9b8a986a9a7b697b698a676b986a998a697b586a595ba65ba box11391_10_gram18_run0_eq (box11391_10_gram18_run32_eq)

private def box11391_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram18_run32 0 0 5 10 (47336463770565) false).map Grid.toRows)
private def box11391_10_gram18_left : Option (Grid 12) := box11391_10_gram18_leftRows.map Grid.ofRows
private theorem box11391_10_gram18_left_eq : splitChild? row11391Orientation.signs box11391_10_gram18_run32 0 0 5 10 (47336463770565) false = box11391_10_gram18_left := by decide +kernel

private def box11391_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram18_run32 0 0 5 10 (47336463770565) true).map Grid.toRows)
private def box11391_10_gram18_right : Option (Grid 12) := box11391_10_gram18_rightRows.map Grid.ofRows
private theorem box11391_10_gram18_right_eq : splitChild? row11391Orientation.signs box11391_10_gram18_run32 0 0 5 10 (47336463770565) true = box11391_10_gram18_right := by decide +kernel

private def box11391_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram18_left.bind (run row11391Orientation.signs 12 0xb4a5b495b594a4b9b4a995a8b498a49898a6b8a586a5b495))).map Grid.toRows)
private def box11391_10_gram19_run0 : Option (Grid 12) := box11391_10_gram19_run0Rows.map Grid.ofRows
private theorem box11391_10_gram19_run0_eq : (box11391_10_gram18_left.bind (run row11391Orientation.signs 12 0xb4a5b495b594a4b9b4a995a8b498a49898a6b8a586a5b495)) = box11391_10_gram19_run0 := by decide +kernel

private theorem box11391_10_gram19_run : box11391_10_gram18_left.bind (run row11391Orientation.signs 12 0xb4a5b495b594a4b9b4a995a8b498a49898a6b8a586a5b495) = box11391_10_gram19_run0 :=
  box11391_10_gram19_run0_eq

def box11391_10_gram19 : Tree 12 := .close 12 0xb4a5b495b594a4b9b4a995a8b498a49898a6b8a586a5b495
private theorem box11391_10_gram19_checked : box11391_10_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram19_run (by decide +kernel)

private def box11391_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram18_right.bind (run row11391Orientation.signs 14 0xa276a2b5b2a572a5a785a265876476ba65bab5a7a2b6b276a7858764))).map Grid.toRows)
private def box11391_10_gram20_run0 : Option (Grid 12) := box11391_10_gram20_run0Rows.map Grid.ofRows
private theorem box11391_10_gram20_run0_eq : (box11391_10_gram18_right.bind (run row11391Orientation.signs 14 0xa276a2b5b2a572a5a785a265876476ba65bab5a7a2b6b276a7858764)) = box11391_10_gram20_run0 := by decide +kernel

private theorem box11391_10_gram20_run : box11391_10_gram18_right.bind (run row11391Orientation.signs 14 0xa276a2b5b2a572a5a785a265876476ba65bab5a7a2b6b276a7858764) = box11391_10_gram20_run0 :=
  box11391_10_gram20_run0_eq

def box11391_10_gram20 : Tree 12 := .close 14 0xa276a2b5b2a572a5a785a265876476ba65bab5a7a2b6b276a7858764
private theorem box11391_10_gram20_checked : box11391_10_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram20_run (by decide +kernel)

def box11391_10_gram18 : Tree 12 := .split 54 0xa7b976b986a997b698a697b574b576b986a9b4a9a49895b797b698a697b576b986a995b797b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b9b8a986a9a7b697b698a676b986a998a697b586a595ba65ba 5 10 (47336463770565) box11391_10_gram19 box11391_10_gram20
private theorem box11391_10_gram18_checked : box11391_10_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram18_run box11391_10_gram18_left_eq box11391_10_gram18_right_eq box11391_10_gram19_checked box11391_10_gram20_checked

def box11391_10_gram14 : Tree 12 := .split 0 0x0 5 11 (-66539000570634) box11391_10_gram15 box11391_10_gram18
private theorem box11391_10_gram14_checked : box11391_10_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram14_run box11391_10_gram14_left_eq box11391_10_gram14_right_eq box11391_10_gram15_checked box11391_10_gram18_checked

private theorem box11391_10_gram21_run : box11391_10_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram13_right

private def box11391_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram13_right 0 0 5 11 (-66539000570634) false).map Grid.toRows)
private def box11391_10_gram21_left : Option (Grid 12) := box11391_10_gram21_leftRows.map Grid.ofRows
private theorem box11391_10_gram21_left_eq : splitChild? row11391Orientation.signs box11391_10_gram13_right 0 0 5 11 (-66539000570634) false = box11391_10_gram21_left := by decide +kernel

private def box11391_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram13_right 0 0 5 11 (-66539000570634) true).map Grid.toRows)
private def box11391_10_gram21_right : Option (Grid 12) := box11391_10_gram21_rightRows.map Grid.ofRows
private theorem box11391_10_gram21_right_eq : splitChild? row11391Orientation.signs box11391_10_gram13_right 0 0 5 11 (-66539000570634) true = box11391_10_gram21_right := by decide +kernel

private theorem box11391_10_gram22_run : box11391_10_gram21_left.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram21_left :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram21_left

private def box11391_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram21_left 0 0 5 10 (93197953583196) false).map Grid.toRows)
private def box11391_10_gram22_left : Option (Grid 12) := box11391_10_gram22_leftRows.map Grid.ofRows
private theorem box11391_10_gram22_left_eq : splitChild? row11391Orientation.signs box11391_10_gram21_left 0 0 5 10 (93197953583196) false = box11391_10_gram22_left := by decide +kernel

private def box11391_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram21_left 0 0 5 10 (93197953583196) true).map Grid.toRows)
private def box11391_10_gram22_right : Option (Grid 12) := box11391_10_gram22_rightRows.map Grid.ofRows
private theorem box11391_10_gram22_right_eq : splitChild? row11391Orientation.signs box11391_10_gram21_left 0 0 5 10 (93197953583196) true = box11391_10_gram22_right := by decide +kernel

private def box11391_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba))).map Grid.toRows)
private def box11391_10_gram23_run0 : Option (Grid 12) := box11391_10_gram23_run0Rows.map Grid.ofRows
private theorem box11391_10_gram23_run0_eq : (box11391_10_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba)) = box11391_10_gram23_run0 := by decide +kernel

private theorem box11391_10_gram23_run : box11391_10_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba) = box11391_10_gram23_run0 :=
  box11391_10_gram23_run0_eq

def box11391_10_gram23 : Tree 12 := .close 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba
private theorem box11391_10_gram23_checked : box11391_10_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram23_run (by decide +kernel)

private def box11391_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram22_right.bind (run row11391Orientation.signs 6 0xb8a698a686a5875365ba53a8))).map Grid.toRows)
private def box11391_10_gram24_run0 : Option (Grid 12) := box11391_10_gram24_run0Rows.map Grid.ofRows
private theorem box11391_10_gram24_run0_eq : (box11391_10_gram22_right.bind (run row11391Orientation.signs 6 0xb8a698a686a5875365ba53a8)) = box11391_10_gram24_run0 := by decide +kernel

private theorem box11391_10_gram24_run : box11391_10_gram22_right.bind (run row11391Orientation.signs 6 0xb8a698a686a5875365ba53a8) = box11391_10_gram24_run0 :=
  box11391_10_gram24_run0_eq

private def box11391_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram24_run0 0 0 5 11 (-87605641423826) false).map Grid.toRows)
private def box11391_10_gram24_left : Option (Grid 12) := box11391_10_gram24_leftRows.map Grid.ofRows
private theorem box11391_10_gram24_left_eq : splitChild? row11391Orientation.signs box11391_10_gram24_run0 0 0 5 11 (-87605641423826) false = box11391_10_gram24_left := by decide +kernel

private def box11391_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram24_run0 0 0 5 11 (-87605641423826) true).map Grid.toRows)
private def box11391_10_gram24_right : Option (Grid 12) := box11391_10_gram24_rightRows.map Grid.ofRows
private theorem box11391_10_gram24_right_eq : splitChild? row11391Orientation.signs box11391_10_gram24_run0 0 0 5 11 (-87605641423826) true = box11391_10_gram24_right := by decide +kernel

private def box11391_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875))).map Grid.toRows)
private def box11391_10_gram25_run0 : Option (Grid 12) := box11391_10_gram25_run0Rows.map Grid.ofRows
private theorem box11391_10_gram25_run0_eq : (box11391_10_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875)) = box11391_10_gram25_run0 := by decide +kernel

private theorem box11391_10_gram25_run : box11391_10_gram24_left.bind (run row11391Orientation.signs 4 0xb98686b5b8a5b875) = box11391_10_gram25_run0 :=
  box11391_10_gram25_run0_eq

def box11391_10_gram25 : Tree 12 := .close 4 0xb98686b5b8a5b875
private theorem box11391_10_gram25_checked : box11391_10_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram25_run (by decide +kernel)

private def box11391_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram24_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_10_gram26_run0 : Option (Grid 12) := box11391_10_gram26_run0Rows.map Grid.ofRows
private theorem box11391_10_gram26_run0_eq : (box11391_10_gram24_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_10_gram26_run0 := by decide +kernel

private theorem box11391_10_gram26_run : box11391_10_gram24_right.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_10_gram26_run0 :=
  box11391_10_gram26_run0_eq

def box11391_10_gram26 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_10_gram26_checked : box11391_10_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram26_run (by decide +kernel)

def box11391_10_gram24 : Tree 12 := .split 6 0xb8a698a686a5875365ba53a8 5 11 (-87605641423826) box11391_10_gram25 box11391_10_gram26
private theorem box11391_10_gram24_checked : box11391_10_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram24_run box11391_10_gram24_left_eq box11391_10_gram24_right_eq box11391_10_gram25_checked box11391_10_gram26_checked

def box11391_10_gram22 : Tree 12 := .split 0 0x0 5 10 (93197953583196) box11391_10_gram23 box11391_10_gram24
private theorem box11391_10_gram22_checked : box11391_10_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram22_run box11391_10_gram22_left_eq box11391_10_gram22_right_eq box11391_10_gram23_checked box11391_10_gram24_checked

private def box11391_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba))).map Grid.toRows)
private def box11391_10_gram27_run0 : Option (Grid 12) := box11391_10_gram27_run0Rows.map Grid.ofRows
private theorem box11391_10_gram27_run0_eq : (box11391_10_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba)) = box11391_10_gram27_run0 := by decide +kernel

private theorem box11391_10_gram27_run : box11391_10_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba) = box11391_10_gram27_run0 :=
  box11391_10_gram27_run0_eq

private def box11391_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram27_run0 0 0 5 10 (93197953583196) false).map Grid.toRows)
private def box11391_10_gram27_left : Option (Grid 12) := box11391_10_gram27_leftRows.map Grid.ofRows
private theorem box11391_10_gram27_left_eq : splitChild? row11391Orientation.signs box11391_10_gram27_run0 0 0 5 10 (93197953583196) false = box11391_10_gram27_left := by decide +kernel

private def box11391_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram27_run0 0 0 5 10 (93197953583196) true).map Grid.toRows)
private def box11391_10_gram27_right : Option (Grid 12) := box11391_10_gram27_rightRows.map Grid.ofRows
private theorem box11391_10_gram27_right_eq : splitChild? row11391Orientation.signs box11391_10_gram27_run0 0 0 5 10 (93197953583196) true = box11391_10_gram27_right := by decide +kernel

private def box11391_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram27_left.bind (run row11391Orientation.signs 32 0xa275a7b272baa7b9a2b797b6a2b672b6b276b2a5a78597a287a2a79276b997b6a2b692b6b27697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5))).map Grid.toRows)
private def box11391_10_gram28_run0 : Option (Grid 12) := box11391_10_gram28_run0Rows.map Grid.ofRows
private theorem box11391_10_gram28_run0_eq : (box11391_10_gram27_left.bind (run row11391Orientation.signs 32 0xa275a7b272baa7b9a2b797b6a2b672b6b276b2a5a78597a287a2a79276b997b6a2b692b6b27697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5)) = box11391_10_gram28_run0 := by decide +kernel

private def box11391_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram28_run0.bind (run row11391Orientation.signs 1 0xa275))).map Grid.toRows)
private def box11391_10_gram28_run32 : Option (Grid 12) := box11391_10_gram28_run32Rows.map Grid.ofRows
private theorem box11391_10_gram28_run32_eq : (box11391_10_gram28_run0.bind (run row11391Orientation.signs 1 0xa275)) = box11391_10_gram28_run32 := by decide +kernel

private theorem box11391_10_gram28_run : box11391_10_gram27_left.bind (run row11391Orientation.signs 33 0xa275a7b272baa7b9a2b797b6a2b672b6b276b2a5a78597a287a2a79276b997b6a2b692b6b27697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5) = box11391_10_gram28_run32 :=
  run_from_eq row11391Orientation.signs 32 1 0xa275a7b272baa7b9a2b797b6a2b672b6b276b2a5a78597a287a2a79276b997b6a2b692b6b27697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5 box11391_10_gram28_run0_eq (box11391_10_gram28_run32_eq)

def box11391_10_gram28 : Tree 12 := .close 33 0xa275a7b272baa7b9a2b797b6a2b672b6b276b2a5a78597a287a2a79276b997b6a2b692b6b27697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5
private theorem box11391_10_gram28_checked : box11391_10_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram28_run (by decide +kernel)

private def box11391_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram27_right.bind (run row11391Orientation.signs 32 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a287a2a79281722130321076ba76b921a797b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a785a265875395ba65ba76b953a897b6a7b5))).map Grid.toRows)
private def box11391_10_gram29_run0 : Option (Grid 12) := box11391_10_gram29_run0Rows.map Grid.ofRows
private theorem box11391_10_gram29_run0_eq : (box11391_10_gram27_right.bind (run row11391Orientation.signs 32 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a287a2a79281722130321076ba76b921a797b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a785a265875395ba65ba76b953a897b6a7b5)) = box11391_10_gram29_run0 := by decide +kernel

private def box11391_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram29_run0.bind (run row11391Orientation.signs 15 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a2))).map Grid.toRows)
private def box11391_10_gram29_run32 : Option (Grid 12) := box11391_10_gram29_run32Rows.map Grid.ofRows
private theorem box11391_10_gram29_run32_eq : (box11391_10_gram29_run0.bind (run row11391Orientation.signs 15 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a2)) = box11391_10_gram29_run32 := by decide +kernel

private theorem box11391_10_gram29_run : box11391_10_gram27_right.bind (run row11391Orientation.signs 47 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a287a2a79281722130321076ba76b921a797b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a785a265875395ba65ba76b953a897b6a7b5) = box11391_10_gram29_run32 :=
  run_from_eq row11391Orientation.signs 32 15 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a287a2a79281722130321076ba76b921a797b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a785a265875395ba65ba76b953a897b6a7b5 box11391_10_gram29_run0_eq (box11391_10_gram29_run32_eq)

def box11391_10_gram29 : Tree 12 := .close 47 0x728121802130321072baa7b9218797b672b6b27687a5b2a582a5a78597a287a2a79281722130321076ba76b921a797b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a785a265875395ba65ba76b953a897b6a7b5
private theorem box11391_10_gram29_checked : box11391_10_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram29_run (by decide +kernel)

def box11391_10_gram27 : Tree 12 := .split 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba 5 10 (93197953583196) box11391_10_gram28 box11391_10_gram29
private theorem box11391_10_gram27_checked : box11391_10_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram27_run box11391_10_gram27_left_eq box11391_10_gram27_right_eq box11391_10_gram28_checked box11391_10_gram29_checked

def box11391_10_gram21 : Tree 12 := .split 0 0x0 5 11 (-66539000570634) box11391_10_gram22 box11391_10_gram27
private theorem box11391_10_gram21_checked : box11391_10_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram21_run box11391_10_gram21_left_eq box11391_10_gram21_right_eq box11391_10_gram22_checked box11391_10_gram27_checked

def box11391_10_gram13 : Tree 12 := .split 0 0x0 5 10 (70267208676881) box11391_10_gram14 box11391_10_gram21
private theorem box11391_10_gram13_checked : box11391_10_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram13_run box11391_10_gram13_left_eq box11391_10_gram13_right_eq box11391_10_gram14_checked box11391_10_gram21_checked

def box11391_10_gram1 : Tree 12 := .split 0 0x0 5 11 (-108672282277018) box11391_10_gram2 box11391_10_gram13
private theorem box11391_10_gram1_checked : box11391_10_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram1_run box11391_10_gram1_left_eq box11391_10_gram1_right_eq box11391_10_gram2_checked box11391_10_gram13_checked

private def box11391_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8))).map Grid.toRows)
private def box11391_10_gram30_run0 : Option (Grid 12) := box11391_10_gram30_run0Rows.map Grid.ofRows
private theorem box11391_10_gram30_run0_eq : (box11391_10_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8)) = box11391_10_gram30_run0 := by decide +kernel

private theorem box11391_10_gram30_run : box11391_10_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8) = box11391_10_gram30_run0 :=
  box11391_10_gram30_run0_eq

private def box11391_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_run0 0 0 5 11 (-116128698489512) false).map Grid.toRows)
private def box11391_10_gram30_left : Option (Grid 12) := box11391_10_gram30_leftRows.map Grid.ofRows
private theorem box11391_10_gram30_left_eq : splitChild? row11391Orientation.signs box11391_10_gram30_run0 0 0 5 11 (-116128698489512) false = box11391_10_gram30_left := by decide +kernel

private def box11391_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_run0 0 0 5 11 (-116128698489512) true).map Grid.toRows)
private def box11391_10_gram30_right : Option (Grid 12) := box11391_10_gram30_rightRows.map Grid.ofRows
private theorem box11391_10_gram30_right_eq : splitChild? row11391Orientation.signs box11391_10_gram30_run0 0 0 5 11 (-116128698489512) true = box11391_10_gram30_right := by decide +kernel

private theorem box11391_10_gram31_run : box11391_10_gram30_left.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram30_left :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram30_left

private def box11391_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_left 0 0 5 10 (161990188302143) false).map Grid.toRows)
private def box11391_10_gram31_left : Option (Grid 12) := box11391_10_gram31_leftRows.map Grid.ofRows
private theorem box11391_10_gram31_left_eq : splitChild? row11391Orientation.signs box11391_10_gram30_left 0 0 5 10 (161990188302143) false = box11391_10_gram31_left := by decide +kernel

private def box11391_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_left 0 0 5 10 (161990188302143) true).map Grid.toRows)
private def box11391_10_gram31_right : Option (Grid 12) := box11391_10_gram31_rightRows.map Grid.ofRows
private theorem box11391_10_gram31_right_eq : splitChild? row11391Orientation.signs box11391_10_gram30_left 0 0 5 10 (161990188302143) true = box11391_10_gram31_right := by decide +kernel

private def box11391_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5))).map Grid.toRows)
private def box11391_10_gram32_run0 : Option (Grid 12) := box11391_10_gram32_run0Rows.map Grid.ofRows
private theorem box11391_10_gram32_run0_eq : (box11391_10_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5)) = box11391_10_gram32_run0 := by decide +kernel

private theorem box11391_10_gram32_run : box11391_10_gram31_left.bind (run row11391Orientation.signs 4 0x875365ba53a882a5) = box11391_10_gram32_run0 :=
  box11391_10_gram32_run0_eq

private def box11391_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram32_run0 0 0 5 11 (-161990188302143) false).map Grid.toRows)
private def box11391_10_gram32_left : Option (Grid 12) := box11391_10_gram32_leftRows.map Grid.ofRows
private theorem box11391_10_gram32_left_eq : splitChild? row11391Orientation.signs box11391_10_gram32_run0 0 0 5 11 (-161990188302143) false = box11391_10_gram32_left := by decide +kernel

private def box11391_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram32_run0 0 0 5 11 (-161990188302143) true).map Grid.toRows)
private def box11391_10_gram32_right : Option (Grid 12) := box11391_10_gram32_rightRows.map Grid.ofRows
private theorem box11391_10_gram32_right_eq : splitChild? row11391Orientation.signs box11391_10_gram32_run0 0 0 5 11 (-161990188302143) true = box11391_10_gram32_right := by decide +kernel

private def box11391_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram32_left.bind (run row11391Orientation.signs 6 0x82baa2b8a2b582b5b875b275))).map Grid.toRows)
private def box11391_10_gram33_run0 : Option (Grid 12) := box11391_10_gram33_run0Rows.map Grid.ofRows
private theorem box11391_10_gram33_run0_eq : (box11391_10_gram32_left.bind (run row11391Orientation.signs 6 0x82baa2b8a2b582b5b875b275)) = box11391_10_gram33_run0 := by decide +kernel

private theorem box11391_10_gram33_run : box11391_10_gram32_left.bind (run row11391Orientation.signs 6 0x82baa2b8a2b582b5b875b275) = box11391_10_gram33_run0 :=
  box11391_10_gram33_run0_eq

def box11391_10_gram33 : Tree 12 := .close 6 0x82baa2b8a2b582b5b875b275
private theorem box11391_10_gram33_checked : box11391_10_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram33_run (by decide +kernel)

private def box11391_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875))).map Grid.toRows)
private def box11391_10_gram34_run0 : Option (Grid 12) := box11391_10_gram34_run0Rows.map Grid.ofRows
private theorem box11391_10_gram34_run0_eq : (box11391_10_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875)) = box11391_10_gram34_run0 := by decide +kernel

private theorem box11391_10_gram34_run : box11391_10_gram32_right.bind (run row11391Orientation.signs 2 0x74b5b875) = box11391_10_gram34_run0 :=
  box11391_10_gram34_run0_eq

private def box11391_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram34_run0 0 0 5 10 (139059443395827) false).map Grid.toRows)
private def box11391_10_gram34_left : Option (Grid 12) := box11391_10_gram34_leftRows.map Grid.ofRows
private theorem box11391_10_gram34_left_eq : splitChild? row11391Orientation.signs box11391_10_gram34_run0 0 0 5 10 (139059443395827) false = box11391_10_gram34_left := by decide +kernel

private def box11391_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram34_run0 0 0 5 10 (139059443395827) true).map Grid.toRows)
private def box11391_10_gram34_right : Option (Grid 12) := box11391_10_gram34_rightRows.map Grid.ofRows
private theorem box11391_10_gram34_right_eq : splitChild? row11391Orientation.signs box11391_10_gram34_run0 0 0 5 10 (139059443395827) true = box11391_10_gram34_right := by decide +kernel

private def box11391_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_10_gram35_run0 : Option (Grid 12) := box11391_10_gram35_run0Rows.map Grid.ofRows
private theorem box11391_10_gram35_run0_eq : (box11391_10_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_10_gram35_run0 := by decide +kernel

private theorem box11391_10_gram35_run : box11391_10_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_10_gram35_run0 :=
  box11391_10_gram35_run0_eq

def box11391_10_gram35 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_10_gram35_checked : box11391_10_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram35_run (by decide +kernel)

private def box11391_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7a485b475847574bab4a574a5a785a485))).map Grid.toRows)
private def box11391_10_gram36_run0 : Option (Grid 12) := box11391_10_gram36_run0Rows.map Grid.ofRows
private theorem box11391_10_gram36_run0_eq : (box11391_10_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7a485b475847574bab4a574a5a785a485)) = box11391_10_gram36_run0 := by decide +kernel

private theorem box11391_10_gram36_run : box11391_10_gram34_right.bind (run row11391Orientation.signs 9 0xa4b7a485b475847574bab4a574a5a785a485) = box11391_10_gram36_run0 :=
  box11391_10_gram36_run0_eq

def box11391_10_gram36 : Tree 12 := .close 9 0xa4b7a485b475847574bab4a574a5a785a485
private theorem box11391_10_gram36_checked : box11391_10_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram36_run (by decide +kernel)

def box11391_10_gram34 : Tree 12 := .split 2 0x74b5b875 5 10 (139059443395827) box11391_10_gram35 box11391_10_gram36
private theorem box11391_10_gram34_checked : box11391_10_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram34_run box11391_10_gram34_left_eq box11391_10_gram34_right_eq box11391_10_gram35_checked box11391_10_gram36_checked

def box11391_10_gram32 : Tree 12 := .split 4 0x875365ba53a882a5 5 11 (-161990188302143) box11391_10_gram33 box11391_10_gram34
private theorem box11391_10_gram32_checked : box11391_10_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram32_run box11391_10_gram32_left_eq box11391_10_gram32_right_eq box11391_10_gram33_checked box11391_10_gram34_checked

private def box11391_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram31_right.bind (run row11391Orientation.signs 10 0xa4b7a4b6b475a7b4b57474bab4a574a5a785a485))).map Grid.toRows)
private def box11391_10_gram37_run0 : Option (Grid 12) := box11391_10_gram37_run0Rows.map Grid.ofRows
private theorem box11391_10_gram37_run0_eq : (box11391_10_gram31_right.bind (run row11391Orientation.signs 10 0xa4b7a4b6b475a7b4b57474bab4a574a5a785a485)) = box11391_10_gram37_run0 := by decide +kernel

private theorem box11391_10_gram37_run : box11391_10_gram31_right.bind (run row11391Orientation.signs 10 0xa4b7a4b6b475a7b4b57474bab4a574a5a785a485) = box11391_10_gram37_run0 :=
  box11391_10_gram37_run0_eq

def box11391_10_gram37 : Tree 12 := .close 10 0xa4b7a4b6b475a7b4b57474bab4a574a5a785a485
private theorem box11391_10_gram37_checked : box11391_10_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram37_run (by decide +kernel)

def box11391_10_gram31 : Tree 12 := .split 0 0x0 5 10 (161990188302143) box11391_10_gram32 box11391_10_gram37
private theorem box11391_10_gram31_checked : box11391_10_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram31_run box11391_10_gram31_left_eq box11391_10_gram31_right_eq box11391_10_gram32_checked box11391_10_gram37_checked

private theorem box11391_10_gram38_run : box11391_10_gram30_right.bind (run row11391Orientation.signs 0 0x0) = box11391_10_gram30_right :=
  run_from_zero row11391Orientation.signs 0 box11391_10_gram30_right

private def box11391_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_right 0 0 5 11 (-70267208676881) false).map Grid.toRows)
private def box11391_10_gram38_left : Option (Grid 12) := box11391_10_gram38_leftRows.map Grid.ofRows
private theorem box11391_10_gram38_left_eq : splitChild? row11391Orientation.signs box11391_10_gram30_right 0 0 5 11 (-70267208676881) false = box11391_10_gram38_left := by decide +kernel

private def box11391_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram30_right 0 0 5 11 (-70267208676881) true).map Grid.toRows)
private def box11391_10_gram38_right : Option (Grid 12) := box11391_10_gram38_rightRows.map Grid.ofRows
private theorem box11391_10_gram38_right_eq : splitChild? row11391Orientation.signs box11391_10_gram30_right 0 0 5 11 (-70267208676881) true = box11391_10_gram38_right := by decide +kernel

private def box11391_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9))).map Grid.toRows)
private def box11391_10_gram39_run0 : Option (Grid 12) := box11391_10_gram39_run0Rows.map Grid.ofRows
private theorem box11391_10_gram39_run0_eq : (box11391_10_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9)) = box11391_10_gram39_run0 := by decide +kernel

private theorem box11391_10_gram39_run : box11391_10_gram38_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9) = box11391_10_gram39_run0 :=
  box11391_10_gram39_run0_eq

private def box11391_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram39_run0 0 0 5 10 (152469484730600) false).map Grid.toRows)
private def box11391_10_gram39_left : Option (Grid 12) := box11391_10_gram39_leftRows.map Grid.ofRows
private theorem box11391_10_gram39_left_eq : splitChild? row11391Orientation.signs box11391_10_gram39_run0 0 0 5 10 (152469484730600) false = box11391_10_gram39_left := by decide +kernel

private def box11391_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram39_run0 0 0 5 10 (152469484730600) true).map Grid.toRows)
private def box11391_10_gram39_right : Option (Grid 12) := box11391_10_gram39_rightRows.map Grid.ofRows
private theorem box11391_10_gram39_right_eq : splitChild? row11391Orientation.signs box11391_10_gram39_run0 0 0 5 10 (152469484730600) true = box11391_10_gram39_right := by decide +kernel

private def box11391_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram39_left.bind (run row11391Orientation.signs 3 0x86a565ba82a5))).map Grid.toRows)
private def box11391_10_gram40_run0 : Option (Grid 12) := box11391_10_gram40_run0Rows.map Grid.ofRows
private theorem box11391_10_gram40_run0_eq : (box11391_10_gram39_left.bind (run row11391Orientation.signs 3 0x86a565ba82a5)) = box11391_10_gram40_run0 := by decide +kernel

private theorem box11391_10_gram40_run : box11391_10_gram39_left.bind (run row11391Orientation.signs 3 0x86a565ba82a5) = box11391_10_gram40_run0 :=
  box11391_10_gram40_run0_eq

private def box11391_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram40_run0 0 0 5 11 (-93197953583197) false).map Grid.toRows)
private def box11391_10_gram40_left : Option (Grid 12) := box11391_10_gram40_leftRows.map Grid.ofRows
private theorem box11391_10_gram40_left_eq : splitChild? row11391Orientation.signs box11391_10_gram40_run0 0 0 5 11 (-93197953583197) false = box11391_10_gram40_left := by decide +kernel

private def box11391_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram40_run0 0 0 5 11 (-93197953583197) true).map Grid.toRows)
private def box11391_10_gram40_right : Option (Grid 12) := box11391_10_gram40_rightRows.map Grid.ofRows
private theorem box11391_10_gram40_right_eq : splitChild? row11391Orientation.signs box11391_10_gram40_run0 0 0 5 11 (-93197953583197) true = box11391_10_gram40_right := by decide +kernel

private def box11391_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_10_gram41_run0 : Option (Grid 12) := box11391_10_gram41_run0Rows.map Grid.ofRows
private theorem box11391_10_gram41_run0_eq : (box11391_10_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_10_gram41_run0 := by decide +kernel

private theorem box11391_10_gram41_run : box11391_10_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_10_gram41_run0 :=
  box11391_10_gram41_run0_eq

def box11391_10_gram41 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_10_gram41_checked : box11391_10_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram41_run (by decide +kernel)

private def box11391_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875))).map Grid.toRows)
private def box11391_10_gram42_run0 : Option (Grid 12) := box11391_10_gram42_run0Rows.map Grid.ofRows
private theorem box11391_10_gram42_run0_eq : (box11391_10_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875)) = box11391_10_gram42_run0 := by decide +kernel

private theorem box11391_10_gram42_run : box11391_10_gram40_right.bind (run row11391Orientation.signs 9 0x928798b698a697b587b586b582b5b8a5b875) = box11391_10_gram42_run0 :=
  box11391_10_gram42_run0_eq

def box11391_10_gram42 : Tree 12 := .close 9 0x928798b698a697b587b586b582b5b8a5b875
private theorem box11391_10_gram42_checked : box11391_10_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram42_run (by decide +kernel)

def box11391_10_gram40 : Tree 12 := .split 3 0x86a565ba82a5 5 11 (-93197953583197) box11391_10_gram41 box11391_10_gram42
private theorem box11391_10_gram40_checked : box11391_10_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram40_run box11391_10_gram40_left_eq box11391_10_gram40_right_eq box11391_10_gram41_checked box11391_10_gram42_checked

private def box11391_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485))).map Grid.toRows)
private def box11391_10_gram43_run0 : Option (Grid 12) := box11391_10_gram43_run0Rows.map Grid.ofRows
private theorem box11391_10_gram43_run0_eq : (box11391_10_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485)) = box11391_10_gram43_run0 := by decide +kernel

private theorem box11391_10_gram43_run : box11391_10_gram39_right.bind (run row11391Orientation.signs 10 0x50a9a5b8b896b87598a486a4875353a886a5a485) = box11391_10_gram43_run0 :=
  box11391_10_gram43_run0_eq

def box11391_10_gram43 : Tree 12 := .close 10 0x50a9a5b8b896b87598a486a4875353a886a5a485
private theorem box11391_10_gram43_checked : box11391_10_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram43_run (by decide +kernel)

def box11391_10_gram39 : Tree 12 := .split 3 0x65b995baa5b9 5 10 (152469484730600) box11391_10_gram40 box11391_10_gram43
private theorem box11391_10_gram39_checked : box11391_10_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box11391_10_gram39_run box11391_10_gram39_left_eq box11391_10_gram39_right_eq box11391_10_gram40_checked box11391_10_gram43_checked

private def box11391_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram38_right.bind (run row11391Orientation.signs 16 0xa2b6b27682a5b295327076b953a8a2b692b6b27697b5b295765495ba65baa5b9))).map Grid.toRows)
private def box11391_10_gram44_run0 : Option (Grid 12) := box11391_10_gram44_run0Rows.map Grid.ofRows
private theorem box11391_10_gram44_run0_eq : (box11391_10_gram38_right.bind (run row11391Orientation.signs 16 0xa2b6b27682a5b295327076b953a8a2b692b6b27697b5b295765495ba65baa5b9)) = box11391_10_gram44_run0 := by decide +kernel

private theorem box11391_10_gram44_run : box11391_10_gram38_right.bind (run row11391Orientation.signs 16 0xa2b6b27682a5b295327076b953a8a2b692b6b27697b5b295765495ba65baa5b9) = box11391_10_gram44_run0 :=
  box11391_10_gram44_run0_eq

private def box11391_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram44_run0 0 0 5 10 (139700742855907) false).map Grid.toRows)
private def box11391_10_gram44_left : Option (Grid 12) := box11391_10_gram44_leftRows.map Grid.ofRows
private theorem box11391_10_gram44_left_eq : splitChild? row11391Orientation.signs box11391_10_gram44_run0 0 0 5 10 (139700742855907) false = box11391_10_gram44_left := by decide +kernel

private def box11391_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_10_gram44_run0 0 0 5 10 (139700742855907) true).map Grid.toRows)
private def box11391_10_gram44_right : Option (Grid 12) := box11391_10_gram44_rightRows.map Grid.ofRows
private theorem box11391_10_gram44_right_eq : splitChild? row11391Orientation.signs box11391_10_gram44_run0 0 0 5 10 (139700742855907) true = box11391_10_gram44_right := by decide +kernel

private def box11391_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram44_left.bind (run row11391Orientation.signs 25 0x7281218021303210218782a58143438182718721213032102187a2b6b2a582a58753814381724381a2b6b2a582a581722130))).map Grid.toRows)
private def box11391_10_gram45_run0 : Option (Grid 12) := box11391_10_gram45_run0Rows.map Grid.ofRows
private theorem box11391_10_gram45_run0_eq : (box11391_10_gram44_left.bind (run row11391Orientation.signs 25 0x7281218021303210218782a58143438182718721213032102187a2b6b2a582a58753814381724381a2b6b2a582a581722130)) = box11391_10_gram45_run0 := by decide +kernel

private theorem box11391_10_gram45_run : box11391_10_gram44_left.bind (run row11391Orientation.signs 25 0x7281218021303210218782a58143438182718721213032102187a2b6b2a582a58753814381724381a2b6b2a582a581722130) = box11391_10_gram45_run0 :=
  box11391_10_gram45_run0_eq

def box11391_10_gram45 : Tree 12 := .close 25 0x7281218021303210218782a58143438182718721213032102187a2b6b2a582a58753814381724381a2b6b2a582a581722130
private theorem box11391_10_gram45_checked : box11391_10_gram45.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box11391_10_gram45_run (by decide +kernel)

private def box11391_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_10_gram44_right.bind (run row11391Orientation.signs 10 0x72818271218021303210218782a5a29581722130))).map Grid.toRows)
private def box11391_10_gram46_run0 : Option (Grid 12) := box11391_10_gram46_run0Rows.map Grid.ofRows
private theorem box11391_10_gram46_run0_eq : (box11391_10_gram44_right.bind (run row11391Orientation.signs 10 0x72818271218021303210218782a5a29581722130)) = box11391_10_gram46_run0 := by decide +kernel

private theorem box11391_10_gram46_run : box11391_10_gram44_right.bind (run row11391Orientation.signs 10 0x72818271218021303210218782a5a29581722130) = box11391_10_gram46_run0 :=
  box11391_10_gram46_run0_eq

def box11391_10_gram46 : Tree 12 := .close 10 0x72818271218021303210218782a5a29581722130
private theorem box11391_10_gram46_checked : box11391_10_gram46.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box11391_10_gram46_run (by decide +kernel)

def box11391_10_gram44 : Tree 12 := .split 16 0xa2b6b27682a5b295327076b953a8a2b692b6b27697b5b295765495ba65baa5b9 5 10 (139700742855907) box11391_10_gram45 box11391_10_gram46
private theorem box11391_10_gram44_checked : box11391_10_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram44_run box11391_10_gram44_left_eq box11391_10_gram44_right_eq box11391_10_gram45_checked box11391_10_gram46_checked

def box11391_10_gram38 : Tree 12 := .split 0 0x0 5 11 (-70267208676881) box11391_10_gram39 box11391_10_gram44
private theorem box11391_10_gram38_checked : box11391_10_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram38_run box11391_10_gram38_left_eq box11391_10_gram38_right_eq box11391_10_gram39_checked box11391_10_gram44_checked

def box11391_10_gram30 : Tree 12 := .split 2 0x875353a8 5 11 (-116128698489512) box11391_10_gram31 box11391_10_gram38
private theorem box11391_10_gram30_checked : box11391_10_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_10_gram30_run box11391_10_gram30_left_eq box11391_10_gram30_right_eq box11391_10_gram31_checked box11391_10_gram38_checked

def box11391_10_gram0 : Tree 12 := .split 5 0xa384a1848143b3724381 5 10 (116128698489512) box11391_10_gram1 box11391_10_gram30
private theorem box11391_10_gram0_checked : box11391_10_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_10_start = true :=
  Tree.checkToFrom_split_eq box11391_10_gram0_run box11391_10_gram0_left_eq box11391_10_gram0_right_eq box11391_10_gram1_checked box11391_10_gram30_checked

def box11391_10 : CoherenceTree 12 := .box box11391_10_gram0

theorem box11391_10_checked : box11391_10.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box11391_10_gram0)
    box11391_10_start_eq box11391_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
