module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11391_7_start : Option (Grid 12) := box11391_7_startRows.map Grid.ofRows
private theorem box11391_7_start_eq : (some (angleStart row11391Pattern row11391Cuts (206373934487043, 206743370393976))) = box11391_7_start := by decide +kernel

private def box11391_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_start.bind (run row11391Orientation.signs 9 0x2130a2b6b276a384a1848143b37243813270))).map Grid.toRows)
private def box11391_7_gram0_run0 : Option (Grid 12) := box11391_7_gram0_run0Rows.map Grid.ofRows
private theorem box11391_7_gram0_run0_eq : (box11391_7_start.bind (run row11391Orientation.signs 9 0x2130a2b6b276a384a1848143b37243813270)) = box11391_7_gram0_run0 := by decide +kernel

private theorem box11391_7_gram0_run : box11391_7_start.bind (run row11391Orientation.signs 9 0x2130a2b6b276a384a1848143b37243813270) = box11391_7_gram0_run0 :=
  box11391_7_gram0_run0_eq

private def box11391_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_run0 0 0 5 10 (113944985933378) false).map Grid.toRows)
private def box11391_7_gram0_left : Option (Grid 12) := box11391_7_gram0_leftRows.map Grid.ofRows
private theorem box11391_7_gram0_left_eq : splitChild? row11391Orientation.signs box11391_7_gram0_run0 0 0 5 10 (113944985933378) false = box11391_7_gram0_left := by decide +kernel

private def box11391_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_run0 0 0 5 10 (113944985933378) true).map Grid.toRows)
private def box11391_7_gram0_right : Option (Grid 12) := box11391_7_gram0_rightRows.map Grid.ofRows
private theorem box11391_7_gram0_right_eq : splitChild? row11391Orientation.signs box11391_7_gram0_run0 0 0 5 10 (113944985933378) true = box11391_7_gram0_right := by decide +kernel

private theorem box11391_7_gram1_run : box11391_7_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram0_left

private def box11391_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_left 0 0 5 11 (-108834109830785) false).map Grid.toRows)
private def box11391_7_gram1_left : Option (Grid 12) := box11391_7_gram1_leftRows.map Grid.ofRows
private theorem box11391_7_gram1_left_eq : splitChild? row11391Orientation.signs box11391_7_gram0_left 0 0 5 11 (-108834109830785) false = box11391_7_gram1_left := by decide +kernel

private def box11391_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_left 0 0 5 11 (-108834109830785) true).map Grid.toRows)
private def box11391_7_gram1_right : Option (Grid 12) := box11391_7_gram1_rightRows.map Grid.ofRows
private theorem box11391_7_gram1_right_eq : splitChild? row11391Orientation.signs box11391_7_gram0_left 0 0 5 11 (-108834109830785) true = box11391_7_gram1_right := by decide +kernel

private theorem box11391_7_gram2_run : box11391_7_gram1_left.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram1_left :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram1_left

private def box11391_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram1_left 0 0 5 10 (67545793703079) false).map Grid.toRows)
private def box11391_7_gram2_left : Option (Grid 12) := box11391_7_gram2_leftRows.map Grid.ofRows
private theorem box11391_7_gram2_left_eq : splitChild? row11391Orientation.signs box11391_7_gram1_left 0 0 5 10 (67545793703079) false = box11391_7_gram2_left := by decide +kernel

private def box11391_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram1_left 0 0 5 10 (67545793703079) true).map Grid.toRows)
private def box11391_7_gram2_right : Option (Grid 12) := box11391_7_gram2_rightRows.map Grid.ofRows
private theorem box11391_7_gram2_right_eq : splitChild? row11391Orientation.signs box11391_7_gram1_left 0 0 5 10 (67545793703079) true = box11391_7_gram2_right := by decide +kernel

private def box11391_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6))).map Grid.toRows)
private def box11391_7_gram3_run0 : Option (Grid 12) := box11391_7_gram3_run0Rows.map Grid.ofRows
private theorem box11391_7_gram3_run0_eq : (box11391_7_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6)) = box11391_7_gram3_run0 := by decide +kernel

private theorem box11391_7_gram3_run : box11391_7_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6) = box11391_7_gram3_run0 :=
  box11391_7_gram3_run0_eq

private def box11391_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram3_run0 0 0 5 11 (-137622185509716) false).map Grid.toRows)
private def box11391_7_gram3_left : Option (Grid 12) := box11391_7_gram3_leftRows.map Grid.ofRows
private theorem box11391_7_gram3_left_eq : splitChild? row11391Orientation.signs box11391_7_gram3_run0 0 0 5 11 (-137622185509716) false = box11391_7_gram3_left := by decide +kernel

private def box11391_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram3_run0 0 0 5 11 (-137622185509716) true).map Grid.toRows)
private def box11391_7_gram3_right : Option (Grid 12) := box11391_7_gram3_rightRows.map Grid.ofRows
private theorem box11391_7_gram3_right_eq : splitChild? row11391Orientation.signs box11391_7_gram3_run0 0 0 5 11 (-137622185509716) true = box11391_7_gram3_right := by decide +kernel

private def box11391_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b274b5a785a4b9b4a9a5b6a4b697b5b275b465))).map Grid.toRows)
private def box11391_7_gram4_run0 : Option (Grid 12) := box11391_7_gram4_run0Rows.map Grid.ofRows
private theorem box11391_7_gram4_run0_eq : (box11391_7_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b274b5a785a4b9b4a9a5b6a4b697b5b275b465)) = box11391_7_gram4_run0 := by decide +kernel

private theorem box11391_7_gram4_run : box11391_7_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b274b5a785a4b9b4a9a5b6a4b697b5b275b465) = box11391_7_gram4_run0 :=
  box11391_7_gram4_run0_eq

def box11391_7_gram4 : Tree 12 := .close 13 0xb5a7a7b4a79497b274b5a785a4b9b4a9a5b6a4b697b5b275b465
private theorem box11391_7_gram4_checked : box11391_7_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram4_run (by decide +kernel)

private def box11391_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875))).map Grid.toRows)
private def box11391_7_gram5_run0 : Option (Grid 12) := box11391_7_gram5_run0Rows.map Grid.ofRows
private theorem box11391_7_gram5_run0_eq : (box11391_7_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875)) = box11391_7_gram5_run0 := by decide +kernel

private theorem box11391_7_gram5_run : box11391_7_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875) = box11391_7_gram5_run0 :=
  box11391_7_gram5_run0_eq

private def box11391_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram5_run0 0 0 5 10 (44346197587929) false).map Grid.toRows)
private def box11391_7_gram5_left : Option (Grid 12) := box11391_7_gram5_leftRows.map Grid.ofRows
private theorem box11391_7_gram5_left_eq : splitChild? row11391Orientation.signs box11391_7_gram5_run0 0 0 5 10 (44346197587929) false = box11391_7_gram5_left := by decide +kernel

private def box11391_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram5_run0 0 0 5 10 (44346197587929) true).map Grid.toRows)
private def box11391_7_gram5_right : Option (Grid 12) := box11391_7_gram5_rightRows.map Grid.ofRows
private theorem box11391_7_gram5_right_eq : splitChild? row11391Orientation.signs box11391_7_gram5_run0 0 0 5 10 (44346197587929) true = box11391_7_gram5_right := by decide +kernel

private def box11391_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5))).map Grid.toRows)
private def box11391_7_gram6_run0 : Option (Grid 12) := box11391_7_gram6_run0Rows.map Grid.ofRows
private theorem box11391_7_gram6_run0_eq : (box11391_7_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5)) = box11391_7_gram6_run0 := by decide +kernel

private theorem box11391_7_gram6_run : box11391_7_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5) = box11391_7_gram6_run0 :=
  box11391_7_gram6_run0_eq

def box11391_7_gram6 : Tree 12 := .close 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5
private theorem box11391_7_gram6_checked : box11391_7_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram6_run (by decide +kernel)

private def box11391_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5))).map Grid.toRows)
private def box11391_7_gram7_run0 : Option (Grid 12) := box11391_7_gram7_run0Rows.map Grid.ofRows
private theorem box11391_7_gram7_run0_eq : (box11391_7_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5)) = box11391_7_gram7_run0 := by decide +kernel

private theorem box11391_7_gram7_run : box11391_7_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5) = box11391_7_gram7_run0 :=
  box11391_7_gram7_run0_eq

def box11391_7_gram7 : Tree 12 := .close 4 0x84b6b896b8a586a5
private theorem box11391_7_gram7_checked : box11391_7_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram7_run (by decide +kernel)

def box11391_7_gram5 : Tree 12 := .split 5 0xb4a998a6b49595bab875 5 10 (44346197587929) box11391_7_gram6 box11391_7_gram7
private theorem box11391_7_gram5_checked : box11391_7_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram5_run box11391_7_gram5_left_eq box11391_7_gram5_right_eq box11391_7_gram6_checked box11391_7_gram7_checked

def box11391_7_gram3 : Tree 12 := .split 8 0x95a6b4a686a5a465875365ba53b7b5a6 5 11 (-137622185509716) box11391_7_gram4 box11391_7_gram5
private theorem box11391_7_gram3_checked : box11391_7_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram3_run box11391_7_gram3_left_eq box11391_7_gram3_right_eq box11391_7_gram4_checked box11391_7_gram5_checked

private def box11391_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram2_right.bind (run row11391Orientation.signs 5 0x95a6875365ba53b7b5a6))).map Grid.toRows)
private def box11391_7_gram8_run0 : Option (Grid 12) := box11391_7_gram8_run0Rows.map Grid.ofRows
private theorem box11391_7_gram8_run0_eq : (box11391_7_gram2_right.bind (run row11391Orientation.signs 5 0x95a6875365ba53b7b5a6)) = box11391_7_gram8_run0 := by decide +kernel

private theorem box11391_7_gram8_run : box11391_7_gram2_right.bind (run row11391Orientation.signs 5 0x95a6875365ba53b7b5a6) = box11391_7_gram8_run0 :=
  box11391_7_gram8_run0_eq

private def box11391_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram8_run0 0 0 5 11 (-150717309670912) false).map Grid.toRows)
private def box11391_7_gram8_left : Option (Grid 12) := box11391_7_gram8_leftRows.map Grid.ofRows
private theorem box11391_7_gram8_left_eq : splitChild? row11391Orientation.signs box11391_7_gram8_run0 0 0 5 11 (-150717309670912) false = box11391_7_gram8_left := by decide +kernel

private def box11391_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram8_run0 0 0 5 11 (-150717309670912) true).map Grid.toRows)
private def box11391_7_gram8_right : Option (Grid 12) := box11391_7_gram8_rightRows.map Grid.ofRows
private theorem box11391_7_gram8_right_eq : splitChild? row11391Orientation.signs box11391_7_gram8_run0 0 0 5 11 (-150717309670912) true = box11391_7_gram8_right := by decide +kernel

private def box11391_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram8_left.bind (run row11391Orientation.signs 11 0xb5a7a7b6a79676a9a785875397b276b253b797b5b275))).map Grid.toRows)
private def box11391_7_gram9_run0 : Option (Grid 12) := box11391_7_gram9_run0Rows.map Grid.ofRows
private theorem box11391_7_gram9_run0_eq : (box11391_7_gram8_left.bind (run row11391Orientation.signs 11 0xb5a7a7b6a79676a9a785875397b276b253b797b5b275)) = box11391_7_gram9_run0 := by decide +kernel

private theorem box11391_7_gram9_run : box11391_7_gram8_left.bind (run row11391Orientation.signs 11 0xb5a7a7b6a79676a9a785875397b276b253b797b5b275) = box11391_7_gram9_run0 :=
  box11391_7_gram9_run0_eq

def box11391_7_gram9 : Tree 12 := .close 11 0xb5a7a7b6a79676a9a785875397b276b253b797b5b275
private theorem box11391_7_gram9_checked : box11391_7_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram9_run (by decide +kernel)

private def box11391_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_7_gram10_run0 : Option (Grid 12) := box11391_7_gram10_run0Rows.map Grid.ofRows
private theorem box11391_7_gram10_run0_eq : (box11391_7_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_7_gram10_run0 := by decide +kernel

private theorem box11391_7_gram10_run : box11391_7_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_7_gram10_run0 :=
  box11391_7_gram10_run0_eq

private def box11391_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram10_run0 0 0 5 10 (90745389818228) false).map Grid.toRows)
private def box11391_7_gram10_left : Option (Grid 12) := box11391_7_gram10_leftRows.map Grid.ofRows
private theorem box11391_7_gram10_left_eq : splitChild? row11391Orientation.signs box11391_7_gram10_run0 0 0 5 10 (90745389818228) false = box11391_7_gram10_left := by decide +kernel

private def box11391_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram10_run0 0 0 5 10 (90745389818228) true).map Grid.toRows)
private def box11391_7_gram10_right : Option (Grid 12) := box11391_7_gram10_rightRows.map Grid.ofRows
private theorem box11391_7_gram10_right_eq : splitChild? row11391Orientation.signs box11391_7_gram10_run0 0 0 5 10 (90745389818228) true = box11391_7_gram10_right := by decide +kernel

private def box11391_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_7_gram11_run0 : Option (Grid 12) := box11391_7_gram11_run0Rows.map Grid.ofRows
private theorem box11391_7_gram11_run0_eq : (box11391_7_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_7_gram11_run0 := by decide +kernel

private theorem box11391_7_gram11_run : box11391_7_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_7_gram11_run0 :=
  box11391_7_gram11_run0_eq

def box11391_7_gram11 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_7_gram11_checked : box11391_7_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram11_run (by decide +kernel)

private def box11391_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_7_gram12_run0 : Option (Grid 12) := box11391_7_gram12_run0Rows.map Grid.ofRows
private theorem box11391_7_gram12_run0_eq : (box11391_7_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_7_gram12_run0 := by decide +kernel

private theorem box11391_7_gram12_run : box11391_7_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_7_gram12_run0 :=
  box11391_7_gram12_run0_eq

def box11391_7_gram12 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_7_gram12_checked : box11391_7_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram12_run (by decide +kernel)

def box11391_7_gram10 : Tree 12 := .split 1 0xb875 5 10 (90745389818228) box11391_7_gram11 box11391_7_gram12
private theorem box11391_7_gram10_checked : box11391_7_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram10_run box11391_7_gram10_left_eq box11391_7_gram10_right_eq box11391_7_gram11_checked box11391_7_gram12_checked

def box11391_7_gram8 : Tree 12 := .split 5 0x95a6875365ba53b7b5a6 5 11 (-150717309670912) box11391_7_gram9 box11391_7_gram10
private theorem box11391_7_gram8_checked : box11391_7_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram8_run box11391_7_gram8_left_eq box11391_7_gram8_right_eq box11391_7_gram9_checked box11391_7_gram10_checked

def box11391_7_gram2 : Tree 12 := .split 0 0x0 5 10 (67545793703079) box11391_7_gram3 box11391_7_gram8
private theorem box11391_7_gram2_checked : box11391_7_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram2_run box11391_7_gram2_left_eq box11391_7_gram2_right_eq box11391_7_gram3_checked box11391_7_gram8_checked

private theorem box11391_7_gram13_run : box11391_7_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram1_right

private def box11391_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram1_right 0 0 5 10 (67545793703079) false).map Grid.toRows)
private def box11391_7_gram13_left : Option (Grid 12) := box11391_7_gram13_leftRows.map Grid.ofRows
private theorem box11391_7_gram13_left_eq : splitChild? row11391Orientation.signs box11391_7_gram1_right 0 0 5 10 (67545793703079) false = box11391_7_gram13_left := by decide +kernel

private def box11391_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram1_right 0 0 5 10 (67545793703079) true).map Grid.toRows)
private def box11391_7_gram13_right : Option (Grid 12) := box11391_7_gram13_rightRows.map Grid.ofRows
private theorem box11391_7_gram13_right_eq : splitChild? row11391Orientation.signs box11391_7_gram1_right 0 0 5 10 (67545793703079) true = box11391_7_gram13_right := by decide +kernel

private def box11391_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_7_gram14_run0 : Option (Grid 12) := box11391_7_gram14_run0Rows.map Grid.ofRows
private theorem box11391_7_gram14_run0_eq : (box11391_7_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_7_gram14_run0 := by decide +kernel

private theorem box11391_7_gram14_run : box11391_7_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_7_gram14_run0 :=
  box11391_7_gram14_run0_eq

private def box11391_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram14_run0 0 0 5 11 (-64990355651783) false).map Grid.toRows)
private def box11391_7_gram14_left : Option (Grid 12) := box11391_7_gram14_leftRows.map Grid.ofRows
private theorem box11391_7_gram14_left_eq : splitChild? row11391Orientation.signs box11391_7_gram14_run0 0 0 5 11 (-64990355651783) false = box11391_7_gram14_left := by decide +kernel

private def box11391_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram14_run0 0 0 5 11 (-64990355651783) true).map Grid.toRows)
private def box11391_7_gram14_right : Option (Grid 12) := box11391_7_gram14_rightRows.map Grid.ofRows
private theorem box11391_7_gram14_right_eq : splitChild? row11391Orientation.signs box11391_7_gram14_run0 0 0 5 11 (-64990355651783) true = box11391_7_gram14_right := by decide +kernel

private def box11391_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram14_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba))).map Grid.toRows)
private def box11391_7_gram15_run0 : Option (Grid 12) := box11391_7_gram15_run0Rows.map Grid.ofRows
private theorem box11391_7_gram15_run0_eq : (box11391_7_gram14_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba)) = box11391_7_gram15_run0 := by decide +kernel

private theorem box11391_7_gram15_run : box11391_7_gram14_left.bind (run row11391Orientation.signs 8 0x86a998a686a998a686a998a686a565ba) = box11391_7_gram15_run0 :=
  box11391_7_gram15_run0_eq

private def box11391_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram15_run0 0 0 5 10 (44346197587929) false).map Grid.toRows)
private def box11391_7_gram15_left : Option (Grid 12) := box11391_7_gram15_leftRows.map Grid.ofRows
private theorem box11391_7_gram15_left_eq : splitChild? row11391Orientation.signs box11391_7_gram15_run0 0 0 5 10 (44346197587929) false = box11391_7_gram15_left := by decide +kernel

private def box11391_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram15_run0 0 0 5 10 (44346197587929) true).map Grid.toRows)
private def box11391_7_gram15_right : Option (Grid 12) := box11391_7_gram15_rightRows.map Grid.ofRows
private theorem box11391_7_gram15_right_eq : splitChild? row11391Orientation.signs box11391_7_gram15_run0 0 0 5 10 (44346197587929) true = box11391_7_gram15_right := by decide +kernel

private def box11391_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b486ba86a9b4a964a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_7_gram16_run0 : Option (Grid 12) := box11391_7_gram16_run0Rows.map Grid.ofRows
private theorem box11391_7_gram16_run0_eq : (box11391_7_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b486ba86a9b4a964a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5)) = box11391_7_gram16_run0 := by decide +kernel

private theorem box11391_7_gram16_run : box11391_7_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b486ba86a9b4a964a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5) = box11391_7_gram16_run0 :=
  box11391_7_gram16_run0_eq

def box11391_7_gram16 : Tree 12 := .close 26 0xb48684b5b4a5b87587b486ba86a9b4a964a9a498b8a698a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5
private theorem box11391_7_gram16_checked : box11391_7_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram16_run (by decide +kernel)

private def box11391_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram15_right.bind (run row11391Orientation.signs 32 0xba85b87587b4b5a874b5b8a5b87587b4b86486a9b4a964a9a498a4b574b598bab4a9a49898a6b896a4b586a9b4a9a49898a6a4b586a5b495b875873295ba65bab8a582a5))).map Grid.toRows)
private def box11391_7_gram17_run0 : Option (Grid 12) := box11391_7_gram17_run0Rows.map Grid.ofRows
private theorem box11391_7_gram17_run0_eq : (box11391_7_gram15_right.bind (run row11391Orientation.signs 32 0xba85b87587b4b5a874b5b8a5b87587b4b86486a9b4a964a9a498a4b574b598bab4a9a49898a6b896a4b586a9b4a9a49898a6a4b586a5b495b875873295ba65bab8a582a5)) = box11391_7_gram17_run0 := by decide +kernel

private def box11391_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram17_run0.bind (run row11391Orientation.signs 2 0xba85b875))).map Grid.toRows)
private def box11391_7_gram17_run32 : Option (Grid 12) := box11391_7_gram17_run32Rows.map Grid.ofRows
private theorem box11391_7_gram17_run32_eq : (box11391_7_gram17_run0.bind (run row11391Orientation.signs 2 0xba85b875)) = box11391_7_gram17_run32 := by decide +kernel

private theorem box11391_7_gram17_run : box11391_7_gram15_right.bind (run row11391Orientation.signs 34 0xba85b87587b4b5a874b5b8a5b87587b4b86486a9b4a964a9a498a4b574b598bab4a9a49898a6b896a4b586a9b4a9a49898a6a4b586a5b495b875873295ba65bab8a582a5) = box11391_7_gram17_run32 :=
  run_from_eq row11391Orientation.signs 32 2 0xba85b87587b4b5a874b5b8a5b87587b4b86486a9b4a964a9a498a4b574b598bab4a9a49898a6b896a4b586a9b4a9a49898a6a4b586a5b495b875873295ba65bab8a582a5 box11391_7_gram17_run0_eq (box11391_7_gram17_run32_eq)

def box11391_7_gram17 : Tree 12 := .close 34 0xba85b87587b4b5a874b5b8a5b87587b4b86486a9b4a964a9a498a4b574b598bab4a9a49898a6b896a4b586a9b4a9a49898a6a4b586a5b495b875873295ba65bab8a582a5
private theorem box11391_7_gram17_checked : box11391_7_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram17_run (by decide +kernel)

def box11391_7_gram15 : Tree 12 := .split 8 0x86a998a686a998a686a998a686a565ba 5 10 (44346197587929) box11391_7_gram16 box11391_7_gram17
private theorem box11391_7_gram15_checked : box11391_7_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram15_run box11391_7_gram15_left_eq box11391_7_gram15_right_eq box11391_7_gram16_checked box11391_7_gram17_checked

private def box11391_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram14_right.bind (run row11391Orientation.signs 32 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b28576b997b6b8a6b89676b986a997b698a682a576b9b8a986a997b6a2b698a6b27676b986a997b698a697b586a595ba65ba76b997b5b8a5))).map Grid.toRows)
private def box11391_7_gram18_run0 : Option (Grid 12) := box11391_7_gram18_run0Rows.map Grid.ofRows
private theorem box11391_7_gram18_run0_eq : (box11391_7_gram14_right.bind (run row11391Orientation.signs 32 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b28576b997b6b8a6b89676b986a997b698a682a576b9b8a986a997b6a2b698a6b27676b986a997b698a697b586a595ba65ba76b997b5b8a5)) = box11391_7_gram18_run0 := by decide +kernel

private def box11391_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram18_run0.bind (run row11391Orientation.signs 11 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6))).map Grid.toRows)
private def box11391_7_gram18_run32 : Option (Grid 12) := box11391_7_gram18_run32Rows.map Grid.ofRows
private theorem box11391_7_gram18_run32_eq : (box11391_7_gram18_run0.bind (run row11391Orientation.signs 11 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6)) = box11391_7_gram18_run32 := by decide +kernel

private theorem box11391_7_gram18_run : box11391_7_gram14_right.bind (run row11391Orientation.signs 43 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b28576b997b6b8a6b89676b986a997b698a682a576b9b8a986a997b6a2b698a6b27676b986a997b698a697b586a595ba65ba76b997b5b8a5) = box11391_7_gram18_run32 :=
  run_from_eq row11391Orientation.signs 32 11 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b28576b997b6b8a6b89676b986a997b698a682a576b9b8a986a997b6a2b698a6b27676b986a997b698a697b586a595ba65ba76b997b5b8a5 box11391_7_gram18_run0_eq (box11391_7_gram18_run32_eq)

def box11391_7_gram18 : Tree 12 := .close 43 0xba52a2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b28576b997b6b8a6b89676b986a997b698a682a576b9b8a986a997b6a2b698a6b27676b986a997b698a697b586a595ba65ba76b997b5b8a5
private theorem box11391_7_gram18_checked : box11391_7_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram18_run (by decide +kernel)

def box11391_7_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-64990355651783) box11391_7_gram15 box11391_7_gram18
private theorem box11391_7_gram14_checked : box11391_7_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram14_run box11391_7_gram14_left_eq box11391_7_gram14_right_eq box11391_7_gram15_checked box11391_7_gram18_checked

private theorem box11391_7_gram19_run : box11391_7_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram13_right

private def box11391_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram13_right 0 0 5 11 (-64990355651783) false).map Grid.toRows)
private def box11391_7_gram19_left : Option (Grid 12) := box11391_7_gram19_leftRows.map Grid.ofRows
private theorem box11391_7_gram19_left_eq : splitChild? row11391Orientation.signs box11391_7_gram13_right 0 0 5 11 (-64990355651783) false = box11391_7_gram19_left := by decide +kernel

private def box11391_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram13_right 0 0 5 11 (-64990355651783) true).map Grid.toRows)
private def box11391_7_gram19_right : Option (Grid 12) := box11391_7_gram19_rightRows.map Grid.ofRows
private theorem box11391_7_gram19_right_eq : splitChild? row11391Orientation.signs box11391_7_gram13_right 0 0 5 11 (-64990355651783) true = box11391_7_gram19_right := by decide +kernel

private theorem box11391_7_gram20_run : box11391_7_gram19_left.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram19_left :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram19_left

private def box11391_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram19_left 0 0 5 10 (90745389818228) false).map Grid.toRows)
private def box11391_7_gram20_left : Option (Grid 12) := box11391_7_gram20_leftRows.map Grid.ofRows
private theorem box11391_7_gram20_left_eq : splitChild? row11391Orientation.signs box11391_7_gram19_left 0 0 5 10 (90745389818228) false = box11391_7_gram20_left := by decide +kernel

private def box11391_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram19_left 0 0 5 10 (90745389818228) true).map Grid.toRows)
private def box11391_7_gram20_right : Option (Grid 12) := box11391_7_gram20_rightRows.map Grid.ofRows
private theorem box11391_7_gram20_right_eq : splitChild? row11391Orientation.signs box11391_7_gram19_left 0 0 5 10 (90745389818228) true = box11391_7_gram20_right := by decide +kernel

private def box11391_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram20_left.bind (run row11391Orientation.signs 14 0xba85b875b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_7_gram21_run0 : Option (Grid 12) := box11391_7_gram21_run0Rows.map Grid.ofRows
private theorem box11391_7_gram21_run0_eq : (box11391_7_gram20_left.bind (run row11391Orientation.signs 14 0xba85b875b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba)) = box11391_7_gram21_run0 := by decide +kernel

private theorem box11391_7_gram21_run : box11391_7_gram20_left.bind (run row11391Orientation.signs 14 0xba85b875b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba) = box11391_7_gram21_run0 :=
  box11391_7_gram21_run0_eq

def box11391_7_gram21 : Tree 12 := .close 14 0xba85b875b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba
private theorem box11391_7_gram21_checked : box11391_7_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram21_run (by decide +kernel)

private def box11391_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram20_right.bind (run row11391Orientation.signs 6 0x98a686a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_7_gram22_run0 : Option (Grid 12) := box11391_7_gram22_run0Rows.map Grid.ofRows
private theorem box11391_7_gram22_run0_eq : (box11391_7_gram20_right.bind (run row11391Orientation.signs 6 0x98a686a582a5a26595ba65ba)) = box11391_7_gram22_run0 := by decide +kernel

private theorem box11391_7_gram22_run : box11391_7_gram20_right.bind (run row11391Orientation.signs 6 0x98a686a582a5a26595ba65ba) = box11391_7_gram22_run0 :=
  box11391_7_gram22_run0_eq

private def box11391_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram22_run0 0 0 5 11 (-86912232741284) false).map Grid.toRows)
private def box11391_7_gram22_left : Option (Grid 12) := box11391_7_gram22_leftRows.map Grid.ofRows
private theorem box11391_7_gram22_left_eq : splitChild? row11391Orientation.signs box11391_7_gram22_run0 0 0 5 11 (-86912232741284) false = box11391_7_gram22_left := by decide +kernel

private def box11391_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram22_run0 0 0 5 11 (-86912232741284) true).map Grid.toRows)
private def box11391_7_gram22_right : Option (Grid 12) := box11391_7_gram22_rightRows.map Grid.ofRows
private theorem box11391_7_gram22_right_eq : splitChild? row11391Orientation.signs box11391_7_gram22_run0 0 0 5 11 (-86912232741284) true = box11391_7_gram22_right := by decide +kernel

private def box11391_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5))).map Grid.toRows)
private def box11391_7_gram23_run0 : Option (Grid 12) := box11391_7_gram23_run0Rows.map Grid.ofRows
private theorem box11391_7_gram23_run0_eq : (box11391_7_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5)) = box11391_7_gram23_run0 := by decide +kernel

private theorem box11391_7_gram23_run : box11391_7_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5) = box11391_7_gram23_run0 :=
  box11391_7_gram23_run0_eq

def box11391_7_gram23 : Tree 12 := .close 6 0xb98686b5b8a5b875879297b5
private theorem box11391_7_gram23_checked : box11391_7_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram23_run (by decide +kernel)

private def box11391_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram22_right.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875879265ba97b5))).map Grid.toRows)
private def box11391_7_gram24_run0 : Option (Grid 12) := box11391_7_gram24_run0Rows.map Grid.ofRows
private theorem box11391_7_gram24_run0_eq : (box11391_7_gram22_right.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875879265ba97b5)) = box11391_7_gram24_run0 := by decide +kernel

private theorem box11391_7_gram24_run : box11391_7_gram22_right.bind (run row11391Orientation.signs 8 0xb98686b5b8a586a5b875879265ba97b5) = box11391_7_gram24_run0 :=
  box11391_7_gram24_run0_eq

def box11391_7_gram24 : Tree 12 := .close 8 0xb98686b5b8a586a5b875879265ba97b5
private theorem box11391_7_gram24_checked : box11391_7_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram24_run (by decide +kernel)

def box11391_7_gram22 : Tree 12 := .split 6 0x98a686a582a5a26595ba65ba 5 11 (-86912232741284) box11391_7_gram23 box11391_7_gram24
private theorem box11391_7_gram22_checked : box11391_7_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram22_run box11391_7_gram22_left_eq box11391_7_gram22_right_eq box11391_7_gram23_checked box11391_7_gram24_checked

def box11391_7_gram20 : Tree 12 := .split 0 0x0 5 10 (90745389818228) box11391_7_gram21 box11391_7_gram22
private theorem box11391_7_gram20_checked : box11391_7_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram20_run box11391_7_gram20_left_eq box11391_7_gram20_right_eq box11391_7_gram21_checked box11391_7_gram22_checked

private def box11391_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram19_right.bind (run row11391Orientation.signs 8 0x76b997b676b997b676b997b595ba65ba))).map Grid.toRows)
private def box11391_7_gram25_run0 : Option (Grid 12) := box11391_7_gram25_run0Rows.map Grid.ofRows
private theorem box11391_7_gram25_run0_eq : (box11391_7_gram19_right.bind (run row11391Orientation.signs 8 0x76b997b676b997b676b997b595ba65ba)) = box11391_7_gram25_run0 := by decide +kernel

private theorem box11391_7_gram25_run : box11391_7_gram19_right.bind (run row11391Orientation.signs 8 0x76b997b676b997b676b997b595ba65ba) = box11391_7_gram25_run0 :=
  box11391_7_gram25_run0_eq

private def box11391_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram25_run0 0 0 5 10 (90745389818228) false).map Grid.toRows)
private def box11391_7_gram25_left : Option (Grid 12) := box11391_7_gram25_leftRows.map Grid.ofRows
private theorem box11391_7_gram25_left_eq : splitChild? row11391Orientation.signs box11391_7_gram25_run0 0 0 5 10 (90745389818228) false = box11391_7_gram25_left := by decide +kernel

private def box11391_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram25_run0 0 0 5 10 (90745389818228) true).map Grid.toRows)
private def box11391_7_gram25_right : Option (Grid 12) := box11391_7_gram25_rightRows.map Grid.ofRows
private theorem box11391_7_gram25_right_eq : splitChild? row11391Orientation.signs box11391_7_gram25_run0 0 0 5 10 (90745389818228) true = box11391_7_gram25_right := by decide +kernel

private def box11391_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram25_left.bind (run row11391Orientation.signs 16 0xa2b772b6b2a5a78587a2a79297b6a2b692b6b276b2a582a5a2b6a7b5b2a5a265))).map Grid.toRows)
private def box11391_7_gram26_run0 : Option (Grid 12) := box11391_7_gram26_run0Rows.map Grid.ofRows
private theorem box11391_7_gram26_run0_eq : (box11391_7_gram25_left.bind (run row11391Orientation.signs 16 0xa2b772b6b2a5a78587a2a79297b6a2b692b6b276b2a582a5a2b6a7b5b2a5a265)) = box11391_7_gram26_run0 := by decide +kernel

private theorem box11391_7_gram26_run : box11391_7_gram25_left.bind (run row11391Orientation.signs 16 0xa2b772b6b2a5a78587a2a79297b6a2b692b6b276b2a582a5a2b6a7b5b2a5a265) = box11391_7_gram26_run0 :=
  box11391_7_gram26_run0_eq

def box11391_7_gram26 : Tree 12 := .close 16 0xa2b772b6b2a5a78587a2a79297b6a2b692b6b276b2a582a5a2b6a7b5b2a5a265
private theorem box11391_7_gram26_checked : box11391_7_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram26_run (by decide +kernel)

private def box11391_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram25_right.bind (run row11391Orientation.signs 31 0x873272818721218021308210321072ba21a7a2b672b6b2a582a5a78587a2a7928172875297b6a2b692b6b2a582a5a785a26565ba76b997b6a2b6b276a7b5))).map Grid.toRows)
private def box11391_7_gram27_run0 : Option (Grid 12) := box11391_7_gram27_run0Rows.map Grid.ofRows
private theorem box11391_7_gram27_run0_eq : (box11391_7_gram25_right.bind (run row11391Orientation.signs 31 0x873272818721218021308210321072ba21a7a2b672b6b2a582a5a78587a2a7928172875297b6a2b692b6b2a582a5a785a26565ba76b997b6a2b6b276a7b5)) = box11391_7_gram27_run0 := by decide +kernel

private theorem box11391_7_gram27_run : box11391_7_gram25_right.bind (run row11391Orientation.signs 31 0x873272818721218021308210321072ba21a7a2b672b6b2a582a5a78587a2a7928172875297b6a2b692b6b2a582a5a785a26565ba76b997b6a2b6b276a7b5) = box11391_7_gram27_run0 :=
  box11391_7_gram27_run0_eq

def box11391_7_gram27 : Tree 12 := .close 31 0x873272818721218021308210321072ba21a7a2b672b6b2a582a5a78587a2a7928172875297b6a2b692b6b2a582a5a785a26565ba76b997b6a2b6b276a7b5
private theorem box11391_7_gram27_checked : box11391_7_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram27_run (by decide +kernel)

def box11391_7_gram25 : Tree 12 := .split 8 0x76b997b676b997b676b997b595ba65ba 5 10 (90745389818228) box11391_7_gram26 box11391_7_gram27
private theorem box11391_7_gram25_checked : box11391_7_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram25_run box11391_7_gram25_left_eq box11391_7_gram25_right_eq box11391_7_gram26_checked box11391_7_gram27_checked

def box11391_7_gram19 : Tree 12 := .split 0 0x0 5 11 (-64990355651783) box11391_7_gram20 box11391_7_gram25
private theorem box11391_7_gram19_checked : box11391_7_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram19_run box11391_7_gram19_left_eq box11391_7_gram19_right_eq box11391_7_gram20_checked box11391_7_gram25_checked

def box11391_7_gram13 : Tree 12 := .split 0 0x0 5 10 (67545793703079) box11391_7_gram14 box11391_7_gram19
private theorem box11391_7_gram13_checked : box11391_7_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram13_run box11391_7_gram13_left_eq box11391_7_gram13_right_eq box11391_7_gram14_checked box11391_7_gram19_checked

def box11391_7_gram1 : Tree 12 := .split 0 0x0 5 11 (-108834109830785) box11391_7_gram2 box11391_7_gram13
private theorem box11391_7_gram1_checked : box11391_7_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram1_run box11391_7_gram1_left_eq box11391_7_gram1_right_eq box11391_7_gram2_checked box11391_7_gram13_checked

private theorem box11391_7_gram28_run : box11391_7_gram0_right.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram0_right :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram0_right

private def box11391_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_right 0 0 5 11 (-113944985933378) false).map Grid.toRows)
private def box11391_7_gram28_left : Option (Grid 12) := box11391_7_gram28_leftRows.map Grid.ofRows
private theorem box11391_7_gram28_left_eq : splitChild? row11391Orientation.signs box11391_7_gram0_right 0 0 5 11 (-113944985933378) false = box11391_7_gram28_left := by decide +kernel

private def box11391_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram0_right 0 0 5 11 (-113944985933378) true).map Grid.toRows)
private def box11391_7_gram28_right : Option (Grid 12) := box11391_7_gram28_rightRows.map Grid.ofRows
private theorem box11391_7_gram28_right_eq : splitChild? row11391Orientation.signs box11391_7_gram0_right 0 0 5 11 (-113944985933378) true = box11391_7_gram28_right := by decide +kernel

private theorem box11391_7_gram29_run : box11391_7_gram28_left.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram28_left :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram28_left

private def box11391_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram28_left 0 0 5 10 (160344178163677) false).map Grid.toRows)
private def box11391_7_gram29_left : Option (Grid 12) := box11391_7_gram29_leftRows.map Grid.ofRows
private theorem box11391_7_gram29_left_eq : splitChild? row11391Orientation.signs box11391_7_gram28_left 0 0 5 10 (160344178163677) false = box11391_7_gram29_left := by decide +kernel

private def box11391_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram28_left 0 0 5 10 (160344178163677) true).map Grid.toRows)
private def box11391_7_gram29_right : Option (Grid 12) := box11391_7_gram29_rightRows.map Grid.ofRows
private theorem box11391_7_gram29_right_eq : splitChild? row11391Orientation.signs box11391_7_gram28_left 0 0 5 10 (160344178163677) true = box11391_7_gram29_right := by decide +kernel

private def box11391_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram29_left.bind (run row11391Orientation.signs 3 0x875365ba53a8))).map Grid.toRows)
private def box11391_7_gram30_run0 : Option (Grid 12) := box11391_7_gram30_run0Rows.map Grid.ofRows
private theorem box11391_7_gram30_run0_eq : (box11391_7_gram29_left.bind (run row11391Orientation.signs 3 0x875365ba53a8)) = box11391_7_gram30_run0 := by decide +kernel

private theorem box11391_7_gram30_run : box11391_7_gram29_left.bind (run row11391Orientation.signs 3 0x875365ba53a8) = box11391_7_gram30_run0 :=
  box11391_7_gram30_run0_eq

private def box11391_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram30_run0 0 0 5 11 (-160344178163677) false).map Grid.toRows)
private def box11391_7_gram30_left : Option (Grid 12) := box11391_7_gram30_leftRows.map Grid.ofRows
private theorem box11391_7_gram30_left_eq : splitChild? row11391Orientation.signs box11391_7_gram30_run0 0 0 5 11 (-160344178163677) false = box11391_7_gram30_left := by decide +kernel

private def box11391_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram30_run0 0 0 5 11 (-160344178163677) true).map Grid.toRows)
private def box11391_7_gram30_right : Option (Grid 12) := box11391_7_gram30_rightRows.map Grid.ofRows
private theorem box11391_7_gram30_right_eq : splitChild? row11391Orientation.signs box11391_7_gram30_run0 0 0 5 11 (-160344178163677) true = box11391_7_gram30_right := by decide +kernel

private def box11391_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram30_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275))).map Grid.toRows)
private def box11391_7_gram31_run0 : Option (Grid 12) := box11391_7_gram31_run0Rows.map Grid.ofRows
private theorem box11391_7_gram31_run0_eq : (box11391_7_gram30_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275)) = box11391_7_gram31_run0 := by decide +kernel

private theorem box11391_7_gram31_run : box11391_7_gram30_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275) = box11391_7_gram31_run0 :=
  box11391_7_gram31_run0_eq

def box11391_7_gram31 : Tree 12 := .close 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275
private theorem box11391_7_gram31_checked : box11391_7_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram31_run (by decide +kernel)

private def box11391_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram30_right.bind (run row11391Orientation.signs 2 0x74b5b875))).map Grid.toRows)
private def box11391_7_gram32_run0 : Option (Grid 12) := box11391_7_gram32_run0Rows.map Grid.ofRows
private theorem box11391_7_gram32_run0_eq : (box11391_7_gram30_right.bind (run row11391Orientation.signs 2 0x74b5b875)) = box11391_7_gram32_run0 := by decide +kernel

private theorem box11391_7_gram32_run : box11391_7_gram30_right.bind (run row11391Orientation.signs 2 0x74b5b875) = box11391_7_gram32_run0 :=
  box11391_7_gram32_run0_eq

private def box11391_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram32_run0 0 0 5 10 (137144582048527) false).map Grid.toRows)
private def box11391_7_gram32_left : Option (Grid 12) := box11391_7_gram32_leftRows.map Grid.ofRows
private theorem box11391_7_gram32_left_eq : splitChild? row11391Orientation.signs box11391_7_gram32_run0 0 0 5 10 (137144582048527) false = box11391_7_gram32_left := by decide +kernel

private def box11391_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram32_run0 0 0 5 10 (137144582048527) true).map Grid.toRows)
private def box11391_7_gram32_right : Option (Grid 12) := box11391_7_gram32_rightRows.map Grid.ofRows
private theorem box11391_7_gram32_right_eq : splitChild? row11391Orientation.signs box11391_7_gram32_run0 0 0 5 10 (137144582048527) true = box11391_7_gram32_right := by decide +kernel

private def box11391_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram32_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_7_gram33_run0 : Option (Grid 12) := box11391_7_gram33_run0Rows.map Grid.ofRows
private theorem box11391_7_gram33_run0_eq : (box11391_7_gram32_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_7_gram33_run0 := by decide +kernel

private theorem box11391_7_gram33_run : box11391_7_gram32_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_7_gram33_run0 :=
  box11391_7_gram33_run0_eq

def box11391_7_gram33 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_7_gram33_checked : box11391_7_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram33_run (by decide +kernel)

private def box11391_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram32_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485))).map Grid.toRows)
private def box11391_7_gram34_run0 : Option (Grid 12) := box11391_7_gram34_run0Rows.map Grid.ofRows
private theorem box11391_7_gram34_run0_eq : (box11391_7_gram32_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485)) = box11391_7_gram34_run0 := by decide +kernel

private theorem box11391_7_gram34_run : box11391_7_gram32_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485) = box11391_7_gram34_run0 :=
  box11391_7_gram34_run0_eq

def box11391_7_gram34 : Tree 12 := .close 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485
private theorem box11391_7_gram34_checked : box11391_7_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram34_run (by decide +kernel)

def box11391_7_gram32 : Tree 12 := .split 2 0x74b5b875 5 10 (137144582048527) box11391_7_gram33 box11391_7_gram34
private theorem box11391_7_gram32_checked : box11391_7_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram30_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram32_run box11391_7_gram32_left_eq box11391_7_gram32_right_eq box11391_7_gram33_checked box11391_7_gram34_checked

def box11391_7_gram30 : Tree 12 := .split 3 0x875365ba53a8 5 11 (-160344178163677) box11391_7_gram31 box11391_7_gram32
private theorem box11391_7_gram30_checked : box11391_7_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram30_run box11391_7_gram30_left_eq box11391_7_gram30_right_eq box11391_7_gram31_checked box11391_7_gram32_checked

private def box11391_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram29_right.bind (run row11391Orientation.signs 13 0x84bab4a9a4b8b4a8b896b87598a486a4b5a4875353a8b4a5a485))).map Grid.toRows)
private def box11391_7_gram35_run0 : Option (Grid 12) := box11391_7_gram35_run0Rows.map Grid.ofRows
private theorem box11391_7_gram35_run0_eq : (box11391_7_gram29_right.bind (run row11391Orientation.signs 13 0x84bab4a9a4b8b4a8b896b87598a486a4b5a4875353a8b4a5a485)) = box11391_7_gram35_run0 := by decide +kernel

private theorem box11391_7_gram35_run : box11391_7_gram29_right.bind (run row11391Orientation.signs 13 0x84bab4a9a4b8b4a8b896b87598a486a4b5a4875353a8b4a5a485) = box11391_7_gram35_run0 :=
  box11391_7_gram35_run0_eq

def box11391_7_gram35 : Tree 12 := .close 13 0x84bab4a9a4b8b4a8b896b87598a486a4b5a4875353a8b4a5a485
private theorem box11391_7_gram35_checked : box11391_7_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram35_run (by decide +kernel)

def box11391_7_gram29 : Tree 12 := .split 0 0x0 5 10 (160344178163677) box11391_7_gram30 box11391_7_gram35
private theorem box11391_7_gram29_checked : box11391_7_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram29_run box11391_7_gram29_left_eq box11391_7_gram29_right_eq box11391_7_gram30_checked box11391_7_gram35_checked

private theorem box11391_7_gram36_run : box11391_7_gram28_right.bind (run row11391Orientation.signs 0 0x0) = box11391_7_gram28_right :=
  run_from_zero row11391Orientation.signs 0 box11391_7_gram28_right

private def box11391_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram28_right 0 0 5 11 (-67545793703079) false).map Grid.toRows)
private def box11391_7_gram36_left : Option (Grid 12) := box11391_7_gram36_leftRows.map Grid.ofRows
private theorem box11391_7_gram36_left_eq : splitChild? row11391Orientation.signs box11391_7_gram28_right 0 0 5 11 (-67545793703079) false = box11391_7_gram36_left := by decide +kernel

private def box11391_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram28_right 0 0 5 11 (-67545793703079) true).map Grid.toRows)
private def box11391_7_gram36_right : Option (Grid 12) := box11391_7_gram36_rightRows.map Grid.ofRows
private theorem box11391_7_gram36_right_eq : splitChild? row11391Orientation.signs box11391_7_gram28_right 0 0 5 11 (-67545793703079) true = box11391_7_gram36_right := by decide +kernel

private def box11391_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram36_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9))).map Grid.toRows)
private def box11391_7_gram37_run0 : Option (Grid 12) := box11391_7_gram37_run0Rows.map Grid.ofRows
private theorem box11391_7_gram37_run0_eq : (box11391_7_gram36_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9)) = box11391_7_gram37_run0 := by decide +kernel

private theorem box11391_7_gram37_run : box11391_7_gram36_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9) = box11391_7_gram37_run0 :=
  box11391_7_gram37_run0_eq

private def box11391_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram37_run0 0 0 5 10 (153272747722208) false).map Grid.toRows)
private def box11391_7_gram37_left : Option (Grid 12) := box11391_7_gram37_leftRows.map Grid.ofRows
private theorem box11391_7_gram37_left_eq : splitChild? row11391Orientation.signs box11391_7_gram37_run0 0 0 5 10 (153272747722208) false = box11391_7_gram37_left := by decide +kernel

private def box11391_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram37_run0 0 0 5 10 (153272747722208) true).map Grid.toRows)
private def box11391_7_gram37_right : Option (Grid 12) := box11391_7_gram37_rightRows.map Grid.ofRows
private theorem box11391_7_gram37_right_eq : splitChild? row11391Orientation.signs box11391_7_gram37_run0 0 0 5 10 (153272747722208) true = box11391_7_gram37_right := by decide +kernel

private def box11391_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram37_left.bind (run row11391Orientation.signs 7 0xb8a686a5a785875365ba53a882a5))).map Grid.toRows)
private def box11391_7_gram38_run0 : Option (Grid 12) := box11391_7_gram38_run0Rows.map Grid.ofRows
private theorem box11391_7_gram38_run0_eq : (box11391_7_gram37_left.bind (run row11391Orientation.signs 7 0xb8a686a5a785875365ba53a882a5)) = box11391_7_gram38_run0 := by decide +kernel

private theorem box11391_7_gram38_run : box11391_7_gram37_left.bind (run row11391Orientation.signs 7 0xb8a686a5a785875365ba53a882a5) = box11391_7_gram38_run0 :=
  box11391_7_gram38_run0_eq

private def box11391_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram38_run0 0 0 5 11 (-90745389818229) false).map Grid.toRows)
private def box11391_7_gram38_left : Option (Grid 12) := box11391_7_gram38_leftRows.map Grid.ofRows
private theorem box11391_7_gram38_left_eq : splitChild? row11391Orientation.signs box11391_7_gram38_run0 0 0 5 11 (-90745389818229) false = box11391_7_gram38_left := by decide +kernel

private def box11391_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram38_run0 0 0 5 11 (-90745389818229) true).map Grid.toRows)
private def box11391_7_gram38_right : Option (Grid 12) := box11391_7_gram38_rightRows.map Grid.ofRows
private theorem box11391_7_gram38_right_eq : splitChild? row11391Orientation.signs box11391_7_gram38_run0 0 0 5 11 (-90745389818229) true = box11391_7_gram38_right := by decide +kernel

private def box11391_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram38_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875))).map Grid.toRows)
private def box11391_7_gram39_run0 : Option (Grid 12) := box11391_7_gram39_run0Rows.map Grid.ofRows
private theorem box11391_7_gram39_run0_eq : (box11391_7_gram38_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875)) = box11391_7_gram39_run0 := by decide +kernel

private theorem box11391_7_gram39_run : box11391_7_gram38_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875) = box11391_7_gram39_run0 :=
  box11391_7_gram39_run0_eq

def box11391_7_gram39 : Tree 12 := .close 8 0x729898b698a697b587b586b5b8a5b875
private theorem box11391_7_gram39_checked : box11391_7_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram38_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram39_run (by decide +kernel)

private def box11391_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram38_right.bind (run row11391Orientation.signs 12 0x82ba82b9b8a9a2b8a29798a6a7b597b586b582b5b8a5b875))).map Grid.toRows)
private def box11391_7_gram40_run0 : Option (Grid 12) := box11391_7_gram40_run0Rows.map Grid.ofRows
private theorem box11391_7_gram40_run0_eq : (box11391_7_gram38_right.bind (run row11391Orientation.signs 12 0x82ba82b9b8a9a2b8a29798a6a7b597b586b582b5b8a5b875)) = box11391_7_gram40_run0 := by decide +kernel

private theorem box11391_7_gram40_run : box11391_7_gram38_right.bind (run row11391Orientation.signs 12 0x82ba82b9b8a9a2b8a29798a6a7b597b586b582b5b8a5b875) = box11391_7_gram40_run0 :=
  box11391_7_gram40_run0_eq

def box11391_7_gram40 : Tree 12 := .close 12 0x82ba82b9b8a9a2b8a29798a6a7b597b586b582b5b8a5b875
private theorem box11391_7_gram40_checked : box11391_7_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram38_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram40_run (by decide +kernel)

def box11391_7_gram38 : Tree 12 := .split 7 0xb8a686a5a785875365ba53a882a5 5 11 (-90745389818229) box11391_7_gram39 box11391_7_gram40
private theorem box11391_7_gram38_checked : box11391_7_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram37_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram38_run box11391_7_gram38_left_eq box11391_7_gram38_right_eq box11391_7_gram39_checked box11391_7_gram40_checked

private def box11391_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram37_right.bind (run row11391Orientation.signs 23 0xb8a4b89284baa4b9b4a984a9a4b8b4a8b2a798b6b8a698a6b2a6a295a785b87586a4875395ba53a886a582a5a485))).map Grid.toRows)
private def box11391_7_gram41_run0 : Option (Grid 12) := box11391_7_gram41_run0Rows.map Grid.ofRows
private theorem box11391_7_gram41_run0_eq : (box11391_7_gram37_right.bind (run row11391Orientation.signs 23 0xb8a4b89284baa4b9b4a984a9a4b8b4a8b2a798b6b8a698a6b2a6a295a785b87586a4875395ba53a886a582a5a485)) = box11391_7_gram41_run0 := by decide +kernel

private theorem box11391_7_gram41_run : box11391_7_gram37_right.bind (run row11391Orientation.signs 23 0xb8a4b89284baa4b9b4a984a9a4b8b4a8b2a798b6b8a698a6b2a6a295a785b87586a4875395ba53a886a582a5a485) = box11391_7_gram41_run0 :=
  box11391_7_gram41_run0_eq

def box11391_7_gram41 : Tree 12 := .close 23 0xb8a4b89284baa4b9b4a984a9a4b8b4a8b2a798b6b8a698a6b2a6a295a785b87586a4875395ba53a886a582a5a485
private theorem box11391_7_gram41_checked : box11391_7_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram41_run (by decide +kernel)

def box11391_7_gram37 : Tree 12 := .split 3 0x65b995baa5b9 5 10 (153272747722208) box11391_7_gram38 box11391_7_gram41
private theorem box11391_7_gram37_checked : box11391_7_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box11391_7_gram37_run box11391_7_gram37_left_eq box11391_7_gram37_right_eq box11391_7_gram38_checked box11391_7_gram41_checked

private def box11391_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram36_right.bind (run row11391Orientation.signs 32 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276b29597a276b997b6a2b692b6b276b29576b997b692b6b276b2959852827176b997b692b6b27682a5b295a785875376b953a8a2b692b6a7b597b5b29595baa5b9))).map Grid.toRows)
private def box11391_7_gram42_run0 : Option (Grid 12) := box11391_7_gram42_run0Rows.map Grid.ofRows
private theorem box11391_7_gram42_run0_eq : (box11391_7_gram36_right.bind (run row11391Orientation.signs 32 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276b29597a276b997b6a2b692b6b276b29576b997b692b6b276b2959852827176b997b692b6b27682a5b295a785875376b953a8a2b692b6a7b597b5b29595baa5b9)) = box11391_7_gram42_run0 := by decide +kernel

private def box11391_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram42_run0.bind (run row11391Orientation.signs 32 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276))).map Grid.toRows)
private def box11391_7_gram42_run32 : Option (Grid 12) := box11391_7_gram42_run32Rows.map Grid.ofRows
private theorem box11391_7_gram42_run32_eq : (box11391_7_gram42_run0.bind (run row11391Orientation.signs 32 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276)) = box11391_7_gram42_run32 := by decide +kernel

private def box11391_7_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram42_run32.bind (run row11391Orientation.signs 4 0x76bab2a797b6a785))).map Grid.toRows)
private def box11391_7_gram42_run64 : Option (Grid 12) := box11391_7_gram42_run64Rows.map Grid.ofRows
private theorem box11391_7_gram42_run64_eq : (box11391_7_gram42_run32.bind (run row11391Orientation.signs 4 0x76bab2a797b6a785)) = box11391_7_gram42_run64 := by decide +kernel

private theorem box11391_7_gram42_run : box11391_7_gram36_right.bind (run row11391Orientation.signs 68 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276b29597a276b997b6a2b692b6b276b29576b997b692b6b276b2959852827176b997b692b6b27682a5b295a785875376b953a8a2b692b6a7b597b5b29595baa5b9) = box11391_7_gram42_run64 :=
  run_from_eq row11391Orientation.signs 32 36 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276b29597a276b997b6a2b692b6b276b29576b997b692b6b276b2959852827176b997b692b6b27682a5b295a785875376b953a8a2b692b6a7b597b5b29595baa5b9 box11391_7_gram42_run0_eq (run_from_eq row11391Orientation.signs 32 4 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276 box11391_7_gram42_run32_eq (box11391_7_gram42_run64_eq))

private def box11391_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram42_run64 0 0 5 10 (140177623561012) false).map Grid.toRows)
private def box11391_7_gram42_left : Option (Grid 12) := box11391_7_gram42_leftRows.map Grid.ofRows
private theorem box11391_7_gram42_left_eq : splitChild? row11391Orientation.signs box11391_7_gram42_run64 0 0 5 10 (140177623561012) false = box11391_7_gram42_left := by decide +kernel

private def box11391_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_7_gram42_run64 0 0 5 10 (140177623561012) true).map Grid.toRows)
private def box11391_7_gram42_right : Option (Grid 12) := box11391_7_gram42_rightRows.map Grid.ofRows
private theorem box11391_7_gram42_right_eq : splitChild? row11391Orientation.signs box11391_7_gram42_run64 0 0 5 10 (140177623561012) true = box11391_7_gram42_right := by decide +kernel

private def box11391_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram42_left.bind (run row11391Orientation.signs 6 0x97baa7b997b697a6a7858792))).map Grid.toRows)
private def box11391_7_gram43_run0 : Option (Grid 12) := box11391_7_gram43_run0Rows.map Grid.ofRows
private theorem box11391_7_gram43_run0_eq : (box11391_7_gram42_left.bind (run row11391Orientation.signs 6 0x97baa7b997b697a6a7858792)) = box11391_7_gram43_run0 := by decide +kernel

private theorem box11391_7_gram43_run : box11391_7_gram42_left.bind (run row11391Orientation.signs 6 0x97baa7b997b697a6a7858792) = box11391_7_gram43_run0 :=
  box11391_7_gram43_run0_eq

def box11391_7_gram43 : Tree 12 := .close 6 0x97baa7b997b697a6a7858792
private theorem box11391_7_gram43_checked : box11391_7_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box11391_7_gram43_run (by decide +kernel)

private def box11391_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_7_gram42_right.bind (run row11391Orientation.signs 19 0x82718721218072baa7b9b2a7218797b6a2b697a6b27687a582a5a7858143a792879281724381))).map Grid.toRows)
private def box11391_7_gram44_run0 : Option (Grid 12) := box11391_7_gram44_run0Rows.map Grid.ofRows
private theorem box11391_7_gram44_run0_eq : (box11391_7_gram42_right.bind (run row11391Orientation.signs 19 0x82718721218072baa7b9b2a7218797b6a2b697a6b27687a582a5a7858143a792879281724381)) = box11391_7_gram44_run0 := by decide +kernel

private theorem box11391_7_gram44_run : box11391_7_gram42_right.bind (run row11391Orientation.signs 19 0x82718721218072baa7b9b2a7218797b6a2b697a6b27687a582a5a7858143a792879281724381) = box11391_7_gram44_run0 :=
  box11391_7_gram44_run0_eq

def box11391_7_gram44 : Tree 12 := .close 19 0x82718721218072baa7b9b2a7218797b6a2b697a6b27687a582a5a7858143a792879281724381
private theorem box11391_7_gram44_checked : box11391_7_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box11391_7_gram44_run (by decide +kernel)

def box11391_7_gram42 : Tree 12 := .split 68 0x76bab2a797b6a785a792879276b997b676b997b697a2a79276b997b6a2b692b6b27676b997b6b29598a297a276b997b6a2b692b6b27682a5b29597a2817276b997b6a2b692b6b276b29597a276b997b6a2b692b6b276b29576b997b692b6b276b2959852827176b997b692b6b27682a5b295a785875376b953a8a2b692b6a7b597b5b29595baa5b9 5 10 (140177623561012) box11391_7_gram43 box11391_7_gram44
private theorem box11391_7_gram42_checked : box11391_7_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram42_run box11391_7_gram42_left_eq box11391_7_gram42_right_eq box11391_7_gram43_checked box11391_7_gram44_checked

def box11391_7_gram36 : Tree 12 := .split 0 0x0 5 11 (-67545793703079) box11391_7_gram37 box11391_7_gram42
private theorem box11391_7_gram36_checked : box11391_7_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram36_run box11391_7_gram36_left_eq box11391_7_gram36_right_eq box11391_7_gram37_checked box11391_7_gram42_checked

def box11391_7_gram28 : Tree 12 := .split 0 0x0 5 11 (-113944985933378) box11391_7_gram29 box11391_7_gram36
private theorem box11391_7_gram28_checked : box11391_7_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_7_gram28_run box11391_7_gram28_left_eq box11391_7_gram28_right_eq box11391_7_gram29_checked box11391_7_gram36_checked

def box11391_7_gram0 : Tree 12 := .split 9 0x2130a2b6b276a384a1848143b37243813270 5 10 (113944985933378) box11391_7_gram1 box11391_7_gram28
private theorem box11391_7_gram0_checked : box11391_7_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_7_start = true :=
  Tree.checkToFrom_split_eq box11391_7_gram0_run box11391_7_gram0_left_eq box11391_7_gram0_right_eq box11391_7_gram1_checked box11391_7_gram28_checked

def box11391_7 : CoherenceTree 12 := .box box11391_7_gram0

theorem box11391_7_checked : box11391_7.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11391_7_gram0)
    box11391_7_start_eq box11391_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
