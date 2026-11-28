module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11391_6_start : Option (Grid 12) := box11391_6_startRows.map Grid.ofRows
private theorem box11391_6_start_eq : (some (angleStart row11391Pattern row11391Cuts (206004498580110, 206373934487043))) = box11391_6_start := by decide +kernel

private def box11391_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_start.bind (run row11391Orientation.signs 4 0xa2b6b276a384b372))).map Grid.toRows)
private def box11391_6_gram0_run0 : Option (Grid 12) := box11391_6_gram0_run0Rows.map Grid.ofRows
private theorem box11391_6_gram0_run0_eq : (box11391_6_start.bind (run row11391Orientation.signs 4 0xa2b6b276a384b372)) = box11391_6_gram0_run0 := by decide +kernel

private theorem box11391_6_gram0_run : box11391_6_start.bind (run row11391Orientation.signs 4 0xa2b6b276a384b372) = box11391_6_gram0_run0 :=
  box11391_6_gram0_run0_eq

private def box11391_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_run0 0 0 5 10 (113219021286510) false).map Grid.toRows)
private def box11391_6_gram0_left : Option (Grid 12) := box11391_6_gram0_leftRows.map Grid.ofRows
private theorem box11391_6_gram0_left_eq : splitChild? row11391Orientation.signs box11391_6_gram0_run0 0 0 5 10 (113219021286510) false = box11391_6_gram0_left := by decide +kernel

private def box11391_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_run0 0 0 5 10 (113219021286510) true).map Grid.toRows)
private def box11391_6_gram0_right : Option (Grid 12) := box11391_6_gram0_rightRows.map Grid.ofRows
private theorem box11391_6_gram0_right_eq : splitChild? row11391Orientation.signs box11391_6_gram0_run0 0 0 5 10 (113219021286510) true = box11391_6_gram0_right := by decide +kernel

private theorem box11391_6_gram1_run : box11391_6_gram0_left.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram0_left :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram0_left

private def box11391_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_left 0 0 5 11 (-108879662988637) false).map Grid.toRows)
private def box11391_6_gram1_left : Option (Grid 12) := box11391_6_gram1_leftRows.map Grid.ofRows
private theorem box11391_6_gram1_left_eq : splitChild? row11391Orientation.signs box11391_6_gram0_left 0 0 5 11 (-108879662988637) false = box11391_6_gram1_left := by decide +kernel

private def box11391_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_left 0 0 5 11 (-108879662988637) true).map Grid.toRows)
private def box11391_6_gram1_right : Option (Grid 12) := box11391_6_gram1_rightRows.map Grid.ofRows
private theorem box11391_6_gram1_right_eq : splitChild? row11391Orientation.signs box11391_6_gram0_left 0 0 5 11 (-108879662988637) true = box11391_6_gram1_right := by decide +kernel

private theorem box11391_6_gram2_run : box11391_6_gram1_left.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram1_left :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram1_left

private def box11391_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram1_left 0 0 5 10 (66641564686244) false).map Grid.toRows)
private def box11391_6_gram2_left : Option (Grid 12) := box11391_6_gram2_leftRows.map Grid.ofRows
private theorem box11391_6_gram2_left_eq : splitChild? row11391Orientation.signs box11391_6_gram1_left 0 0 5 10 (66641564686244) false = box11391_6_gram2_left := by decide +kernel

private def box11391_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram1_left 0 0 5 10 (66641564686244) true).map Grid.toRows)
private def box11391_6_gram2_right : Option (Grid 12) := box11391_6_gram2_rightRows.map Grid.ofRows
private theorem box11391_6_gram2_right_eq : splitChild? row11391Orientation.signs box11391_6_gram1_left 0 0 5 10 (66641564686244) true = box11391_6_gram2_right := by decide +kernel

private def box11391_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6))).map Grid.toRows)
private def box11391_6_gram3_run0 : Option (Grid 12) := box11391_6_gram3_run0Rows.map Grid.ofRows
private theorem box11391_6_gram3_run0_eq : (box11391_6_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6)) = box11391_6_gram3_run0 := by decide +kernel

private theorem box11391_6_gram3_run : box11391_6_gram2_left.bind (run row11391Orientation.signs 8 0x95a6b4a686a5a465875365ba53b7b5a6) = box11391_6_gram3_run0 :=
  box11391_6_gram3_run0_eq

private def box11391_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram3_run0 0 0 5 11 (-138157575960310) false).map Grid.toRows)
private def box11391_6_gram3_left : Option (Grid 12) := box11391_6_gram3_leftRows.map Grid.ofRows
private theorem box11391_6_gram3_left_eq : splitChild? row11391Orientation.signs box11391_6_gram3_run0 0 0 5 11 (-138157575960310) false = box11391_6_gram3_left := by decide +kernel

private def box11391_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram3_run0 0 0 5 11 (-138157575960310) true).map Grid.toRows)
private def box11391_6_gram3_right : Option (Grid 12) := box11391_6_gram3_rightRows.map Grid.ofRows
private theorem box11391_6_gram3_right_eq : splitChild? row11391Orientation.signs box11391_6_gram3_run0 0 0 5 11 (-138157575960310) true = box11391_6_gram3_right := by decide +kernel

private def box11391_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b2a4b974b5a785b4a9a5b6a4b697b5b275b465))).map Grid.toRows)
private def box11391_6_gram4_run0 : Option (Grid 12) := box11391_6_gram4_run0Rows.map Grid.ofRows
private theorem box11391_6_gram4_run0_eq : (box11391_6_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b2a4b974b5a785b4a9a5b6a4b697b5b275b465)) = box11391_6_gram4_run0 := by decide +kernel

private theorem box11391_6_gram4_run : box11391_6_gram3_left.bind (run row11391Orientation.signs 13 0xb5a7a7b4a79497b2a4b974b5a785b4a9a5b6a4b697b5b275b465) = box11391_6_gram4_run0 :=
  box11391_6_gram4_run0_eq

def box11391_6_gram4 : Tree 12 := .close 13 0xb5a7a7b4a79497b2a4b974b5a785b4a9a5b6a4b697b5b275b465
private theorem box11391_6_gram4_checked : box11391_6_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram4_run (by decide +kernel)

private def box11391_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875))).map Grid.toRows)
private def box11391_6_gram5_run0 : Option (Grid 12) := box11391_6_gram5_run0Rows.map Grid.ofRows
private theorem box11391_6_gram5_run0_eq : (box11391_6_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875)) = box11391_6_gram5_run0 := by decide +kernel

private theorem box11391_6_gram5_run : box11391_6_gram3_right.bind (run row11391Orientation.signs 5 0xb4a998a6b49595bab875) = box11391_6_gram5_run0 :=
  box11391_6_gram5_run0_eq

private def box11391_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram5_run0 0 0 5 10 (43352836386111) false).map Grid.toRows)
private def box11391_6_gram5_left : Option (Grid 12) := box11391_6_gram5_leftRows.map Grid.ofRows
private theorem box11391_6_gram5_left_eq : splitChild? row11391Orientation.signs box11391_6_gram5_run0 0 0 5 10 (43352836386111) false = box11391_6_gram5_left := by decide +kernel

private def box11391_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram5_run0 0 0 5 10 (43352836386111) true).map Grid.toRows)
private def box11391_6_gram5_right : Option (Grid 12) := box11391_6_gram5_rightRows.map Grid.ofRows
private theorem box11391_6_gram5_right_eq : splitChild? row11391Orientation.signs box11391_6_gram5_run0 0 0 5 10 (43352836386111) true = box11391_6_gram5_right := by decide +kernel

private def box11391_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5))).map Grid.toRows)
private def box11391_6_gram6_run0 : Option (Grid 12) := box11391_6_gram6_run0Rows.map Grid.ofRows
private theorem box11391_6_gram6_run0_eq : (box11391_6_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5)) = box11391_6_gram6_run0 := by decide +kernel

private theorem box11391_6_gram6_run : box11391_6_gram5_left.bind (run row11391Orientation.signs 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5) = box11391_6_gram6_run0 :=
  box11391_6_gram6_run0_eq

def box11391_6_gram6 : Tree 12 := .close 12 0x86ba86b986a998a6b875875386a953b798a6b8a586a5b3a5
private theorem box11391_6_gram6_checked : box11391_6_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram6_run (by decide +kernel)

private def box11391_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5))).map Grid.toRows)
private def box11391_6_gram7_run0 : Option (Grid 12) := box11391_6_gram7_run0Rows.map Grid.ofRows
private theorem box11391_6_gram7_run0_eq : (box11391_6_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5)) = box11391_6_gram7_run0 := by decide +kernel

private theorem box11391_6_gram7_run : box11391_6_gram5_right.bind (run row11391Orientation.signs 4 0x84b6b896b8a586a5) = box11391_6_gram7_run0 :=
  box11391_6_gram7_run0_eq

def box11391_6_gram7 : Tree 12 := .close 4 0x84b6b896b8a586a5
private theorem box11391_6_gram7_checked : box11391_6_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram7_run (by decide +kernel)

def box11391_6_gram5 : Tree 12 := .split 5 0xb4a998a6b49595bab875 5 10 (43352836386111) box11391_6_gram6 box11391_6_gram7
private theorem box11391_6_gram5_checked : box11391_6_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram5_run box11391_6_gram5_left_eq box11391_6_gram5_right_eq box11391_6_gram6_checked box11391_6_gram7_checked

def box11391_6_gram3 : Tree 12 := .split 8 0x95a6b4a686a5a465875365ba53b7b5a6 5 11 (-138157575960310) box11391_6_gram4 box11391_6_gram5
private theorem box11391_6_gram3_checked : box11391_6_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram3_run box11391_6_gram3_left_eq box11391_6_gram3_right_eq box11391_6_gram4_checked box11391_6_gram5_checked

private def box11391_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_6_gram8_run0 : Option (Grid 12) := box11391_6_gram8_run0Rows.map Grid.ofRows
private theorem box11391_6_gram8_run0_eq : (box11391_6_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_6_gram8_run0 := by decide +kernel

private theorem box11391_6_gram8_run : box11391_6_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_6_gram8_run0 :=
  box11391_6_gram8_run0_eq

private def box11391_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram8_run0 0 0 5 11 (-151362130316485) false).map Grid.toRows)
private def box11391_6_gram8_left : Option (Grid 12) := box11391_6_gram8_leftRows.map Grid.ofRows
private theorem box11391_6_gram8_left_eq : splitChild? row11391Orientation.signs box11391_6_gram8_run0 0 0 5 11 (-151362130316485) false = box11391_6_gram8_left := by decide +kernel

private def box11391_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram8_run0 0 0 5 11 (-151362130316485) true).map Grid.toRows)
private def box11391_6_gram8_right : Option (Grid 12) := box11391_6_gram8_rightRows.map Grid.ofRows
private theorem box11391_6_gram8_right_eq : splitChild? row11391Orientation.signs box11391_6_gram8_run0 0 0 5 11 (-151362130316485) true = box11391_6_gram8_right := by decide +kernel

private def box11391_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram8_left.bind (run row11391Orientation.signs 20 0xb2a7a297a7b697b6b2a6a796a28582baa7b976b976a982b5a785b875875397b253b7a2b697b5b275))).map Grid.toRows)
private def box11391_6_gram9_run0 : Option (Grid 12) := box11391_6_gram9_run0Rows.map Grid.ofRows
private theorem box11391_6_gram9_run0_eq : (box11391_6_gram8_left.bind (run row11391Orientation.signs 20 0xb2a7a297a7b697b6b2a6a796a28582baa7b976b976a982b5a785b875875397b253b7a2b697b5b275)) = box11391_6_gram9_run0 := by decide +kernel

private theorem box11391_6_gram9_run : box11391_6_gram8_left.bind (run row11391Orientation.signs 20 0xb2a7a297a7b697b6b2a6a796a28582baa7b976b976a982b5a785b875875397b253b7a2b697b5b275) = box11391_6_gram9_run0 :=
  box11391_6_gram9_run0_eq

def box11391_6_gram9 : Tree 12 := .close 20 0xb2a7a297a7b697b6b2a6a796a28582baa7b976b976a982b5a785b875875397b253b7a2b697b5b275
private theorem box11391_6_gram9_checked : box11391_6_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram9_run (by decide +kernel)

private def box11391_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram8_right.bind (run row11391Orientation.signs 3 0xb875875353b7))).map Grid.toRows)
private def box11391_6_gram10_run0 : Option (Grid 12) := box11391_6_gram10_run0Rows.map Grid.ofRows
private theorem box11391_6_gram10_run0_eq : (box11391_6_gram8_right.bind (run row11391Orientation.signs 3 0xb875875353b7)) = box11391_6_gram10_run0 := by decide +kernel

private theorem box11391_6_gram10_run : box11391_6_gram8_right.bind (run row11391Orientation.signs 3 0xb875875353b7) = box11391_6_gram10_run0 :=
  box11391_6_gram10_run0_eq

private def box11391_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram10_run0 0 0 5 10 (89930292986377) false).map Grid.toRows)
private def box11391_6_gram10_left : Option (Grid 12) := box11391_6_gram10_leftRows.map Grid.ofRows
private theorem box11391_6_gram10_left_eq : splitChild? row11391Orientation.signs box11391_6_gram10_run0 0 0 5 10 (89930292986377) false = box11391_6_gram10_left := by decide +kernel

private def box11391_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram10_run0 0 0 5 10 (89930292986377) true).map Grid.toRows)
private def box11391_6_gram10_right : Option (Grid 12) := box11391_6_gram10_rightRows.map Grid.ofRows
private theorem box11391_6_gram10_right_eq : splitChild? row11391Orientation.signs box11391_6_gram10_run0 0 0 5 10 (89930292986377) true = box11391_6_gram10_right := by decide +kernel

private def box11391_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_6_gram11_run0 : Option (Grid 12) := box11391_6_gram11_run0Rows.map Grid.ofRows
private theorem box11391_6_gram11_run0_eq : (box11391_6_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_6_gram11_run0 := by decide +kernel

private theorem box11391_6_gram11_run : box11391_6_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_6_gram11_run0 :=
  box11391_6_gram11_run0_eq

def box11391_6_gram11 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_6_gram11_checked : box11391_6_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram11_run (by decide +kernel)

private def box11391_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_6_gram12_run0 : Option (Grid 12) := box11391_6_gram12_run0Rows.map Grid.ofRows
private theorem box11391_6_gram12_run0_eq : (box11391_6_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_6_gram12_run0 := by decide +kernel

private theorem box11391_6_gram12_run : box11391_6_gram10_right.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_6_gram12_run0 :=
  box11391_6_gram12_run0_eq

def box11391_6_gram12 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_6_gram12_checked : box11391_6_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram12_run (by decide +kernel)

def box11391_6_gram10 : Tree 12 := .split 3 0xb875875353b7 5 10 (89930292986377) box11391_6_gram11 box11391_6_gram12
private theorem box11391_6_gram10_checked : box11391_6_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram10_run box11391_6_gram10_left_eq box11391_6_gram10_right_eq box11391_6_gram11_checked box11391_6_gram12_checked

def box11391_6_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-151362130316485) box11391_6_gram9 box11391_6_gram10
private theorem box11391_6_gram8_checked : box11391_6_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram8_run box11391_6_gram8_left_eq box11391_6_gram8_right_eq box11391_6_gram9_checked box11391_6_gram10_checked

def box11391_6_gram2 : Tree 12 := .split 0 0x0 5 10 (66641564686244) box11391_6_gram3 box11391_6_gram8
private theorem box11391_6_gram2_checked : box11391_6_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram2_run box11391_6_gram2_left_eq box11391_6_gram2_right_eq box11391_6_gram3_checked box11391_6_gram8_checked

private theorem box11391_6_gram13_run : box11391_6_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram1_right

private def box11391_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram1_right 0 0 5 10 (66641564686244) false).map Grid.toRows)
private def box11391_6_gram13_left : Option (Grid 12) := box11391_6_gram13_leftRows.map Grid.ofRows
private theorem box11391_6_gram13_left_eq : splitChild? row11391Orientation.signs box11391_6_gram1_right 0 0 5 10 (66641564686244) false = box11391_6_gram13_left := by decide +kernel

private def box11391_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram1_right 0 0 5 10 (66641564686244) true).map Grid.toRows)
private def box11391_6_gram13_right : Option (Grid 12) := box11391_6_gram13_rightRows.map Grid.ofRows
private theorem box11391_6_gram13_right_eq : splitChild? row11391Orientation.signs box11391_6_gram1_right 0 0 5 10 (66641564686244) true = box11391_6_gram13_right := by decide +kernel

private def box11391_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_6_gram14_run0 : Option (Grid 12) := box11391_6_gram14_run0Rows.map Grid.ofRows
private theorem box11391_6_gram14_run0_eq : (box11391_6_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_6_gram14_run0 := by decide +kernel

private theorem box11391_6_gram14_run : box11391_6_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_6_gram14_run0 :=
  box11391_6_gram14_run0_eq

private def box11391_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram14_run0 0 0 5 11 (-64471885537308) false).map Grid.toRows)
private def box11391_6_gram14_left : Option (Grid 12) := box11391_6_gram14_leftRows.map Grid.ofRows
private theorem box11391_6_gram14_left_eq : splitChild? row11391Orientation.signs box11391_6_gram14_run0 0 0 5 11 (-64471885537308) false = box11391_6_gram14_left := by decide +kernel

private def box11391_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram14_run0 0 0 5 11 (-64471885537308) true).map Grid.toRows)
private def box11391_6_gram14_right : Option (Grid 12) := box11391_6_gram14_rightRows.map Grid.ofRows
private theorem box11391_6_gram14_right_eq : splitChild? row11391Orientation.signs box11391_6_gram14_run0 0 0 5 11 (-64471885537308) true = box11391_6_gram14_right := by decide +kernel

private def box11391_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram14_left.bind (run row11391Orientation.signs 4 0x86a998a686a565ba))).map Grid.toRows)
private def box11391_6_gram15_run0 : Option (Grid 12) := box11391_6_gram15_run0Rows.map Grid.ofRows
private theorem box11391_6_gram15_run0_eq : (box11391_6_gram14_left.bind (run row11391Orientation.signs 4 0x86a998a686a565ba)) = box11391_6_gram15_run0 := by decide +kernel

private theorem box11391_6_gram15_run : box11391_6_gram14_left.bind (run row11391Orientation.signs 4 0x86a998a686a565ba) = box11391_6_gram15_run0 :=
  box11391_6_gram15_run0_eq

private def box11391_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram15_run0 0 0 5 10 (43352836386111) false).map Grid.toRows)
private def box11391_6_gram15_left : Option (Grid 12) := box11391_6_gram15_leftRows.map Grid.ofRows
private theorem box11391_6_gram15_left_eq : splitChild? row11391Orientation.signs box11391_6_gram15_run0 0 0 5 10 (43352836386111) false = box11391_6_gram15_left := by decide +kernel

private def box11391_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram15_run0 0 0 5 10 (43352836386111) true).map Grid.toRows)
private def box11391_6_gram15_right : Option (Grid 12) := box11391_6_gram15_rightRows.map Grid.ofRows
private theorem box11391_6_gram15_right_eq : splitChild? row11391Orientation.signs box11391_6_gram15_run0 0 0 5 10 (43352836386111) true = box11391_6_gram15_right := by decide +kernel

private def box11391_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b4b86486ba86a9b4a964a9a49898a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5))).map Grid.toRows)
private def box11391_6_gram16_run0 : Option (Grid 12) := box11391_6_gram16_run0Rows.map Grid.ofRows
private theorem box11391_6_gram16_run0_eq : (box11391_6_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b4b86486ba86a9b4a964a9a49898a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5)) = box11391_6_gram16_run0 := by decide +kernel

private theorem box11391_6_gram16_run : box11391_6_gram15_left.bind (run row11391Orientation.signs 26 0xb48684b5b4a5b87587b4b86486ba86a9b4a964a9a49898a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5) = box11391_6_gram16_run0 :=
  box11391_6_gram16_run0_eq

def box11391_6_gram16 : Tree 12 := .close 26 0xb48684b5b4a5b87587b4b86486ba86a9b4a964a9a49898a6b896a4b574b586a5b495b875873295ba65bab8a986a998a686a582a5
private theorem box11391_6_gram16_checked : box11391_6_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram16_run (by decide +kernel)

private def box11391_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram15_right.bind (run row11391Orientation.signs 29 0x85b787b5b87587b4b4a9b5a8a498a4b584b574b5b8a5b86486a9b4a998a6a4b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_6_gram17_run0 : Option (Grid 12) := box11391_6_gram17_run0Rows.map Grid.ofRows
private theorem box11391_6_gram17_run0_eq : (box11391_6_gram15_right.bind (run row11391Orientation.signs 29 0x85b787b5b87587b4b4a9b5a8a498a4b584b574b5b8a5b86486a9b4a998a6a4b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5)) = box11391_6_gram17_run0 := by decide +kernel

private theorem box11391_6_gram17_run : box11391_6_gram15_right.bind (run row11391Orientation.signs 29 0x85b787b5b87587b4b4a9b5a8a498a4b584b574b5b8a5b86486a9b4a998a6a4b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5) = box11391_6_gram17_run0 :=
  box11391_6_gram17_run0_eq

def box11391_6_gram17 : Tree 12 := .close 29 0x85b787b5b87587b4b4a9b5a8a498a4b584b574b5b8a5b86486a9b4a998a6a4b5b8a986a9b4a9a49898a6a4b586a5b495b875873295ba65ba82a5
private theorem box11391_6_gram17_checked : box11391_6_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram17_run (by decide +kernel)

def box11391_6_gram15 : Tree 12 := .split 4 0x86a998a686a565ba 5 10 (43352836386111) box11391_6_gram16 box11391_6_gram17
private theorem box11391_6_gram15_checked : box11391_6_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram15_run box11391_6_gram15_left_eq box11391_6_gram15_right_eq box11391_6_gram16_checked box11391_6_gram17_checked

private def box11391_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram14_right.bind (run row11391Orientation.signs 31 0x52baa2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b27697b5a26595ba65ba76b997b5))).map Grid.toRows)
private def box11391_6_gram18_run0 : Option (Grid 12) := box11391_6_gram18_run0Rows.map Grid.ofRows
private theorem box11391_6_gram18_run0_eq : (box11391_6_gram14_right.bind (run row11391Orientation.signs 31 0x52baa2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b27697b5a26595ba65ba76b997b5)) = box11391_6_gram18_run0 := by decide +kernel

private theorem box11391_6_gram18_run : box11391_6_gram14_right.bind (run row11391Orientation.signs 31 0x52baa2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b27697b5a26595ba65ba76b997b5) = box11391_6_gram18_run0 :=
  box11391_6_gram18_run0_eq

def box11391_6_gram18 : Tree 12 := .close 31 0x52baa2b6b2a6a2b5b2a5a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b27697b5a26595ba65ba76b997b5
private theorem box11391_6_gram18_checked : box11391_6_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram18_run (by decide +kernel)

def box11391_6_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-64471885537308) box11391_6_gram15 box11391_6_gram18
private theorem box11391_6_gram14_checked : box11391_6_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram14_run box11391_6_gram14_left_eq box11391_6_gram14_right_eq box11391_6_gram15_checked box11391_6_gram18_checked

private theorem box11391_6_gram19_run : box11391_6_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram13_right

private def box11391_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram13_right 0 0 5 11 (-64471885537308) false).map Grid.toRows)
private def box11391_6_gram19_left : Option (Grid 12) := box11391_6_gram19_leftRows.map Grid.ofRows
private theorem box11391_6_gram19_left_eq : splitChild? row11391Orientation.signs box11391_6_gram13_right 0 0 5 11 (-64471885537308) false = box11391_6_gram19_left := by decide +kernel

private def box11391_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram13_right 0 0 5 11 (-64471885537308) true).map Grid.toRows)
private def box11391_6_gram19_right : Option (Grid 12) := box11391_6_gram19_rightRows.map Grid.ofRows
private theorem box11391_6_gram19_right_eq : splitChild? row11391Orientation.signs box11391_6_gram13_right 0 0 5 11 (-64471885537308) true = box11391_6_gram19_right := by decide +kernel

private theorem box11391_6_gram20_run : box11391_6_gram19_left.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram19_left :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram19_left

private def box11391_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram19_left 0 0 5 10 (89930292986377) false).map Grid.toRows)
private def box11391_6_gram20_left : Option (Grid 12) := box11391_6_gram20_leftRows.map Grid.ofRows
private theorem box11391_6_gram20_left_eq : splitChild? row11391Orientation.signs box11391_6_gram19_left 0 0 5 10 (89930292986377) false = box11391_6_gram20_left := by decide +kernel

private def box11391_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram19_left 0 0 5 10 (89930292986377) true).map Grid.toRows)
private def box11391_6_gram20_right : Option (Grid 12) := box11391_6_gram20_rightRows.map Grid.ofRows
private theorem box11391_6_gram20_right_eq : splitChild? row11391Orientation.signs box11391_6_gram19_left 0 0 5 10 (89930292986377) true = box11391_6_gram20_right := by decide +kernel

private def box11391_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram20_left.bind (run row11391Orientation.signs 13 0xba85b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba))).map Grid.toRows)
private def box11391_6_gram21_run0 : Option (Grid 12) := box11391_6_gram21_run0Rows.map Grid.ofRows
private theorem box11391_6_gram21_run0_eq : (box11391_6_gram20_left.bind (run row11391Orientation.signs 13 0xba85b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba)) = box11391_6_gram21_run0 := by decide +kernel

private theorem box11391_6_gram21_run : box11391_6_gram20_left.bind (run row11391Orientation.signs 13 0xba85b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba) = box11391_6_gram21_run0 :=
  box11391_6_gram21_run0_eq

def box11391_6_gram21 : Tree 12 := .close 13 0xba85b5a8b896b8758792b8a998a697b586a582a5a26595ba65ba
private theorem box11391_6_gram21_checked : box11391_6_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram21_run (by decide +kernel)

private def box11391_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram20_right.bind (run row11391Orientation.signs 5 0x98a686a582a595ba65ba))).map Grid.toRows)
private def box11391_6_gram22_run0 : Option (Grid 12) := box11391_6_gram22_run0Rows.map Grid.ofRows
private theorem box11391_6_gram22_run0_eq : (box11391_6_gram20_right.bind (run row11391Orientation.signs 5 0x98a686a582a595ba65ba)) = box11391_6_gram22_run0 := by decide +kernel

private theorem box11391_6_gram22_run : box11391_6_gram20_right.bind (run row11391Orientation.signs 5 0x98a686a582a595ba65ba) = box11391_6_gram22_run0 :=
  box11391_6_gram22_run0_eq

private def box11391_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram22_run0 0 0 5 11 (-86675774262973) false).map Grid.toRows)
private def box11391_6_gram22_left : Option (Grid 12) := box11391_6_gram22_leftRows.map Grid.ofRows
private theorem box11391_6_gram22_left_eq : splitChild? row11391Orientation.signs box11391_6_gram22_run0 0 0 5 11 (-86675774262973) false = box11391_6_gram22_left := by decide +kernel

private def box11391_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram22_run0 0 0 5 11 (-86675774262973) true).map Grid.toRows)
private def box11391_6_gram22_right : Option (Grid 12) := box11391_6_gram22_rightRows.map Grid.ofRows
private theorem box11391_6_gram22_right_eq : splitChild? row11391Orientation.signs box11391_6_gram22_run0 0 0 5 11 (-86675774262973) true = box11391_6_gram22_right := by decide +kernel

private def box11391_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5))).map Grid.toRows)
private def box11391_6_gram23_run0 : Option (Grid 12) := box11391_6_gram23_run0Rows.map Grid.ofRows
private theorem box11391_6_gram23_run0_eq : (box11391_6_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5)) = box11391_6_gram23_run0 := by decide +kernel

private theorem box11391_6_gram23_run : box11391_6_gram22_left.bind (run row11391Orientation.signs 6 0xb98686b5b8a5b875879297b5) = box11391_6_gram23_run0 :=
  box11391_6_gram23_run0_eq

def box11391_6_gram23 : Tree 12 := .close 6 0xb98686b5b8a5b875879297b5
private theorem box11391_6_gram23_checked : box11391_6_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram23_run (by decide +kernel)

private def box11391_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram22_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5))).map Grid.toRows)
private def box11391_6_gram24_run0 : Option (Grid 12) := box11391_6_gram24_run0Rows.map Grid.ofRows
private theorem box11391_6_gram24_run0_eq : (box11391_6_gram22_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5)) = box11391_6_gram24_run0 := by decide +kernel

private theorem box11391_6_gram24_run : box11391_6_gram22_right.bind (run row11391Orientation.signs 9 0xb98686b5b8a586a5b875876465ba76b997b5) = box11391_6_gram24_run0 :=
  box11391_6_gram24_run0_eq

def box11391_6_gram24 : Tree 12 := .close 9 0xb98686b5b8a586a5b875876465ba76b997b5
private theorem box11391_6_gram24_checked : box11391_6_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram24_run (by decide +kernel)

def box11391_6_gram22 : Tree 12 := .split 5 0x98a686a582a595ba65ba 5 11 (-86675774262973) box11391_6_gram23 box11391_6_gram24
private theorem box11391_6_gram22_checked : box11391_6_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram22_run box11391_6_gram22_left_eq box11391_6_gram22_right_eq box11391_6_gram23_checked box11391_6_gram24_checked

def box11391_6_gram20 : Tree 12 := .split 0 0x0 5 10 (89930292986377) box11391_6_gram21 box11391_6_gram22
private theorem box11391_6_gram20_checked : box11391_6_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram20_run box11391_6_gram20_left_eq box11391_6_gram20_right_eq box11391_6_gram21_checked box11391_6_gram22_checked

private def box11391_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram19_right.bind (run row11391Orientation.signs 32 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b997b6a2b692b6b2a582a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b9a2b6b2a5a2b6b27697b5b2a5a26595ba65ba76b9a7b597b5))).map Grid.toRows)
private def box11391_6_gram25_run0 : Option (Grid 12) := box11391_6_gram25_run0Rows.map Grid.ofRows
private theorem box11391_6_gram25_run0_eq : (box11391_6_gram19_right.bind (run row11391Orientation.signs 32 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b997b6a2b692b6b2a582a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b9a2b6b2a5a2b6b27697b5b2a5a26595ba65ba76b9a7b597b5)) = box11391_6_gram25_run0 := by decide +kernel

private def box11391_6_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram25_run0.bind (run row11391Orientation.signs 32 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b9))).map Grid.toRows)
private def box11391_6_gram25_run32 : Option (Grid 12) := box11391_6_gram25_run32Rows.map Grid.ofRows
private theorem box11391_6_gram25_run32_eq : (box11391_6_gram25_run0.bind (run row11391Orientation.signs 32 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b9)) = box11391_6_gram25_run32 := by decide +kernel

private def box11391_6_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram25_run32.bind (run row11391Orientation.signs 3 0xa27572baa7b9))).map Grid.toRows)
private def box11391_6_gram25_run64 : Option (Grid 12) := box11391_6_gram25_run64Rows.map Grid.ofRows
private theorem box11391_6_gram25_run64_eq : (box11391_6_gram25_run32.bind (run row11391Orientation.signs 3 0xa27572baa7b9)) = box11391_6_gram25_run64 := by decide +kernel

private theorem box11391_6_gram25_run : box11391_6_gram19_right.bind (run row11391Orientation.signs 67 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b997b6a2b692b6b2a582a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b9a2b6b2a5a2b6b27697b5b2a5a26595ba65ba76b9a7b597b5) = box11391_6_gram25_run64 :=
  run_from_eq row11391Orientation.signs 32 35 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b997b6a2b692b6b2a582a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b9a2b6b2a5a2b6b27697b5b2a5a26595ba65ba76b9a7b597b5 box11391_6_gram25_run0_eq (run_from_eq row11391Orientation.signs 32 3 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b9 box11391_6_gram25_run32_eq (box11391_6_gram25_run64_eq))

def box11391_6_gram25 : Tree 12 := .close 67 0xa27572baa7b997b6a2b6b276b2a597a2a79276b997b6a2b6b2a5a78597a2879276b997b6a2b692b6b276b2a5a78598a2879276b997b6a2b692b6b276b2a582a598a2985276b997b6a2b692b6b2a582a576b997b6a2b6b276b2a576b997b6a2b6b2a576b997b6a2b6b276b2a576b9a2b6b2a5a2b6b27697b5b2a5a26595ba65ba76b9a7b597b5
private theorem box11391_6_gram25_checked : box11391_6_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram25_run (by decide +kernel)

def box11391_6_gram19 : Tree 12 := .split 0 0x0 5 11 (-64471885537308) box11391_6_gram20 box11391_6_gram25
private theorem box11391_6_gram19_checked : box11391_6_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram19_run box11391_6_gram19_left_eq box11391_6_gram19_right_eq box11391_6_gram20_checked box11391_6_gram25_checked

def box11391_6_gram13 : Tree 12 := .split 0 0x0 5 10 (66641564686244) box11391_6_gram14 box11391_6_gram19
private theorem box11391_6_gram13_checked : box11391_6_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram13_run box11391_6_gram13_left_eq box11391_6_gram13_right_eq box11391_6_gram14_checked box11391_6_gram19_checked

def box11391_6_gram1 : Tree 12 := .split 0 0x0 5 11 (-108879662988637) box11391_6_gram2 box11391_6_gram13
private theorem box11391_6_gram1_checked : box11391_6_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram1_run box11391_6_gram1_left_eq box11391_6_gram1_right_eq box11391_6_gram2_checked box11391_6_gram13_checked

private theorem box11391_6_gram26_run : box11391_6_gram0_right.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram0_right :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram0_right

private def box11391_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_right 0 0 5 11 (-113219021286511) false).map Grid.toRows)
private def box11391_6_gram26_left : Option (Grid 12) := box11391_6_gram26_leftRows.map Grid.ofRows
private theorem box11391_6_gram26_left_eq : splitChild? row11391Orientation.signs box11391_6_gram0_right 0 0 5 11 (-113219021286511) false = box11391_6_gram26_left := by decide +kernel

private def box11391_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram0_right 0 0 5 11 (-113219021286511) true).map Grid.toRows)
private def box11391_6_gram26_right : Option (Grid 12) := box11391_6_gram26_rightRows.map Grid.ofRows
private theorem box11391_6_gram26_right_eq : splitChild? row11391Orientation.signs box11391_6_gram0_right 0 0 5 11 (-113219021286511) true = box11391_6_gram26_right := by decide +kernel

private theorem box11391_6_gram27_run : box11391_6_gram26_left.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram26_left :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram26_left

private def box11391_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram26_left 0 0 5 10 (159796477886776) false).map Grid.toRows)
private def box11391_6_gram27_left : Option (Grid 12) := box11391_6_gram27_leftRows.map Grid.ofRows
private theorem box11391_6_gram27_left_eq : splitChild? row11391Orientation.signs box11391_6_gram26_left 0 0 5 10 (159796477886776) false = box11391_6_gram27_left := by decide +kernel

private def box11391_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram26_left 0 0 5 10 (159796477886776) true).map Grid.toRows)
private def box11391_6_gram27_right : Option (Grid 12) := box11391_6_gram27_rightRows.map Grid.ofRows
private theorem box11391_6_gram27_right_eq : splitChild? row11391Orientation.signs box11391_6_gram26_left 0 0 5 10 (159796477886776) true = box11391_6_gram27_right := by decide +kernel

private def box11391_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram27_left.bind (run row11391Orientation.signs 3 0x875365ba53a8))).map Grid.toRows)
private def box11391_6_gram28_run0 : Option (Grid 12) := box11391_6_gram28_run0Rows.map Grid.ofRows
private theorem box11391_6_gram28_run0_eq : (box11391_6_gram27_left.bind (run row11391Orientation.signs 3 0x875365ba53a8)) = box11391_6_gram28_run0 := by decide +kernel

private theorem box11391_6_gram28_run : box11391_6_gram27_left.bind (run row11391Orientation.signs 3 0x875365ba53a8) = box11391_6_gram28_run0 :=
  box11391_6_gram28_run0_eq

private def box11391_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram28_run0 0 0 5 11 (-159796477886777) false).map Grid.toRows)
private def box11391_6_gram28_left : Option (Grid 12) := box11391_6_gram28_leftRows.map Grid.ofRows
private theorem box11391_6_gram28_left_eq : splitChild? row11391Orientation.signs box11391_6_gram28_run0 0 0 5 11 (-159796477886777) false = box11391_6_gram28_left := by decide +kernel

private def box11391_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram28_run0 0 0 5 11 (-159796477886777) true).map Grid.toRows)
private def box11391_6_gram28_right : Option (Grid 12) := box11391_6_gram28_rightRows.map Grid.ofRows
private theorem box11391_6_gram28_right_eq : splitChild? row11391Orientation.signs box11391_6_gram28_run0 0 0 5 11 (-159796477886777) true = box11391_6_gram28_right := by decide +kernel

private def box11391_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram28_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275))).map Grid.toRows)
private def box11391_6_gram29_run0 : Option (Grid 12) := box11391_6_gram29_run0Rows.map Grid.ofRows
private theorem box11391_6_gram29_run0_eq : (box11391_6_gram28_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275)) = box11391_6_gram29_run0 := by decide +kernel

private theorem box11391_6_gram29_run : box11391_6_gram28_left.bind (run row11391Orientation.signs 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275) = box11391_6_gram29_run0 :=
  box11391_6_gram29_run0_eq

def box11391_6_gram29 : Tree 12 := .close 12 0xb2a7a796a785a28597b276b2873282baa2b582b5b875b275
private theorem box11391_6_gram29_checked : box11391_6_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram29_run (by decide +kernel)

private def box11391_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram28_right.bind (run row11391Orientation.signs 2 0x74b5b875))).map Grid.toRows)
private def box11391_6_gram30_run0 : Option (Grid 12) := box11391_6_gram30_run0Rows.map Grid.ofRows
private theorem box11391_6_gram30_run0_eq : (box11391_6_gram28_right.bind (run row11391Orientation.signs 2 0x74b5b875)) = box11391_6_gram30_run0 := by decide +kernel

private theorem box11391_6_gram30_run : box11391_6_gram28_right.bind (run row11391Orientation.signs 2 0x74b5b875) = box11391_6_gram30_run0 :=
  box11391_6_gram30_run0_eq

private def box11391_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram30_run0 0 0 5 10 (136507749586643) false).map Grid.toRows)
private def box11391_6_gram30_left : Option (Grid 12) := box11391_6_gram30_leftRows.map Grid.ofRows
private theorem box11391_6_gram30_left_eq : splitChild? row11391Orientation.signs box11391_6_gram30_run0 0 0 5 10 (136507749586643) false = box11391_6_gram30_left := by decide +kernel

private def box11391_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram30_run0 0 0 5 10 (136507749586643) true).map Grid.toRows)
private def box11391_6_gram30_right : Option (Grid 12) := box11391_6_gram30_rightRows.map Grid.ofRows
private theorem box11391_6_gram30_right_eq : splitChild? row11391Orientation.signs box11391_6_gram30_run0 0 0 5 10 (136507749586643) true = box11391_6_gram30_right := by decide +kernel

private def box11391_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram30_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5))).map Grid.toRows)
private def box11391_6_gram31_run0 : Option (Grid 12) := box11391_6_gram31_run0Rows.map Grid.ofRows
private theorem box11391_6_gram31_run0_eq : (box11391_6_gram30_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5)) = box11391_6_gram31_run0 := by decide +kernel

private theorem box11391_6_gram31_run : box11391_6_gram30_left.bind (run row11391Orientation.signs 5 0x84a998b6b8a6b8a586a5) = box11391_6_gram31_run0 :=
  box11391_6_gram31_run0_eq

def box11391_6_gram31 : Tree 12 := .close 5 0x84a998b6b8a6b8a586a5
private theorem box11391_6_gram31_checked : box11391_6_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram31_run (by decide +kernel)

private def box11391_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram30_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485))).map Grid.toRows)
private def box11391_6_gram32_run0 : Option (Grid 12) := box11391_6_gram32_run0Rows.map Grid.ofRows
private theorem box11391_6_gram32_run0_eq : (box11391_6_gram30_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485)) = box11391_6_gram32_run0 := by decide +kernel

private theorem box11391_6_gram32_run : box11391_6_gram30_right.bind (run row11391Orientation.signs 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485) = box11391_6_gram32_run0 :=
  box11391_6_gram32_run0_eq

def box11391_6_gram32 : Tree 12 := .close 9 0xa4b7b4a7a7b574a5a7858753b4a953a8a485
private theorem box11391_6_gram32_checked : box11391_6_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram32_run (by decide +kernel)

def box11391_6_gram30 : Tree 12 := .split 2 0x74b5b875 5 10 (136507749586643) box11391_6_gram31 box11391_6_gram32
private theorem box11391_6_gram30_checked : box11391_6_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram30_run box11391_6_gram30_left_eq box11391_6_gram30_right_eq box11391_6_gram31_checked box11391_6_gram32_checked

def box11391_6_gram28 : Tree 12 := .split 3 0x875365ba53a8 5 11 (-159796477886777) box11391_6_gram29 box11391_6_gram30
private theorem box11391_6_gram28_checked : box11391_6_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram28_run box11391_6_gram28_left_eq box11391_6_gram28_right_eq box11391_6_gram29_checked box11391_6_gram30_checked

private def box11391_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram27_right.bind (run row11391Orientation.signs 20 0xb4a7a785a4857485a7b4a58484ba74baa4b9b4a8b89674a5a785b87598a486a4875353a8b4a5a485))).map Grid.toRows)
private def box11391_6_gram33_run0 : Option (Grid 12) := box11391_6_gram33_run0Rows.map Grid.ofRows
private theorem box11391_6_gram33_run0_eq : (box11391_6_gram27_right.bind (run row11391Orientation.signs 20 0xb4a7a785a4857485a7b4a58484ba74baa4b9b4a8b89674a5a785b87598a486a4875353a8b4a5a485)) = box11391_6_gram33_run0 := by decide +kernel

private theorem box11391_6_gram33_run : box11391_6_gram27_right.bind (run row11391Orientation.signs 20 0xb4a7a785a4857485a7b4a58484ba74baa4b9b4a8b89674a5a785b87598a486a4875353a8b4a5a485) = box11391_6_gram33_run0 :=
  box11391_6_gram33_run0_eq

def box11391_6_gram33 : Tree 12 := .close 20 0xb4a7a785a4857485a7b4a58484ba74baa4b9b4a8b89674a5a785b87598a486a4875353a8b4a5a485
private theorem box11391_6_gram33_checked : box11391_6_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram33_run (by decide +kernel)

def box11391_6_gram27 : Tree 12 := .split 0 0x0 5 10 (159796477886776) box11391_6_gram28 box11391_6_gram33
private theorem box11391_6_gram27_checked : box11391_6_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram27_run box11391_6_gram27_left_eq box11391_6_gram27_right_eq box11391_6_gram28_checked box11391_6_gram33_checked

private theorem box11391_6_gram34_run : box11391_6_gram26_right.bind (run row11391Orientation.signs 0 0x0) = box11391_6_gram26_right :=
  run_from_zero row11391Orientation.signs 0 box11391_6_gram26_right

private def box11391_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram26_right 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box11391_6_gram34_left : Option (Grid 12) := box11391_6_gram34_leftRows.map Grid.ofRows
private theorem box11391_6_gram34_left_eq : splitChild? row11391Orientation.signs box11391_6_gram26_right 0 0 5 11 (-66641564686245) false = box11391_6_gram34_left := by decide +kernel

private def box11391_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram26_right 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box11391_6_gram34_right : Option (Grid 12) := box11391_6_gram34_rightRows.map Grid.ofRows
private theorem box11391_6_gram34_right_eq : splitChild? row11391Orientation.signs box11391_6_gram26_right 0 0 5 11 (-66641564686245) true = box11391_6_gram34_right := by decide +kernel

private def box11391_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram34_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9))).map Grid.toRows)
private def box11391_6_gram35_run0 : Option (Grid 12) := box11391_6_gram35_run0Rows.map Grid.ofRows
private theorem box11391_6_gram35_run0_eq : (box11391_6_gram34_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9)) = box11391_6_gram35_run0 := by decide +kernel

private theorem box11391_6_gram35_run : box11391_6_gram34_left.bind (run row11391Orientation.signs 3 0x65b995baa5b9) = box11391_6_gram35_run0 :=
  box11391_6_gram35_run0_eq

private def box11391_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram35_run0 0 0 5 10 (153531809465422) false).map Grid.toRows)
private def box11391_6_gram35_left : Option (Grid 12) := box11391_6_gram35_leftRows.map Grid.ofRows
private theorem box11391_6_gram35_left_eq : splitChild? row11391Orientation.signs box11391_6_gram35_run0 0 0 5 10 (153531809465422) false = box11391_6_gram35_left := by decide +kernel

private def box11391_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram35_run0 0 0 5 10 (153531809465422) true).map Grid.toRows)
private def box11391_6_gram35_right : Option (Grid 12) := box11391_6_gram35_rightRows.map Grid.ofRows
private theorem box11391_6_gram35_right_eq : splitChild? row11391Orientation.signs box11391_6_gram35_run0 0 0 5 10 (153531809465422) true = box11391_6_gram35_right := by decide +kernel

private def box11391_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram35_left.bind (run row11391Orientation.signs 5 0x86a5875365ba53a882a5))).map Grid.toRows)
private def box11391_6_gram36_run0 : Option (Grid 12) := box11391_6_gram36_run0Rows.map Grid.ofRows
private theorem box11391_6_gram36_run0_eq : (box11391_6_gram35_left.bind (run row11391Orientation.signs 5 0x86a5875365ba53a882a5)) = box11391_6_gram36_run0 := by decide +kernel

private theorem box11391_6_gram36_run : box11391_6_gram35_left.bind (run row11391Orientation.signs 5 0x86a5875365ba53a882a5) = box11391_6_gram36_run0 :=
  box11391_6_gram36_run0_eq

private def box11391_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram36_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box11391_6_gram36_left : Option (Grid 12) := box11391_6_gram36_leftRows.map Grid.ofRows
private theorem box11391_6_gram36_left_eq : splitChild? row11391Orientation.signs box11391_6_gram36_run0 0 0 5 11 (-89930292986378) false = box11391_6_gram36_left := by decide +kernel

private def box11391_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_6_gram36_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box11391_6_gram36_right : Option (Grid 12) := box11391_6_gram36_rightRows.map Grid.ofRows
private theorem box11391_6_gram36_right_eq : splitChild? row11391Orientation.signs box11391_6_gram36_run0 0 0 5 11 (-89930292986378) true = box11391_6_gram36_right := by decide +kernel

private def box11391_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram36_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875))).map Grid.toRows)
private def box11391_6_gram37_run0 : Option (Grid 12) := box11391_6_gram37_run0Rows.map Grid.ofRows
private theorem box11391_6_gram37_run0_eq : (box11391_6_gram36_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875)) = box11391_6_gram37_run0 := by decide +kernel

private theorem box11391_6_gram37_run : box11391_6_gram36_left.bind (run row11391Orientation.signs 8 0x729898b698a697b587b586b5b8a5b875) = box11391_6_gram37_run0 :=
  box11391_6_gram37_run0_eq

def box11391_6_gram37 : Tree 12 := .close 8 0x729898b698a697b587b586b5b8a5b875
private theorem box11391_6_gram37_checked : box11391_6_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box11391_6_gram37_run (by decide +kernel)

private def box11391_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram36_right.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875))).map Grid.toRows)
private def box11391_6_gram38_run0 : Option (Grid 12) := box11391_6_gram38_run0Rows.map Grid.ofRows
private theorem box11391_6_gram38_run0_eq : (box11391_6_gram36_right.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875)) = box11391_6_gram38_run0 := by decide +kernel

private theorem box11391_6_gram38_run : box11391_6_gram36_right.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998a686b5b8a5b875) = box11391_6_gram38_run0 :=
  box11391_6_gram38_run0_eq

def box11391_6_gram38 : Tree 12 := .close 7 0x86ba86b9b8a998a686b5b8a5b875
private theorem box11391_6_gram38_checked : box11391_6_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram38_run (by decide +kernel)

def box11391_6_gram36 : Tree 12 := .split 5 0x86a5875365ba53a882a5 5 11 (-89930292986378) box11391_6_gram37 box11391_6_gram38
private theorem box11391_6_gram36_checked : box11391_6_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram35_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram36_run box11391_6_gram36_left_eq box11391_6_gram36_right_eq box11391_6_gram37_checked box11391_6_gram38_checked

private def box11391_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram35_right.bind (run row11391Orientation.signs 13 0x84baa4b984a9a4b8b4a898b6b8a6b87586a4875353a886a5a485))).map Grid.toRows)
private def box11391_6_gram39_run0 : Option (Grid 12) := box11391_6_gram39_run0Rows.map Grid.ofRows
private theorem box11391_6_gram39_run0_eq : (box11391_6_gram35_right.bind (run row11391Orientation.signs 13 0x84baa4b984a9a4b8b4a898b6b8a6b87586a4875353a886a5a485)) = box11391_6_gram39_run0 := by decide +kernel

private theorem box11391_6_gram39_run : box11391_6_gram35_right.bind (run row11391Orientation.signs 13 0x84baa4b984a9a4b8b4a898b6b8a6b87586a4875353a886a5a485) = box11391_6_gram39_run0 :=
  box11391_6_gram39_run0_eq

def box11391_6_gram39 : Tree 12 := .close 13 0x84baa4b984a9a4b8b4a898b6b8a6b87586a4875353a886a5a485
private theorem box11391_6_gram39_checked : box11391_6_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram39_run (by decide +kernel)

def box11391_6_gram35 : Tree 12 := .split 3 0x65b995baa5b9 5 10 (153531809465422) box11391_6_gram36 box11391_6_gram39
private theorem box11391_6_gram35_checked : box11391_6_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box11391_6_gram35_run box11391_6_gram35_left_eq box11391_6_gram35_right_eq box11391_6_gram36_checked box11391_6_gram39_checked

private def box11391_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram34_right.bind (run row11391Orientation.signs 32 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b692b6b276b295814397a276b997b6a2b692b6b276b295985276b997b692b6b27682a5b295a785875376b953a8a2b692b6b276a7b597b5b29595ba76b9a5b997b5))).map Grid.toRows)
private def box11391_6_gram40_run0 : Option (Grid 12) := box11391_6_gram40_run0Rows.map Grid.ofRows
private theorem box11391_6_gram40_run0_eq : (box11391_6_gram34_right.bind (run row11391Orientation.signs 32 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b692b6b276b295814397a276b997b6a2b692b6b276b295985276b997b692b6b27682a5b295a785875376b953a8a2b692b6b276a7b597b5b29595ba76b9a5b997b5)) = box11391_6_gram40_run0 := by decide +kernel

private def box11391_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram40_run0.bind (run row11391Orientation.signs 32 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b6))).map Grid.toRows)
private def box11391_6_gram40_run32 : Option (Grid 12) := box11391_6_gram40_run32Rows.map Grid.ofRows
private theorem box11391_6_gram40_run32_eq : (box11391_6_gram40_run0.bind (run row11391Orientation.signs 32 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b6)) = box11391_6_gram40_run32 := by decide +kernel

private def box11391_6_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_6_gram40_run32.bind (run row11391Orientation.signs 10 0x97b697ba76baa7b997b6a78597a2a792879276b9))).map Grid.toRows)
private def box11391_6_gram40_run64 : Option (Grid 12) := box11391_6_gram40_run64Rows.map Grid.ofRows
private theorem box11391_6_gram40_run64_eq : (box11391_6_gram40_run32.bind (run row11391Orientation.signs 10 0x97b697ba76baa7b997b6a78597a2a792879276b9)) = box11391_6_gram40_run64 := by decide +kernel

private theorem box11391_6_gram40_run : box11391_6_gram34_right.bind (run row11391Orientation.signs 74 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b692b6b276b295814397a276b997b6a2b692b6b276b295985276b997b692b6b27682a5b295a785875376b953a8a2b692b6b276a7b597b5b29595ba76b9a5b997b5) = box11391_6_gram40_run64 :=
  run_from_eq row11391Orientation.signs 32 42 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b692b6b276b295814397a276b997b6a2b692b6b276b295985276b997b692b6b27682a5b295a785875376b953a8a2b692b6b276a7b597b5b29595ba76b9a5b997b5 box11391_6_gram40_run0_eq (run_from_eq row11391Orientation.signs 32 10 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b6 box11391_6_gram40_run32_eq (box11391_6_gram40_run64_eq))

def box11391_6_gram40 : Tree 12 := .close 74 0x97b697ba76baa7b997b6a78597a2a792879276b997b6a2b692b6b276b295a785879276b997b692b6b27682a5b29598a297a2a7928271213076b997b6a2b692b6b27682a5b295814397a24381327076b997b6a2b692b6b276b295814397a276b997b6a2b692b6b276b295985276b997b692b6b27682a5b295a785875376b953a8a2b692b6b276a7b597b5b29595ba76b9a5b997b5
private theorem box11391_6_gram40_checked : box11391_6_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_6_gram40_run (by decide +kernel)

def box11391_6_gram34 : Tree 12 := .split 0 0x0 5 11 (-66641564686245) box11391_6_gram35 box11391_6_gram40
private theorem box11391_6_gram34_checked : box11391_6_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram34_run box11391_6_gram34_left_eq box11391_6_gram34_right_eq box11391_6_gram35_checked box11391_6_gram40_checked

def box11391_6_gram26 : Tree 12 := .split 0 0x0 5 11 (-113219021286511) box11391_6_gram27 box11391_6_gram34
private theorem box11391_6_gram26_checked : box11391_6_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_6_gram26_run box11391_6_gram26_left_eq box11391_6_gram26_right_eq box11391_6_gram27_checked box11391_6_gram34_checked

def box11391_6_gram0 : Tree 12 := .split 4 0xa2b6b276a384b372 5 10 (113219021286510) box11391_6_gram1 box11391_6_gram26
private theorem box11391_6_gram0_checked : box11391_6_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_6_start = true :=
  Tree.checkToFrom_split_eq box11391_6_gram0_run box11391_6_gram0_left_eq box11391_6_gram0_right_eq box11391_6_gram1_checked box11391_6_gram26_checked

def box11391_6 : CoherenceTree 12 := .box box11391_6_gram0

theorem box11391_6_checked : box11391_6.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11391_6_gram0)
    box11391_6_start_eq box11391_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
