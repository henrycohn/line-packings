module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11391Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11391 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11391_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11391Pattern row11391Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box11391_12_start : Option (Grid 12) := box11391_12_startRows.map Grid.ofRows
private theorem box11391_12_start_eq : (some (angleStart row11391Pattern row11391Cuts (208221114021707, 208590549928640))) = box11391_12_start := by decide +kernel

private def box11391_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_start.bind (run row11391Orientation.signs 6 0x2130a3848143b37243813270))).map Grid.toRows)
private def box11391_12_gram0_run0 : Option (Grid 12) := box11391_12_gram0_run0Rows.map Grid.ofRows
private theorem box11391_12_gram0_run0_eq : (box11391_12_start.bind (run row11391Orientation.signs 6 0x2130a3848143b37243813270)) = box11391_12_gram0_run0 := by decide +kernel

private theorem box11391_12_gram0_run : box11391_12_start.bind (run row11391Orientation.signs 6 0x2130a3848143b37243813270) = box11391_12_gram0_run0 :=
  box11391_12_gram0_run0_eq

private def box11391_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram0_run0 0 0 5 10 (117589355706549) false).map Grid.toRows)
private def box11391_12_gram0_left : Option (Grid 12) := box11391_12_gram0_leftRows.map Grid.ofRows
private theorem box11391_12_gram0_left_eq : splitChild? row11391Orientation.signs box11391_12_gram0_run0 0 0 5 10 (117589355706549) false = box11391_12_gram0_left := by decide +kernel

private def box11391_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram0_run0 0 0 5 10 (117589355706549) true).map Grid.toRows)
private def box11391_12_gram0_right : Option (Grid 12) := box11391_12_gram0_rightRows.map Grid.ofRows
private theorem box11391_12_gram0_right_eq : splitChild? row11391Orientation.signs box11391_12_gram0_run0 0 0 5 10 (117589355706549) true = box11391_12_gram0_right := by decide +kernel

private def box11391_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box11391_12_gram1_run0 : Option (Grid 12) := box11391_12_gram1_run0Rows.map Grid.ofRows
private theorem box11391_12_gram1_run0_eq : (box11391_12_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6)) = box11391_12_gram1_run0 := by decide +kernel

private theorem box11391_12_gram1_run : box11391_12_gram0_left.bind (run row11391Orientation.signs 1 0xb5a6) = box11391_12_gram1_run0 :=
  box11391_12_gram1_run0_eq

private def box11391_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram1_run0 0 0 5 11 (-108543342980146) false).map Grid.toRows)
private def box11391_12_gram1_left : Option (Grid 12) := box11391_12_gram1_leftRows.map Grid.ofRows
private theorem box11391_12_gram1_left_eq : splitChild? row11391Orientation.signs box11391_12_gram1_run0 0 0 5 11 (-108543342980146) false = box11391_12_gram1_left := by decide +kernel

private def box11391_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram1_run0 0 0 5 11 (-108543342980146) true).map Grid.toRows)
private def box11391_12_gram1_right : Option (Grid 12) := box11391_12_gram1_rightRows.map Grid.ofRows
private theorem box11391_12_gram1_right_eq : splitChild? row11391Orientation.signs box11391_12_gram1_run0 0 0 5 11 (-108543342980146) true = box11391_12_gram1_right := by decide +kernel

private def box11391_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7))).map Grid.toRows)
private def box11391_12_gram2_run0 : Option (Grid 12) := box11391_12_gram2_run0Rows.map Grid.ofRows
private theorem box11391_12_gram2_run0_eq : (box11391_12_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7)) = box11391_12_gram2_run0 := by decide +kernel

private theorem box11391_12_gram2_run : box11391_12_gram1_left.bind (run row11391Orientation.signs 2 0x875353b7) = box11391_12_gram2_run0 :=
  box11391_12_gram2_run0_eq

private def box11391_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram2_run0 0 0 5 10 (72088758595503) false).map Grid.toRows)
private def box11391_12_gram2_left : Option (Grid 12) := box11391_12_gram2_leftRows.map Grid.ofRows
private theorem box11391_12_gram2_left_eq : splitChild? row11391Orientation.signs box11391_12_gram2_run0 0 0 5 10 (72088758595503) false = box11391_12_gram2_left := by decide +kernel

private def box11391_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram2_run0 0 0 5 10 (72088758595503) true).map Grid.toRows)
private def box11391_12_gram2_right : Option (Grid 12) := box11391_12_gram2_rightRows.map Grid.ofRows
private theorem box11391_12_gram2_right_eq : splitChild? row11391Orientation.signs box11391_12_gram2_run0 0 0 5 10 (72088758595503) true = box11391_12_gram2_right := by decide +kernel

private def box11391_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram2_left.bind (run row11391Orientation.signs 5 0x7465985295ba65bab5a6))).map Grid.toRows)
private def box11391_12_gram3_run0 : Option (Grid 12) := box11391_12_gram3_run0Rows.map Grid.ofRows
private theorem box11391_12_gram3_run0_eq : (box11391_12_gram2_left.bind (run row11391Orientation.signs 5 0x7465985295ba65bab5a6)) = box11391_12_gram3_run0 := by decide +kernel

private theorem box11391_12_gram3_run : box11391_12_gram2_left.bind (run row11391Orientation.signs 5 0x7465985295ba65bab5a6) = box11391_12_gram3_run0 :=
  box11391_12_gram3_run0_eq

private def box11391_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram3_run0 0 0 5 11 (-134836408814610) false).map Grid.toRows)
private def box11391_12_gram3_left : Option (Grid 12) := box11391_12_gram3_leftRows.map Grid.ofRows
private theorem box11391_12_gram3_left_eq : splitChild? row11391Orientation.signs box11391_12_gram3_run0 0 0 5 11 (-134836408814610) false = box11391_12_gram3_left := by decide +kernel

private def box11391_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram3_run0 0 0 5 11 (-134836408814610) true).map Grid.toRows)
private def box11391_12_gram3_right : Option (Grid 12) := box11391_12_gram3_rightRows.map Grid.ofRows
private theorem box11391_12_gram3_right_eq : splitChild? row11391Orientation.signs box11391_12_gram3_run0 0 0 5 11 (-134836408814610) true = box11391_12_gram3_right := by decide +kernel

private def box11391_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6))).map Grid.toRows)
private def box11391_12_gram4_run0 : Option (Grid 12) := box11391_12_gram4_run0Rows.map Grid.ofRows
private theorem box11391_12_gram4_run0_eq : (box11391_12_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6)) = box11391_12_gram4_run0 := by decide +kernel

private theorem box11391_12_gram4_run : box11391_12_gram3_left.bind (run row11391Orientation.signs 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6) = box11391_12_gram4_run0 :=
  box11391_12_gram4_run0_eq

def box11391_12_gram4 : Tree 12 := .close 14 0xb5a7a7b4a4b9b4a974b5b495a785b465a465875395ba65ba53b7a5b6
private theorem box11391_12_gram4_checked : box11391_12_gram4.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram4_run (by decide +kernel)

private def box11391_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram3_right.bind (run row11391Orientation.signs 4 0x74b5b49595bab875))).map Grid.toRows)
private def box11391_12_gram5_run0 : Option (Grid 12) := box11391_12_gram5_run0Rows.map Grid.ofRows
private theorem box11391_12_gram5_run0_eq : (box11391_12_gram3_right.bind (run row11391Orientation.signs 4 0x74b5b49595bab875)) = box11391_12_gram5_run0 := by decide +kernel

private theorem box11391_12_gram5_run : box11391_12_gram3_right.bind (run row11391Orientation.signs 4 0x74b5b49595bab875) = box11391_12_gram5_run0 :=
  box11391_12_gram5_run0_eq

private def box11391_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram5_run0 0 0 5 10 (49338460039980) false).map Grid.toRows)
private def box11391_12_gram5_left : Option (Grid 12) := box11391_12_gram5_leftRows.map Grid.ofRows
private theorem box11391_12_gram5_left_eq : splitChild? row11391Orientation.signs box11391_12_gram5_run0 0 0 5 10 (49338460039980) false = box11391_12_gram5_left := by decide +kernel

private def box11391_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram5_run0 0 0 5 10 (49338460039980) true).map Grid.toRows)
private def box11391_12_gram5_right : Option (Grid 12) := box11391_12_gram5_rightRows.map Grid.ofRows
private theorem box11391_12_gram5_right_eq : splitChild? row11391Orientation.signs box11391_12_gram5_run0 0 0 5 10 (49338460039980) true = box11391_12_gram5_right := by decide +kernel

private def box11391_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram5_left.bind (run row11391Orientation.signs 15 0x86ba86b986a998a6b89686a5b875875365ba86a953b798a686a5b3a5a385))).map Grid.toRows)
private def box11391_12_gram6_run0 : Option (Grid 12) := box11391_12_gram6_run0Rows.map Grid.ofRows
private theorem box11391_12_gram6_run0_eq : (box11391_12_gram5_left.bind (run row11391Orientation.signs 15 0x86ba86b986a998a6b89686a5b875875365ba86a953b798a686a5b3a5a385)) = box11391_12_gram6_run0 := by decide +kernel

private theorem box11391_12_gram6_run : box11391_12_gram5_left.bind (run row11391Orientation.signs 15 0x86ba86b986a998a6b89686a5b875875365ba86a953b798a686a5b3a5a385) = box11391_12_gram6_run0 :=
  box11391_12_gram6_run0_eq

def box11391_12_gram6 : Tree 12 := .close 15 0x86ba86b986a998a6b89686a5b875875365ba86a953b798a686a5b3a5a385
private theorem box11391_12_gram6_checked : box11391_12_gram6.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram6_run (by decide +kernel)

private def box11391_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785))).map Grid.toRows)
private def box11391_12_gram7_run0 : Option (Grid 12) := box11391_12_gram7_run0Rows.map Grid.ofRows
private theorem box11391_12_gram7_run0_eq : (box11391_12_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785)) = box11391_12_gram7_run0 := by decide +kernel

private theorem box11391_12_gram7_run : box11391_12_gram5_right.bind (run row11391Orientation.signs 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785) = box11391_12_gram7_run0 :=
  box11391_12_gram7_run0_eq

def box11391_12_gram7 : Tree 12 := .close 10 0xa498a4b798b698a6b896b486a7b5b8a586a5a785
private theorem box11391_12_gram7_checked : box11391_12_gram7.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram7_run (by decide +kernel)

def box11391_12_gram5 : Tree 12 := .split 4 0x74b5b49595bab875 5 10 (49338460039980) box11391_12_gram6 box11391_12_gram7
private theorem box11391_12_gram5_checked : box11391_12_gram5.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram5_run box11391_12_gram5_left_eq box11391_12_gram5_right_eq box11391_12_gram6_checked box11391_12_gram7_checked

def box11391_12_gram3 : Tree 12 := .split 5 0x7465985295ba65bab5a6 5 11 (-134836408814610) box11391_12_gram4 box11391_12_gram5
private theorem box11391_12_gram3_checked : box11391_12_gram3.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram3_run box11391_12_gram3_left_eq box11391_12_gram3_right_eq box11391_12_gram4_checked box11391_12_gram5_checked

private def box11391_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6))).map Grid.toRows)
private def box11391_12_gram8_run0 : Option (Grid 12) := box11391_12_gram8_run0Rows.map Grid.ofRows
private theorem box11391_12_gram8_run0_eq : (box11391_12_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6)) = box11391_12_gram8_run0 := by decide +kernel

private theorem box11391_12_gram8_run : box11391_12_gram2_right.bind (run row11391Orientation.signs 3 0x95a665bab5a6) = box11391_12_gram8_run0 :=
  box11391_12_gram8_run0_eq

private def box11391_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram8_run0 0 0 5 11 (-147389173217907) false).map Grid.toRows)
private def box11391_12_gram8_left : Option (Grid 12) := box11391_12_gram8_leftRows.map Grid.ofRows
private theorem box11391_12_gram8_left_eq : splitChild? row11391Orientation.signs box11391_12_gram8_run0 0 0 5 11 (-147389173217907) false = box11391_12_gram8_left := by decide +kernel

private def box11391_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram8_run0 0 0 5 11 (-147389173217907) true).map Grid.toRows)
private def box11391_12_gram8_right : Option (Grid 12) := box11391_12_gram8_rightRows.map Grid.ofRows
private theorem box11391_12_gram8_right_eq : splitChild? row11391Orientation.signs box11391_12_gram8_run0 0 0 5 11 (-147389173217907) true = box11391_12_gram8_right := by decide +kernel

private def box11391_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram8_left.bind (run row11391Orientation.signs 30 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28576b297ba82ba76a9a5b7a2b7b2a7a796a785b875875397b276b253b7a2b697b582b5b875b275))).map Grid.toRows)
private def box11391_12_gram9_run0 : Option (Grid 12) := box11391_12_gram9_run0Rows.map Grid.ofRows
private theorem box11391_12_gram9_run0_eq : (box11391_12_gram8_left.bind (run row11391Orientation.signs 30 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28576b297ba82ba76a9a5b7a2b7b2a7a796a785b875875397b276b253b7a2b697b582b5b875b275)) = box11391_12_gram9_run0 := by decide +kernel

private theorem box11391_12_gram9_run : box11391_12_gram8_left.bind (run row11391Orientation.signs 30 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28576b297ba82ba76a9a5b7a2b7b2a7a796a785b875875397b276b253b7a2b697b582b5b875b275) = box11391_12_gram9_run0 :=
  box11391_12_gram9_run0_eq

def box11391_12_gram9 : Tree 12 := .close 30 0x62baa2b9a2b8b2a8a2b7b2a7a2b6b2a6a796a785a28576b297ba82ba76a9a5b7a2b7b2a7a796a785b875875397b276b253b7a2b697b582b5b875b275
private theorem box11391_12_gram9_checked : box11391_12_gram9.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram9_run (by decide +kernel)

private def box11391_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram8_right.bind (run row11391Orientation.signs 1 0xb875))).map Grid.toRows)
private def box11391_12_gram10_run0 : Option (Grid 12) := box11391_12_gram10_run0Rows.map Grid.ofRows
private theorem box11391_12_gram10_run0_eq : (box11391_12_gram8_right.bind (run row11391Orientation.signs 1 0xb875)) = box11391_12_gram10_run0 := by decide +kernel

private theorem box11391_12_gram10_run : box11391_12_gram8_right.bind (run row11391Orientation.signs 1 0xb875) = box11391_12_gram10_run0 :=
  box11391_12_gram10_run0_eq

private def box11391_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram10_run0 0 0 5 10 (94839057151026) false).map Grid.toRows)
private def box11391_12_gram10_left : Option (Grid 12) := box11391_12_gram10_leftRows.map Grid.ofRows
private theorem box11391_12_gram10_left_eq : splitChild? row11391Orientation.signs box11391_12_gram10_run0 0 0 5 10 (94839057151026) false = box11391_12_gram10_left := by decide +kernel

private def box11391_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram10_run0 0 0 5 10 (94839057151026) true).map Grid.toRows)
private def box11391_12_gram10_right : Option (Grid 12) := box11391_12_gram10_rightRows.map Grid.ofRows
private theorem box11391_12_gram10_right_eq : splitChild? row11391Orientation.signs box11391_12_gram10_run0 0 0 5 10 (94839057151026) true = box11391_12_gram10_right := by decide +kernel

private def box11391_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5))).map Grid.toRows)
private def box11391_12_gram11_run0 : Option (Grid 12) := box11391_12_gram11_run0Rows.map Grid.ofRows
private theorem box11391_12_gram11_run0_eq : (box11391_12_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5)) = box11391_12_gram11_run0 := by decide +kernel

private theorem box11391_12_gram11_run : box11391_12_gram10_left.bind (run row11391Orientation.signs 7 0x86ba86b9b8a998b698a6b8a586a5) = box11391_12_gram11_run0 :=
  box11391_12_gram11_run0_eq

def box11391_12_gram11 : Tree 12 := .close 7 0x86ba86b9b8a998b698a6b8a586a5
private theorem box11391_12_gram11_checked : box11391_12_gram11.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram11_run (by decide +kernel)

private def box11391_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_12_gram12_run0 : Option (Grid 12) := box11391_12_gram12_run0Rows.map Grid.ofRows
private theorem box11391_12_gram12_run0_eq : (box11391_12_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_12_gram12_run0 := by decide +kernel

private theorem box11391_12_gram12_run : box11391_12_gram10_right.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_12_gram12_run0 :=
  box11391_12_gram12_run0_eq

def box11391_12_gram12 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_12_gram12_checked : box11391_12_gram12.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram12_run (by decide +kernel)

def box11391_12_gram10 : Tree 12 := .split 1 0xb875 5 10 (94839057151026) box11391_12_gram11 box11391_12_gram12
private theorem box11391_12_gram10_checked : box11391_12_gram10.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram10_run box11391_12_gram10_left_eq box11391_12_gram10_right_eq box11391_12_gram11_checked box11391_12_gram12_checked

def box11391_12_gram8 : Tree 12 := .split 3 0x95a665bab5a6 5 11 (-147389173217907) box11391_12_gram9 box11391_12_gram10
private theorem box11391_12_gram8_checked : box11391_12_gram8.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram8_run box11391_12_gram8_left_eq box11391_12_gram8_right_eq box11391_12_gram9_checked box11391_12_gram10_checked

def box11391_12_gram2 : Tree 12 := .split 2 0x875353b7 5 10 (72088758595503) box11391_12_gram3 box11391_12_gram8
private theorem box11391_12_gram2_checked : box11391_12_gram2.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram2_run box11391_12_gram2_left_eq box11391_12_gram2_right_eq box11391_12_gram3_checked box11391_12_gram8_checked

private theorem box11391_12_gram13_run : box11391_12_gram1_right.bind (run row11391Orientation.signs 0 0x0) = box11391_12_gram1_right :=
  run_from_zero row11391Orientation.signs 0 box11391_12_gram1_right

private def box11391_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram1_right 0 0 5 10 (72088758595503) false).map Grid.toRows)
private def box11391_12_gram13_left : Option (Grid 12) := box11391_12_gram13_leftRows.map Grid.ofRows
private theorem box11391_12_gram13_left_eq : splitChild? row11391Orientation.signs box11391_12_gram1_right 0 0 5 10 (72088758595503) false = box11391_12_gram13_left := by decide +kernel

private def box11391_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram1_right 0 0 5 10 (72088758595503) true).map Grid.toRows)
private def box11391_12_gram13_right : Option (Grid 12) := box11391_12_gram13_rightRows.map Grid.ofRows
private theorem box11391_12_gram13_right_eq : splitChild? row11391Orientation.signs box11391_12_gram1_right 0 0 5 10 (72088758595503) true = box11391_12_gram13_right := by decide +kernel

private def box11391_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram13_left.bind (run row11391Orientation.signs 1 0x95ba))).map Grid.toRows)
private def box11391_12_gram14_run0 : Option (Grid 12) := box11391_12_gram14_run0Rows.map Grid.ofRows
private theorem box11391_12_gram14_run0_eq : (box11391_12_gram13_left.bind (run row11391Orientation.signs 1 0x95ba)) = box11391_12_gram14_run0 := by decide +kernel

private theorem box11391_12_gram14_run : box11391_12_gram13_left.bind (run row11391Orientation.signs 1 0x95ba) = box11391_12_gram14_run0 :=
  box11391_12_gram14_run0_eq

private def box11391_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram14_run0 0 0 5 11 (-67565752232302) false).map Grid.toRows)
private def box11391_12_gram14_left : Option (Grid 12) := box11391_12_gram14_leftRows.map Grid.ofRows
private theorem box11391_12_gram14_left_eq : splitChild? row11391Orientation.signs box11391_12_gram14_run0 0 0 5 11 (-67565752232302) false = box11391_12_gram14_left := by decide +kernel

private def box11391_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram14_run0 0 0 5 11 (-67565752232302) true).map Grid.toRows)
private def box11391_12_gram14_right : Option (Grid 12) := box11391_12_gram14_rightRows.map Grid.ofRows
private theorem box11391_12_gram14_right_eq : splitChild? row11391Orientation.signs box11391_12_gram14_run0 0 0 5 11 (-67565752232302) true = box11391_12_gram14_right := by decide +kernel

private def box11391_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba))).map Grid.toRows)
private def box11391_12_gram15_run0 : Option (Grid 12) := box11391_12_gram15_run0Rows.map Grid.ofRows
private theorem box11391_12_gram15_run0_eq : (box11391_12_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba)) = box11391_12_gram15_run0 := by decide +kernel

private theorem box11391_12_gram15_run : box11391_12_gram14_left.bind (run row11391Orientation.signs 3 0xa2b6b27665ba) = box11391_12_gram15_run0 :=
  box11391_12_gram15_run0_eq

private def box11391_12_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram15_run0 0 0 5 10 (49338460039980) false).map Grid.toRows)
private def box11391_12_gram15_left : Option (Grid 12) := box11391_12_gram15_leftRows.map Grid.ofRows
private theorem box11391_12_gram15_left_eq : splitChild? row11391Orientation.signs box11391_12_gram15_run0 0 0 5 10 (49338460039980) false = box11391_12_gram15_left := by decide +kernel

private def box11391_12_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram15_run0 0 0 5 10 (49338460039980) true).map Grid.toRows)
private def box11391_12_gram15_right : Option (Grid 12) := box11391_12_gram15_rightRows.map Grid.ofRows
private theorem box11391_12_gram15_right_eq : splitChild? row11391Orientation.signs box11391_12_gram15_run0 0 0 5 10 (49338460039980) true = box11391_12_gram15_right := by decide +kernel

private def box11391_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5))).map Grid.toRows)
private def box11391_12_gram16_run0 : Option (Grid 12) := box11391_12_gram16_run0Rows.map Grid.ofRows
private theorem box11391_12_gram16_run0_eq : (box11391_12_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5)) = box11391_12_gram16_run0 := by decide +kernel

private theorem box11391_12_gram16_run : box11391_12_gram15_left.bind (run row11391Orientation.signs 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5) = box11391_12_gram16_run0 :=
  box11391_12_gram16_run0_eq

def box11391_12_gram16 : Tree 12 := .close 14 0x96a898a686bab8a6b89686a5b875873265ba86a998a6b8a586a582a5
private theorem box11391_12_gram16_checked : box11391_12_gram16.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram15_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram16_run (by decide +kernel)

private def box11391_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram15_right.bind (run row11391Orientation.signs 32 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5b495b87598ba95bab4a9b5a8a498b8a6b89686a9b875873298bab89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5))).map Grid.toRows)
private def box11391_12_gram17_run0 : Option (Grid 12) := box11391_12_gram17_run0Rows.map Grid.ofRows
private theorem box11391_12_gram17_run0_eq : (box11391_12_gram15_right.bind (run row11391Orientation.signs 32 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5b495b87598ba95bab4a9b5a8a498b8a6b89686a9b875873298bab89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5)) = box11391_12_gram17_run0 := by decide +kernel

private def box11391_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram17_run0.bind (run row11391Orientation.signs 12 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5))).map Grid.toRows)
private def box11391_12_gram17_run32 : Option (Grid 12) := box11391_12_gram17_run32Rows.map Grid.ofRows
private theorem box11391_12_gram17_run32_eq : (box11391_12_gram17_run0.bind (run row11391Orientation.signs 12 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5)) = box11391_12_gram17_run32 := by decide +kernel

private theorem box11391_12_gram17_run : box11391_12_gram15_right.bind (run row11391Orientation.signs 44 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5b495b87598ba95bab4a9b5a8a498b8a6b89686a9b875873298bab89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5) = box11391_12_gram17_run32 :=
  run_from_eq row11391Orientation.signs 32 12 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5b495b87598ba95bab4a9b5a8a498b8a6b89686a9b875873298bab89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5 box11391_12_gram17_run0_eq (box11391_12_gram17_run32_eq)

def box11391_12_gram17 : Tree 12 := .close 44 0xba85b87587b4b4a9a5b8a4b8b5a8b498a49884b574b5b8a5b495b87598ba95bab4a9b5a8a498b8a6b89686a9b875873298bab89682a598ba86a9a2b698a6b896b27676b9b8a986a998a697b586a5b875873295ba65ba82a5
private theorem box11391_12_gram17_checked : box11391_12_gram17.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram15_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram17_run (by decide +kernel)

def box11391_12_gram15 : Tree 12 := .split 3 0xa2b6b27665ba 5 10 (49338460039980) box11391_12_gram16 box11391_12_gram17
private theorem box11391_12_gram15_checked : box11391_12_gram15.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram14_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram15_run box11391_12_gram15_left_eq box11391_12_gram15_right_eq box11391_12_gram16_checked box11391_12_gram17_checked

private def box11391_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram14_right.bind (run row11391Orientation.signs 32 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5))).map Grid.toRows)
private def box11391_12_gram18_run0 : Option (Grid 12) := box11391_12_gram18_run0Rows.map Grid.ofRows
private theorem box11391_12_gram18_run0_eq : (box11391_12_gram14_right.bind (run row11391Orientation.signs 32 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5)) = box11391_12_gram18_run0 := by decide +kernel

private def box11391_12_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram18_run0.bind (run row11391Orientation.signs 21 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a6))).map Grid.toRows)
private def box11391_12_gram18_run32 : Option (Grid 12) := box11391_12_gram18_run32Rows.map Grid.ofRows
private theorem box11391_12_gram18_run32_eq : (box11391_12_gram18_run0.bind (run row11391Orientation.signs 21 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a6)) = box11391_12_gram18_run32 := by decide +kernel

private theorem box11391_12_gram18_run : box11391_12_gram14_right.bind (run row11391Orientation.signs 53 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5) = box11391_12_gram18_run32 :=
  run_from_eq row11391Orientation.signs 32 21 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5 box11391_12_gram18_run0_eq (box11391_12_gram18_run32_eq)

private def box11391_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram18_run32 0 0 5 10 (49338460039980) false).map Grid.toRows)
private def box11391_12_gram18_left : Option (Grid 12) := box11391_12_gram18_leftRows.map Grid.ofRows
private theorem box11391_12_gram18_left_eq : splitChild? row11391Orientation.signs box11391_12_gram18_run32 0 0 5 10 (49338460039980) false = box11391_12_gram18_left := by decide +kernel

private def box11391_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram18_run32 0 0 5 10 (49338460039980) true).map Grid.toRows)
private def box11391_12_gram18_right : Option (Grid 12) := box11391_12_gram18_rightRows.map Grid.ofRows
private theorem box11391_12_gram18_right_eq : splitChild? row11391Orientation.signs box11391_12_gram18_run32 0 0 5 10 (49338460039980) true = box11391_12_gram18_right := by decide +kernel

private def box11391_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram18_left.bind (run row11391Orientation.signs 14 0x72b67685b2858265879286ba65ba86a965a898a6b896b8a586a582a5))).map Grid.toRows)
private def box11391_12_gram19_run0 : Option (Grid 12) := box11391_12_gram19_run0Rows.map Grid.ofRows
private theorem box11391_12_gram19_run0_eq : (box11391_12_gram18_left.bind (run row11391Orientation.signs 14 0x72b67685b2858265879286ba65ba86a965a898a6b896b8a586a582a5)) = box11391_12_gram19_run0 := by decide +kernel

private theorem box11391_12_gram19_run : box11391_12_gram18_left.bind (run row11391Orientation.signs 14 0x72b67685b2858265879286ba65ba86a965a898a6b896b8a586a582a5) = box11391_12_gram19_run0 :=
  box11391_12_gram19_run0_eq

def box11391_12_gram19 : Tree 12 := .close 14 0x72b67685b2858265879286ba65ba86a965a898a6b896b8a586a582a5
private theorem box11391_12_gram19_checked : box11391_12_gram19.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram19_run (by decide +kernel)

private def box11391_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram18_right.bind (run row11391Orientation.signs 8 0x96b797b697ba76baa7b997b6a7858764))).map Grid.toRows)
private def box11391_12_gram20_run0 : Option (Grid 12) := box11391_12_gram20_run0Rows.map Grid.ofRows
private theorem box11391_12_gram20_run0_eq : (box11391_12_gram18_right.bind (run row11391Orientation.signs 8 0x96b797b697ba76baa7b997b6a7858764)) = box11391_12_gram20_run0 := by decide +kernel

private theorem box11391_12_gram20_run : box11391_12_gram18_right.bind (run row11391Orientation.signs 8 0x96b797b697ba76baa7b997b6a7858764) = box11391_12_gram20_run0 :=
  box11391_12_gram20_run0_eq

def box11391_12_gram20 : Tree 12 := .close 8 0x96b797b697ba76baa7b997b6a7858764
private theorem box11391_12_gram20_checked : box11391_12_gram20.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram20_run (by decide +kernel)

def box11391_12_gram18 : Tree 12 := .split 53 0x76b986a997b6a2b698a6b27674b576b986a9b4a9a49897b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a676b986a997b698a6a79676b986a997b698a676b986a9a7b697b698a676b986a997b698a697b586a595ba65ba76b997b5 5 10 (49338460039980) box11391_12_gram19 box11391_12_gram20
private theorem box11391_12_gram18_checked : box11391_12_gram18.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram14_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram18_run box11391_12_gram18_left_eq box11391_12_gram18_right_eq box11391_12_gram19_checked box11391_12_gram20_checked

def box11391_12_gram14 : Tree 12 := .split 1 0x95ba 5 11 (-67565752232302) box11391_12_gram15 box11391_12_gram18
private theorem box11391_12_gram14_checked : box11391_12_gram14.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram14_run box11391_12_gram14_left_eq box11391_12_gram14_right_eq box11391_12_gram15_checked box11391_12_gram18_checked

private theorem box11391_12_gram21_run : box11391_12_gram13_right.bind (run row11391Orientation.signs 0 0x0) = box11391_12_gram13_right :=
  run_from_zero row11391Orientation.signs 0 box11391_12_gram13_right

private def box11391_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram13_right 0 0 5 11 (-67565752232302) false).map Grid.toRows)
private def box11391_12_gram21_left : Option (Grid 12) := box11391_12_gram21_leftRows.map Grid.ofRows
private theorem box11391_12_gram21_left_eq : splitChild? row11391Orientation.signs box11391_12_gram13_right 0 0 5 11 (-67565752232302) false = box11391_12_gram21_left := by decide +kernel

private def box11391_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram13_right 0 0 5 11 (-67565752232302) true).map Grid.toRows)
private def box11391_12_gram21_right : Option (Grid 12) := box11391_12_gram21_rightRows.map Grid.ofRows
private theorem box11391_12_gram21_right_eq : splitChild? row11391Orientation.signs box11391_12_gram13_right 0 0 5 11 (-67565752232302) true = box11391_12_gram21_right := by decide +kernel

private theorem box11391_12_gram22_run : box11391_12_gram21_left.bind (run row11391Orientation.signs 0 0x0) = box11391_12_gram21_left :=
  run_from_zero row11391Orientation.signs 0 box11391_12_gram21_left

private def box11391_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram21_left 0 0 5 10 (94839057151026) false).map Grid.toRows)
private def box11391_12_gram22_left : Option (Grid 12) := box11391_12_gram22_leftRows.map Grid.ofRows
private theorem box11391_12_gram22_left_eq : splitChild? row11391Orientation.signs box11391_12_gram21_left 0 0 5 10 (94839057151026) false = box11391_12_gram22_left := by decide +kernel

private def box11391_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram21_left 0 0 5 10 (94839057151026) true).map Grid.toRows)
private def box11391_12_gram22_right : Option (Grid 12) := box11391_12_gram22_rightRows.map Grid.ofRows
private theorem box11391_12_gram22_right_eq : splitChild? row11391Orientation.signs box11391_12_gram21_left 0 0 5 10 (94839057151026) true = box11391_12_gram22_right := by decide +kernel

private def box11391_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba))).map Grid.toRows)
private def box11391_12_gram23_run0 : Option (Grid 12) := box11391_12_gram23_run0Rows.map Grid.ofRows
private theorem box11391_12_gram23_run0_eq : (box11391_12_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba)) = box11391_12_gram23_run0 := by decide +kernel

private theorem box11391_12_gram23_run : box11391_12_gram22_left.bind (run row11391Orientation.signs 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba) = box11391_12_gram23_run0 :=
  box11391_12_gram23_run0_eq

def box11391_12_gram23 : Tree 12 := .close 16 0xb875875353b8b5a8b8a5b875873253a8b89682a5b8a9a2b698a6b27686a565ba
private theorem box11391_12_gram23_checked : box11391_12_gram23.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram23_run (by decide +kernel)

private def box11391_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8))).map Grid.toRows)
private def box11391_12_gram24_run0 : Option (Grid 12) := box11391_12_gram24_run0Rows.map Grid.ofRows
private theorem box11391_12_gram24_run0_eq : (box11391_12_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8)) = box11391_12_gram24_run0 := by decide +kernel

private theorem box11391_12_gram24_run : box11391_12_gram22_right.bind (run row11391Orientation.signs 5 0x98a686a5875365ba53a8) = box11391_12_gram24_run0 :=
  box11391_12_gram24_run0_eq

private def box11391_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram24_run0 0 0 5 11 (-88054547606224) false).map Grid.toRows)
private def box11391_12_gram24_left : Option (Grid 12) := box11391_12_gram24_leftRows.map Grid.ofRows
private theorem box11391_12_gram24_left_eq : splitChild? row11391Orientation.signs box11391_12_gram24_run0 0 0 5 11 (-88054547606224) false = box11391_12_gram24_left := by decide +kernel

private def box11391_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram24_run0 0 0 5 11 (-88054547606224) true).map Grid.toRows)
private def box11391_12_gram24_right : Option (Grid 12) := box11391_12_gram24_rightRows.map Grid.ofRows
private theorem box11391_12_gram24_right_eq : splitChild? row11391Orientation.signs box11391_12_gram24_run0 0 0 5 11 (-88054547606224) true = box11391_12_gram24_right := by decide +kernel

private def box11391_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram24_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875))).map Grid.toRows)
private def box11391_12_gram25_run0 : Option (Grid 12) := box11391_12_gram25_run0Rows.map Grid.ofRows
private theorem box11391_12_gram25_run0_eq : (box11391_12_gram24_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875)) = box11391_12_gram25_run0 := by decide +kernel

private theorem box11391_12_gram25_run : box11391_12_gram24_left.bind (run row11391Orientation.signs 4 0xb89686b5b8a5b875) = box11391_12_gram25_run0 :=
  box11391_12_gram25_run0_eq

def box11391_12_gram25 : Tree 12 := .close 4 0xb89686b5b8a5b875
private theorem box11391_12_gram25_checked : box11391_12_gram25.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram25_run (by decide +kernel)

private def box11391_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram24_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_12_gram26_run0 : Option (Grid 12) := box11391_12_gram26_run0Rows.map Grid.ofRows
private theorem box11391_12_gram26_run0_eq : (box11391_12_gram24_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_12_gram26_run0 := by decide +kernel

private theorem box11391_12_gram26_run : box11391_12_gram24_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_12_gram26_run0 :=
  box11391_12_gram26_run0_eq

def box11391_12_gram26 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_12_gram26_checked : box11391_12_gram26.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram26_run (by decide +kernel)

def box11391_12_gram24 : Tree 12 := .split 5 0x98a686a5875365ba53a8 5 11 (-88054547606224) box11391_12_gram25 box11391_12_gram26
private theorem box11391_12_gram24_checked : box11391_12_gram24.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram24_run box11391_12_gram24_left_eq box11391_12_gram24_right_eq box11391_12_gram25_checked box11391_12_gram26_checked

def box11391_12_gram22 : Tree 12 := .split 0 0x0 5 10 (94839057151026) box11391_12_gram23 box11391_12_gram24
private theorem box11391_12_gram22_checked : box11391_12_gram22.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram22_run box11391_12_gram22_left_eq box11391_12_gram22_right_eq box11391_12_gram23_checked box11391_12_gram24_checked

private def box11391_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba))).map Grid.toRows)
private def box11391_12_gram27_run0 : Option (Grid 12) := box11391_12_gram27_run0Rows.map Grid.ofRows
private theorem box11391_12_gram27_run0_eq : (box11391_12_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba)) = box11391_12_gram27_run0 := by decide +kernel

private theorem box11391_12_gram27_run : box11391_12_gram21_right.bind (run row11391Orientation.signs 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba) = box11391_12_gram27_run0 :=
  box11391_12_gram27_run0_eq

private def box11391_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram27_run0 0 0 5 10 (94839057151026) false).map Grid.toRows)
private def box11391_12_gram27_left : Option (Grid 12) := box11391_12_gram27_leftRows.map Grid.ofRows
private theorem box11391_12_gram27_left_eq : splitChild? row11391Orientation.signs box11391_12_gram27_run0 0 0 5 10 (94839057151026) false = box11391_12_gram27_left := by decide +kernel

private def box11391_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram27_run0 0 0 5 10 (94839057151026) true).map Grid.toRows)
private def box11391_12_gram27_right : Option (Grid 12) := box11391_12_gram27_rightRows.map Grid.ofRows
private theorem box11391_12_gram27_right_eq : splitChild? row11391Orientation.signs box11391_12_gram27_run0 0 0 5 10 (94839057151026) true = box11391_12_gram27_right := by decide +kernel

private def box11391_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram27_left.bind (run row11391Orientation.signs 32 0xa29797b6a2b692b6b276b2a572a5a78587a297ba76baa7b997b6a2b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5))).map Grid.toRows)
private def box11391_12_gram28_run0 : Option (Grid 12) := box11391_12_gram28_run0Rows.map Grid.ofRows
private theorem box11391_12_gram28_run0_eq : (box11391_12_gram27_left.bind (run row11391Orientation.signs 32 0xa29797b6a2b692b6b276b2a572a5a78587a297ba76baa7b997b6a2b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5)) = box11391_12_gram28_run0 := by decide +kernel

private def box11391_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram28_run0.bind (run row11391Orientation.signs 6 0xa29797b6a2b692b6b276b2a5))).map Grid.toRows)
private def box11391_12_gram28_run32 : Option (Grid 12) := box11391_12_gram28_run32Rows.map Grid.ofRows
private theorem box11391_12_gram28_run32_eq : (box11391_12_gram28_run0.bind (run row11391Orientation.signs 6 0xa29797b6a2b692b6b276b2a5)) = box11391_12_gram28_run32 := by decide +kernel

private theorem box11391_12_gram28_run : box11391_12_gram27_left.bind (run row11391Orientation.signs 38 0xa29797b6a2b692b6b276b2a572a5a78587a297ba76baa7b997b6a2b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5) = box11391_12_gram28_run32 :=
  run_from_eq row11391Orientation.signs 32 6 0xa29797b6a2b692b6b276b2a572a5a78587a297ba76baa7b997b6a2b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5 box11391_12_gram28_run0_eq (box11391_12_gram28_run32_eq)

def box11391_12_gram28 : Tree 12 := .close 38 0xa29797b6a2b692b6b276b2a572a5a78587a297ba76baa7b997b6a2b6b276b2a5a78597a287a2a79276b997b6a2b692b697b5b2a582a5a785a265873295ba65ba76b997b6a2b6b276a7b582a5
private theorem box11391_12_gram28_checked : box11391_12_gram28.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram28_run (by decide +kernel)

private def box11391_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram27_right.bind (run row11391Orientation.signs 29 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a26595ba65baa7b5))).map Grid.toRows)
private def box11391_12_gram29_run0 : Option (Grid 12) := box11391_12_gram29_run0Rows.map Grid.ofRows
private theorem box11391_12_gram29_run0_eq : (box11391_12_gram27_right.bind (run row11391Orientation.signs 29 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a26595ba65baa7b5)) = box11391_12_gram29_run0 := by decide +kernel

private theorem box11391_12_gram29_run : box11391_12_gram27_right.bind (run row11391Orientation.signs 29 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a26595ba65baa7b5) = box11391_12_gram29_run0 :=
  box11391_12_gram29_run0_eq

def box11391_12_gram29 : Tree 12 := .close 29 0x97b697ba76baa7b997b6a78597a287a2a79276b997b6a2b692b6b2a582a5a78587a2a79276b997b6a2b692b697b5b2a582a5a26595ba65baa7b5
private theorem box11391_12_gram29_checked : box11391_12_gram29.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram29_run (by decide +kernel)

def box11391_12_gram27 : Tree 12 := .split 11 0x76b997b6a2b6b27676b997b676b997b676b997b595ba 5 10 (94839057151026) box11391_12_gram28 box11391_12_gram29
private theorem box11391_12_gram27_checked : box11391_12_gram27.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram27_run box11391_12_gram27_left_eq box11391_12_gram27_right_eq box11391_12_gram28_checked box11391_12_gram29_checked

def box11391_12_gram21 : Tree 12 := .split 0 0x0 5 11 (-67565752232302) box11391_12_gram22 box11391_12_gram27
private theorem box11391_12_gram21_checked : box11391_12_gram21.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram21_run box11391_12_gram21_left_eq box11391_12_gram21_right_eq box11391_12_gram22_checked box11391_12_gram27_checked

def box11391_12_gram13 : Tree 12 := .split 0 0x0 5 10 (72088758595503) box11391_12_gram14 box11391_12_gram21
private theorem box11391_12_gram13_checked : box11391_12_gram13.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram13_run box11391_12_gram13_left_eq box11391_12_gram13_right_eq box11391_12_gram14_checked box11391_12_gram21_checked

def box11391_12_gram1 : Tree 12 := .split 1 0xb5a6 5 11 (-108543342980146) box11391_12_gram2 box11391_12_gram13
private theorem box11391_12_gram1_checked : box11391_12_gram1.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram1_run box11391_12_gram1_left_eq box11391_12_gram1_right_eq box11391_12_gram2_checked box11391_12_gram13_checked

private def box11391_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8))).map Grid.toRows)
private def box11391_12_gram30_run0 : Option (Grid 12) := box11391_12_gram30_run0Rows.map Grid.ofRows
private theorem box11391_12_gram30_run0_eq : (box11391_12_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8)) = box11391_12_gram30_run0 := by decide +kernel

private theorem box11391_12_gram30_run : box11391_12_gram0_right.bind (run row11391Orientation.signs 2 0x875353a8) = box11391_12_gram30_run0 :=
  box11391_12_gram30_run0_eq

private def box11391_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram30_run0 0 0 5 11 (-117589355706549) false).map Grid.toRows)
private def box11391_12_gram30_left : Option (Grid 12) := box11391_12_gram30_leftRows.map Grid.ofRows
private theorem box11391_12_gram30_left_eq : splitChild? row11391Orientation.signs box11391_12_gram30_run0 0 0 5 11 (-117589355706549) false = box11391_12_gram30_left := by decide +kernel

private def box11391_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram30_run0 0 0 5 11 (-117589355706549) true).map Grid.toRows)
private def box11391_12_gram30_right : Option (Grid 12) := box11391_12_gram30_rightRows.map Grid.ofRows
private theorem box11391_12_gram30_right_eq : splitChild? row11391Orientation.signs box11391_12_gram30_run0 0 0 5 11 (-117589355706549) true = box11391_12_gram30_right := by decide +kernel

private def box11391_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram30_left.bind (run row11391Orientation.signs 1 0xb275))).map Grid.toRows)
private def box11391_12_gram31_run0 : Option (Grid 12) := box11391_12_gram31_run0Rows.map Grid.ofRows
private theorem box11391_12_gram31_run0_eq : (box11391_12_gram30_left.bind (run row11391Orientation.signs 1 0xb275)) = box11391_12_gram31_run0 := by decide +kernel

private theorem box11391_12_gram31_run : box11391_12_gram30_left.bind (run row11391Orientation.signs 1 0xb275) = box11391_12_gram31_run0 :=
  box11391_12_gram31_run0_eq

private def box11391_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram31_run0 0 0 5 10 (163089952817594) false).map Grid.toRows)
private def box11391_12_gram31_left : Option (Grid 12) := box11391_12_gram31_leftRows.map Grid.ofRows
private theorem box11391_12_gram31_left_eq : splitChild? row11391Orientation.signs box11391_12_gram31_run0 0 0 5 10 (163089952817594) false = box11391_12_gram31_left := by decide +kernel

private def box11391_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram31_run0 0 0 5 10 (163089952817594) true).map Grid.toRows)
private def box11391_12_gram31_right : Option (Grid 12) := box11391_12_gram31_rightRows.map Grid.ofRows
private theorem box11391_12_gram31_right_eq : splitChild? row11391Orientation.signs box11391_12_gram31_run0 0 0 5 10 (163089952817594) true = box11391_12_gram31_right := by decide +kernel

private def box11391_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram31_left.bind (run row11391Orientation.signs 5 0x875365ba53a8b5a682a5))).map Grid.toRows)
private def box11391_12_gram32_run0 : Option (Grid 12) := box11391_12_gram32_run0Rows.map Grid.ofRows
private theorem box11391_12_gram32_run0_eq : (box11391_12_gram31_left.bind (run row11391Orientation.signs 5 0x875365ba53a8b5a682a5)) = box11391_12_gram32_run0 := by decide +kernel

private theorem box11391_12_gram32_run : box11391_12_gram31_left.bind (run row11391Orientation.signs 5 0x875365ba53a8b5a682a5) = box11391_12_gram32_run0 :=
  box11391_12_gram32_run0_eq

private def box11391_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram32_run0 0 0 5 11 (-162308954559397) false).map Grid.toRows)
private def box11391_12_gram32_left : Option (Grid 12) := box11391_12_gram32_leftRows.map Grid.ofRows
private theorem box11391_12_gram32_left_eq : splitChild? row11391Orientation.signs box11391_12_gram32_run0 0 0 5 11 (-162308954559397) false = box11391_12_gram32_left := by decide +kernel

private def box11391_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram32_run0 0 0 5 11 (-162308954559397) true).map Grid.toRows)
private def box11391_12_gram32_right : Option (Grid 12) := box11391_12_gram32_rightRows.map Grid.ofRows
private theorem box11391_12_gram32_right_eq : splitChild? row11391Orientation.signs box11391_12_gram32_run0 0 0 5 11 (-162308954559397) true = box11391_12_gram32_right := by decide +kernel

private def box11391_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram32_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b852))).map Grid.toRows)
private def box11391_12_gram33_run0 : Option (Grid 12) := box11391_12_gram33_run0Rows.map Grid.ofRows
private theorem box11391_12_gram33_run0_eq : (box11391_12_gram32_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b852)) = box11391_12_gram33_run0 := by decide +kernel

private theorem box11391_12_gram33_run : box11391_12_gram32_left.bind (run row11391Orientation.signs 6 0xb2a8b2a6a2b582b5b875b852) = box11391_12_gram33_run0 :=
  box11391_12_gram33_run0_eq

def box11391_12_gram33 : Tree 12 := .close 6 0xb2a8b2a6a2b582b5b875b852
private theorem box11391_12_gram33_checked : box11391_12_gram33.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram33_run (by decide +kernel)

private def box11391_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram32_right.bind (run row11391Orientation.signs 2 0x82b5b875))).map Grid.toRows)
private def box11391_12_gram34_run0 : Option (Grid 12) := box11391_12_gram34_run0Rows.map Grid.ofRows
private theorem box11391_12_gram34_run0_eq : (box11391_12_gram32_right.bind (run row11391Orientation.signs 2 0x82b5b875)) = box11391_12_gram34_run0 := by decide +kernel

private theorem box11391_12_gram34_run : box11391_12_gram32_right.bind (run row11391Orientation.signs 2 0x82b5b875) = box11391_12_gram34_run0 :=
  box11391_12_gram34_run0_eq

private def box11391_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram34_run0 0 0 5 10 (140339654262071) false).map Grid.toRows)
private def box11391_12_gram34_left : Option (Grid 12) := box11391_12_gram34_leftRows.map Grid.ofRows
private theorem box11391_12_gram34_left_eq : splitChild? row11391Orientation.signs box11391_12_gram34_run0 0 0 5 10 (140339654262071) false = box11391_12_gram34_left := by decide +kernel

private def box11391_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram34_run0 0 0 5 10 (140339654262071) true).map Grid.toRows)
private def box11391_12_gram34_right : Option (Grid 12) := box11391_12_gram34_rightRows.map Grid.ofRows
private theorem box11391_12_gram34_right_eq : splitChild? row11391Orientation.signs box11391_12_gram34_run0 0 0 5 10 (140339654262071) true = box11391_12_gram34_right := by decide +kernel

private def box11391_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5))).map Grid.toRows)
private def box11391_12_gram35_run0 : Option (Grid 12) := box11391_12_gram35_run0Rows.map Grid.ofRows
private theorem box11391_12_gram35_run0_eq : (box11391_12_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5)) = box11391_12_gram35_run0 := by decide +kernel

private theorem box11391_12_gram35_run : box11391_12_gram34_left.bind (run row11391Orientation.signs 4 0x84a998b6b8a586a5) = box11391_12_gram35_run0 :=
  box11391_12_gram35_run0_eq

def box11391_12_gram35 : Tree 12 := .close 4 0x84a998b6b8a586a5
private theorem box11391_12_gram35_checked : box11391_12_gram35.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram35_run (by decide +kernel)

private def box11391_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram34_right.bind (run row11391Orientation.signs 8 0x82718721218082baa2b8b2a682a5a285))).map Grid.toRows)
private def box11391_12_gram36_run0 : Option (Grid 12) := box11391_12_gram36_run0Rows.map Grid.ofRows
private theorem box11391_12_gram36_run0_eq : (box11391_12_gram34_right.bind (run row11391Orientation.signs 8 0x82718721218082baa2b8b2a682a5a285)) = box11391_12_gram36_run0 := by decide +kernel

private theorem box11391_12_gram36_run : box11391_12_gram34_right.bind (run row11391Orientation.signs 8 0x82718721218082baa2b8b2a682a5a285) = box11391_12_gram36_run0 :=
  box11391_12_gram36_run0_eq

def box11391_12_gram36 : Tree 12 := .close 8 0x82718721218082baa2b8b2a682a5a285
private theorem box11391_12_gram36_checked : box11391_12_gram36.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram36_run (by decide +kernel)

def box11391_12_gram34 : Tree 12 := .split 2 0x82b5b875 5 10 (140339654262071) box11391_12_gram35 box11391_12_gram36
private theorem box11391_12_gram34_checked : box11391_12_gram34.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram34_run box11391_12_gram34_left_eq box11391_12_gram34_right_eq box11391_12_gram35_checked box11391_12_gram36_checked

def box11391_12_gram32 : Tree 12 := .split 5 0x875365ba53a8b5a682a5 5 11 (-162308954559397) box11391_12_gram33 box11391_12_gram34
private theorem box11391_12_gram32_checked : box11391_12_gram32.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram32_run box11391_12_gram32_left_eq box11391_12_gram32_right_eq box11391_12_gram33_checked box11391_12_gram34_checked

private def box11391_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram31_right.bind (run row11391Orientation.signs 6 0x704174bab4a574a5a785a485))).map Grid.toRows)
private def box11391_12_gram37_run0 : Option (Grid 12) := box11391_12_gram37_run0Rows.map Grid.ofRows
private theorem box11391_12_gram37_run0_eq : (box11391_12_gram31_right.bind (run row11391Orientation.signs 6 0x704174bab4a574a5a785a485)) = box11391_12_gram37_run0 := by decide +kernel

private theorem box11391_12_gram37_run : box11391_12_gram31_right.bind (run row11391Orientation.signs 6 0x704174bab4a574a5a785a485) = box11391_12_gram37_run0 :=
  box11391_12_gram37_run0_eq

def box11391_12_gram37 : Tree 12 := .close 6 0x704174bab4a574a5a785a485
private theorem box11391_12_gram37_checked : box11391_12_gram37.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram37_run (by decide +kernel)

def box11391_12_gram31 : Tree 12 := .split 1 0xb275 5 10 (163089952817594) box11391_12_gram32 box11391_12_gram37
private theorem box11391_12_gram31_checked : box11391_12_gram31.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram31_run box11391_12_gram31_left_eq box11391_12_gram31_right_eq box11391_12_gram32_checked box11391_12_gram37_checked

private theorem box11391_12_gram38_run : box11391_12_gram30_right.bind (run row11391Orientation.signs 0 0x0) = box11391_12_gram30_right :=
  run_from_zero row11391Orientation.signs 0 box11391_12_gram30_right

private def box11391_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram30_right 0 0 5 11 (-72088758595504) false).map Grid.toRows)
private def box11391_12_gram38_left : Option (Grid 12) := box11391_12_gram38_leftRows.map Grid.ofRows
private theorem box11391_12_gram38_left_eq : splitChild? row11391Orientation.signs box11391_12_gram30_right 0 0 5 11 (-72088758595504) false = box11391_12_gram38_left := by decide +kernel

private def box11391_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram30_right 0 0 5 11 (-72088758595504) true).map Grid.toRows)
private def box11391_12_gram38_right : Option (Grid 12) := box11391_12_gram38_rightRows.map Grid.ofRows
private theorem box11391_12_gram38_right_eq : splitChild? row11391Orientation.signs box11391_12_gram30_right 0 0 5 11 (-72088758595504) true = box11391_12_gram38_right := by decide +kernel

private def box11391_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram38_left.bind (run row11391Orientation.signs 2 0xa5b965b9))).map Grid.toRows)
private def box11391_12_gram39_run0 : Option (Grid 12) := box11391_12_gram39_run0Rows.map Grid.ofRows
private theorem box11391_12_gram39_run0_eq : (box11391_12_gram38_left.bind (run row11391Orientation.signs 2 0xa5b965b9)) = box11391_12_gram39_run0 := by decide +kernel

private theorem box11391_12_gram39_run : box11391_12_gram38_left.bind (run row11391Orientation.signs 2 0xa5b965b9) = box11391_12_gram39_run0 :=
  box11391_12_gram39_run0_eq

private def box11391_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram39_run0 0 0 5 10 (151912179581108) false).map Grid.toRows)
private def box11391_12_gram39_left : Option (Grid 12) := box11391_12_gram39_leftRows.map Grid.ofRows
private theorem box11391_12_gram39_left_eq : splitChild? row11391Orientation.signs box11391_12_gram39_run0 0 0 5 10 (151912179581108) false = box11391_12_gram39_left := by decide +kernel

private def box11391_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram39_run0 0 0 5 10 (151912179581108) true).map Grid.toRows)
private def box11391_12_gram39_right : Option (Grid 12) := box11391_12_gram39_rightRows.map Grid.ofRows
private theorem box11391_12_gram39_right_eq : splitChild? row11391Orientation.signs box11391_12_gram39_run0 0 0 5 10 (151912179581108) true = box11391_12_gram39_right := by decide +kernel

private def box11391_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram39_left.bind (run row11391Orientation.signs 2 0x86a565ba))).map Grid.toRows)
private def box11391_12_gram40_run0 : Option (Grid 12) := box11391_12_gram40_run0Rows.map Grid.ofRows
private theorem box11391_12_gram40_run0_eq : (box11391_12_gram39_left.bind (run row11391Orientation.signs 2 0x86a565ba)) = box11391_12_gram40_run0 := by decide +kernel

private theorem box11391_12_gram40_run : box11391_12_gram39_left.bind (run row11391Orientation.signs 2 0x86a565ba) = box11391_12_gram40_run0 :=
  box11391_12_gram40_run0_eq

private def box11391_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram40_run0 0 0 5 11 (-94839057151027) false).map Grid.toRows)
private def box11391_12_gram40_left : Option (Grid 12) := box11391_12_gram40_leftRows.map Grid.ofRows
private theorem box11391_12_gram40_left_eq : splitChild? row11391Orientation.signs box11391_12_gram40_run0 0 0 5 11 (-94839057151027) false = box11391_12_gram40_left := by decide +kernel

private def box11391_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram40_run0 0 0 5 11 (-94839057151027) true).map Grid.toRows)
private def box11391_12_gram40_right : Option (Grid 12) := box11391_12_gram40_rightRows.map Grid.ofRows
private theorem box11391_12_gram40_right_eq : splitChild? row11391Orientation.signs box11391_12_gram40_run0 0 0 5 11 (-94839057151027) true = box11391_12_gram40_right := by decide +kernel

private def box11391_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_12_gram41_run0 : Option (Grid 12) := box11391_12_gram41_run0Rows.map Grid.ofRows
private theorem box11391_12_gram41_run0_eq : (box11391_12_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_12_gram41_run0 := by decide +kernel

private theorem box11391_12_gram41_run : box11391_12_gram40_left.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_12_gram41_run0 :=
  box11391_12_gram41_run0_eq

def box11391_12_gram41 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_12_gram41_checked : box11391_12_gram41.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram41_run (by decide +kernel)

private def box11391_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram40_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875))).map Grid.toRows)
private def box11391_12_gram42_run0 : Option (Grid 12) := box11391_12_gram42_run0Rows.map Grid.ofRows
private theorem box11391_12_gram42_run0_eq : (box11391_12_gram40_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875)) = box11391_12_gram42_run0 := by decide +kernel

private theorem box11391_12_gram42_run : box11391_12_gram40_right.bind (run row11391Orientation.signs 5 0x98b698a686b5b8a5b875) = box11391_12_gram42_run0 :=
  box11391_12_gram42_run0_eq

def box11391_12_gram42 : Tree 12 := .close 5 0x98b698a686b5b8a5b875
private theorem box11391_12_gram42_checked : box11391_12_gram42.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram42_run (by decide +kernel)

def box11391_12_gram40 : Tree 12 := .split 2 0x86a565ba 5 11 (-94839057151027) box11391_12_gram41 box11391_12_gram42
private theorem box11391_12_gram40_checked : box11391_12_gram40.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram40_run box11391_12_gram40_left_eq box11391_12_gram40_right_eq box11391_12_gram41_checked box11391_12_gram42_checked

private def box11391_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram39_right.bind (run row11391Orientation.signs 14 0x54bab4a9a5b8a4b8b5a8b4a8b896b87598a486a4875353a886a5a485))).map Grid.toRows)
private def box11391_12_gram43_run0 : Option (Grid 12) := box11391_12_gram43_run0Rows.map Grid.ofRows
private theorem box11391_12_gram43_run0_eq : (box11391_12_gram39_right.bind (run row11391Orientation.signs 14 0x54bab4a9a5b8a4b8b5a8b4a8b896b87598a486a4875353a886a5a485)) = box11391_12_gram43_run0 := by decide +kernel

private theorem box11391_12_gram43_run : box11391_12_gram39_right.bind (run row11391Orientation.signs 14 0x54bab4a9a5b8a4b8b5a8b4a8b896b87598a486a4875353a886a5a485) = box11391_12_gram43_run0 :=
  box11391_12_gram43_run0_eq

def box11391_12_gram43 : Tree 12 := .close 14 0x54bab4a9a5b8a4b8b5a8b4a8b896b87598a486a4875353a886a5a485
private theorem box11391_12_gram43_checked : box11391_12_gram43.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram43_run (by decide +kernel)

def box11391_12_gram39 : Tree 12 := .split 2 0xa5b965b9 5 10 (151912179581108) box11391_12_gram40 box11391_12_gram43
private theorem box11391_12_gram39_checked : box11391_12_gram39.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box11391_12_gram39_run box11391_12_gram39_left_eq box11391_12_gram39_right_eq box11391_12_gram40_checked box11391_12_gram43_checked

private def box11391_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram38_right.bind (run row11391Orientation.signs 28 0xa2b692b682a5b295a2b692b6b295985292b6b27682a5b29576b997b6a2b692b6b276b29576b992b6b27697b5b2958295765495ba65baa5b9))).map Grid.toRows)
private def box11391_12_gram44_run0 : Option (Grid 12) := box11391_12_gram44_run0Rows.map Grid.ofRows
private theorem box11391_12_gram44_run0_eq : (box11391_12_gram38_right.bind (run row11391Orientation.signs 28 0xa2b692b682a5b295a2b692b6b295985292b6b27682a5b29576b997b6a2b692b6b276b29576b992b6b27697b5b2958295765495ba65baa5b9)) = box11391_12_gram44_run0 := by decide +kernel

private theorem box11391_12_gram44_run : box11391_12_gram38_right.bind (run row11391Orientation.signs 28 0xa2b692b682a5b295a2b692b6b295985292b6b27682a5b29576b997b6a2b692b6b276b29576b992b6b27697b5b2958295765495ba65baa5b9) = box11391_12_gram44_run0 :=
  box11391_12_gram44_run0_eq

private def box11391_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram44_run0 0 0 5 11 (-49338460039981) false).map Grid.toRows)
private def box11391_12_gram44_left : Option (Grid 12) := box11391_12_gram44_leftRows.map Grid.ofRows
private theorem box11391_12_gram44_left_eq : splitChild? row11391Orientation.signs box11391_12_gram44_run0 0 0 5 11 (-49338460039981) false = box11391_12_gram44_left := by decide +kernel

private def box11391_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11391Orientation.signs box11391_12_gram44_run0 0 0 5 11 (-49338460039981) true).map Grid.toRows)
private def box11391_12_gram44_right : Option (Grid 12) := box11391_12_gram44_rightRows.map Grid.ofRows
private theorem box11391_12_gram44_right_eq : splitChild? row11391Orientation.signs box11391_12_gram44_run0 0 0 5 11 (-49338460039981) true = box11391_12_gram44_right := by decide +kernel

private def box11391_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram44_left.bind (run row11391Orientation.signs 6 0xa28582bab8a9b2a8b87598a2))).map Grid.toRows)
private def box11391_12_gram45_run0 : Option (Grid 12) := box11391_12_gram45_run0Rows.map Grid.ofRows
private theorem box11391_12_gram45_run0_eq : (box11391_12_gram44_left.bind (run row11391Orientation.signs 6 0xa28582bab8a9b2a8b87598a2)) = box11391_12_gram45_run0 := by decide +kernel

private theorem box11391_12_gram45_run : box11391_12_gram44_left.bind (run row11391Orientation.signs 6 0xa28582bab8a9b2a8b87598a2) = box11391_12_gram45_run0 :=
  box11391_12_gram45_run0_eq

def box11391_12_gram45 : Tree 12 := .close 6 0xa28582bab8a9b2a8b87598a2
private theorem box11391_12_gram45_checked : box11391_12_gram45.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box11391_12_gram45_run (by decide +kernel)

private def box11391_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11391_12_gram44_right.bind (run row11391Orientation.signs 27 0x728121802130321072baa7b9218797b6a2b672b6b27687a582a5b295a785817295baa7b976b9a5b997b6a2b692b6a7b597b576b5b295))).map Grid.toRows)
private def box11391_12_gram46_run0 : Option (Grid 12) := box11391_12_gram46_run0Rows.map Grid.ofRows
private theorem box11391_12_gram46_run0_eq : (box11391_12_gram44_right.bind (run row11391Orientation.signs 27 0x728121802130321072baa7b9218797b6a2b672b6b27687a582a5b295a785817295baa7b976b9a5b997b6a2b692b6a7b597b576b5b295)) = box11391_12_gram46_run0 := by decide +kernel

private theorem box11391_12_gram46_run : box11391_12_gram44_right.bind (run row11391Orientation.signs 27 0x728121802130321072baa7b9218797b6a2b672b6b27687a582a5b295a785817295baa7b976b9a5b997b6a2b692b6a7b597b576b5b295) = box11391_12_gram46_run0 :=
  box11391_12_gram46_run0_eq

def box11391_12_gram46 : Tree 12 := .close 27 0x728121802130321072baa7b9218797b6a2b672b6b27687a582a5b295a785817295baa7b976b9a5b997b6a2b692b6a7b597b576b5b295
private theorem box11391_12_gram46_checked : box11391_12_gram46.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box11391_12_gram46_run (by decide +kernel)

def box11391_12_gram44 : Tree 12 := .split 28 0xa2b692b682a5b295a2b692b6b295985292b6b27682a5b29576b997b6a2b692b6b276b29576b992b6b27697b5b2958295765495ba65baa5b9 5 11 (-49338460039981) box11391_12_gram45 box11391_12_gram46
private theorem box11391_12_gram44_checked : box11391_12_gram44.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram44_run box11391_12_gram44_left_eq box11391_12_gram44_right_eq box11391_12_gram45_checked box11391_12_gram46_checked

def box11391_12_gram38 : Tree 12 := .split 0 0x0 5 11 (-72088758595504) box11391_12_gram39 box11391_12_gram44
private theorem box11391_12_gram38_checked : box11391_12_gram38.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram38_run box11391_12_gram38_left_eq box11391_12_gram38_right_eq box11391_12_gram39_checked box11391_12_gram44_checked

def box11391_12_gram30 : Tree 12 := .split 2 0x875353a8 5 11 (-117589355706549) box11391_12_gram31 box11391_12_gram38
private theorem box11391_12_gram30_checked : box11391_12_gram30.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box11391_12_gram30_run box11391_12_gram30_left_eq box11391_12_gram30_right_eq box11391_12_gram31_checked box11391_12_gram38_checked

def box11391_12_gram0 : Tree 12 := .split 6 0x2130a3848143b37243813270 5 10 (117589355706549) box11391_12_gram1 box11391_12_gram30
private theorem box11391_12_gram0_checked : box11391_12_gram0.checkToFrom row11391Orientation.signs (fun _ => false) box11391_12_start = true :=
  Tree.checkToFrom_split_eq box11391_12_gram0_run box11391_12_gram0_left_eq box11391_12_gram0_right_eq box11391_12_gram1_checked box11391_12_gram30_checked

def box11391_12 : CoherenceTree 12 := .box box11391_12_gram0

theorem box11391_12_checked : box11391_12.withAngles row11391Pattern row11391Orientation.signs row11391Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11391Pattern) (s := row11391Orientation.signs) (cuts := row11391Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box11391_12_gram0)
    box11391_12_start_eq box11391_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
