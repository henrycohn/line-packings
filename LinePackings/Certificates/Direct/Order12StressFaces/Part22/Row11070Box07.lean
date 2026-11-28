module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11070_7_start : Option (Grid 12) := box11070_7_startRows.map Grid.ofRows
private theorem box11070_7_start_eq : (some (angleStart row11070Pattern row11070Cuts (206373934487043, 206743370393976))) = box11070_7_start := by decide +kernel

private def box11070_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_start.bind (run row11070Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box11070_7_gram0_run0 : Option (Grid 12) := box11070_7_gram0_run0Rows.map Grid.ofRows
private theorem box11070_7_gram0_run0_eq : (box11070_7_start.bind (run row11070Orientation.signs 1 0xa6b9)) = box11070_7_gram0_run0 := by decide +kernel

private theorem box11070_7_gram0_run : box11070_7_start.bind (run row11070Orientation.signs 1 0xa6b9) = box11070_7_gram0_run0 :=
  box11070_7_gram0_run0_eq

private def box11070_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram0_run0 0 0 4 5 (113944985933378) false).map Grid.toRows)
private def box11070_7_gram0_left : Option (Grid 12) := box11070_7_gram0_leftRows.map Grid.ofRows
private theorem box11070_7_gram0_left_eq : splitChild? row11070Orientation.signs box11070_7_gram0_run0 0 0 4 5 (113944985933378) false = box11070_7_gram0_left := by decide +kernel

private def box11070_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram0_run0 0 0 4 5 (113944985933378) true).map Grid.toRows)
private def box11070_7_gram0_right : Option (Grid 12) := box11070_7_gram0_rightRows.map Grid.ofRows
private theorem box11070_7_gram0_right_eq : splitChild? row11070Orientation.signs box11070_7_gram0_run0 0 0 4 5 (113944985933378) true = box11070_7_gram0_right := by decide +kernel

private theorem box11070_7_gram1_run : box11070_7_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_7_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_7_gram0_left

private def box11070_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram0_left 0 0 6 10 (-126379104998198) false).map Grid.toRows)
private def box11070_7_gram1_left : Option (Grid 12) := box11070_7_gram1_leftRows.map Grid.ofRows
private theorem box11070_7_gram1_left_eq : splitChild? row11070Orientation.signs box11070_7_gram0_left 0 0 6 10 (-126379104998198) false = box11070_7_gram1_left := by decide +kernel

private def box11070_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram0_left 0 0 6 10 (-126379104998198) true).map Grid.toRows)
private def box11070_7_gram1_right : Option (Grid 12) := box11070_7_gram1_rightRows.map Grid.ofRows
private theorem box11070_7_gram1_right_eq : splitChild? row11070Orientation.signs box11070_7_gram0_left 0 0 6 10 (-126379104998198) true = box11070_7_gram1_right := by decide +kernel

private theorem box11070_7_gram2_run : box11070_7_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_7_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_7_gram1_left

private def box11070_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram1_left 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box11070_7_gram2_left : Option (Grid 12) := box11070_7_gram2_leftRows.map Grid.ofRows
private theorem box11070_7_gram2_left_eq : splitChild? row11070Orientation.signs box11070_7_gram1_left 0 0 4 5 (67545793703079) false = box11070_7_gram2_left := by decide +kernel

private def box11070_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram1_left 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box11070_7_gram2_right : Option (Grid 12) := box11070_7_gram2_rightRows.map Grid.ofRows
private theorem box11070_7_gram2_right_eq : splitChild? row11070Orientation.signs box11070_7_gram1_left 0 0 4 5 (67545793703079) true = box11070_7_gram2_right := by decide +kernel

private theorem box11070_7_gram3_run : box11070_7_gram2_left.bind (run row11070Orientation.signs 0 0x0) = box11070_7_gram2_left :=
  run_from_zero row11070Orientation.signs 0 box11070_7_gram2_left

private def box11070_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram2_left 0 0 6 10 (-166561237696087) false).map Grid.toRows)
private def box11070_7_gram3_left : Option (Grid 12) := box11070_7_gram3_leftRows.map Grid.ofRows
private theorem box11070_7_gram3_left_eq : splitChild? row11070Orientation.signs box11070_7_gram2_left 0 0 6 10 (-166561237696087) false = box11070_7_gram3_left := by decide +kernel

private def box11070_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram2_left 0 0 6 10 (-166561237696087) true).map Grid.toRows)
private def box11070_7_gram3_right : Option (Grid 12) := box11070_7_gram3_rightRows.map Grid.ofRows
private theorem box11070_7_gram3_right_eq : splitChild? row11070Orientation.signs box11070_7_gram2_left 0 0 6 10 (-166561237696087) true = box11070_7_gram3_right := by decide +kernel

private def box11070_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_7_gram4_run0 : Option (Grid 12) := box11070_7_gram4_run0Rows.map Grid.ofRows
private theorem box11070_7_gram4_run0_eq : (box11070_7_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264)) = box11070_7_gram4_run0 := by decide +kernel

private theorem box11070_7_gram4_run : box11070_7_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264) = box11070_7_gram4_run0 :=
  box11070_7_gram4_run0_eq

def box11070_7_gram4 : Tree 12 := .close 6 0x869484a2849686a582a5a264
private theorem box11070_7_gram4_checked : box11070_7_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram4_run (by decide +kernel)

private def box11070_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram3_right.bind (run row11070Orientation.signs 5 0x82a5869484a9a296a964))).map Grid.toRows)
private def box11070_7_gram5_run0 : Option (Grid 12) := box11070_7_gram5_run0Rows.map Grid.ofRows
private theorem box11070_7_gram5_run0_eq : (box11070_7_gram3_right.bind (run row11070Orientation.signs 5 0x82a5869484a9a296a964)) = box11070_7_gram5_run0 := by decide +kernel

private theorem box11070_7_gram5_run : box11070_7_gram3_right.bind (run row11070Orientation.signs 5 0x82a5869484a9a296a964) = box11070_7_gram5_run0 :=
  box11070_7_gram5_run0_eq

private def box11070_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram5_run0 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box11070_7_gram5_left : Option (Grid 12) := box11070_7_gram5_leftRows.map Grid.ofRows
private theorem box11070_7_gram5_left_eq : splitChild? row11070Orientation.signs box11070_7_gram5_run0 0 0 4 5 (44346197587929) false = box11070_7_gram5_left := by decide +kernel

private def box11070_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram5_run0 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box11070_7_gram5_right : Option (Grid 12) := box11070_7_gram5_rightRows.map Grid.ofRows
private theorem box11070_7_gram5_right_eq : splitChild? row11070Orientation.signs box11070_7_gram5_run0 0 0 4 5 (44346197587929) true = box11070_7_gram5_right := by decide +kernel

private def box11070_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram5_left.bind (run row11070Orientation.signs 4 0x9785956487a265a4))).map Grid.toRows)
private def box11070_7_gram6_run0 : Option (Grid 12) := box11070_7_gram6_run0Rows.map Grid.ofRows
private theorem box11070_7_gram6_run0_eq : (box11070_7_gram5_left.bind (run row11070Orientation.signs 4 0x9785956487a265a4)) = box11070_7_gram6_run0 := by decide +kernel

private theorem box11070_7_gram6_run : box11070_7_gram5_left.bind (run row11070Orientation.signs 4 0x9785956487a265a4) = box11070_7_gram6_run0 :=
  box11070_7_gram6_run0_eq

private def box11070_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram6_run0 0 0 6 10 (-146470171347143) false).map Grid.toRows)
private def box11070_7_gram6_left : Option (Grid 12) := box11070_7_gram6_leftRows.map Grid.ofRows
private theorem box11070_7_gram6_left_eq : splitChild? row11070Orientation.signs box11070_7_gram6_run0 0 0 6 10 (-146470171347143) false = box11070_7_gram6_left := by decide +kernel

private def box11070_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram6_run0 0 0 6 10 (-146470171347143) true).map Grid.toRows)
private def box11070_7_gram6_right : Option (Grid 12) := box11070_7_gram6_rightRows.map Grid.ofRows
private theorem box11070_7_gram6_right_eq : splitChild? row11070Orientation.signs box11070_7_gram6_run0 0 0 6 10 (-146470171347143) true = box11070_7_gram6_right := by decide +kernel

private def box11070_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram6_left.bind (run row11070Orientation.signs 13 0x9785874297ba95ba74bab4a9b9a6b4a6849686a5a7657465a964))).map Grid.toRows)
private def box11070_7_gram7_run0 : Option (Grid 12) := box11070_7_gram7_run0Rows.map Grid.ofRows
private theorem box11070_7_gram7_run0_eq : (box11070_7_gram6_left.bind (run row11070Orientation.signs 13 0x9785874297ba95ba74bab4a9b9a6b4a6849686a5a7657465a964)) = box11070_7_gram7_run0 := by decide +kernel

private theorem box11070_7_gram7_run : box11070_7_gram6_left.bind (run row11070Orientation.signs 13 0x9785874297ba95ba74bab4a9b9a6b4a6849686a5a7657465a964) = box11070_7_gram7_run0 :=
  box11070_7_gram7_run0_eq

def box11070_7_gram7 : Tree 12 := .close 13 0x9785874297ba95ba74bab4a9b9a6b4a6849686a5a7657465a964
private theorem box11070_7_gram7_checked : box11070_7_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram7_run (by decide +kernel)

private def box11070_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram6_right.bind (run row11070Orientation.signs 17 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a765a964))).map Grid.toRows)
private def box11070_7_gram8_run0 : Option (Grid 12) := box11070_7_gram8_run0Rows.map Grid.ofRows
private theorem box11070_7_gram8_run0_eq : (box11070_7_gram6_right.bind (run row11070Orientation.signs 17 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a765a964)) = box11070_7_gram8_run0 := by decide +kernel

private theorem box11070_7_gram8_run : box11070_7_gram6_right.bind (run row11070Orientation.signs 17 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a765a964) = box11070_7_gram8_run0 :=
  box11070_7_gram8_run0_eq

def box11070_7_gram8 : Tree 12 := .close 17 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a765a964
private theorem box11070_7_gram8_checked : box11070_7_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram8_run (by decide +kernel)

def box11070_7_gram6 : Tree 12 := .split 4 0x9785956487a265a4 6 10 (-146470171347143) box11070_7_gram7 box11070_7_gram8
private theorem box11070_7_gram6_checked : box11070_7_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram6_run box11070_7_gram6_left_eq box11070_7_gram6_right_eq box11070_7_gram7_checked box11070_7_gram8_checked

private def box11070_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram5_right.bind (run row11070Orientation.signs 6 0x975487a274a5a76565a4a254))).map Grid.toRows)
private def box11070_7_gram9_run0 : Option (Grid 12) := box11070_7_gram9_run0Rows.map Grid.ofRows
private theorem box11070_7_gram9_run0_eq : (box11070_7_gram5_right.bind (run row11070Orientation.signs 6 0x975487a274a5a76565a4a254)) = box11070_7_gram9_run0 := by decide +kernel

private theorem box11070_7_gram9_run : box11070_7_gram5_right.bind (run row11070Orientation.signs 6 0x975487a274a5a76565a4a254) = box11070_7_gram9_run0 :=
  box11070_7_gram9_run0_eq

private def box11070_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram9_run0 0 0 6 10 (-146470171347143) false).map Grid.toRows)
private def box11070_7_gram9_left : Option (Grid 12) := box11070_7_gram9_leftRows.map Grid.ofRows
private theorem box11070_7_gram9_left_eq : splitChild? row11070Orientation.signs box11070_7_gram9_run0 0 0 6 10 (-146470171347143) false = box11070_7_gram9_left := by decide +kernel

private def box11070_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram9_run0 0 0 6 10 (-146470171347143) true).map Grid.toRows)
private def box11070_7_gram9_right : Option (Grid 12) := box11070_7_gram9_rightRows.map Grid.ofRows
private theorem box11070_7_gram9_right_eq : splitChild? row11070Orientation.signs box11070_7_gram9_run0 0 0 6 10 (-146470171347143) true = box11070_7_gram9_right := by decide +kernel

private def box11070_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram9_left.bind (run row11070Orientation.signs 7 0x9785956497bab9a6a76565a4a964))).map Grid.toRows)
private def box11070_7_gram10_run0 : Option (Grid 12) := box11070_7_gram10_run0Rows.map Grid.ofRows
private theorem box11070_7_gram10_run0_eq : (box11070_7_gram9_left.bind (run row11070Orientation.signs 7 0x9785956497bab9a6a76565a4a964)) = box11070_7_gram10_run0 := by decide +kernel

private theorem box11070_7_gram10_run : box11070_7_gram9_left.bind (run row11070Orientation.signs 7 0x9785956497bab9a6a76565a4a964) = box11070_7_gram10_run0 :=
  box11070_7_gram10_run0_eq

def box11070_7_gram10 : Tree 12 := .close 7 0x9785956497bab9a6a76565a4a964
private theorem box11070_7_gram10_checked : box11070_7_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram10_run (by decide +kernel)

private def box11070_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram9_right.bind (run row11070Orientation.signs 17 0xa897a7b6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964))).map Grid.toRows)
private def box11070_7_gram11_run0 : Option (Grid 12) := box11070_7_gram11_run0Rows.map Grid.ofRows
private theorem box11070_7_gram11_run0_eq : (box11070_7_gram9_right.bind (run row11070Orientation.signs 17 0xa897a7b6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964)) = box11070_7_gram11_run0 := by decide +kernel

private theorem box11070_7_gram11_run : box11070_7_gram9_right.bind (run row11070Orientation.signs 17 0xa897a7b6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964) = box11070_7_gram11_run0 :=
  box11070_7_gram11_run0_eq

def box11070_7_gram11 : Tree 12 := .close 17 0xa897a7b6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964
private theorem box11070_7_gram11_checked : box11070_7_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram11_run (by decide +kernel)

def box11070_7_gram9 : Tree 12 := .split 6 0x975487a274a5a76565a4a254 6 10 (-146470171347143) box11070_7_gram10 box11070_7_gram11
private theorem box11070_7_gram9_checked : box11070_7_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram9_run box11070_7_gram9_left_eq box11070_7_gram9_right_eq box11070_7_gram10_checked box11070_7_gram11_checked

def box11070_7_gram5 : Tree 12 := .split 5 0x82a5869484a9a296a964 4 5 (44346197587929) box11070_7_gram6 box11070_7_gram9
private theorem box11070_7_gram5_checked : box11070_7_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram5_run box11070_7_gram5_left_eq box11070_7_gram5_right_eq box11070_7_gram6_checked box11070_7_gram9_checked

def box11070_7_gram3 : Tree 12 := .split 0 0x0 6 10 (-166561237696087) box11070_7_gram4 box11070_7_gram5
private theorem box11070_7_gram3_checked : box11070_7_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram3_run box11070_7_gram3_left_eq box11070_7_gram3_right_eq box11070_7_gram4_checked box11070_7_gram5_checked

private def box11070_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram2_right.bind (run row11070Orientation.signs 10 0x21303210402121303210217474a5a76565a47452))).map Grid.toRows)
private def box11070_7_gram12_run0 : Option (Grid 12) := box11070_7_gram12_run0Rows.map Grid.ofRows
private theorem box11070_7_gram12_run0_eq : (box11070_7_gram2_right.bind (run row11070Orientation.signs 10 0x21303210402121303210217474a5a76565a47452)) = box11070_7_gram12_run0 := by decide +kernel

private theorem box11070_7_gram12_run : box11070_7_gram2_right.bind (run row11070Orientation.signs 10 0x21303210402121303210217474a5a76565a47452) = box11070_7_gram12_run0 :=
  box11070_7_gram12_run0_eq

private def box11070_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram12_run0 0 0 6 10 (-166561237696087) false).map Grid.toRows)
private def box11070_7_gram12_left : Option (Grid 12) := box11070_7_gram12_leftRows.map Grid.ofRows
private theorem box11070_7_gram12_left_eq : splitChild? row11070Orientation.signs box11070_7_gram12_run0 0 0 6 10 (-166561237696087) false = box11070_7_gram12_left := by decide +kernel

private def box11070_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram12_run0 0 0 6 10 (-166561237696087) true).map Grid.toRows)
private def box11070_7_gram12_right : Option (Grid 12) := box11070_7_gram12_rightRows.map Grid.ofRows
private theorem box11070_7_gram12_right_eq : splitChild? row11070Orientation.signs box11070_7_gram12_run0 0 0 6 10 (-166561237696087) true = box11070_7_gram12_right := by decide +kernel

private def box11070_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram12_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_7_gram13_run0 : Option (Grid 12) := box11070_7_gram13_run0Rows.map Grid.ofRows
private theorem box11070_7_gram13_run0_eq : (box11070_7_gram12_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264)) = box11070_7_gram13_run0 := by decide +kernel

private theorem box11070_7_gram13_run : box11070_7_gram12_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264) = box11070_7_gram13_run0 :=
  box11070_7_gram13_run0_eq

def box11070_7_gram13 : Tree 12 := .close 6 0x869484a2849686a582a5a264
private theorem box11070_7_gram13_checked : box11070_7_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram13_run (by decide +kernel)

private def box11070_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram12_right.bind (run row11070Orientation.signs 2 0x84a9a964))).map Grid.toRows)
private def box11070_7_gram14_run0 : Option (Grid 12) := box11070_7_gram14_run0Rows.map Grid.ofRows
private theorem box11070_7_gram14_run0_eq : (box11070_7_gram12_right.bind (run row11070Orientation.signs 2 0x84a9a964)) = box11070_7_gram14_run0 := by decide +kernel

private theorem box11070_7_gram14_run : box11070_7_gram12_right.bind (run row11070Orientation.signs 2 0x84a9a964) = box11070_7_gram14_run0 :=
  box11070_7_gram14_run0_eq

private def box11070_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram14_run0 0 0 4 5 (90745389818228) false).map Grid.toRows)
private def box11070_7_gram14_left : Option (Grid 12) := box11070_7_gram14_leftRows.map Grid.ofRows
private theorem box11070_7_gram14_left_eq : splitChild? row11070Orientation.signs box11070_7_gram14_run0 0 0 4 5 (90745389818228) false = box11070_7_gram14_left := by decide +kernel

private def box11070_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram14_run0 0 0 4 5 (90745389818228) true).map Grid.toRows)
private def box11070_7_gram14_right : Option (Grid 12) := box11070_7_gram14_rightRows.map Grid.ofRows
private theorem box11070_7_gram14_right_eq : splitChild? row11070Orientation.signs box11070_7_gram14_run0 0 0 4 5 (90745389818228) true = box11070_7_gram14_right := by decide +kernel

private def box11070_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram14_left.bind (run row11070Orientation.signs 26 0x61a7a7b6768565747654a154a742514274328761432121304310321086a974a58694217484a2a75274a582a5a76565a47654a254))).map Grid.toRows)
private def box11070_7_gram15_run0 : Option (Grid 12) := box11070_7_gram15_run0Rows.map Grid.ofRows
private theorem box11070_7_gram15_run0_eq : (box11070_7_gram14_left.bind (run row11070Orientation.signs 26 0x61a7a7b6768565747654a154a742514274328761432121304310321086a974a58694217484a2a75274a582a5a76565a47654a254)) = box11070_7_gram15_run0 := by decide +kernel

private theorem box11070_7_gram15_run : box11070_7_gram14_left.bind (run row11070Orientation.signs 26 0x61a7a7b6768565747654a154a742514274328761432121304310321086a974a58694217484a2a75274a582a5a76565a47654a254) = box11070_7_gram15_run0 :=
  box11070_7_gram15_run0_eq

def box11070_7_gram15 : Tree 12 := .close 26 0x61a7a7b6768565747654a154a742514274328761432121304310321086a974a58694217484a2a75274a582a5a76565a47654a254
private theorem box11070_7_gram15_checked : box11070_7_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram15_run (by decide +kernel)

private def box11070_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram14_right.bind (run row11070Orientation.signs 18 0x857676858675876586946574765484a28452874274a582a542a58475a7647654a2547452))).map Grid.toRows)
private def box11070_7_gram16_run0 : Option (Grid 12) := box11070_7_gram16_run0Rows.map Grid.ofRows
private theorem box11070_7_gram16_run0_eq : (box11070_7_gram14_right.bind (run row11070Orientation.signs 18 0x857676858675876586946574765484a28452874274a582a542a58475a7647654a2547452)) = box11070_7_gram16_run0 := by decide +kernel

private theorem box11070_7_gram16_run : box11070_7_gram14_right.bind (run row11070Orientation.signs 18 0x857676858675876586946574765484a28452874274a582a542a58475a7647654a2547452) = box11070_7_gram16_run0 :=
  box11070_7_gram16_run0_eq

def box11070_7_gram16 : Tree 12 := .close 18 0x857676858675876586946574765484a28452874274a582a542a58475a7647654a2547452
private theorem box11070_7_gram16_checked : box11070_7_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram16_run (by decide +kernel)

def box11070_7_gram14 : Tree 12 := .split 2 0x84a9a964 4 5 (90745389818228) box11070_7_gram15 box11070_7_gram16
private theorem box11070_7_gram14_checked : box11070_7_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram14_run box11070_7_gram14_left_eq box11070_7_gram14_right_eq box11070_7_gram15_checked box11070_7_gram16_checked

def box11070_7_gram12 : Tree 12 := .split 10 0x21303210402121303210217474a5a76565a47452 6 10 (-166561237696087) box11070_7_gram13 box11070_7_gram14
private theorem box11070_7_gram12_checked : box11070_7_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram12_run box11070_7_gram12_left_eq box11070_7_gram12_right_eq box11070_7_gram13_checked box11070_7_gram14_checked

def box11070_7_gram2 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box11070_7_gram3 box11070_7_gram12
private theorem box11070_7_gram2_checked : box11070_7_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram2_run box11070_7_gram2_left_eq box11070_7_gram2_right_eq box11070_7_gram3_checked box11070_7_gram12_checked

private theorem box11070_7_gram17_run : box11070_7_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_7_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_7_gram1_right

private def box11070_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram1_right 0 0 4 5 (67545793703079) false).map Grid.toRows)
private def box11070_7_gram17_left : Option (Grid 12) := box11070_7_gram17_leftRows.map Grid.ofRows
private theorem box11070_7_gram17_left_eq : splitChild? row11070Orientation.signs box11070_7_gram1_right 0 0 4 5 (67545793703079) false = box11070_7_gram17_left := by decide +kernel

private def box11070_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram1_right 0 0 4 5 (67545793703079) true).map Grid.toRows)
private def box11070_7_gram17_right : Option (Grid 12) := box11070_7_gram17_rightRows.map Grid.ofRows
private theorem box11070_7_gram17_right_eq : splitChild? row11070Orientation.signs box11070_7_gram1_right 0 0 4 5 (67545793703079) true = box11070_7_gram17_right := by decide +kernel

private def box11070_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_7_gram18_run0 : Option (Grid 12) := box11070_7_gram18_run0Rows.map Grid.ofRows
private theorem box11070_7_gram18_run0_eq : (box11070_7_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_7_gram18_run0 := by decide +kernel

private theorem box11070_7_gram18_run : box11070_7_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_7_gram18_run0 :=
  box11070_7_gram18_run0_eq

private def box11070_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram18_run0 0 0 6 10 (-86196972300309) false).map Grid.toRows)
private def box11070_7_gram18_left : Option (Grid 12) := box11070_7_gram18_leftRows.map Grid.ofRows
private theorem box11070_7_gram18_left_eq : splitChild? row11070Orientation.signs box11070_7_gram18_run0 0 0 6 10 (-86196972300309) false = box11070_7_gram18_left := by decide +kernel

private def box11070_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram18_run0 0 0 6 10 (-86196972300309) true).map Grid.toRows)
private def box11070_7_gram18_right : Option (Grid 12) := box11070_7_gram18_rightRows.map Grid.ofRows
private theorem box11070_7_gram18_right_eq : splitChild? row11070Orientation.signs box11070_7_gram18_run0 0 0 6 10 (-86196972300309) true = box11070_7_gram18_right := by decide +kernel

private def box11070_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram18_left.bind (run row11070Orientation.signs 17 0xb486b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964))).map Grid.toRows)
private def box11070_7_gram19_run0 : Option (Grid 12) := box11070_7_gram19_run0Rows.map Grid.ofRows
private theorem box11070_7_gram19_run0_eq : (box11070_7_gram18_left.bind (run row11070Orientation.signs 17 0xb486b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964)) = box11070_7_gram19_run0 := by decide +kernel

private theorem box11070_7_gram19_run : box11070_7_gram18_left.bind (run row11070Orientation.signs 17 0xb486b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964) = box11070_7_gram19_run0 :=
  box11070_7_gram19_run0_eq

private def box11070_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram19_run0 0 0 4 5 (44346197587929) false).map Grid.toRows)
private def box11070_7_gram19_left : Option (Grid 12) := box11070_7_gram19_leftRows.map Grid.ofRows
private theorem box11070_7_gram19_left_eq : splitChild? row11070Orientation.signs box11070_7_gram19_run0 0 0 4 5 (44346197587929) false = box11070_7_gram19_left := by decide +kernel

private def box11070_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram19_run0 0 0 4 5 (44346197587929) true).map Grid.toRows)
private def box11070_7_gram19_right : Option (Grid 12) := box11070_7_gram19_rightRows.map Grid.ofRows
private theorem box11070_7_gram19_right_eq : splitChild? row11070Orientation.signs box11070_7_gram19_run0 0 0 4 5 (44346197587929) true = box11070_7_gram19_right := by decide +kernel

private def box11070_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram19_left.bind (run row11070Orientation.signs 19 0x82b9b9a892a882b7a8b6b286b2767685b875b5a4875474828742b48674a5b875b5a4a2548254))).map Grid.toRows)
private def box11070_7_gram20_run0 : Option (Grid 12) := box11070_7_gram20_run0Rows.map Grid.ofRows
private theorem box11070_7_gram20_run0_eq : (box11070_7_gram19_left.bind (run row11070Orientation.signs 19 0x82b9b9a892a882b7a8b6b286b2767685b875b5a4875474828742b48674a5b875b5a4a2548254)) = box11070_7_gram20_run0 := by decide +kernel

private theorem box11070_7_gram20_run : box11070_7_gram19_left.bind (run row11070Orientation.signs 19 0x82b9b9a892a882b7a8b6b286b2767685b875b5a4875474828742b48674a5b875b5a4a2548254) = box11070_7_gram20_run0 :=
  box11070_7_gram20_run0_eq

def box11070_7_gram20 : Tree 12 := .close 19 0x82b9b9a892a882b7a8b6b286b2767685b875b5a4875474828742b48674a5b875b5a4a2548254
private theorem box11070_7_gram20_checked : box11070_7_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram20_run (by decide +kernel)

private def box11070_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram19_right.bind (run row11070Orientation.signs 2 0xb875b5a4))).map Grid.toRows)
private def box11070_7_gram21_run0 : Option (Grid 12) := box11070_7_gram21_run0Rows.map Grid.ofRows
private theorem box11070_7_gram21_run0_eq : (box11070_7_gram19_right.bind (run row11070Orientation.signs 2 0xb875b5a4)) = box11070_7_gram21_run0 := by decide +kernel

private theorem box11070_7_gram21_run : box11070_7_gram19_right.bind (run row11070Orientation.signs 2 0xb875b5a4) = box11070_7_gram21_run0 :=
  box11070_7_gram21_run0_eq

def box11070_7_gram21 : Tree 12 := .close 2 0xb875b5a4
private theorem box11070_7_gram21_checked : box11070_7_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram21_run (by decide +kernel)

def box11070_7_gram19 : Tree 12 := .split 17 0xb486b875b5a8b8758742b5a874658265b8a965a8b896849686a9869484a9b4a6a964 4 5 (44346197587929) box11070_7_gram20 box11070_7_gram21
private theorem box11070_7_gram19_checked : box11070_7_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram19_run box11070_7_gram19_left_eq box11070_7_gram19_right_eq box11070_7_gram20_checked box11070_7_gram21_checked

private def box11070_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram18_right.bind (run row11070Orientation.signs 32 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1a6b9b8a9b5a8b4a68496a2969286b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b8a6b4a681a6b896b8a5b5a4a964a6b986a9b9a6b4a665a4a964a164))).map Grid.toRows)
private def box11070_7_gram22_run0 : Option (Grid 12) := box11070_7_gram22_run0Rows.map Grid.ofRows
private theorem box11070_7_gram22_run0_eq : (box11070_7_gram18_right.bind (run row11070Orientation.signs 32 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1a6b9b8a9b5a8b4a68496a2969286b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b8a6b4a681a6b896b8a5b5a4a964a6b986a9b9a6b4a665a4a964a164)) = box11070_7_gram22_run0 := by decide +kernel

private def box11070_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram22_run0.bind (run row11070Orientation.signs 22 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1))).map Grid.toRows)
private def box11070_7_gram22_run32 : Option (Grid 12) := box11070_7_gram22_run32Rows.map Grid.ofRows
private theorem box11070_7_gram22_run32_eq : (box11070_7_gram22_run0.bind (run row11070Orientation.signs 22 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1)) = box11070_7_gram22_run32 := by decide +kernel

private theorem box11070_7_gram22_run : box11070_7_gram18_right.bind (run row11070Orientation.signs 54 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1a6b9b8a9b5a8b4a68496a2969286b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b8a6b4a681a6b896b8a5b5a4a964a6b986a9b9a6b4a665a4a964a164) = box11070_7_gram22_run32 :=
  run_from_eq row11070Orientation.signs 32 22 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1a6b9b8a9b5a8b4a68496a2969286b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b8a6b4a681a6b896b8a5b5a4a964a6b986a9b9a6b4a665a4a964a164 box11070_7_gram22_run0_eq (box11070_7_gram22_run32_eq)

def box11070_7_gram22 : Tree 12 := .close 54 0xb298b2869286b27682a5b875b5a48264a25487ba84ba54baa8b9b8a986a9a9b8b9a8b5a8b875a7b2874274b1a6b9b8a9b5a8b4a68496a2969286b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b8a6b4a681a6b896b8a5b5a4a964a6b986a9b9a6b4a665a4a964a164
private theorem box11070_7_gram22_checked : box11070_7_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram22_run (by decide +kernel)

def box11070_7_gram18 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-86196972300309) box11070_7_gram19 box11070_7_gram22
private theorem box11070_7_gram18_checked : box11070_7_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram18_run box11070_7_gram18_left_eq box11070_7_gram18_right_eq box11070_7_gram19_checked box11070_7_gram22_checked

private def box11070_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram17_right.bind (run row11070Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11070_7_gram23_run0 : Option (Grid 12) := box11070_7_gram23_run0Rows.map Grid.ofRows
private theorem box11070_7_gram23_run0_eq : (box11070_7_gram17_right.bind (run row11070Orientation.signs 1 0x74a5)) = box11070_7_gram23_run0 := by decide +kernel

private theorem box11070_7_gram23_run : box11070_7_gram17_right.bind (run row11070Orientation.signs 1 0x74a5) = box11070_7_gram23_run0 :=
  box11070_7_gram23_run0_eq

private def box11070_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram23_run0 0 0 6 10 (-86196972300309) false).map Grid.toRows)
private def box11070_7_gram23_left : Option (Grid 12) := box11070_7_gram23_leftRows.map Grid.ofRows
private theorem box11070_7_gram23_left_eq : splitChild? row11070Orientation.signs box11070_7_gram23_run0 0 0 6 10 (-86196972300309) false = box11070_7_gram23_left := by decide +kernel

private def box11070_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_7_gram23_run0 0 0 6 10 (-86196972300309) true).map Grid.toRows)
private def box11070_7_gram23_right : Option (Grid 12) := box11070_7_gram23_rightRows.map Grid.ofRows
private theorem box11070_7_gram23_right_eq : splitChild? row11070Orientation.signs box11070_7_gram23_run0 0 0 6 10 (-86196972300309) true = box11070_7_gram23_right := by decide +kernel

private def box11070_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram23_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964))).map Grid.toRows)
private def box11070_7_gram24_run0 : Option (Grid 12) := box11070_7_gram24_run0Rows.map Grid.ofRows
private theorem box11070_7_gram24_run0_eq : (box11070_7_gram23_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964)) = box11070_7_gram24_run0 := by decide +kernel

private theorem box11070_7_gram24_run : box11070_7_gram23_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964) = box11070_7_gram24_run0 :=
  box11070_7_gram24_run0_eq

def box11070_7_gram24 : Tree 12 := .close 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964
private theorem box11070_7_gram24_checked : box11070_7_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box11070_7_gram24_run (by decide +kernel)

private def box11070_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram23_right.bind (run row11070Orientation.signs 8 0xb9a8a8b6b896b8a5b5a486a9b4a6a964))).map Grid.toRows)
private def box11070_7_gram25_run0 : Option (Grid 12) := box11070_7_gram25_run0Rows.map Grid.ofRows
private theorem box11070_7_gram25_run0_eq : (box11070_7_gram23_right.bind (run row11070Orientation.signs 8 0xb9a8a8b6b896b8a5b5a486a9b4a6a964)) = box11070_7_gram25_run0 := by decide +kernel

private theorem box11070_7_gram25_run : box11070_7_gram23_right.bind (run row11070Orientation.signs 8 0xb9a8a8b6b896b8a5b5a486a9b4a6a964) = box11070_7_gram25_run0 :=
  box11070_7_gram25_run0_eq

def box11070_7_gram25 : Tree 12 := .close 8 0xb9a8a8b6b896b8a5b5a486a9b4a6a964
private theorem box11070_7_gram25_checked : box11070_7_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram25_run (by decide +kernel)

def box11070_7_gram23 : Tree 12 := .split 1 0x74a5 6 10 (-86196972300309) box11070_7_gram24 box11070_7_gram25
private theorem box11070_7_gram23_checked : box11070_7_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram23_run box11070_7_gram23_left_eq box11070_7_gram23_right_eq box11070_7_gram24_checked box11070_7_gram25_checked

def box11070_7_gram17 : Tree 12 := .split 0 0x0 4 5 (67545793703079) box11070_7_gram18 box11070_7_gram23
private theorem box11070_7_gram17_checked : box11070_7_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_7_gram17_run box11070_7_gram17_left_eq box11070_7_gram17_right_eq box11070_7_gram18_checked box11070_7_gram23_checked

def box11070_7_gram1 : Tree 12 := .split 0 0x0 6 10 (-126379104998198) box11070_7_gram2 box11070_7_gram17
private theorem box11070_7_gram1_checked : box11070_7_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_7_gram1_run box11070_7_gram1_left_eq box11070_7_gram1_right_eq box11070_7_gram2_checked box11070_7_gram17_checked

private def box11070_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_7_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_7_gram26_run0 : Option (Grid 12) := box11070_7_gram26_run0Rows.map Grid.ofRows
private theorem box11070_7_gram26_run0_eq : (box11070_7_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_7_gram26_run0 := by decide +kernel

private theorem box11070_7_gram26_run : box11070_7_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_7_gram26_run0 :=
  box11070_7_gram26_run0_eq

def box11070_7_gram26 : Tree 12 := .close 1 0x42a5
private theorem box11070_7_gram26_checked : box11070_7_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_7_gram26_run (by decide +kernel)

def box11070_7_gram0 : Tree 12 := .split 1 0xa6b9 4 5 (113944985933378) box11070_7_gram1 box11070_7_gram26
private theorem box11070_7_gram0_checked : box11070_7_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_7_start = true :=
  Tree.checkToFrom_split_eq box11070_7_gram0_run box11070_7_gram0_left_eq box11070_7_gram0_right_eq box11070_7_gram1_checked box11070_7_gram26_checked

def box11070_7 : CoherenceTree 12 := .box box11070_7_gram0

theorem box11070_7_checked : box11070_7.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11070_7_gram0)
    box11070_7_start_eq box11070_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
