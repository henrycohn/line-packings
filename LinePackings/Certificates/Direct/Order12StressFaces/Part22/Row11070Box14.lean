module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box11070_14_start : Option (Grid 12) := box11070_14_startRows.map Grid.ofRows
private theorem box11070_14_start_eq : (some (angleStart row11070Pattern row11070Cuts (208959985835573, 209329421742506))) = box11070_14_start := by decide +kernel

private def box11070_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_start.bind (run row11070Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box11070_14_gram0_run0 : Option (Grid 12) := box11070_14_gram0_run0Rows.map Grid.ofRows
private theorem box11070_14_gram0_run0_eq : (box11070_14_start.bind (run row11070Orientation.signs 1 0xa6b9)) = box11070_14_gram0_run0 := by decide +kernel

private theorem box11070_14_gram0_run : box11070_14_start.bind (run row11070Orientation.signs 1 0xa6b9) = box11070_14_gram0_run0 :=
  box11070_14_gram0_run0_eq

private def box11070_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram0_run0 0 0 4 5 (113754485772511) false).map Grid.toRows)
private def box11070_14_gram0_left : Option (Grid 12) := box11070_14_gram0_leftRows.map Grid.ofRows
private theorem box11070_14_gram0_left_eq : splitChild? row11070Orientation.signs box11070_14_gram0_run0 0 0 4 5 (113754485772511) false = box11070_14_gram0_left := by decide +kernel

private def box11070_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram0_run0 0 0 4 5 (113754485772511) true).map Grid.toRows)
private def box11070_14_gram0_right : Option (Grid 12) := box11070_14_gram0_rightRows.map Grid.ofRows
private theorem box11070_14_gram0_right_eq : splitChild? row11070Orientation.signs box11070_14_gram0_run0 0 0 4 5 (113754485772511) true = box11070_14_gram0_right := by decide +kernel

private theorem box11070_14_gram1_run : box11070_14_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_14_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_14_gram0_left

private def box11070_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram0_left 0 0 6 10 (-130360724871544) false).map Grid.toRows)
private def box11070_14_gram1_left : Option (Grid 12) := box11070_14_gram1_leftRows.map Grid.ofRows
private theorem box11070_14_gram1_left_eq : splitChild? row11070Orientation.signs box11070_14_gram0_left 0 0 6 10 (-130360724871544) false = box11070_14_gram1_left := by decide +kernel

private def box11070_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram0_left 0 0 6 10 (-130360724871544) true).map Grid.toRows)
private def box11070_14_gram1_right : Option (Grid 12) := box11070_14_gram1_rightRows.map Grid.ofRows
private theorem box11070_14_gram1_right_eq : splitChild? row11070Orientation.signs box11070_14_gram0_left 0 0 6 10 (-130360724871544) true = box11070_14_gram1_right := by decide +kernel

private theorem box11070_14_gram2_run : box11070_14_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_14_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_14_gram1_left

private def box11070_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram1_left 0 0 4 5 (71266424015610) false).map Grid.toRows)
private def box11070_14_gram2_left : Option (Grid 12) := box11070_14_gram2_leftRows.map Grid.ofRows
private theorem box11070_14_gram2_left_eq : splitChild? row11070Orientation.signs box11070_14_gram1_left 0 0 4 5 (71266424015610) false = box11070_14_gram2_left := by decide +kernel

private def box11070_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram1_left 0 0 4 5 (71266424015610) true).map Grid.toRows)
private def box11070_14_gram2_right : Option (Grid 12) := box11070_14_gram2_rightRows.map Grid.ofRows
private theorem box11070_14_gram2_right_eq : splitChild? row11070Orientation.signs box11070_14_gram1_left 0 0 4 5 (71266424015610) true = box11070_14_gram2_right := by decide +kernel

private def box11070_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_14_gram3_run0 : Option (Grid 12) := box11070_14_gram3_run0Rows.map Grid.ofRows
private theorem box11070_14_gram3_run0_eq : (box11070_14_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_14_gram3_run0 := by decide +kernel

private theorem box11070_14_gram3_run : box11070_14_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_14_gram3_run0 :=
  box11070_14_gram3_run0_eq

private def box11070_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram3_run0 0 0 6 10 (-163944904504086) false).map Grid.toRows)
private def box11070_14_gram3_left : Option (Grid 12) := box11070_14_gram3_leftRows.map Grid.ofRows
private theorem box11070_14_gram3_left_eq : splitChild? row11070Orientation.signs box11070_14_gram3_run0 0 0 6 10 (-163944904504086) false = box11070_14_gram3_left := by decide +kernel

private def box11070_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram3_run0 0 0 6 10 (-163944904504086) true).map Grid.toRows)
private def box11070_14_gram3_right : Option (Grid 12) := box11070_14_gram3_rightRows.map Grid.ofRows
private theorem box11070_14_gram3_right_eq : splitChild? row11070Orientation.signs box11070_14_gram3_run0 0 0 6 10 (-163944904504086) true = box11070_14_gram3_right := by decide +kernel

private def box11070_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram3_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_14_gram4_run0 : Option (Grid 12) := box11070_14_gram4_run0Rows.map Grid.ofRows
private theorem box11070_14_gram4_run0_eq : (box11070_14_gram3_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_14_gram4_run0 := by decide +kernel

private theorem box11070_14_gram4_run : box11070_14_gram3_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_14_gram4_run0 :=
  box11070_14_gram4_run0_eq

def box11070_14_gram4 : Tree 12 := .close 1 0xa062
private theorem box11070_14_gram4_checked : box11070_14_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram4_run (by decide +kernel)

private def box11070_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964))).map Grid.toRows)
private def box11070_14_gram5_run0 : Option (Grid 12) := box11070_14_gram5_run0Rows.map Grid.ofRows
private theorem box11070_14_gram5_run0_eq : (box11070_14_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964)) = box11070_14_gram5_run0 := by decide +kernel

private theorem box11070_14_gram5_run : box11070_14_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964) = box11070_14_gram5_run0 :=
  box11070_14_gram5_run0_eq

private def box11070_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram5_run0 0 0 4 5 (50022393137160) false).map Grid.toRows)
private def box11070_14_gram5_left : Option (Grid 12) := box11070_14_gram5_leftRows.map Grid.ofRows
private theorem box11070_14_gram5_left_eq : splitChild? row11070Orientation.signs box11070_14_gram5_run0 0 0 4 5 (50022393137160) false = box11070_14_gram5_left := by decide +kernel

private def box11070_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram5_run0 0 0 4 5 (50022393137160) true).map Grid.toRows)
private def box11070_14_gram5_right : Option (Grid 12) := box11070_14_gram5_rightRows.map Grid.ofRows
private theorem box11070_14_gram5_right_eq : splitChild? row11070Orientation.signs box11070_14_gram5_run0 0 0 4 5 (50022393137160) true = box11070_14_gram5_right := by decide +kernel

private def box11070_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564))).map Grid.toRows)
private def box11070_14_gram6_run0 : Option (Grid 12) := box11070_14_gram6_run0Rows.map Grid.ofRows
private theorem box11070_14_gram6_run0_eq : (box11070_14_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564)) = box11070_14_gram6_run0 := by decide +kernel

private theorem box11070_14_gram6_run : box11070_14_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564) = box11070_14_gram6_run0 :=
  box11070_14_gram6_run0_eq

private def box11070_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram6_run0 0 0 6 10 (-147152814687815) false).map Grid.toRows)
private def box11070_14_gram6_left : Option (Grid 12) := box11070_14_gram6_leftRows.map Grid.ofRows
private theorem box11070_14_gram6_left_eq : splitChild? row11070Orientation.signs box11070_14_gram6_run0 0 0 6 10 (-147152814687815) false = box11070_14_gram6_left := by decide +kernel

private def box11070_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram6_run0 0 0 6 10 (-147152814687815) true).map Grid.toRows)
private def box11070_14_gram6_right : Option (Grid 12) := box11070_14_gram6_rightRows.map Grid.ofRows
private theorem box11070_14_gram6_right_eq : splitChild? row11070Orientation.signs box11070_14_gram6_run0 0 0 6 10 (-147152814687815) true = box11070_14_gram6_right := by decide +kernel

private def box11070_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram6_left.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964))).map Grid.toRows)
private def box11070_14_gram7_run0 : Option (Grid 12) := box11070_14_gram7_run0Rows.map Grid.ofRows
private theorem box11070_14_gram7_run0_eq : (box11070_14_gram6_left.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964)) = box11070_14_gram7_run0 := by decide +kernel

private theorem box11070_14_gram7_run : box11070_14_gram6_left.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964) = box11070_14_gram7_run0 :=
  box11070_14_gram7_run0_eq

def box11070_14_gram7 : Tree 12 := .close 3 0xa9b7b9a6a964
private theorem box11070_14_gram7_checked : box11070_14_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram7_run (by decide +kernel)

private def box11070_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram6_right.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964))).map Grid.toRows)
private def box11070_14_gram8_run0 : Option (Grid 12) := box11070_14_gram8_run0Rows.map Grid.ofRows
private theorem box11070_14_gram8_run0_eq : (box11070_14_gram6_right.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964)) = box11070_14_gram8_run0 := by decide +kernel

private theorem box11070_14_gram8_run : box11070_14_gram6_right.bind (run row11070Orientation.signs 3 0xa9b7b9a6a964) = box11070_14_gram8_run0 :=
  box11070_14_gram8_run0_eq

def box11070_14_gram8 : Tree 12 := .close 3 0xa9b7b9a6a964
private theorem box11070_14_gram8_checked : box11070_14_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram8_run (by decide +kernel)

def box11070_14_gram6 : Tree 12 := .split 7 0x9785956497ba9785a76565a49564 6 10 (-147152814687815) box11070_14_gram7 box11070_14_gram8
private theorem box11070_14_gram6_checked : box11070_14_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram6_run box11070_14_gram6_left_eq box11070_14_gram6_right_eq box11070_14_gram7_checked box11070_14_gram8_checked

private def box11070_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4))).map Grid.toRows)
private def box11070_14_gram9_run0 : Option (Grid 12) := box11070_14_gram9_run0Rows.map Grid.ofRows
private theorem box11070_14_gram9_run0_eq : (box11070_14_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4)) = box11070_14_gram9_run0 := by decide +kernel

private theorem box11070_14_gram9_run : box11070_14_gram5_right.bind (run row11070Orientation.signs 2 0x956465a4) = box11070_14_gram9_run0 :=
  box11070_14_gram9_run0_eq

private def box11070_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram9_run0 0 0 6 10 (-147152814687815) false).map Grid.toRows)
private def box11070_14_gram9_left : Option (Grid 12) := box11070_14_gram9_leftRows.map Grid.ofRows
private theorem box11070_14_gram9_left_eq : splitChild? row11070Orientation.signs box11070_14_gram9_run0 0 0 6 10 (-147152814687815) false = box11070_14_gram9_left := by decide +kernel

private def box11070_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram9_run0 0 0 6 10 (-147152814687815) true).map Grid.toRows)
private def box11070_14_gram9_right : Option (Grid 12) := box11070_14_gram9_rightRows.map Grid.ofRows
private theorem box11070_14_gram9_right_eq : splitChild? row11070Orientation.signs box11070_14_gram9_run0 0 0 6 10 (-147152814687815) true = box11070_14_gram9_right := by decide +kernel

private def box11070_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964))).map Grid.toRows)
private def box11070_14_gram10_run0 : Option (Grid 12) := box11070_14_gram10_run0Rows.map Grid.ofRows
private theorem box11070_14_gram10_run0_eq : (box11070_14_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964)) = box11070_14_gram10_run0 := by decide +kernel

private theorem box11070_14_gram10_run : box11070_14_gram9_left.bind (run row11070Orientation.signs 8 0x9785956497bab9a69785a76565a4a964) = box11070_14_gram10_run0 :=
  box11070_14_gram10_run0_eq

def box11070_14_gram10 : Tree 12 := .close 8 0x9785956497bab9a69785a76565a4a964
private theorem box11070_14_gram10_checked : box11070_14_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram10_run (by decide +kernel)

private def box11070_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram9_right.bind (run row11070Orientation.signs 10 0xa7b6a7867685876186a9869476ba84a9a765a964))).map Grid.toRows)
private def box11070_14_gram11_run0 : Option (Grid 12) := box11070_14_gram11_run0Rows.map Grid.ofRows
private theorem box11070_14_gram11_run0_eq : (box11070_14_gram9_right.bind (run row11070Orientation.signs 10 0xa7b6a7867685876186a9869476ba84a9a765a964)) = box11070_14_gram11_run0 := by decide +kernel

private theorem box11070_14_gram11_run : box11070_14_gram9_right.bind (run row11070Orientation.signs 10 0xa7b6a7867685876186a9869476ba84a9a765a964) = box11070_14_gram11_run0 :=
  box11070_14_gram11_run0_eq

def box11070_14_gram11 : Tree 12 := .close 10 0xa7b6a7867685876186a9869476ba84a9a765a964
private theorem box11070_14_gram11_checked : box11070_14_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram11_run (by decide +kernel)

def box11070_14_gram9 : Tree 12 := .split 2 0x956465a4 6 10 (-147152814687815) box11070_14_gram10 box11070_14_gram11
private theorem box11070_14_gram9_checked : box11070_14_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram9_run box11070_14_gram9_left_eq box11070_14_gram9_right_eq box11070_14_gram10_checked box11070_14_gram11_checked

def box11070_14_gram5 : Tree 12 := .split 4 0x873282a5a296a964 4 5 (50022393137160) box11070_14_gram6 box11070_14_gram9
private theorem box11070_14_gram5_checked : box11070_14_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram5_run box11070_14_gram5_left_eq box11070_14_gram5_right_eq box11070_14_gram6_checked box11070_14_gram9_checked

def box11070_14_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-163944904504086) box11070_14_gram4 box11070_14_gram5
private theorem box11070_14_gram3_checked : box11070_14_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram3_run box11070_14_gram3_left_eq box11070_14_gram3_right_eq box11070_14_gram4_checked box11070_14_gram5_checked

private def box11070_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765))).map Grid.toRows)
private def box11070_14_gram12_run0 : Option (Grid 12) := box11070_14_gram12_run0Rows.map Grid.ofRows
private theorem box11070_14_gram12_run0_eq : (box11070_14_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765)) = box11070_14_gram12_run0 := by decide +kernel

private theorem box11070_14_gram12_run : box11070_14_gram2_right.bind (run row11070Orientation.signs 2 0x74a5a765) = box11070_14_gram12_run0 :=
  box11070_14_gram12_run0_eq

private def box11070_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram12_run0 0 0 6 10 (-167682352975668) false).map Grid.toRows)
private def box11070_14_gram12_left : Option (Grid 12) := box11070_14_gram12_leftRows.map Grid.ofRows
private theorem box11070_14_gram12_left_eq : splitChild? row11070Orientation.signs box11070_14_gram12_run0 0 0 6 10 (-167682352975668) false = box11070_14_gram12_left := by decide +kernel

private def box11070_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram12_run0 0 0 6 10 (-167682352975668) true).map Grid.toRows)
private def box11070_14_gram12_right : Option (Grid 12) := box11070_14_gram12_rightRows.map Grid.ofRows
private theorem box11070_14_gram12_right_eq : splitChild? row11070Orientation.signs box11070_14_gram12_run0 0 0 6 10 (-167682352975668) true = box11070_14_gram12_right := by decide +kernel

private def box11070_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram12_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_14_gram13_run0 : Option (Grid 12) := box11070_14_gram13_run0Rows.map Grid.ofRows
private theorem box11070_14_gram13_run0_eq : (box11070_14_gram12_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_14_gram13_run0 := by decide +kernel

private theorem box11070_14_gram13_run : box11070_14_gram12_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_14_gram13_run0 :=
  box11070_14_gram13_run0_eq

def box11070_14_gram13 : Tree 12 := .close 1 0xa062
private theorem box11070_14_gram13_checked : box11070_14_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram13_run (by decide +kernel)

private def box11070_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box11070_14_gram14_run0 : Option (Grid 12) := box11070_14_gram14_run0Rows.map Grid.ofRows
private theorem box11070_14_gram14_run0_eq : (box11070_14_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964)) = box11070_14_gram14_run0 := by decide +kernel

private theorem box11070_14_gram14_run : box11070_14_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964) = box11070_14_gram14_run0 :=
  box11070_14_gram14_run0_eq

private def box11070_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram14_run0 0 0 4 5 (92510454894060) false).map Grid.toRows)
private def box11070_14_gram14_left : Option (Grid 12) := box11070_14_gram14_leftRows.map Grid.ofRows
private theorem box11070_14_gram14_left_eq : splitChild? row11070Orientation.signs box11070_14_gram14_run0 0 0 4 5 (92510454894060) false = box11070_14_gram14_left := by decide +kernel

private def box11070_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram14_run0 0 0 4 5 (92510454894060) true).map Grid.toRows)
private def box11070_14_gram14_right : Option (Grid 12) := box11070_14_gram14_rightRows.map Grid.ofRows
private theorem box11070_14_gram14_right_eq : splitChild? row11070Orientation.signs box11070_14_gram14_run0 0 0 4 5 (92510454894060) true = box11070_14_gram14_right := by decide +kernel

private def box11070_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram14_left.bind (run row11070Orientation.signs 22 0x429692a882a5a254429692a882a5a254429692a882a58475a2544296765492a874a582a5a765746565a4a254))).map Grid.toRows)
private def box11070_14_gram15_run0 : Option (Grid 12) := box11070_14_gram15_run0Rows.map Grid.ofRows
private theorem box11070_14_gram15_run0_eq : (box11070_14_gram14_left.bind (run row11070Orientation.signs 22 0x429692a882a5a254429692a882a5a254429692a882a58475a2544296765492a874a582a5a765746565a4a254)) = box11070_14_gram15_run0 := by decide +kernel

private theorem box11070_14_gram15_run : box11070_14_gram14_left.bind (run row11070Orientation.signs 22 0x429692a882a5a254429692a882a5a254429692a882a58475a2544296765492a874a582a5a765746565a4a254) = box11070_14_gram15_run0 :=
  box11070_14_gram15_run0_eq

private def box11070_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram15_run0 0 0 6 10 (-149021538923606) false).map Grid.toRows)
private def box11070_14_gram15_left : Option (Grid 12) := box11070_14_gram15_leftRows.map Grid.ofRows
private theorem box11070_14_gram15_left_eq : splitChild? row11070Orientation.signs box11070_14_gram15_run0 0 0 6 10 (-149021538923606) false = box11070_14_gram15_left := by decide +kernel

private def box11070_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram15_run0 0 0 6 10 (-149021538923606) true).map Grid.toRows)
private def box11070_14_gram15_right : Option (Grid 12) := box11070_14_gram15_rightRows.map Grid.ofRows
private theorem box11070_14_gram15_right_eq : splitChild? row11070Orientation.signs box11070_14_gram15_run0 0 0 6 10 (-149021538923606) true = box11070_14_gram15_right := by decide +kernel

private def box11070_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264))).map Grid.toRows)
private def box11070_14_gram16_run0 : Option (Grid 12) := box11070_14_gram16_run0Rows.map Grid.ofRows
private theorem box11070_14_gram16_run0_eq : (box11070_14_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264)) = box11070_14_gram16_run0 := by decide +kernel

private theorem box11070_14_gram16_run : box11070_14_gram15_left.bind (run row11070Orientation.signs 6 0x812082a9a29682a5a964a264) = box11070_14_gram16_run0 :=
  box11070_14_gram16_run0_eq

def box11070_14_gram16 : Tree 12 := .close 6 0x812082a9a29682a5a964a264
private theorem box11070_14_gram16_checked : box11070_14_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram16_run (by decide +kernel)

private def box11070_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram15_right.bind (run row11070Orientation.signs 15 0x84767685867584758765846565747654876174ba86a9b4a68694a96484a2))).map Grid.toRows)
private def box11070_14_gram17_run0 : Option (Grid 12) := box11070_14_gram17_run0Rows.map Grid.ofRows
private theorem box11070_14_gram17_run0_eq : (box11070_14_gram15_right.bind (run row11070Orientation.signs 15 0x84767685867584758765846565747654876174ba86a9b4a68694a96484a2)) = box11070_14_gram17_run0 := by decide +kernel

private theorem box11070_14_gram17_run : box11070_14_gram15_right.bind (run row11070Orientation.signs 15 0x84767685867584758765846565747654876174ba86a9b4a68694a96484a2) = box11070_14_gram17_run0 :=
  box11070_14_gram17_run0_eq

def box11070_14_gram17 : Tree 12 := .close 15 0x84767685867584758765846565747654876174ba86a9b4a68694a96484a2
private theorem box11070_14_gram17_checked : box11070_14_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram17_run (by decide +kernel)

def box11070_14_gram15 : Tree 12 := .split 22 0x429692a882a5a254429692a882a5a254429692a882a58475a2544296765492a874a582a5a765746565a4a254 6 10 (-149021538923606) box11070_14_gram16 box11070_14_gram17
private theorem box11070_14_gram15_checked : box11070_14_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram14_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram15_run box11070_14_gram15_left_eq box11070_14_gram15_right_eq box11070_14_gram16_checked box11070_14_gram17_checked

private def box11070_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram14_right.bind (run row11070Orientation.signs 19 0x8496867584758765869465747654875384a284527452534274a582a542a5a7647654a2547452))).map Grid.toRows)
private def box11070_14_gram18_run0 : Option (Grid 12) := box11070_14_gram18_run0Rows.map Grid.ofRows
private theorem box11070_14_gram18_run0_eq : (box11070_14_gram14_right.bind (run row11070Orientation.signs 19 0x8496867584758765869465747654875384a284527452534274a582a542a5a7647654a2547452)) = box11070_14_gram18_run0 := by decide +kernel

private theorem box11070_14_gram18_run : box11070_14_gram14_right.bind (run row11070Orientation.signs 19 0x8496867584758765869465747654875384a284527452534274a582a542a5a7647654a2547452) = box11070_14_gram18_run0 :=
  box11070_14_gram18_run0_eq

def box11070_14_gram18 : Tree 12 := .close 19 0x8496867584758765869465747654875384a284527452534274a582a542a5a7647654a2547452
private theorem box11070_14_gram18_checked : box11070_14_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram18_run (by decide +kernel)

def box11070_14_gram14 : Tree 12 := .split 2 0x92a6a964 4 5 (92510454894060) box11070_14_gram15 box11070_14_gram18
private theorem box11070_14_gram14_checked : box11070_14_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram14_run box11070_14_gram14_left_eq box11070_14_gram14_right_eq box11070_14_gram15_checked box11070_14_gram18_checked

def box11070_14_gram12 : Tree 12 := .split 2 0x74a5a765 6 10 (-167682352975668) box11070_14_gram13 box11070_14_gram14
private theorem box11070_14_gram12_checked : box11070_14_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram12_run box11070_14_gram12_left_eq box11070_14_gram12_right_eq box11070_14_gram13_checked box11070_14_gram14_checked

def box11070_14_gram2 : Tree 12 := .split 0 0x0 4 5 (71266424015610) box11070_14_gram3 box11070_14_gram12
private theorem box11070_14_gram2_checked : box11070_14_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram2_run box11070_14_gram2_left_eq box11070_14_gram2_right_eq box11070_14_gram3_checked box11070_14_gram12_checked

private theorem box11070_14_gram19_run : box11070_14_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_14_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_14_gram1_right

private def box11070_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram1_right 0 0 4 5 (71266424015610) false).map Grid.toRows)
private def box11070_14_gram19_left : Option (Grid 12) := box11070_14_gram19_leftRows.map Grid.ofRows
private theorem box11070_14_gram19_left_eq : splitChild? row11070Orientation.signs box11070_14_gram1_right 0 0 4 5 (71266424015610) false = box11070_14_gram19_left := by decide +kernel

private def box11070_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram1_right 0 0 4 5 (71266424015610) true).map Grid.toRows)
private def box11070_14_gram19_right : Option (Grid 12) := box11070_14_gram19_rightRows.map Grid.ofRows
private theorem box11070_14_gram19_right_eq : splitChild? row11070Orientation.signs box11070_14_gram1_right 0 0 4 5 (71266424015610) true = box11070_14_gram19_right := by decide +kernel

private def box11070_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254))).map Grid.toRows)
private def box11070_14_gram20_run0 : Option (Grid 12) := box11070_14_gram20_run0Rows.map Grid.ofRows
private theorem box11070_14_gram20_run0_eq : (box11070_14_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254)) = box11070_14_gram20_run0 := by decide +kernel

private theorem box11070_14_gram20_run : box11070_14_gram19_left.bind (run row11070Orientation.signs 3 0x873282a5a254) = box11070_14_gram20_run0 :=
  box11070_14_gram20_run0_eq

private def box11070_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram20_run0 0 0 6 10 (-90876376436063) false).map Grid.toRows)
private def box11070_14_gram20_left : Option (Grid 12) := box11070_14_gram20_leftRows.map Grid.ofRows
private theorem box11070_14_gram20_left_eq : splitChild? row11070Orientation.signs box11070_14_gram20_run0 0 0 6 10 (-90876376436063) false = box11070_14_gram20_left := by decide +kernel

private def box11070_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram20_run0 0 0 6 10 (-90876376436063) true).map Grid.toRows)
private def box11070_14_gram20_right : Option (Grid 12) := box11070_14_gram20_rightRows.map Grid.ofRows
private theorem box11070_14_gram20_right_eq : splitChild? row11070Orientation.signs box11070_14_gram20_run0 0 0 6 10 (-90876376436063) true = box11070_14_gram20_right := by decide +kernel

private def box11070_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram20_left.bind (run row11070Orientation.signs 1 0xa964))).map Grid.toRows)
private def box11070_14_gram21_run0 : Option (Grid 12) := box11070_14_gram21_run0Rows.map Grid.ofRows
private theorem box11070_14_gram21_run0_eq : (box11070_14_gram20_left.bind (run row11070Orientation.signs 1 0xa964)) = box11070_14_gram21_run0 := by decide +kernel

private theorem box11070_14_gram21_run : box11070_14_gram20_left.bind (run row11070Orientation.signs 1 0xa964) = box11070_14_gram21_run0 :=
  box11070_14_gram21_run0_eq

private def box11070_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram21_run0 0 0 4 5 (50022393137160) false).map Grid.toRows)
private def box11070_14_gram21_left : Option (Grid 12) := box11070_14_gram21_leftRows.map Grid.ofRows
private theorem box11070_14_gram21_left_eq : splitChild? row11070Orientation.signs box11070_14_gram21_run0 0 0 4 5 (50022393137160) false = box11070_14_gram21_left := by decide +kernel

private def box11070_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram21_run0 0 0 4 5 (50022393137160) true).map Grid.toRows)
private def box11070_14_gram21_right : Option (Grid 12) := box11070_14_gram21_rightRows.map Grid.ofRows
private theorem box11070_14_gram21_right_eq : splitChild? row11070Orientation.signs box11070_14_gram21_run0 0 0 4 5 (50022393137160) true = box11070_14_gram21_right := by decide +kernel

private def box11070_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram21_left.bind (run row11070Orientation.signs 3 0x975474a595a4))).map Grid.toRows)
private def box11070_14_gram22_run0 : Option (Grid 12) := box11070_14_gram22_run0Rows.map Grid.ofRows
private theorem box11070_14_gram22_run0_eq : (box11070_14_gram21_left.bind (run row11070Orientation.signs 3 0x975474a595a4)) = box11070_14_gram22_run0 := by decide +kernel

private theorem box11070_14_gram22_run : box11070_14_gram21_left.bind (run row11070Orientation.signs 3 0x975474a595a4) = box11070_14_gram22_run0 :=
  box11070_14_gram22_run0_eq

private def box11070_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram22_run0 0 0 6 10 (-110618550653804) false).map Grid.toRows)
private def box11070_14_gram22_left : Option (Grid 12) := box11070_14_gram22_leftRows.map Grid.ofRows
private theorem box11070_14_gram22_left_eq : splitChild? row11070Orientation.signs box11070_14_gram22_run0 0 0 6 10 (-110618550653804) false = box11070_14_gram22_left := by decide +kernel

private def box11070_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram22_run0 0 0 6 10 (-110618550653804) true).map Grid.toRows)
private def box11070_14_gram22_right : Option (Grid 12) := box11070_14_gram22_rightRows.map Grid.ofRows
private theorem box11070_14_gram22_right_eq : splitChild? row11070Orientation.signs box11070_14_gram22_run0 0 0 6 10 (-110618550653804) true = box11070_14_gram22_right := by decide +kernel

private def box11070_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram22_left.bind (run row11070Orientation.signs 31 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b875826586a9b5a48694b564765497ba74ba84a9b9a6b4a6a76565a4a964))).map Grid.toRows)
private def box11070_14_gram23_run0 : Option (Grid 12) := box11070_14_gram23_run0Rows.map Grid.ofRows
private theorem box11070_14_gram23_run0_eq : (box11070_14_gram22_left.bind (run row11070Orientation.signs 31 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b875826586a9b5a48694b564765497ba74ba84a9b9a6b4a6a76565a4a964)) = box11070_14_gram23_run0 := by decide +kernel

private theorem box11070_14_gram23_run : box11070_14_gram22_left.bind (run row11070Orientation.signs 31 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b875826586a9b5a48694b564765497ba74ba84a9b9a6b4a6a76565a4a964) = box11070_14_gram23_run0 :=
  box11070_14_gram23_run0_eq

def box11070_14_gram23 : Tree 12 := .close 31 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b875826586a9b5a48694b564765497ba74ba84a9b9a6b4a6a76565a4a964
private theorem box11070_14_gram23_checked : box11070_14_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram23_run (by decide +kernel)

private def box11070_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram22_right.bind (run row11070Orientation.signs 32 0x7284827482648754748284ba74baa8b9a7b987a986a9a6b8b9a897a8a8b6a7b697857685b875a76597ba87bab5a897857685b875a765956482548742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964))).map Grid.toRows)
private def box11070_14_gram24_run0 : Option (Grid 12) := box11070_14_gram24_run0Rows.map Grid.ofRows
private theorem box11070_14_gram24_run0_eq : (box11070_14_gram22_right.bind (run row11070Orientation.signs 32 0x7284827482648754748284ba74baa8b9a7b987a986a9a6b8b9a897a8a8b6a7b697857685b875a76597ba87bab5a897857685b875a765956482548742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964)) = box11070_14_gram24_run0 := by decide +kernel

private def box11070_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram24_run0.bind (run row11070Orientation.signs 11 0x7284827482648754748284ba74baa8b9a7b987a986a9))).map Grid.toRows)
private def box11070_14_gram24_run32 : Option (Grid 12) := box11070_14_gram24_run32Rows.map Grid.ofRows
private theorem box11070_14_gram24_run32_eq : (box11070_14_gram24_run0.bind (run row11070Orientation.signs 11 0x7284827482648754748284ba74baa8b9a7b987a986a9)) = box11070_14_gram24_run32 := by decide +kernel

private theorem box11070_14_gram24_run : box11070_14_gram22_right.bind (run row11070Orientation.signs 43 0x7284827482648754748284ba74baa8b9a7b987a986a9a6b8b9a897a8a8b6a7b697857685b875a76597ba87bab5a897857685b875a765956482548742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964) = box11070_14_gram24_run32 :=
  run_from_eq row11070Orientation.signs 32 11 0x7284827482648754748284ba74baa8b9a7b987a986a9a6b8b9a897a8a8b6a7b697857685b875a76597ba87bab5a897857685b875a765956482548742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964 box11070_14_gram24_run0_eq (box11070_14_gram24_run32_eq)

def box11070_14_gram24 : Tree 12 := .close 43 0x7284827482648754748284ba74baa8b9a7b987a986a9a6b8b9a897a8a8b6a7b697857685b875a76597ba87bab5a897857685b875a765956482548742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964
private theorem box11070_14_gram24_checked : box11070_14_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram24_run (by decide +kernel)

def box11070_14_gram22 : Tree 12 := .split 3 0x975474a595a4 6 10 (-110618550653804) box11070_14_gram23 box11070_14_gram24
private theorem box11070_14_gram22_checked : box11070_14_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram22_run box11070_14_gram22_left_eq box11070_14_gram22_right_eq box11070_14_gram23_checked box11070_14_gram24_checked

private def box11070_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254))).map Grid.toRows)
private def box11070_14_gram25_run0 : Option (Grid 12) := box11070_14_gram25_run0Rows.map Grid.ofRows
private theorem box11070_14_gram25_run0_eq : (box11070_14_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254)) = box11070_14_gram25_run0 := by decide +kernel

private theorem box11070_14_gram25_run : box11070_14_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254) = box11070_14_gram25_run0 :=
  box11070_14_gram25_run0_eq

private def box11070_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram25_run0 0 0 6 10 (-110618550653804) false).map Grid.toRows)
private def box11070_14_gram25_left : Option (Grid 12) := box11070_14_gram25_leftRows.map Grid.ofRows
private theorem box11070_14_gram25_left_eq : splitChild? row11070Orientation.signs box11070_14_gram25_run0 0 0 6 10 (-110618550653804) false = box11070_14_gram25_left := by decide +kernel

private def box11070_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram25_run0 0 0 6 10 (-110618550653804) true).map Grid.toRows)
private def box11070_14_gram25_right : Option (Grid 12) := box11070_14_gram25_rightRows.map Grid.ofRows
private theorem box11070_14_gram25_right_eq : splitChild? row11070Orientation.signs box11070_14_gram25_run0 0 0 6 10 (-110618550653804) true = box11070_14_gram25_right := by decide +kernel

private def box11070_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram25_left.bind (run row11070Orientation.signs 24 0x54bab5a8a8b7a7b6b8a687a6b896a7867685a865876186a9b8a5b5a486946574765484a9b4a674a5a765746565a4a964))).map Grid.toRows)
private def box11070_14_gram26_run0 : Option (Grid 12) := box11070_14_gram26_run0Rows.map Grid.ofRows
private theorem box11070_14_gram26_run0_eq : (box11070_14_gram25_left.bind (run row11070Orientation.signs 24 0x54bab5a8a8b7a7b6b8a687a6b896a7867685a865876186a9b8a5b5a486946574765484a9b4a674a5a765746565a4a964)) = box11070_14_gram26_run0 := by decide +kernel

private theorem box11070_14_gram26_run : box11070_14_gram25_left.bind (run row11070Orientation.signs 24 0x54bab5a8a8b7a7b6b8a687a6b896a7867685a865876186a9b8a5b5a486946574765484a9b4a674a5a765746565a4a964) = box11070_14_gram26_run0 :=
  box11070_14_gram26_run0_eq

def box11070_14_gram26 : Tree 12 := .close 24 0x54bab5a8a8b7a7b6b8a687a6b896a7867685a865876186a9b8a5b5a486946574765484a9b4a674a5a765746565a4a964
private theorem box11070_14_gram26_checked : box11070_14_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram26_run (by decide +kernel)

private def box11070_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram25_right.bind (run row11070Orientation.signs 14 0x648584758465657487647654865286a984a974a5a765746565a4a964))).map Grid.toRows)
private def box11070_14_gram27_run0 : Option (Grid 12) := box11070_14_gram27_run0Rows.map Grid.ofRows
private theorem box11070_14_gram27_run0_eq : (box11070_14_gram25_right.bind (run row11070Orientation.signs 14 0x648584758465657487647654865286a984a974a5a765746565a4a964)) = box11070_14_gram27_run0 := by decide +kernel

private theorem box11070_14_gram27_run : box11070_14_gram25_right.bind (run row11070Orientation.signs 14 0x648584758465657487647654865286a984a974a5a765746565a4a964) = box11070_14_gram27_run0 :=
  box11070_14_gram27_run0_eq

def box11070_14_gram27 : Tree 12 := .close 14 0x648584758465657487647654865286a984a974a5a765746565a4a964
private theorem box11070_14_gram27_checked : box11070_14_gram27.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram27_run (by decide +kernel)

def box11070_14_gram25 : Tree 12 := .split 2 0x82a5a254 6 10 (-110618550653804) box11070_14_gram26 box11070_14_gram27
private theorem box11070_14_gram25_checked : box11070_14_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram25_run box11070_14_gram25_left_eq box11070_14_gram25_right_eq box11070_14_gram26_checked box11070_14_gram27_checked

def box11070_14_gram21 : Tree 12 := .split 1 0xa964 4 5 (50022393137160) box11070_14_gram22 box11070_14_gram25
private theorem box11070_14_gram21_checked : box11070_14_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram21_run box11070_14_gram21_left_eq box11070_14_gram21_right_eq box11070_14_gram22_checked box11070_14_gram25_checked

private def box11070_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram20_right.bind (run row11070Orientation.signs 23 0x86a9b5a865a8b4a6b875b5a4a964a6b9b8a986a9b5a8b9a6a964a6b9b8a9b8a6b4a6b89686a9a964a6b9a9b6b9a6))).map Grid.toRows)
private def box11070_14_gram28_run0 : Option (Grid 12) := box11070_14_gram28_run0Rows.map Grid.ofRows
private theorem box11070_14_gram28_run0_eq : (box11070_14_gram20_right.bind (run row11070Orientation.signs 23 0x86a9b5a865a8b4a6b875b5a4a964a6b9b8a986a9b5a8b9a6a964a6b9b8a9b8a6b4a6b89686a9a964a6b9a9b6b9a6)) = box11070_14_gram28_run0 := by decide +kernel

private theorem box11070_14_gram28_run : box11070_14_gram20_right.bind (run row11070Orientation.signs 23 0x86a9b5a865a8b4a6b875b5a4a964a6b9b8a986a9b5a8b9a6a964a6b9b8a9b8a6b4a6b89686a9a964a6b9a9b6b9a6) = box11070_14_gram28_run0 :=
  box11070_14_gram28_run0_eq

private def box11070_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram28_run0 0 0 4 5 (50022393137160) false).map Grid.toRows)
private def box11070_14_gram28_left : Option (Grid 12) := box11070_14_gram28_leftRows.map Grid.ofRows
private theorem box11070_14_gram28_left_eq : splitChild? row11070Orientation.signs box11070_14_gram28_run0 0 0 4 5 (50022393137160) false = box11070_14_gram28_left := by decide +kernel

private def box11070_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram28_run0 0 0 4 5 (50022393137160) true).map Grid.toRows)
private def box11070_14_gram28_right : Option (Grid 12) := box11070_14_gram28_rightRows.map Grid.ofRows
private theorem box11070_14_gram28_right_eq : splitChild? row11070Orientation.signs box11070_14_gram28_run0 0 0 4 5 (50022393137160) true = box11070_14_gram28_right := by decide +kernel

private def box11070_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram28_left.bind (run row11070Orientation.signs 8 0x85baa8b9b87587bab5a8a7b5b875b5a4))).map Grid.toRows)
private def box11070_14_gram29_run0 : Option (Grid 12) := box11070_14_gram29_run0Rows.map Grid.ofRows
private theorem box11070_14_gram29_run0_eq : (box11070_14_gram28_left.bind (run row11070Orientation.signs 8 0x85baa8b9b87587bab5a8a7b5b875b5a4)) = box11070_14_gram29_run0 := by decide +kernel

private theorem box11070_14_gram29_run : box11070_14_gram28_left.bind (run row11070Orientation.signs 8 0x85baa8b9b87587bab5a8a7b5b875b5a4) = box11070_14_gram29_run0 :=
  box11070_14_gram29_run0_eq

def box11070_14_gram29 : Tree 12 := .close 8 0x85baa8b9b87587bab5a8a7b5b875b5a4
private theorem box11070_14_gram29_checked : box11070_14_gram29.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram29_run (by decide +kernel)

private def box11070_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram28_right.bind (run row11070Orientation.signs 8 0xb486b4a5b8758465b5a465a487535342))).map Grid.toRows)
private def box11070_14_gram30_run0 : Option (Grid 12) := box11070_14_gram30_run0Rows.map Grid.ofRows
private theorem box11070_14_gram30_run0_eq : (box11070_14_gram28_right.bind (run row11070Orientation.signs 8 0xb486b4a5b8758465b5a465a487535342)) = box11070_14_gram30_run0 := by decide +kernel

private theorem box11070_14_gram30_run : box11070_14_gram28_right.bind (run row11070Orientation.signs 8 0xb486b4a5b8758465b5a465a487535342) = box11070_14_gram30_run0 :=
  box11070_14_gram30_run0_eq

def box11070_14_gram30 : Tree 12 := .close 8 0xb486b4a5b8758465b5a465a487535342
private theorem box11070_14_gram30_checked : box11070_14_gram30.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram30_run (by decide +kernel)

def box11070_14_gram28 : Tree 12 := .split 23 0x86a9b5a865a8b4a6b875b5a4a964a6b9b8a986a9b5a8b9a6a964a6b9b8a9b8a6b4a6b89686a9a964a6b9a9b6b9a6 4 5 (50022393137160) box11070_14_gram29 box11070_14_gram30
private theorem box11070_14_gram28_checked : box11070_14_gram28.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram28_run box11070_14_gram28_left_eq box11070_14_gram28_right_eq box11070_14_gram29_checked box11070_14_gram30_checked

def box11070_14_gram20 : Tree 12 := .split 3 0x873282a5a254 6 10 (-90876376436063) box11070_14_gram21 box11070_14_gram28
private theorem box11070_14_gram20_checked : box11070_14_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram20_run box11070_14_gram20_left_eq box11070_14_gram20_right_eq box11070_14_gram21_checked box11070_14_gram28_checked

private theorem box11070_14_gram31_run : box11070_14_gram19_right.bind (run row11070Orientation.signs 0 0x0) = box11070_14_gram19_right :=
  run_from_zero row11070Orientation.signs 0 box11070_14_gram19_right

private def box11070_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram19_right 0 0 6 10 (-90876376436063) false).map Grid.toRows)
private def box11070_14_gram31_left : Option (Grid 12) := box11070_14_gram31_leftRows.map Grid.ofRows
private theorem box11070_14_gram31_left_eq : splitChild? row11070Orientation.signs box11070_14_gram19_right 0 0 6 10 (-90876376436063) false = box11070_14_gram31_left := by decide +kernel

private def box11070_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram19_right 0 0 6 10 (-90876376436063) true).map Grid.toRows)
private def box11070_14_gram31_right : Option (Grid 12) := box11070_14_gram31_rightRows.map Grid.ofRows
private theorem box11070_14_gram31_right_eq : splitChild? row11070Orientation.signs box11070_14_gram19_right 0 0 6 10 (-90876376436063) true = box11070_14_gram31_right := by decide +kernel

private def box11070_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram31_left.bind (run row11070Orientation.signs 6 0x74a5a7b5b5a484a9b4a6a964))).map Grid.toRows)
private def box11070_14_gram32_run0 : Option (Grid 12) := box11070_14_gram32_run0Rows.map Grid.ofRows
private theorem box11070_14_gram32_run0_eq : (box11070_14_gram31_left.bind (run row11070Orientation.signs 6 0x74a5a7b5b5a484a9b4a6a964)) = box11070_14_gram32_run0 := by decide +kernel

private theorem box11070_14_gram32_run : box11070_14_gram31_left.bind (run row11070Orientation.signs 6 0x74a5a7b5b5a484a9b4a6a964) = box11070_14_gram32_run0 :=
  box11070_14_gram32_run0_eq

private def box11070_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram32_run0 0 0 4 5 (92510454894060) false).map Grid.toRows)
private def box11070_14_gram32_left : Option (Grid 12) := box11070_14_gram32_leftRows.map Grid.ofRows
private theorem box11070_14_gram32_left_eq : splitChild? row11070Orientation.signs box11070_14_gram32_run0 0 0 4 5 (92510454894060) false = box11070_14_gram32_left := by decide +kernel

private def box11070_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_14_gram32_run0 0 0 4 5 (92510454894060) true).map Grid.toRows)
private def box11070_14_gram32_right : Option (Grid 12) := box11070_14_gram32_rightRows.map Grid.ofRows
private theorem box11070_14_gram32_right_eq : splitChild? row11070Orientation.signs box11070_14_gram32_run0 0 0 4 5 (92510454894060) true = box11070_14_gram32_right := by decide +kernel

private def box11070_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram32_left.bind (run row11070Orientation.signs 23 0x8276768572858675876582656574876186a98694765474a58475746565748732a7b574a582a57465b5a465a4a254))).map Grid.toRows)
private def box11070_14_gram33_run0 : Option (Grid 12) := box11070_14_gram33_run0Rows.map Grid.ofRows
private theorem box11070_14_gram33_run0_eq : (box11070_14_gram32_left.bind (run row11070Orientation.signs 23 0x8276768572858675876582656574876186a98694765474a58475746565748732a7b574a582a57465b5a465a4a254)) = box11070_14_gram33_run0 := by decide +kernel

private theorem box11070_14_gram33_run : box11070_14_gram32_left.bind (run row11070Orientation.signs 23 0x8276768572858675876582656574876186a98694765474a58475746565748732a7b574a582a57465b5a465a4a254) = box11070_14_gram33_run0 :=
  box11070_14_gram33_run0_eq

def box11070_14_gram33 : Tree 12 := .close 23 0x8276768572858675876582656574876186a98694765474a58475746565748732a7b574a582a57465b5a465a4a254
private theorem box11070_14_gram33_checked : box11070_14_gram33.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11070_14_gram33_run (by decide +kernel)

private def box11070_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram32_right.bind (run row11070Orientation.signs 26 0x826565a482a4a684a284867465748274a864826486547654a25484a2846286a974a582a542a565a48694a7647654a25484527452))).map Grid.toRows)
private def box11070_14_gram34_run0 : Option (Grid 12) := box11070_14_gram34_run0Rows.map Grid.ofRows
private theorem box11070_14_gram34_run0_eq : (box11070_14_gram32_right.bind (run row11070Orientation.signs 26 0x826565a482a4a684a284867465748274a864826486547654a25484a2846286a974a582a542a565a48694a7647654a25484527452)) = box11070_14_gram34_run0 := by decide +kernel

private theorem box11070_14_gram34_run : box11070_14_gram32_right.bind (run row11070Orientation.signs 26 0x826565a482a4a684a284867465748274a864826486547654a25484a2846286a974a582a542a565a48694a7647654a25484527452) = box11070_14_gram34_run0 :=
  box11070_14_gram34_run0_eq

def box11070_14_gram34 : Tree 12 := .close 26 0x826565a482a4a684a284867465748274a864826486547654a25484a2846286a974a582a542a565a48694a7647654a25484527452
private theorem box11070_14_gram34_checked : box11070_14_gram34.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram34_run (by decide +kernel)

def box11070_14_gram32 : Tree 12 := .split 6 0x74a5a7b5b5a484a9b4a6a964 4 5 (92510454894060) box11070_14_gram33 box11070_14_gram34
private theorem box11070_14_gram32_checked : box11070_14_gram32.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram32_run box11070_14_gram32_left_eq box11070_14_gram32_right_eq box11070_14_gram33_checked box11070_14_gram34_checked

private def box11070_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram31_right.bind (run row11070Orientation.signs 15 0xb8a9a9b8b9a8b896b8a5b5a4a964a6b986a9b9a6b4a6a964a6b9a9b6b9a6))).map Grid.toRows)
private def box11070_14_gram35_run0 : Option (Grid 12) := box11070_14_gram35_run0Rows.map Grid.ofRows
private theorem box11070_14_gram35_run0_eq : (box11070_14_gram31_right.bind (run row11070Orientation.signs 15 0xb8a9a9b8b9a8b896b8a5b5a4a964a6b986a9b9a6b4a6a964a6b9a9b6b9a6)) = box11070_14_gram35_run0 := by decide +kernel

private theorem box11070_14_gram35_run : box11070_14_gram31_right.bind (run row11070Orientation.signs 15 0xb8a9a9b8b9a8b896b8a5b5a4a964a6b986a9b9a6b4a6a964a6b9a9b6b9a6) = box11070_14_gram35_run0 :=
  box11070_14_gram35_run0_eq

def box11070_14_gram35 : Tree 12 := .close 15 0xb8a9a9b8b9a8b896b8a5b5a4a964a6b986a9b9a6b4a6a964a6b9a9b6b9a6
private theorem box11070_14_gram35_checked : box11070_14_gram35.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram35_run (by decide +kernel)

def box11070_14_gram31 : Tree 12 := .split 0 0x0 6 10 (-90876376436063) box11070_14_gram32 box11070_14_gram35
private theorem box11070_14_gram31_checked : box11070_14_gram31.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram31_run box11070_14_gram31_left_eq box11070_14_gram31_right_eq box11070_14_gram32_checked box11070_14_gram35_checked

def box11070_14_gram19 : Tree 12 := .split 0 0x0 4 5 (71266424015610) box11070_14_gram20 box11070_14_gram31
private theorem box11070_14_gram19_checked : box11070_14_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_14_gram19_run box11070_14_gram19_left_eq box11070_14_gram19_right_eq box11070_14_gram20_checked box11070_14_gram31_checked

def box11070_14_gram1 : Tree 12 := .split 0 0x0 6 10 (-130360724871544) box11070_14_gram2 box11070_14_gram19
private theorem box11070_14_gram1_checked : box11070_14_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_14_gram1_run box11070_14_gram1_left_eq box11070_14_gram1_right_eq box11070_14_gram2_checked box11070_14_gram19_checked

private def box11070_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_14_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_14_gram36_run0 : Option (Grid 12) := box11070_14_gram36_run0Rows.map Grid.ofRows
private theorem box11070_14_gram36_run0_eq : (box11070_14_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_14_gram36_run0 := by decide +kernel

private theorem box11070_14_gram36_run : box11070_14_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_14_gram36_run0 :=
  box11070_14_gram36_run0_eq

def box11070_14_gram36 : Tree 12 := .close 1 0x42a5
private theorem box11070_14_gram36_checked : box11070_14_gram36.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_14_gram36_run (by decide +kernel)

def box11070_14_gram0 : Tree 12 := .split 1 0xa6b9 4 5 (113754485772511) box11070_14_gram1 box11070_14_gram36
private theorem box11070_14_gram0_checked : box11070_14_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_14_start = true :=
  Tree.checkToFrom_split_eq box11070_14_gram0_run box11070_14_gram0_left_eq box11070_14_gram0_right_eq box11070_14_gram1_checked box11070_14_gram36_checked

def box11070_14 : CoherenceTree 12 := .box box11070_14_gram0

theorem box11070_14_checked : box11070_14.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box11070_14_gram0)
    box11070_14_start_eq box11070_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
