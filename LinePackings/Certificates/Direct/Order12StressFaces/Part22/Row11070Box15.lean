module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11070_15_start : Option (Grid 12) := box11070_15_startRows.map Grid.ofRows
private theorem box11070_15_start_eq : (some (angleStart row11070Pattern row11070Cuts (209329421742506, 209698857649439))) = box11070_15_start := by decide +kernel

private def box11070_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_start.bind (run row11070Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box11070_15_gram0_run0 : Option (Grid 12) := box11070_15_gram0_run0Rows.map Grid.ofRows
private theorem box11070_15_gram0_run0_eq : (box11070_15_start.bind (run row11070Orientation.signs 1 0xa6b9)) = box11070_15_gram0_run0 := by decide +kernel

private theorem box11070_15_gram0_run : box11070_15_start.bind (run row11070Orientation.signs 1 0xa6b9) = box11070_15_gram0_run0 :=
  box11070_15_gram0_run0_eq

private def box11070_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram0_run0 0 0 4 5 (113100626182766) false).map Grid.toRows)
private def box11070_15_gram0_left : Option (Grid 12) := box11070_15_gram0_leftRows.map Grid.ofRows
private theorem box11070_15_gram0_left_eq : splitChild? row11070Orientation.signs box11070_15_gram0_run0 0 0 4 5 (113100626182766) false = box11070_15_gram0_left := by decide +kernel

private def box11070_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram0_run0 0 0 4 5 (113100626182766) true).map Grid.toRows)
private def box11070_15_gram0_right : Option (Grid 12) := box11070_15_gram0_rightRows.map Grid.ofRows
private theorem box11070_15_gram0_right_eq : splitChild? row11070Orientation.signs box11070_15_gram0_run0 0 0 4 5 (113100626182766) true = box11070_15_gram0_right := by decide +kernel

private theorem box11070_15_gram1_run : box11070_15_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_15_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_15_gram0_left

private def box11070_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram0_left 0 0 6 10 (-130934955505240) false).map Grid.toRows)
private def box11070_15_gram1_left : Option (Grid 12) := box11070_15_gram1_leftRows.map Grid.ofRows
private theorem box11070_15_gram1_left_eq : splitChild? row11070Orientation.signs box11070_15_gram0_left 0 0 6 10 (-130934955505240) false = box11070_15_gram1_left := by decide +kernel

private def box11070_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram0_left 0 0 6 10 (-130934955505240) true).map Grid.toRows)
private def box11070_15_gram1_right : Option (Grid 12) := box11070_15_gram1_rightRows.map Grid.ofRows
private theorem box11070_15_gram1_right_eq : splitChild? row11070Orientation.signs box11070_15_gram0_left 0 0 6 10 (-130934955505240) true = box11070_15_gram1_right := by decide +kernel

private theorem box11070_15_gram2_run : box11070_15_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_15_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_15_gram1_left

private def box11070_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram1_left 0 0 4 5 (71488499068184) false).map Grid.toRows)
private def box11070_15_gram2_left : Option (Grid 12) := box11070_15_gram2_leftRows.map Grid.ofRows
private theorem box11070_15_gram2_left_eq : splitChild? row11070Orientation.signs box11070_15_gram1_left 0 0 4 5 (71488499068184) false = box11070_15_gram2_left := by decide +kernel

private def box11070_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram1_left 0 0 4 5 (71488499068184) true).map Grid.toRows)
private def box11070_15_gram2_right : Option (Grid 12) := box11070_15_gram2_rightRows.map Grid.ofRows
private theorem box11070_15_gram2_right_eq : splitChild? row11070Orientation.signs box11070_15_gram1_left 0 0 4 5 (71488499068184) true = box11070_15_gram2_right := by decide +kernel

private def box11070_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_15_gram3_run0 : Option (Grid 12) := box11070_15_gram3_run0Rows.map Grid.ofRows
private theorem box11070_15_gram3_run0_eq : (box11070_15_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_15_gram3_run0 := by decide +kernel

private theorem box11070_15_gram3_run : box11070_15_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_15_gram3_run0 :=
  box11070_15_gram3_run0_eq

private def box11070_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram3_run0 0 0 6 10 (-163361903929990) false).map Grid.toRows)
private def box11070_15_gram3_left : Option (Grid 12) := box11070_15_gram3_leftRows.map Grid.ofRows
private theorem box11070_15_gram3_left_eq : splitChild? row11070Orientation.signs box11070_15_gram3_run0 0 0 6 10 (-163361903929990) false = box11070_15_gram3_left := by decide +kernel

private def box11070_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram3_run0 0 0 6 10 (-163361903929990) true).map Grid.toRows)
private def box11070_15_gram3_right : Option (Grid 12) := box11070_15_gram3_rightRows.map Grid.ofRows
private theorem box11070_15_gram3_right_eq : splitChild? row11070Orientation.signs box11070_15_gram3_run0 0 0 6 10 (-163361903929990) true = box11070_15_gram3_right := by decide +kernel

private def box11070_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram3_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_15_gram4_run0 : Option (Grid 12) := box11070_15_gram4_run0Rows.map Grid.ofRows
private theorem box11070_15_gram4_run0_eq : (box11070_15_gram3_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_15_gram4_run0 := by decide +kernel

private theorem box11070_15_gram4_run : box11070_15_gram3_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_15_gram4_run0 :=
  box11070_15_gram4_run0_eq

def box11070_15_gram4 : Tree 12 := .close 1 0xa062
private theorem box11070_15_gram4_checked : box11070_15_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram4_run (by decide +kernel)

private def box11070_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964))).map Grid.toRows)
private def box11070_15_gram5_run0 : Option (Grid 12) := box11070_15_gram5_run0Rows.map Grid.ofRows
private theorem box11070_15_gram5_run0_eq : (box11070_15_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964)) = box11070_15_gram5_run0 := by decide +kernel

private theorem box11070_15_gram5_run : box11070_15_gram3_right.bind (run row11070Orientation.signs 4 0x873282a5a296a964) = box11070_15_gram5_run0 :=
  box11070_15_gram5_run0_eq

private def box11070_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram5_run0 0 0 4 5 (50682435510893) false).map Grid.toRows)
private def box11070_15_gram5_left : Option (Grid 12) := box11070_15_gram5_leftRows.map Grid.ofRows
private theorem box11070_15_gram5_left_eq : splitChild? row11070Orientation.signs box11070_15_gram5_run0 0 0 4 5 (50682435510893) false = box11070_15_gram5_left := by decide +kernel

private def box11070_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram5_run0 0 0 4 5 (50682435510893) true).map Grid.toRows)
private def box11070_15_gram5_right : Option (Grid 12) := box11070_15_gram5_rightRows.map Grid.ofRows
private theorem box11070_15_gram5_right_eq : splitChild? row11070Orientation.signs box11070_15_gram5_run0 0 0 4 5 (50682435510893) true = box11070_15_gram5_right := by decide +kernel

private def box11070_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564))).map Grid.toRows)
private def box11070_15_gram6_run0 : Option (Grid 12) := box11070_15_gram6_run0Rows.map Grid.ofRows
private theorem box11070_15_gram6_run0_eq : (box11070_15_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564)) = box11070_15_gram6_run0 := by decide +kernel

private theorem box11070_15_gram6_run : box11070_15_gram5_left.bind (run row11070Orientation.signs 7 0x9785956497ba9785a76565a49564) = box11070_15_gram6_run0 :=
  box11070_15_gram6_run0_eq

private def box11070_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram6_run0 0 0 6 10 (-147148429717615) false).map Grid.toRows)
private def box11070_15_gram6_left : Option (Grid 12) := box11070_15_gram6_leftRows.map Grid.ofRows
private theorem box11070_15_gram6_left_eq : splitChild? row11070Orientation.signs box11070_15_gram6_run0 0 0 6 10 (-147148429717615) false = box11070_15_gram6_left := by decide +kernel

private def box11070_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram6_run0 0 0 6 10 (-147148429717615) true).map Grid.toRows)
private def box11070_15_gram6_right : Option (Grid 12) := box11070_15_gram6_rightRows.map Grid.ofRows
private theorem box11070_15_gram6_right_eq : splitChild? row11070Orientation.signs box11070_15_gram6_run0 0 0 6 10 (-147148429717615) true = box11070_15_gram6_right := by decide +kernel

private def box11070_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram6_left.bind (run row11070Orientation.signs 2 0xa9b7b9a6))).map Grid.toRows)
private def box11070_15_gram7_run0 : Option (Grid 12) := box11070_15_gram7_run0Rows.map Grid.ofRows
private theorem box11070_15_gram7_run0_eq : (box11070_15_gram6_left.bind (run row11070Orientation.signs 2 0xa9b7b9a6)) = box11070_15_gram7_run0 := by decide +kernel

private theorem box11070_15_gram7_run : box11070_15_gram6_left.bind (run row11070Orientation.signs 2 0xa9b7b9a6) = box11070_15_gram7_run0 :=
  box11070_15_gram7_run0_eq

def box11070_15_gram7 : Tree 12 := .close 2 0xa9b7b9a6
private theorem box11070_15_gram7_checked : box11070_15_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram7_run (by decide +kernel)

private def box11070_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram6_right.bind (run row11070Orientation.signs 2 0xa9b7b9a6))).map Grid.toRows)
private def box11070_15_gram8_run0 : Option (Grid 12) := box11070_15_gram8_run0Rows.map Grid.ofRows
private theorem box11070_15_gram8_run0_eq : (box11070_15_gram6_right.bind (run row11070Orientation.signs 2 0xa9b7b9a6)) = box11070_15_gram8_run0 := by decide +kernel

private theorem box11070_15_gram8_run : box11070_15_gram6_right.bind (run row11070Orientation.signs 2 0xa9b7b9a6) = box11070_15_gram8_run0 :=
  box11070_15_gram8_run0_eq

def box11070_15_gram8 : Tree 12 := .close 2 0xa9b7b9a6
private theorem box11070_15_gram8_checked : box11070_15_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram8_run (by decide +kernel)

def box11070_15_gram6 : Tree 12 := .split 7 0x9785956497ba9785a76565a49564 6 10 (-147148429717615) box11070_15_gram7 box11070_15_gram8
private theorem box11070_15_gram6_checked : box11070_15_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram6_run box11070_15_gram6_left_eq box11070_15_gram6_right_eq box11070_15_gram7_checked box11070_15_gram8_checked

private def box11070_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram5_right.bind (run row11070Orientation.signs 5 0x9564873282a565a4a254))).map Grid.toRows)
private def box11070_15_gram9_run0 : Option (Grid 12) := box11070_15_gram9_run0Rows.map Grid.ofRows
private theorem box11070_15_gram9_run0_eq : (box11070_15_gram5_right.bind (run row11070Orientation.signs 5 0x9564873282a565a4a254)) = box11070_15_gram9_run0 := by decide +kernel

private theorem box11070_15_gram9_run : box11070_15_gram5_right.bind (run row11070Orientation.signs 5 0x9564873282a565a4a254) = box11070_15_gram9_run0 :=
  box11070_15_gram9_run0_eq

private def box11070_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram9_run0 0 0 6 10 (-147148429717615) false).map Grid.toRows)
private def box11070_15_gram9_left : Option (Grid 12) := box11070_15_gram9_leftRows.map Grid.ofRows
private theorem box11070_15_gram9_left_eq : splitChild? row11070Orientation.signs box11070_15_gram9_run0 0 0 6 10 (-147148429717615) false = box11070_15_gram9_left := by decide +kernel

private def box11070_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram9_run0 0 0 6 10 (-147148429717615) true).map Grid.toRows)
private def box11070_15_gram9_right : Option (Grid 12) := box11070_15_gram9_rightRows.map Grid.ofRows
private theorem box11070_15_gram9_right_eq : splitChild? row11070Orientation.signs box11070_15_gram9_run0 0 0 6 10 (-147148429717615) true = box11070_15_gram9_right := by decide +kernel

private def box11070_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram9_left.bind (run row11070Orientation.signs 5 0x869486a984a986a5a964))).map Grid.toRows)
private def box11070_15_gram10_run0 : Option (Grid 12) := box11070_15_gram10_run0Rows.map Grid.ofRows
private theorem box11070_15_gram10_run0_eq : (box11070_15_gram9_left.bind (run row11070Orientation.signs 5 0x869486a984a986a5a964)) = box11070_15_gram10_run0 := by decide +kernel

private theorem box11070_15_gram10_run : box11070_15_gram9_left.bind (run row11070Orientation.signs 5 0x869486a984a986a5a964) = box11070_15_gram10_run0 :=
  box11070_15_gram10_run0_eq

def box11070_15_gram10 : Tree 12 := .close 5 0x869486a984a986a5a964
private theorem box11070_15_gram10_checked : box11070_15_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram10_run (by decide +kernel)

private def box11070_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram9_right.bind (run row11070Orientation.signs 16 0x8765876176baa7b986a997858694956497ba84a9b9a69785a76595a465a4a964))).map Grid.toRows)
private def box11070_15_gram11_run0 : Option (Grid 12) := box11070_15_gram11_run0Rows.map Grid.ofRows
private theorem box11070_15_gram11_run0_eq : (box11070_15_gram9_right.bind (run row11070Orientation.signs 16 0x8765876176baa7b986a997858694956497ba84a9b9a69785a76595a465a4a964)) = box11070_15_gram11_run0 := by decide +kernel

private theorem box11070_15_gram11_run : box11070_15_gram9_right.bind (run row11070Orientation.signs 16 0x8765876176baa7b986a997858694956497ba84a9b9a69785a76595a465a4a964) = box11070_15_gram11_run0 :=
  box11070_15_gram11_run0_eq

def box11070_15_gram11 : Tree 12 := .close 16 0x8765876176baa7b986a997858694956497ba84a9b9a69785a76595a465a4a964
private theorem box11070_15_gram11_checked : box11070_15_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram11_run (by decide +kernel)

def box11070_15_gram9 : Tree 12 := .split 5 0x9564873282a565a4a254 6 10 (-147148429717615) box11070_15_gram10 box11070_15_gram11
private theorem box11070_15_gram9_checked : box11070_15_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram9_run box11070_15_gram9_left_eq box11070_15_gram9_right_eq box11070_15_gram10_checked box11070_15_gram11_checked

def box11070_15_gram5 : Tree 12 := .split 4 0x873282a5a296a964 4 5 (50682435510893) box11070_15_gram6 box11070_15_gram9
private theorem box11070_15_gram5_checked : box11070_15_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram5_run box11070_15_gram5_left_eq box11070_15_gram5_right_eq box11070_15_gram6_checked box11070_15_gram9_checked

def box11070_15_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-163361903929990) box11070_15_gram4 box11070_15_gram5
private theorem box11070_15_gram3_checked : box11070_15_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram3_run box11070_15_gram3_left_eq box11070_15_gram3_right_eq box11070_15_gram4_checked box11070_15_gram5_checked

private def box11070_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4))).map Grid.toRows)
private def box11070_15_gram12_run0 : Option (Grid 12) := box11070_15_gram12_run0Rows.map Grid.ofRows
private theorem box11070_15_gram12_run0_eq : (box11070_15_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4)) = box11070_15_gram12_run0 := by decide +kernel

private theorem box11070_15_gram12_run : box11070_15_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4) = box11070_15_gram12_run0 :=
  box11070_15_gram12_run0_eq

private def box11070_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram12_run0 0 0 6 10 (-166942216987503) false).map Grid.toRows)
private def box11070_15_gram12_left : Option (Grid 12) := box11070_15_gram12_leftRows.map Grid.ofRows
private theorem box11070_15_gram12_left_eq : splitChild? row11070Orientation.signs box11070_15_gram12_run0 0 0 6 10 (-166942216987503) false = box11070_15_gram12_left := by decide +kernel

private def box11070_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram12_run0 0 0 6 10 (-166942216987503) true).map Grid.toRows)
private def box11070_15_gram12_right : Option (Grid 12) := box11070_15_gram12_rightRows.map Grid.ofRows
private theorem box11070_15_gram12_right_eq : splitChild? row11070Orientation.signs box11070_15_gram12_run0 0 0 6 10 (-166942216987503) true = box11070_15_gram12_right := by decide +kernel

private def box11070_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram12_left.bind (run row11070Orientation.signs 1 0xa062))).map Grid.toRows)
private def box11070_15_gram13_run0 : Option (Grid 12) := box11070_15_gram13_run0Rows.map Grid.ofRows
private theorem box11070_15_gram13_run0_eq : (box11070_15_gram12_left.bind (run row11070Orientation.signs 1 0xa062)) = box11070_15_gram13_run0 := by decide +kernel

private theorem box11070_15_gram13_run : box11070_15_gram12_left.bind (run row11070Orientation.signs 1 0xa062) = box11070_15_gram13_run0 :=
  box11070_15_gram13_run0_eq

def box11070_15_gram13 : Tree 12 := .close 1 0xa062
private theorem box11070_15_gram13_checked : box11070_15_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram13_run (by decide +kernel)

private def box11070_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box11070_15_gram14_run0 : Option (Grid 12) := box11070_15_gram14_run0Rows.map Grid.ofRows
private theorem box11070_15_gram14_run0_eq : (box11070_15_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964)) = box11070_15_gram14_run0 := by decide +kernel

private theorem box11070_15_gram14_run : box11070_15_gram12_right.bind (run row11070Orientation.signs 2 0x92a6a964) = box11070_15_gram14_run0 :=
  box11070_15_gram14_run0_eq

private def box11070_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram14_run0 0 0 4 5 (92294562625475) false).map Grid.toRows)
private def box11070_15_gram14_left : Option (Grid 12) := box11070_15_gram14_leftRows.map Grid.ofRows
private theorem box11070_15_gram14_left_eq : splitChild? row11070Orientation.signs box11070_15_gram14_run0 0 0 4 5 (92294562625475) false = box11070_15_gram14_left := by decide +kernel

private def box11070_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram14_run0 0 0 4 5 (92294562625475) true).map Grid.toRows)
private def box11070_15_gram14_right : Option (Grid 12) := box11070_15_gram14_rightRows.map Grid.ofRows
private theorem box11070_15_gram14_right_eq : splitChild? row11070Orientation.signs box11070_15_gram14_run0 0 0 4 5 (92294562625475) true = box11070_15_gram14_right := by decide +kernel

private def box11070_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram14_left.bind (run row11070Orientation.signs 29 0x8694847587535342429692a882a5a254429692a882a5a254429692a882a5a254429692a882a574656574a254429692a874a582a574657654a254))).map Grid.toRows)
private def box11070_15_gram15_run0 : Option (Grid 12) := box11070_15_gram15_run0Rows.map Grid.ofRows
private theorem box11070_15_gram15_run0_eq : (box11070_15_gram14_left.bind (run row11070Orientation.signs 29 0x8694847587535342429692a882a5a254429692a882a5a254429692a882a5a254429692a882a574656574a254429692a874a582a574657654a254)) = box11070_15_gram15_run0 := by decide +kernel

private theorem box11070_15_gram15_run : box11070_15_gram14_left.bind (run row11070Orientation.signs 29 0x8694847587535342429692a882a5a254429692a882a5a254429692a882a5a254429692a882a574656574a254429692a874a582a574657654a254) = box11070_15_gram15_run0 :=
  box11070_15_gram15_run0_eq

private def box11070_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram15_run0 0 0 6 10 (-148938586246372) false).map Grid.toRows)
private def box11070_15_gram15_left : Option (Grid 12) := box11070_15_gram15_leftRows.map Grid.ofRows
private theorem box11070_15_gram15_left_eq : splitChild? row11070Orientation.signs box11070_15_gram15_run0 0 0 6 10 (-148938586246372) false = box11070_15_gram15_left := by decide +kernel

private def box11070_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram15_run0 0 0 6 10 (-148938586246372) true).map Grid.toRows)
private def box11070_15_gram15_right : Option (Grid 12) := box11070_15_gram15_rightRows.map Grid.ofRows
private theorem box11070_15_gram15_right_eq : splitChild? row11070Orientation.signs box11070_15_gram15_run0 0 0 6 10 (-148938586246372) true = box11070_15_gram15_right := by decide +kernel

private def box11070_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram15_left.bind (run row11070Orientation.signs 3 0x86a986a5a964))).map Grid.toRows)
private def box11070_15_gram16_run0 : Option (Grid 12) := box11070_15_gram16_run0Rows.map Grid.ofRows
private theorem box11070_15_gram16_run0_eq : (box11070_15_gram15_left.bind (run row11070Orientation.signs 3 0x86a986a5a964)) = box11070_15_gram16_run0 := by decide +kernel

private theorem box11070_15_gram16_run : box11070_15_gram15_left.bind (run row11070Orientation.signs 3 0x86a986a5a964) = box11070_15_gram16_run0 :=
  box11070_15_gram16_run0_eq

def box11070_15_gram16 : Tree 12 := .close 3 0x86a986a5a964
private theorem box11070_15_gram16_checked : box11070_15_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram16_run (by decide +kernel)

private def box11070_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram15_right.bind (run row11070Orientation.signs 13 0x84767685867584758765846565747654876174ba86a9b4a6a964))).map Grid.toRows)
private def box11070_15_gram17_run0 : Option (Grid 12) := box11070_15_gram17_run0Rows.map Grid.ofRows
private theorem box11070_15_gram17_run0_eq : (box11070_15_gram15_right.bind (run row11070Orientation.signs 13 0x84767685867584758765846565747654876174ba86a9b4a6a964)) = box11070_15_gram17_run0 := by decide +kernel

private theorem box11070_15_gram17_run : box11070_15_gram15_right.bind (run row11070Orientation.signs 13 0x84767685867584758765846565747654876174ba86a9b4a6a964) = box11070_15_gram17_run0 :=
  box11070_15_gram17_run0_eq

def box11070_15_gram17 : Tree 12 := .close 13 0x84767685867584758765846565747654876174ba86a9b4a6a964
private theorem box11070_15_gram17_checked : box11070_15_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram17_run (by decide +kernel)

def box11070_15_gram15 : Tree 12 := .split 29 0x8694847587535342429692a882a5a254429692a882a5a254429692a882a5a254429692a882a574656574a254429692a874a582a574657654a254 6 10 (-148938586246372) box11070_15_gram16 box11070_15_gram17
private theorem box11070_15_gram15_checked : box11070_15_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram15_run box11070_15_gram15_left_eq box11070_15_gram15_right_eq box11070_15_gram16_checked box11070_15_gram17_checked

private def box11070_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654845274a542a5847574656574875374525342))).map Grid.toRows)
private def box11070_15_gram18_run0 : Option (Grid 12) := box11070_15_gram18_run0Rows.map Grid.ofRows
private theorem box11070_15_gram18_run0_eq : (box11070_15_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654845274a542a5847574656574875374525342)) = box11070_15_gram18_run0 := by decide +kernel

private theorem box11070_15_gram18_run : box11070_15_gram14_right.bind (run row11070Orientation.signs 16 0x8496867584758765869465747654845274a542a5847574656574875374525342) = box11070_15_gram18_run0 :=
  box11070_15_gram18_run0_eq

def box11070_15_gram18 : Tree 12 := .close 16 0x8496867584758765869465747654845274a542a5847574656574875374525342
private theorem box11070_15_gram18_checked : box11070_15_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram18_run (by decide +kernel)

def box11070_15_gram14 : Tree 12 := .split 2 0x92a6a964 4 5 (92294562625475) box11070_15_gram15 box11070_15_gram18
private theorem box11070_15_gram14_checked : box11070_15_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram14_run box11070_15_gram14_left_eq box11070_15_gram14_right_eq box11070_15_gram15_checked box11070_15_gram18_checked

def box11070_15_gram12 : Tree 12 := .split 3 0x74a5a76565a4 6 10 (-166942216987503) box11070_15_gram13 box11070_15_gram14
private theorem box11070_15_gram12_checked : box11070_15_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram12_run box11070_15_gram12_left_eq box11070_15_gram12_right_eq box11070_15_gram13_checked box11070_15_gram14_checked

def box11070_15_gram2 : Tree 12 := .split 0 0x0 4 5 (71488499068184) box11070_15_gram3 box11070_15_gram12
private theorem box11070_15_gram2_checked : box11070_15_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram2_run box11070_15_gram2_left_eq box11070_15_gram2_right_eq box11070_15_gram3_checked box11070_15_gram12_checked

private theorem box11070_15_gram19_run : box11070_15_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_15_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_15_gram1_right

private def box11070_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram1_right 0 0 4 5 (71488499068184) false).map Grid.toRows)
private def box11070_15_gram19_left : Option (Grid 12) := box11070_15_gram19_leftRows.map Grid.ofRows
private theorem box11070_15_gram19_left_eq : splitChild? row11070Orientation.signs box11070_15_gram1_right 0 0 4 5 (71488499068184) false = box11070_15_gram19_left := by decide +kernel

private def box11070_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram1_right 0 0 4 5 (71488499068184) true).map Grid.toRows)
private def box11070_15_gram19_right : Option (Grid 12) := box11070_15_gram19_rightRows.map Grid.ofRows
private theorem box11070_15_gram19_right_eq : splitChild? row11070Orientation.signs box11070_15_gram1_right 0 0 4 5 (71488499068184) true = box11070_15_gram19_right := by decide +kernel

private theorem box11070_15_gram20_run : box11070_15_gram19_left.bind (run row11070Orientation.signs 0 0x0) = box11070_15_gram19_left :=
  run_from_zero row11070Orientation.signs 0 box11070_15_gram19_left

private def box11070_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram19_left 0 0 6 10 (-91553004433140) false).map Grid.toRows)
private def box11070_15_gram20_left : Option (Grid 12) := box11070_15_gram20_leftRows.map Grid.ofRows
private theorem box11070_15_gram20_left_eq : splitChild? row11070Orientation.signs box11070_15_gram19_left 0 0 6 10 (-91553004433140) false = box11070_15_gram20_left := by decide +kernel

private def box11070_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram19_left 0 0 6 10 (-91553004433140) true).map Grid.toRows)
private def box11070_15_gram20_right : Option (Grid 12) := box11070_15_gram20_rightRows.map Grid.ofRows
private theorem box11070_15_gram20_right_eq : splitChild? row11070Orientation.signs box11070_15_gram19_left 0 0 6 10 (-91553004433140) true = box11070_15_gram20_right := by decide +kernel

private theorem box11070_15_gram21_run : box11070_15_gram20_left.bind (run row11070Orientation.signs 0 0x0) = box11070_15_gram20_left :=
  run_from_zero row11070Orientation.signs 0 box11070_15_gram20_left

private def box11070_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram20_left 0 0 4 5 (50682435510893) false).map Grid.toRows)
private def box11070_15_gram21_left : Option (Grid 12) := box11070_15_gram21_leftRows.map Grid.ofRows
private theorem box11070_15_gram21_left_eq : splitChild? row11070Orientation.signs box11070_15_gram20_left 0 0 4 5 (50682435510893) false = box11070_15_gram21_left := by decide +kernel

private def box11070_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram20_left 0 0 4 5 (50682435510893) true).map Grid.toRows)
private def box11070_15_gram21_right : Option (Grid 12) := box11070_15_gram21_rightRows.map Grid.ofRows
private theorem box11070_15_gram21_right_eq : splitChild? row11070Orientation.signs box11070_15_gram20_left 0 0 4 5 (50682435510893) true = box11070_15_gram21_right := by decide +kernel

private def box11070_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram21_left.bind (run row11070Orientation.signs 4 0x873274a582a5a254))).map Grid.toRows)
private def box11070_15_gram22_run0 : Option (Grid 12) := box11070_15_gram22_run0Rows.map Grid.ofRows
private theorem box11070_15_gram22_run0_eq : (box11070_15_gram21_left.bind (run row11070Orientation.signs 4 0x873274a582a5a254)) = box11070_15_gram22_run0 := by decide +kernel

private theorem box11070_15_gram22_run : box11070_15_gram21_left.bind (run row11070Orientation.signs 4 0x873274a582a5a254) = box11070_15_gram22_run0 :=
  box11070_15_gram22_run0_eq

private def box11070_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram22_run0 0 0 6 10 (-111243979969190) false).map Grid.toRows)
private def box11070_15_gram22_left : Option (Grid 12) := box11070_15_gram22_leftRows.map Grid.ofRows
private theorem box11070_15_gram22_left_eq : splitChild? row11070Orientation.signs box11070_15_gram22_run0 0 0 6 10 (-111243979969190) false = box11070_15_gram22_left := by decide +kernel

private def box11070_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram22_run0 0 0 6 10 (-111243979969190) true).map Grid.toRows)
private def box11070_15_gram22_right : Option (Grid 12) := box11070_15_gram22_rightRows.map Grid.ofRows
private theorem box11070_15_gram22_right_eq : splitChild? row11070Orientation.signs box11070_15_gram22_run0 0 0 6 10 (-111243979969190) true = box11070_15_gram22_right := by decide +kernel

private def box11070_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram22_left.bind (run row11070Orientation.signs 32 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b8758265876186a9b5a48694b564765497ba74ba84a9b9a6b4a69785a76595a465a4a964))).map Grid.toRows)
private def box11070_15_gram23_run0 : Option (Grid 12) := box11070_15_gram23_run0Rows.map Grid.ofRows
private theorem box11070_15_gram23_run0_eq : (box11070_15_gram22_left.bind (run row11070Orientation.signs 32 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b8758265876186a9b5a48694b564765497ba74ba84a9b9a6b4a69785a76595a465a4a964)) = box11070_15_gram23_run0 := by decide +kernel

private def box11070_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram23_run0.bind (run row11070Orientation.signs 2 0xa798a897))).map Grid.toRows)
private def box11070_15_gram23_run32 : Option (Grid 12) := box11070_15_gram23_run32Rows.map Grid.ofRows
private theorem box11070_15_gram23_run32_eq : (box11070_15_gram23_run0.bind (run row11070Orientation.signs 2 0xa798a897)) = box11070_15_gram23_run32 := by decide +kernel

private theorem box11070_15_gram23_run : box11070_15_gram22_left.bind (run row11070Orientation.signs 34 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b8758265876186a9b5a48694b564765497ba74ba84a9b9a6b4a69785a76595a465a4a964) = box11070_15_gram23_run32 :=
  run_from_eq row11070Orientation.signs 32 2 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b8758265876186a9b5a48694b564765497ba74ba84a9b9a6b4a69785a76595a465a4a964 box11070_15_gram23_run0_eq (box11070_15_gram23_run32_eq)

def box11070_15_gram23 : Tree 12 := .close 34 0xa798a897a8b6a7b687b697857685b87595648742b8a9b5a865a8b8a6b8968496b8758265876186a9b5a48694b564765497ba74ba84a9b9a6b4a69785a76595a465a4a964
private theorem box11070_15_gram23_checked : box11070_15_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram23_run (by decide +kernel)

private def box11070_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram22_right.bind (run row11070Orientation.signs 25 0xb875b5a4b8a9b5a8a8b6b486b87587bab5a8b875a7658742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964))).map Grid.toRows)
private def box11070_15_gram24_run0 : Option (Grid 12) := box11070_15_gram24_run0Rows.map Grid.ofRows
private theorem box11070_15_gram24_run0_eq : (box11070_15_gram22_right.bind (run row11070Orientation.signs 25 0xb875b5a4b8a9b5a8a8b6b486b87587bab5a8b875a7658742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964)) = box11070_15_gram24_run0 := by decide +kernel

private theorem box11070_15_gram24_run : box11070_15_gram22_right.bind (run row11070Orientation.signs 25 0xb875b5a4b8a9b5a8a8b6b486b87587bab5a8b875a7658742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964) = box11070_15_gram24_run0 :=
  box11070_15_gram24_run0_eq

def box11070_15_gram24 : Tree 12 := .close 25 0xb875b5a4b8a9b5a8a8b6b486b87587bab5a8b875a7658742b8a9b5a865a8b8a6b89684968265b5a486a9b4a6746565a4a964
private theorem box11070_15_gram24_checked : box11070_15_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram22_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram24_run (by decide +kernel)

def box11070_15_gram22 : Tree 12 := .split 4 0x873274a582a5a254 6 10 (-111243979969190) box11070_15_gram23 box11070_15_gram24
private theorem box11070_15_gram22_checked : box11070_15_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram22_run box11070_15_gram22_left_eq box11070_15_gram22_right_eq box11070_15_gram23_checked box11070_15_gram24_checked

private def box11070_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254))).map Grid.toRows)
private def box11070_15_gram25_run0 : Option (Grid 12) := box11070_15_gram25_run0Rows.map Grid.ofRows
private theorem box11070_15_gram25_run0_eq : (box11070_15_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254)) = box11070_15_gram25_run0 := by decide +kernel

private theorem box11070_15_gram25_run : box11070_15_gram21_right.bind (run row11070Orientation.signs 2 0x82a5a254) = box11070_15_gram25_run0 :=
  box11070_15_gram25_run0_eq

private def box11070_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram25_run0 0 0 6 10 (-111243979969190) false).map Grid.toRows)
private def box11070_15_gram25_left : Option (Grid 12) := box11070_15_gram25_leftRows.map Grid.ofRows
private theorem box11070_15_gram25_left_eq : splitChild? row11070Orientation.signs box11070_15_gram25_run0 0 0 6 10 (-111243979969190) false = box11070_15_gram25_left := by decide +kernel

private def box11070_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram25_run0 0 0 6 10 (-111243979969190) true).map Grid.toRows)
private def box11070_15_gram25_right : Option (Grid 12) := box11070_15_gram25_rightRows.map Grid.ofRows
private theorem box11070_15_gram25_right_eq : splitChild? row11070Orientation.signs box11070_15_gram25_run0 0 0 6 10 (-111243979969190) true = box11070_15_gram25_right := by decide +kernel

private def box11070_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram25_left.bind (run row11070Orientation.signs 25 0x86548472874274ba82a9a7b67685728582656574876186a9a7b5b5a48694765484a992a8b4a692a674a5a765746565a4a964))).map Grid.toRows)
private def box11070_15_gram26_run0 : Option (Grid 12) := box11070_15_gram26_run0Rows.map Grid.ofRows
private theorem box11070_15_gram26_run0_eq : (box11070_15_gram25_left.bind (run row11070Orientation.signs 25 0x86548472874274ba82a9a7b67685728582656574876186a9a7b5b5a48694765484a992a8b4a692a674a5a765746565a4a964)) = box11070_15_gram26_run0 := by decide +kernel

private theorem box11070_15_gram26_run : box11070_15_gram25_left.bind (run row11070Orientation.signs 25 0x86548472874274ba82a9a7b67685728582656574876186a9a7b5b5a48694765484a992a8b4a692a674a5a765746565a4a964) = box11070_15_gram26_run0 :=
  box11070_15_gram26_run0_eq

def box11070_15_gram26 : Tree 12 := .close 25 0x86548472874274ba82a9a7b67685728582656574876186a9a7b5b5a48694765484a992a8b4a692a674a5a765746565a4a964
private theorem box11070_15_gram26_checked : box11070_15_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram26_run (by decide +kernel)

private def box11070_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram25_right.bind (run row11070Orientation.signs 15 0x6485847584657465657487647654865286a984a974a5a765746565a4a964))).map Grid.toRows)
private def box11070_15_gram27_run0 : Option (Grid 12) := box11070_15_gram27_run0Rows.map Grid.ofRows
private theorem box11070_15_gram27_run0_eq : (box11070_15_gram25_right.bind (run row11070Orientation.signs 15 0x6485847584657465657487647654865286a984a974a5a765746565a4a964)) = box11070_15_gram27_run0 := by decide +kernel

private theorem box11070_15_gram27_run : box11070_15_gram25_right.bind (run row11070Orientation.signs 15 0x6485847584657465657487647654865286a984a974a5a765746565a4a964) = box11070_15_gram27_run0 :=
  box11070_15_gram27_run0_eq

def box11070_15_gram27 : Tree 12 := .close 15 0x6485847584657465657487647654865286a984a974a5a765746565a4a964
private theorem box11070_15_gram27_checked : box11070_15_gram27.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram27_run (by decide +kernel)

def box11070_15_gram25 : Tree 12 := .split 2 0x82a5a254 6 10 (-111243979969190) box11070_15_gram26 box11070_15_gram27
private theorem box11070_15_gram25_checked : box11070_15_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram25_run box11070_15_gram25_left_eq box11070_15_gram25_right_eq box11070_15_gram26_checked box11070_15_gram27_checked

def box11070_15_gram21 : Tree 12 := .split 0 0x0 4 5 (50682435510893) box11070_15_gram22 box11070_15_gram25
private theorem box11070_15_gram21_checked : box11070_15_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram21_run box11070_15_gram21_left_eq box11070_15_gram21_right_eq box11070_15_gram22_checked box11070_15_gram25_checked

private def box11070_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram20_right.bind (run row11070Orientation.signs 16 0xa6b9b9a6b4a6b1a4a964a6b9b9a6a964a6b9b9a6a964a6b9a9b6b9a6b4a6a164))).map Grid.toRows)
private def box11070_15_gram28_run0 : Option (Grid 12) := box11070_15_gram28_run0Rows.map Grid.ofRows
private theorem box11070_15_gram28_run0_eq : (box11070_15_gram20_right.bind (run row11070Orientation.signs 16 0xa6b9b9a6b4a6b1a4a964a6b9b9a6a964a6b9b9a6a964a6b9a9b6b9a6b4a6a164)) = box11070_15_gram28_run0 := by decide +kernel

private theorem box11070_15_gram28_run : box11070_15_gram20_right.bind (run row11070Orientation.signs 16 0xa6b9b9a6b4a6b1a4a964a6b9b9a6a964a6b9b9a6a964a6b9a9b6b9a6b4a6a164) = box11070_15_gram28_run0 :=
  box11070_15_gram28_run0_eq

private def box11070_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram28_run0 0 0 4 5 (50682435510893) false).map Grid.toRows)
private def box11070_15_gram28_left : Option (Grid 12) := box11070_15_gram28_leftRows.map Grid.ofRows
private theorem box11070_15_gram28_left_eq : splitChild? row11070Orientation.signs box11070_15_gram28_run0 0 0 4 5 (50682435510893) false = box11070_15_gram28_left := by decide +kernel

private def box11070_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram28_run0 0 0 4 5 (50682435510893) true).map Grid.toRows)
private def box11070_15_gram28_right : Option (Grid 12) := box11070_15_gram28_rightRows.map Grid.ofRows
private theorem box11070_15_gram28_right_eq : splitChild? row11070Orientation.signs box11070_15_gram28_run0 0 0 4 5 (50682435510893) true = box11070_15_gram28_right := by decide +kernel

private def box11070_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram28_left.bind (run row11070Orientation.signs 4 0x76b1765474a565a4))).map Grid.toRows)
private def box11070_15_gram29_run0 : Option (Grid 12) := box11070_15_gram29_run0Rows.map Grid.ofRows
private theorem box11070_15_gram29_run0_eq : (box11070_15_gram28_left.bind (run row11070Orientation.signs 4 0x76b1765474a565a4)) = box11070_15_gram29_run0 := by decide +kernel

private theorem box11070_15_gram29_run : box11070_15_gram28_left.bind (run row11070Orientation.signs 4 0x76b1765474a565a4) = box11070_15_gram29_run0 :=
  box11070_15_gram29_run0_eq

private def box11070_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram29_run0 0 0 6 10 (-74181766622169) false).map Grid.toRows)
private def box11070_15_gram29_left : Option (Grid 12) := box11070_15_gram29_leftRows.map Grid.ofRows
private theorem box11070_15_gram29_left_eq : splitChild? row11070Orientation.signs box11070_15_gram29_run0 0 0 6 10 (-74181766622169) false = box11070_15_gram29_left := by decide +kernel

private def box11070_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram29_run0 0 0 6 10 (-74181766622169) true).map Grid.toRows)
private def box11070_15_gram29_right : Option (Grid 12) := box11070_15_gram29_rightRows.map Grid.ofRows
private theorem box11070_15_gram29_right_eq : splitChild? row11070Orientation.signs box11070_15_gram29_run0 0 0 6 10 (-74181766622169) true = box11070_15_gram29_right := by decide +kernel

private def box11070_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram29_left.bind (run row11070Orientation.signs 15 0x948686a584baa8b9b875b5a8b8a687a6b896a7b5b8a5b5a486a9b4a6a964))).map Grid.toRows)
private def box11070_15_gram30_run0 : Option (Grid 12) := box11070_15_gram30_run0Rows.map Grid.ofRows
private theorem box11070_15_gram30_run0_eq : (box11070_15_gram29_left.bind (run row11070Orientation.signs 15 0x948686a584baa8b9b875b5a8b8a687a6b896a7b5b8a5b5a486a9b4a6a964)) = box11070_15_gram30_run0 := by decide +kernel

private theorem box11070_15_gram30_run : box11070_15_gram29_left.bind (run row11070Orientation.signs 15 0x948686a584baa8b9b875b5a8b8a687a6b896a7b5b8a5b5a486a9b4a6a964) = box11070_15_gram30_run0 :=
  box11070_15_gram30_run0_eq

def box11070_15_gram30 : Tree 12 := .close 15 0x948686a584baa8b9b875b5a8b8a687a6b896a7b5b8a5b5a486a9b4a6a964
private theorem box11070_15_gram30_checked : box11070_15_gram30.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram30_run (by decide +kernel)

private def box11070_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram29_right.bind (run row11070Orientation.signs 2 0xa694a9b6))).map Grid.toRows)
private def box11070_15_gram31_run0 : Option (Grid 12) := box11070_15_gram31_run0Rows.map Grid.ofRows
private theorem box11070_15_gram31_run0_eq : (box11070_15_gram29_right.bind (run row11070Orientation.signs 2 0xa694a9b6)) = box11070_15_gram31_run0 := by decide +kernel

private theorem box11070_15_gram31_run : box11070_15_gram29_right.bind (run row11070Orientation.signs 2 0xa694a9b6) = box11070_15_gram31_run0 :=
  box11070_15_gram31_run0_eq

def box11070_15_gram31 : Tree 12 := .close 2 0xa694a9b6
private theorem box11070_15_gram31_checked : box11070_15_gram31.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram31_run (by decide +kernel)

def box11070_15_gram29 : Tree 12 := .split 4 0x76b1765474a565a4 6 10 (-74181766622169) box11070_15_gram30 box11070_15_gram31
private theorem box11070_15_gram29_checked : box11070_15_gram29.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram29_run box11070_15_gram29_left_eq box11070_15_gram29_right_eq box11070_15_gram30_checked box11070_15_gram31_checked

private def box11070_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram28_right.bind (run row11070Orientation.signs 18 0x849684758694849674b574a58475b57486528732a7b574b574a582a5a765b5a465a4a254))).map Grid.toRows)
private def box11070_15_gram32_run0 : Option (Grid 12) := box11070_15_gram32_run0Rows.map Grid.ofRows
private theorem box11070_15_gram32_run0_eq : (box11070_15_gram28_right.bind (run row11070Orientation.signs 18 0x849684758694849674b574a58475b57486528732a7b574b574a582a5a765b5a465a4a254)) = box11070_15_gram32_run0 := by decide +kernel

private theorem box11070_15_gram32_run : box11070_15_gram28_right.bind (run row11070Orientation.signs 18 0x849684758694849674b574a58475b57486528732a7b574b574a582a5a765b5a465a4a254) = box11070_15_gram32_run0 :=
  box11070_15_gram32_run0_eq

def box11070_15_gram32 : Tree 12 := .close 18 0x849684758694849674b574a58475b57486528732a7b574b574a582a5a765b5a465a4a254
private theorem box11070_15_gram32_checked : box11070_15_gram32.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram32_run (by decide +kernel)

def box11070_15_gram28 : Tree 12 := .split 16 0xa6b9b9a6b4a6b1a4a964a6b9b9a6a964a6b9b9a6a964a6b9a9b6b9a6b4a6a164 4 5 (50682435510893) box11070_15_gram29 box11070_15_gram32
private theorem box11070_15_gram28_checked : box11070_15_gram28.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram20_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram28_run box11070_15_gram28_left_eq box11070_15_gram28_right_eq box11070_15_gram29_checked box11070_15_gram32_checked

def box11070_15_gram20 : Tree 12 := .split 0 0x0 6 10 (-91553004433140) box11070_15_gram21 box11070_15_gram28
private theorem box11070_15_gram20_checked : box11070_15_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram20_run box11070_15_gram20_left_eq box11070_15_gram20_right_eq box11070_15_gram21_checked box11070_15_gram28_checked

private def box11070_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram19_right.bind (run row11070Orientation.signs 2 0x87535342))).map Grid.toRows)
private def box11070_15_gram33_run0 : Option (Grid 12) := box11070_15_gram33_run0Rows.map Grid.ofRows
private theorem box11070_15_gram33_run0_eq : (box11070_15_gram19_right.bind (run row11070Orientation.signs 2 0x87535342)) = box11070_15_gram33_run0 := by decide +kernel

private theorem box11070_15_gram33_run : box11070_15_gram19_right.bind (run row11070Orientation.signs 2 0x87535342) = box11070_15_gram33_run0 :=
  box11070_15_gram33_run0_eq

private def box11070_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram33_run0 0 0 6 10 (-91553004433140) false).map Grid.toRows)
private def box11070_15_gram33_left : Option (Grid 12) := box11070_15_gram33_leftRows.map Grid.ofRows
private theorem box11070_15_gram33_left_eq : splitChild? row11070Orientation.signs box11070_15_gram33_run0 0 0 6 10 (-91553004433140) false = box11070_15_gram33_left := by decide +kernel

private def box11070_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram33_run0 0 0 6 10 (-91553004433140) true).map Grid.toRows)
private def box11070_15_gram33_right : Option (Grid 12) := box11070_15_gram33_rightRows.map Grid.ofRows
private theorem box11070_15_gram33_right_eq : splitChild? row11070Orientation.signs box11070_15_gram33_run0 0 0 6 10 (-91553004433140) true = box11070_15_gram33_right := by decide +kernel

private def box11070_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram33_left.bind (run row11070Orientation.signs 6 0x74a57465a7b5b5a4b4a6a964))).map Grid.toRows)
private def box11070_15_gram34_run0 : Option (Grid 12) := box11070_15_gram34_run0Rows.map Grid.ofRows
private theorem box11070_15_gram34_run0_eq : (box11070_15_gram33_left.bind (run row11070Orientation.signs 6 0x74a57465a7b5b5a4b4a6a964)) = box11070_15_gram34_run0 := by decide +kernel

private theorem box11070_15_gram34_run : box11070_15_gram33_left.bind (run row11070Orientation.signs 6 0x74a57465a7b5b5a4b4a6a964) = box11070_15_gram34_run0 :=
  box11070_15_gram34_run0_eq

private def box11070_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram34_run0 0 0 4 5 (92294562625475) false).map Grid.toRows)
private def box11070_15_gram34_left : Option (Grid 12) := box11070_15_gram34_leftRows.map Grid.ofRows
private theorem box11070_15_gram34_left_eq : splitChild? row11070Orientation.signs box11070_15_gram34_run0 0 0 4 5 (92294562625475) false = box11070_15_gram34_left := by decide +kernel

private def box11070_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_15_gram34_run0 0 0 4 5 (92294562625475) true).map Grid.toRows)
private def box11070_15_gram34_right : Option (Grid 12) := box11070_15_gram34_rightRows.map Grid.ofRows
private theorem box11070_15_gram34_right_eq : splitChild? row11070Orientation.signs box11070_15_gram34_run0 0 0 4 5 (92294562625475) true = box11070_15_gram34_right := by decide +kernel

private def box11070_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram34_left.bind (run row11070Orientation.signs 15 0x84767685846574656574765486a974a58694a7b584757465b5a465a46574))).map Grid.toRows)
private def box11070_15_gram35_run0 : Option (Grid 12) := box11070_15_gram35_run0Rows.map Grid.ofRows
private theorem box11070_15_gram35_run0_eq : (box11070_15_gram34_left.bind (run row11070Orientation.signs 15 0x84767685846574656574765486a974a58694a7b584757465b5a465a46574)) = box11070_15_gram35_run0 := by decide +kernel

private theorem box11070_15_gram35_run : box11070_15_gram34_left.bind (run row11070Orientation.signs 15 0x84767685846574656574765486a974a58694a7b584757465b5a465a46574) = box11070_15_gram35_run0 :=
  box11070_15_gram35_run0_eq

def box11070_15_gram35 : Tree 12 := .close 15 0x84767685846574656574765486a974a58694a7b584757465b5a465a46574
private theorem box11070_15_gram35_checked : box11070_15_gram35.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box11070_15_gram35_run (by decide +kernel)

private def box11070_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram34_right.bind (run row11070Orientation.signs 15 0xa986867586946574765474a58475746565a46574a7647654875374525342))).map Grid.toRows)
private def box11070_15_gram36_run0 : Option (Grid 12) := box11070_15_gram36_run0Rows.map Grid.ofRows
private theorem box11070_15_gram36_run0_eq : (box11070_15_gram34_right.bind (run row11070Orientation.signs 15 0xa986867586946574765474a58475746565a46574a7647654875374525342)) = box11070_15_gram36_run0 := by decide +kernel

private theorem box11070_15_gram36_run : box11070_15_gram34_right.bind (run row11070Orientation.signs 15 0xa986867586946574765474a58475746565a46574a7647654875374525342) = box11070_15_gram36_run0 :=
  box11070_15_gram36_run0_eq

def box11070_15_gram36 : Tree 12 := .close 15 0xa986867586946574765474a58475746565a46574a7647654875374525342
private theorem box11070_15_gram36_checked : box11070_15_gram36.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram36_run (by decide +kernel)

def box11070_15_gram34 : Tree 12 := .split 6 0x74a57465a7b5b5a4b4a6a964 4 5 (92294562625475) box11070_15_gram35 box11070_15_gram36
private theorem box11070_15_gram34_checked : box11070_15_gram34.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram34_run box11070_15_gram34_left_eq box11070_15_gram34_right_eq box11070_15_gram35_checked box11070_15_gram36_checked

private def box11070_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram33_right.bind (run row11070Orientation.signs 19 0x54bab4a5b5a4b57454bab4a674b574a5b571a6b951b7b9a6a7b5b5a4b1a4a964b4a651a4a164))).map Grid.toRows)
private def box11070_15_gram37_run0 : Option (Grid 12) := box11070_15_gram37_run0Rows.map Grid.ofRows
private theorem box11070_15_gram37_run0_eq : (box11070_15_gram33_right.bind (run row11070Orientation.signs 19 0x54bab4a5b5a4b57454bab4a674b574a5b571a6b951b7b9a6a7b5b5a4b1a4a964b4a651a4a164)) = box11070_15_gram37_run0 := by decide +kernel

private theorem box11070_15_gram37_run : box11070_15_gram33_right.bind (run row11070Orientation.signs 19 0x54bab4a5b5a4b57454bab4a674b574a5b571a6b951b7b9a6a7b5b5a4b1a4a964b4a651a4a164) = box11070_15_gram37_run0 :=
  box11070_15_gram37_run0_eq

def box11070_15_gram37 : Tree 12 := .close 19 0x54bab4a5b5a4b57454bab4a674b574a5b571a6b951b7b9a6a7b5b5a4b1a4a964b4a651a4a164
private theorem box11070_15_gram37_checked : box11070_15_gram37.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram37_run (by decide +kernel)

def box11070_15_gram33 : Tree 12 := .split 2 0x87535342 6 10 (-91553004433140) box11070_15_gram34 box11070_15_gram37
private theorem box11070_15_gram33_checked : box11070_15_gram33.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram33_run box11070_15_gram33_left_eq box11070_15_gram33_right_eq box11070_15_gram34_checked box11070_15_gram37_checked

def box11070_15_gram19 : Tree 12 := .split 0 0x0 4 5 (71488499068184) box11070_15_gram20 box11070_15_gram33
private theorem box11070_15_gram19_checked : box11070_15_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_15_gram19_run box11070_15_gram19_left_eq box11070_15_gram19_right_eq box11070_15_gram20_checked box11070_15_gram33_checked

def box11070_15_gram1 : Tree 12 := .split 0 0x0 6 10 (-130934955505240) box11070_15_gram2 box11070_15_gram19
private theorem box11070_15_gram1_checked : box11070_15_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_15_gram1_run box11070_15_gram1_left_eq box11070_15_gram1_right_eq box11070_15_gram2_checked box11070_15_gram19_checked

private def box11070_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_15_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_15_gram38_run0 : Option (Grid 12) := box11070_15_gram38_run0Rows.map Grid.ofRows
private theorem box11070_15_gram38_run0_eq : (box11070_15_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_15_gram38_run0 := by decide +kernel

private theorem box11070_15_gram38_run : box11070_15_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_15_gram38_run0 :=
  box11070_15_gram38_run0_eq

def box11070_15_gram38 : Tree 12 := .close 1 0x42a5
private theorem box11070_15_gram38_checked : box11070_15_gram38.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_15_gram38_run (by decide +kernel)

def box11070_15_gram0 : Tree 12 := .split 1 0xa6b9 4 5 (113100626182766) box11070_15_gram1 box11070_15_gram38
private theorem box11070_15_gram0_checked : box11070_15_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_15_start = true :=
  Tree.checkToFrom_split_eq box11070_15_gram0_run box11070_15_gram0_left_eq box11070_15_gram0_right_eq box11070_15_gram1_checked box11070_15_gram38_checked

def box11070_15 : CoherenceTree 12 := .box box11070_15_gram0

theorem box11070_15_checked : box11070_15.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11070_15_gram0)
    box11070_15_start_eq box11070_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
