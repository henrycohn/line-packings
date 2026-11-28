module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11070_8_start : Option (Grid 12) := box11070_8_startRows.map Grid.ofRows
private theorem box11070_8_start_eq : (some (angleStart row11070Pattern row11070Cuts (206743370393976, 207112806300908))) = box11070_8_start := by decide +kernel

private def box11070_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_start.bind (run row11070Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box11070_8_gram0_run0 : Option (Grid 12) := box11070_8_gram0_run0Rows.map Grid.ofRows
private theorem box11070_8_gram0_run0_eq : (box11070_8_start.bind (run row11070Orientation.signs 1 0xa6b9)) = box11070_8_gram0_run0 := by decide +kernel

private theorem box11070_8_gram0_run : box11070_8_start.bind (run row11070Orientation.signs 1 0xa6b9) = box11070_8_gram0_run0 :=
  box11070_8_gram0_run0_eq

private def box11070_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram0_run0 0 0 4 5 (114671920349500) false).map Grid.toRows)
private def box11070_8_gram0_left : Option (Grid 12) := box11070_8_gram0_leftRows.map Grid.ofRows
private theorem box11070_8_gram0_left_eq : splitChild? row11070Orientation.signs box11070_8_gram0_run0 0 0 4 5 (114671920349500) false = box11070_8_gram0_left := by decide +kernel

private def box11070_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram0_run0 0 0 4 5 (114671920349500) true).map Grid.toRows)
private def box11070_8_gram0_right : Option (Grid 12) := box11070_8_gram0_rightRows.map Grid.ofRows
private theorem box11070_8_gram0_right_eq : splitChild? row11070Orientation.signs box11070_8_gram0_run0 0 0 4 5 (114671920349500) true = box11070_8_gram0_right := by decide +kernel

private theorem box11070_8_gram1_run : box11070_8_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_8_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_8_gram0_left

private def box11070_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram0_left 0 0 6 10 (-126943906612381) false).map Grid.toRows)
private def box11070_8_gram1_left : Option (Grid 12) := box11070_8_gram1_leftRows.map Grid.ofRows
private theorem box11070_8_gram1_left_eq : splitChild? row11070Orientation.signs box11070_8_gram0_left 0 0 6 10 (-126943906612381) false = box11070_8_gram1_left := by decide +kernel

private def box11070_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram0_left 0 0 6 10 (-126943906612381) true).map Grid.toRows)
private def box11070_8_gram1_right : Option (Grid 12) := box11070_8_gram1_rightRows.map Grid.ofRows
private theorem box11070_8_gram1_right_eq : splitChild? row11070Orientation.signs box11070_8_gram0_left 0 0 6 10 (-126943906612381) true = box11070_8_gram1_right := by decide +kernel

private theorem box11070_8_gram2_run : box11070_8_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_8_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_8_gram1_left

private def box11070_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram1_left 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box11070_8_gram2_left : Option (Grid 12) := box11070_8_gram2_leftRows.map Grid.ofRows
private theorem box11070_8_gram2_left_eq : splitChild? row11070Orientation.signs box11070_8_gram1_left 0 0 4 5 (68451477373796) false = box11070_8_gram2_left := by decide +kernel

private def box11070_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram1_left 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box11070_8_gram2_right : Option (Grid 12) := box11070_8_gram2_rightRows.map Grid.ofRows
private theorem box11070_8_gram2_right_eq : splitChild? row11070Orientation.signs box11070_8_gram1_left 0 0 4 5 (68451477373796) true = box11070_8_gram2_right := by decide +kernel

private def box11070_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4))).map Grid.toRows)
private def box11070_8_gram3_run0 : Option (Grid 12) := box11070_8_gram3_run0Rows.map Grid.ofRows
private theorem box11070_8_gram3_run0_eq : (box11070_8_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4)) = box11070_8_gram3_run0 := by decide +kernel

private theorem box11070_8_gram3_run : box11070_8_gram2_left.bind (run row11070Orientation.signs 2 0xa76565a4) = box11070_8_gram3_run0 :=
  box11070_8_gram3_run0_eq

private def box11070_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram3_run0 0 0 6 10 (-166535891419470) false).map Grid.toRows)
private def box11070_8_gram3_left : Option (Grid 12) := box11070_8_gram3_leftRows.map Grid.ofRows
private theorem box11070_8_gram3_left_eq : splitChild? row11070Orientation.signs box11070_8_gram3_run0 0 0 6 10 (-166535891419470) false = box11070_8_gram3_left := by decide +kernel

private def box11070_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram3_run0 0 0 6 10 (-166535891419470) true).map Grid.toRows)
private def box11070_8_gram3_right : Option (Grid 12) := box11070_8_gram3_rightRows.map Grid.ofRows
private theorem box11070_8_gram3_right_eq : splitChild? row11070Orientation.signs box11070_8_gram3_run0 0 0 6 10 (-166535891419470) true = box11070_8_gram3_right := by decide +kernel

private def box11070_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_8_gram4_run0 : Option (Grid 12) := box11070_8_gram4_run0Rows.map Grid.ofRows
private theorem box11070_8_gram4_run0_eq : (box11070_8_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264)) = box11070_8_gram4_run0 := by decide +kernel

private theorem box11070_8_gram4_run : box11070_8_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264) = box11070_8_gram4_run0 :=
  box11070_8_gram4_run0_eq

def box11070_8_gram4 : Tree 12 := .close 6 0x869484a2849686a582a5a264
private theorem box11070_8_gram4_checked : box11070_8_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram4_run (by decide +kernel)

private def box11070_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram3_right.bind (run row11070Orientation.signs 5 0x869474ba84a9b4a6a964))).map Grid.toRows)
private def box11070_8_gram5_run0 : Option (Grid 12) := box11070_8_gram5_run0Rows.map Grid.ofRows
private theorem box11070_8_gram5_run0_eq : (box11070_8_gram3_right.bind (run row11070Orientation.signs 5 0x869474ba84a9b4a6a964)) = box11070_8_gram5_run0 := by decide +kernel

private theorem box11070_8_gram5_run : box11070_8_gram3_right.bind (run row11070Orientation.signs 5 0x869474ba84a9b4a6a964) = box11070_8_gram5_run0 :=
  box11070_8_gram5_run0_eq

private def box11070_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram5_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box11070_8_gram5_left : Option (Grid 12) := box11070_8_gram5_leftRows.map Grid.ofRows
private theorem box11070_8_gram5_left_eq : splitChild? row11070Orientation.signs box11070_8_gram5_run0 0 0 4 5 (45341255885944) false = box11070_8_gram5_left := by decide +kernel

private def box11070_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram5_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box11070_8_gram5_right : Option (Grid 12) := box11070_8_gram5_rightRows.map Grid.ofRows
private theorem box11070_8_gram5_right_eq : splitChild? row11070Orientation.signs box11070_8_gram5_run0 0 0 4 5 (45341255885944) true = box11070_8_gram5_right := by decide +kernel

private def box11070_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram5_left.bind (run row11070Orientation.signs 2 0x97549564))).map Grid.toRows)
private def box11070_8_gram6_run0 : Option (Grid 12) := box11070_8_gram6_run0Rows.map Grid.ofRows
private theorem box11070_8_gram6_run0_eq : (box11070_8_gram5_left.bind (run row11070Orientation.signs 2 0x97549564)) = box11070_8_gram6_run0 := by decide +kernel

private theorem box11070_8_gram6_run : box11070_8_gram5_left.bind (run row11070Orientation.signs 2 0x97549564) = box11070_8_gram6_run0 :=
  box11070_8_gram6_run0_eq

private def box11070_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram6_run0 0 0 6 10 (-146739899015926) false).map Grid.toRows)
private def box11070_8_gram6_left : Option (Grid 12) := box11070_8_gram6_leftRows.map Grid.ofRows
private theorem box11070_8_gram6_left_eq : splitChild? row11070Orientation.signs box11070_8_gram6_run0 0 0 6 10 (-146739899015926) false = box11070_8_gram6_left := by decide +kernel

private def box11070_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram6_run0 0 0 6 10 (-146739899015926) true).map Grid.toRows)
private def box11070_8_gram6_right : Option (Grid 12) := box11070_8_gram6_rightRows.map Grid.ofRows
private theorem box11070_8_gram6_right_eq : splitChild? row11070Orientation.signs box11070_8_gram6_run0 0 0 6 10 (-146739899015926) true = box11070_8_gram6_right := by decide +kernel

private def box11070_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram6_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264))).map Grid.toRows)
private def box11070_8_gram7_run0 : Option (Grid 12) := box11070_8_gram7_run0Rows.map Grid.ofRows
private theorem box11070_8_gram7_run0_eq : (box11070_8_gram6_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264)) = box11070_8_gram7_run0 := by decide +kernel

private theorem box11070_8_gram7_run : box11070_8_gram6_left.bind (run row11070Orientation.signs 10 0x97859564873297bab9a682a5a76565a4a964a264) = box11070_8_gram7_run0 :=
  box11070_8_gram7_run0_eq

def box11070_8_gram7 : Tree 12 := .close 10 0x97859564873297bab9a682a5a76565a4a964a264
private theorem box11070_8_gram7_checked : box11070_8_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram7_run (by decide +kernel)

private def box11070_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b5649564876197ba76ba86a9b9a6b4a665a4a964))).map Grid.toRows)
private def box11070_8_gram8_run0 : Option (Grid 12) := box11070_8_gram8_run0Rows.map Grid.ofRows
private theorem box11070_8_gram8_run0_eq : (box11070_8_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b5649564876197ba76ba86a9b9a6b4a665a4a964)) = box11070_8_gram8_run0 := by decide +kernel

private theorem box11070_8_gram8_run : box11070_8_gram6_right.bind (run row11070Orientation.signs 18 0xa897a8b6a7b6b89697857685b875b5a4b5649564876197ba76ba86a9b9a6b4a665a4a964) = box11070_8_gram8_run0 :=
  box11070_8_gram8_run0_eq

def box11070_8_gram8 : Tree 12 := .close 18 0xa897a8b6a7b6b89697857685b875b5a4b5649564876197ba76ba86a9b9a6b4a665a4a964
private theorem box11070_8_gram8_checked : box11070_8_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram8_run (by decide +kernel)

def box11070_8_gram6 : Tree 12 := .split 2 0x97549564 6 10 (-146739899015926) box11070_8_gram7 box11070_8_gram8
private theorem box11070_8_gram6_checked : box11070_8_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram6_run box11070_8_gram6_left_eq box11070_8_gram6_right_eq box11070_8_gram7_checked box11070_8_gram8_checked

private def box11070_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram5_right.bind (run row11070Orientation.signs 1 0x9754))).map Grid.toRows)
private def box11070_8_gram9_run0 : Option (Grid 12) := box11070_8_gram9_run0Rows.map Grid.ofRows
private theorem box11070_8_gram9_run0_eq : (box11070_8_gram5_right.bind (run row11070Orientation.signs 1 0x9754)) = box11070_8_gram9_run0 := by decide +kernel

private theorem box11070_8_gram9_run : box11070_8_gram5_right.bind (run row11070Orientation.signs 1 0x9754) = box11070_8_gram9_run0 :=
  box11070_8_gram9_run0_eq

private def box11070_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram9_run0 0 0 6 10 (-146739899015926) false).map Grid.toRows)
private def box11070_8_gram9_left : Option (Grid 12) := box11070_8_gram9_leftRows.map Grid.ofRows
private theorem box11070_8_gram9_left_eq : splitChild? row11070Orientation.signs box11070_8_gram9_run0 0 0 6 10 (-146739899015926) false = box11070_8_gram9_left := by decide +kernel

private def box11070_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram9_run0 0 0 6 10 (-146739899015926) true).map Grid.toRows)
private def box11070_8_gram9_right : Option (Grid 12) := box11070_8_gram9_rightRows.map Grid.ofRows
private theorem box11070_8_gram9_right_eq : splitChild? row11070Orientation.signs box11070_8_gram9_run0 0 0 6 10 (-146739899015926) true = box11070_8_gram9_right := by decide +kernel

private def box11070_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram9_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6849686a5a765746565a4a964))).map Grid.toRows)
private def box11070_8_gram10_run0 : Option (Grid 12) := box11070_8_gram10_run0Rows.map Grid.ofRows
private theorem box11070_8_gram10_run0_eq : (box11070_8_gram9_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6849686a5a765746565a4a964)) = box11070_8_gram10_run0 := by decide +kernel

private theorem box11070_8_gram10_run : box11070_8_gram9_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6849686a5a765746565a4a964) = box11070_8_gram10_run0 :=
  box11070_8_gram10_run0_eq

def box11070_8_gram10 : Tree 12 := .close 13 0x97859564874297ba74bab4a9b9a6849686a5a765746565a4a964
private theorem box11070_8_gram10_checked : box11070_8_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram10_run (by decide +kernel)

private def box11070_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram9_right.bind (run row11070Orientation.signs 18 0xa897a7b687a6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964))).map Grid.toRows)
private def box11070_8_gram11_run0 : Option (Grid 12) := box11070_8_gram11_run0Rows.map Grid.ofRows
private theorem box11070_8_gram11_run0_eq : (box11070_8_gram9_right.bind (run row11070Orientation.signs 18 0xa897a7b687a6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964)) = box11070_8_gram11_run0 := by decide +kernel

private theorem box11070_8_gram11_run : box11070_8_gram9_right.bind (run row11070Orientation.signs 18 0xa897a7b687a6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964) = box11070_8_gram11_run0 :=
  box11070_8_gram11_run0_eq

def box11070_8_gram11 : Tree 12 := .close 18 0xa897a7b687a6a7869785768595647654876197ba76ba74ba86a9b9a6b4a6a76565a4a964
private theorem box11070_8_gram11_checked : box11070_8_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram11_run (by decide +kernel)

def box11070_8_gram9 : Tree 12 := .split 1 0x9754 6 10 (-146739899015926) box11070_8_gram10 box11070_8_gram11
private theorem box11070_8_gram9_checked : box11070_8_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram9_run box11070_8_gram9_left_eq box11070_8_gram9_right_eq box11070_8_gram10_checked box11070_8_gram11_checked

def box11070_8_gram5 : Tree 12 := .split 5 0x869474ba84a9b4a6a964 4 5 (45341255885944) box11070_8_gram6 box11070_8_gram9
private theorem box11070_8_gram5_checked : box11070_8_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram5_run box11070_8_gram5_left_eq box11070_8_gram5_right_eq box11070_8_gram6_checked box11070_8_gram9_checked

def box11070_8_gram3 : Tree 12 := .split 2 0xa76565a4 6 10 (-166535891419470) box11070_8_gram4 box11070_8_gram5
private theorem box11070_8_gram3_checked : box11070_8_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram3_run box11070_8_gram3_left_eq box11070_8_gram3_right_eq box11070_8_gram4_checked box11070_8_gram5_checked

private def box11070_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4))).map Grid.toRows)
private def box11070_8_gram12_run0 : Option (Grid 12) := box11070_8_gram12_run0Rows.map Grid.ofRows
private theorem box11070_8_gram12_run0_eq : (box11070_8_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4)) = box11070_8_gram12_run0 := by decide +kernel

private theorem box11070_8_gram12_run : box11070_8_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4) = box11070_8_gram12_run0 :=
  box11070_8_gram12_run0_eq

private def box11070_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram12_run0 0 0 6 10 (-167028356456645) false).map Grid.toRows)
private def box11070_8_gram12_left : Option (Grid 12) := box11070_8_gram12_leftRows.map Grid.ofRows
private theorem box11070_8_gram12_left_eq : splitChild? row11070Orientation.signs box11070_8_gram12_run0 0 0 6 10 (-167028356456645) false = box11070_8_gram12_left := by decide +kernel

private def box11070_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram12_run0 0 0 6 10 (-167028356456645) true).map Grid.toRows)
private def box11070_8_gram12_right : Option (Grid 12) := box11070_8_gram12_rightRows.map Grid.ofRows
private theorem box11070_8_gram12_right_eq : splitChild? row11070Orientation.signs box11070_8_gram12_run0 0 0 6 10 (-167028356456645) true = box11070_8_gram12_right := by decide +kernel

private def box11070_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram12_left.bind (run row11070Orientation.signs 6 0x812082a992a682a5a26565a4))).map Grid.toRows)
private def box11070_8_gram13_run0 : Option (Grid 12) := box11070_8_gram13_run0Rows.map Grid.ofRows
private theorem box11070_8_gram13_run0_eq : (box11070_8_gram12_left.bind (run row11070Orientation.signs 6 0x812082a992a682a5a26565a4)) = box11070_8_gram13_run0 := by decide +kernel

private theorem box11070_8_gram13_run : box11070_8_gram12_left.bind (run row11070Orientation.signs 6 0x812082a992a682a5a26565a4) = box11070_8_gram13_run0 :=
  box11070_8_gram13_run0_eq

def box11070_8_gram13 : Tree 12 := .close 6 0x812082a992a682a5a26565a4
private theorem box11070_8_gram13_checked : box11070_8_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram13_run (by decide +kernel)

private def box11070_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram12_right.bind (run row11070Orientation.signs 3 0x84a992a6a964))).map Grid.toRows)
private def box11070_8_gram14_run0 : Option (Grid 12) := box11070_8_gram14_run0Rows.map Grid.ofRows
private theorem box11070_8_gram14_run0_eq : (box11070_8_gram12_right.bind (run row11070Orientation.signs 3 0x84a992a6a964)) = box11070_8_gram14_run0 := by decide +kernel

private theorem box11070_8_gram14_run : box11070_8_gram12_right.bind (run row11070Orientation.signs 3 0x84a992a6a964) = box11070_8_gram14_run0 :=
  box11070_8_gram14_run0_eq

private def box11070_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram14_run0 0 0 4 5 (91561698861648) false).map Grid.toRows)
private def box11070_8_gram14_left : Option (Grid 12) := box11070_8_gram14_leftRows.map Grid.ofRows
private theorem box11070_8_gram14_left_eq : splitChild? row11070Orientation.signs box11070_8_gram14_run0 0 0 4 5 (91561698861648) false = box11070_8_gram14_left := by decide +kernel

private def box11070_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram14_run0 0 0 4 5 (91561698861648) true).map Grid.toRows)
private def box11070_8_gram14_right : Option (Grid 12) := box11070_8_gram14_rightRows.map Grid.ofRows
private theorem box11070_8_gram14_right_eq : splitChild? row11070Orientation.signs box11070_8_gram14_run0 0 0 4 5 (91561698861648) true = box11070_8_gram14_right := by decide +kernel

private def box11070_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram14_left.bind (run row11070Orientation.signs 12 0x82a992a882a58265a25486a94296869484a292a882a5a254))).map Grid.toRows)
private def box11070_8_gram15_run0 : Option (Grid 12) := box11070_8_gram15_run0Rows.map Grid.ofRows
private theorem box11070_8_gram15_run0_eq : (box11070_8_gram14_left.bind (run row11070Orientation.signs 12 0x82a992a882a58265a25486a94296869484a292a882a5a254)) = box11070_8_gram15_run0 := by decide +kernel

private theorem box11070_8_gram15_run : box11070_8_gram14_left.bind (run row11070Orientation.signs 12 0x82a992a882a58265a25486a94296869484a292a882a5a254) = box11070_8_gram15_run0 :=
  box11070_8_gram15_run0_eq

def box11070_8_gram15 : Tree 12 := .close 12 0x82a992a882a58265a25486a94296869484a292a882a5a254
private theorem box11070_8_gram15_checked : box11070_8_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram15_run (by decide +kernel)

private def box11070_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram14_right.bind (run row11070Orientation.signs 19 0x85767685867587658694657486547654875384a2845274a582a542a5a7647654a25474525342))).map Grid.toRows)
private def box11070_8_gram16_run0 : Option (Grid 12) := box11070_8_gram16_run0Rows.map Grid.ofRows
private theorem box11070_8_gram16_run0_eq : (box11070_8_gram14_right.bind (run row11070Orientation.signs 19 0x85767685867587658694657486547654875384a2845274a582a542a5a7647654a25474525342)) = box11070_8_gram16_run0 := by decide +kernel

private theorem box11070_8_gram16_run : box11070_8_gram14_right.bind (run row11070Orientation.signs 19 0x85767685867587658694657486547654875384a2845274a582a542a5a7647654a25474525342) = box11070_8_gram16_run0 :=
  box11070_8_gram16_run0_eq

def box11070_8_gram16 : Tree 12 := .close 19 0x85767685867587658694657486547654875384a2845274a582a542a5a7647654a25474525342
private theorem box11070_8_gram16_checked : box11070_8_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram16_run (by decide +kernel)

def box11070_8_gram14 : Tree 12 := .split 3 0x84a992a6a964 4 5 (91561698861648) box11070_8_gram15 box11070_8_gram16
private theorem box11070_8_gram14_checked : box11070_8_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram14_run box11070_8_gram14_left_eq box11070_8_gram14_right_eq box11070_8_gram15_checked box11070_8_gram16_checked

def box11070_8_gram12 : Tree 12 := .split 3 0x74a5a76565a4 6 10 (-167028356456645) box11070_8_gram13 box11070_8_gram14
private theorem box11070_8_gram12_checked : box11070_8_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram12_run box11070_8_gram12_left_eq box11070_8_gram12_right_eq box11070_8_gram13_checked box11070_8_gram14_checked

def box11070_8_gram2 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box11070_8_gram3 box11070_8_gram12
private theorem box11070_8_gram2_checked : box11070_8_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram2_run box11070_8_gram2_left_eq box11070_8_gram2_right_eq box11070_8_gram3_checked box11070_8_gram12_checked

private theorem box11070_8_gram17_run : box11070_8_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_8_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_8_gram1_right

private def box11070_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram1_right 0 0 4 5 (68451477373796) false).map Grid.toRows)
private def box11070_8_gram17_left : Option (Grid 12) := box11070_8_gram17_leftRows.map Grid.ofRows
private theorem box11070_8_gram17_left_eq : splitChild? row11070Orientation.signs box11070_8_gram1_right 0 0 4 5 (68451477373796) false = box11070_8_gram17_left := by decide +kernel

private def box11070_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram1_right 0 0 4 5 (68451477373796) true).map Grid.toRows)
private def box11070_8_gram17_right : Option (Grid 12) := box11070_8_gram17_rightRows.map Grid.ofRows
private theorem box11070_8_gram17_right_eq : splitChild? row11070Orientation.signs box11070_8_gram1_right 0 0 4 5 (68451477373796) true = box11070_8_gram17_right := by decide +kernel

private def box11070_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_8_gram18_run0 : Option (Grid 12) := box11070_8_gram18_run0Rows.map Grid.ofRows
private theorem box11070_8_gram18_run0_eq : (box11070_8_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_8_gram18_run0 := by decide +kernel

private theorem box11070_8_gram18_run : box11070_8_gram17_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_8_gram18_run0 :=
  box11070_8_gram18_run0_eq

private def box11070_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram18_run0 0 0 6 10 (-86859456768118) false).map Grid.toRows)
private def box11070_8_gram18_left : Option (Grid 12) := box11070_8_gram18_leftRows.map Grid.ofRows
private theorem box11070_8_gram18_left_eq : splitChild? row11070Orientation.signs box11070_8_gram18_run0 0 0 6 10 (-86859456768118) false = box11070_8_gram18_left := by decide +kernel

private def box11070_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram18_run0 0 0 6 10 (-86859456768118) true).map Grid.toRows)
private def box11070_8_gram18_right : Option (Grid 12) := box11070_8_gram18_rightRows.map Grid.ofRows
private theorem box11070_8_gram18_right_eq : splitChild? row11070Orientation.signs box11070_8_gram18_run0 0 0 6 10 (-86859456768118) true = box11070_8_gram18_right := by decide +kernel

private def box11070_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram18_left.bind (run row11070Orientation.signs 22 0xb5a8b875b5a8b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a98694b8a984a9b4a6a964))).map Grid.toRows)
private def box11070_8_gram19_run0 : Option (Grid 12) := box11070_8_gram19_run0Rows.map Grid.ofRows
private theorem box11070_8_gram19_run0_eq : (box11070_8_gram18_left.bind (run row11070Orientation.signs 22 0xb5a8b875b5a8b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a98694b8a984a9b4a6a964)) = box11070_8_gram19_run0 := by decide +kernel

private theorem box11070_8_gram19_run : box11070_8_gram18_left.bind (run row11070Orientation.signs 22 0xb5a8b875b5a8b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a98694b8a984a9b4a6a964) = box11070_8_gram19_run0 :=
  box11070_8_gram19_run0_eq

private def box11070_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram19_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box11070_8_gram19_left : Option (Grid 12) := box11070_8_gram19_leftRows.map Grid.ofRows
private theorem box11070_8_gram19_left_eq : splitChild? row11070Orientation.signs box11070_8_gram19_run0 0 0 4 5 (45341255885944) false = box11070_8_gram19_left := by decide +kernel

private def box11070_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram19_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box11070_8_gram19_right : Option (Grid 12) := box11070_8_gram19_rightRows.map Grid.ofRows
private theorem box11070_8_gram19_right_eq : splitChild? row11070Orientation.signs box11070_8_gram19_run0 0 0 4 5 (45341255885944) true = box11070_8_gram19_right := by decide +kernel

private def box11070_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram19_left.bind (run row11070Orientation.signs 28 0x82b982a9a9b8b9a892a882b7a8b6b286b276b875b5a487ba76bab5a8a7b6b4867685b8757654a7828742b5a874a582a5a285b875a2548254))).map Grid.toRows)
private def box11070_8_gram20_run0 : Option (Grid 12) := box11070_8_gram20_run0Rows.map Grid.ofRows
private theorem box11070_8_gram20_run0_eq : (box11070_8_gram19_left.bind (run row11070Orientation.signs 28 0x82b982a9a9b8b9a892a882b7a8b6b286b276b875b5a487ba76bab5a8a7b6b4867685b8757654a7828742b5a874a582a5a285b875a2548254)) = box11070_8_gram20_run0 := by decide +kernel

private theorem box11070_8_gram20_run : box11070_8_gram19_left.bind (run row11070Orientation.signs 28 0x82b982a9a9b8b9a892a882b7a8b6b286b276b875b5a487ba76bab5a8a7b6b4867685b8757654a7828742b5a874a582a5a285b875a2548254) = box11070_8_gram20_run0 :=
  box11070_8_gram20_run0_eq

def box11070_8_gram20 : Tree 12 := .close 28 0x82b982a9a9b8b9a892a882b7a8b6b286b276b875b5a487ba76bab5a8a7b6b4867685b8757654a7828742b5a874a582a5a285b875a2548254
private theorem box11070_8_gram20_checked : box11070_8_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram20_run (by decide +kernel)

private def box11070_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram19_right.bind (run row11070Orientation.signs 5 0x84b6b486b4a5b875b5a4))).map Grid.toRows)
private def box11070_8_gram21_run0 : Option (Grid 12) := box11070_8_gram21_run0Rows.map Grid.ofRows
private theorem box11070_8_gram21_run0_eq : (box11070_8_gram19_right.bind (run row11070Orientation.signs 5 0x84b6b486b4a5b875b5a4)) = box11070_8_gram21_run0 := by decide +kernel

private theorem box11070_8_gram21_run : box11070_8_gram19_right.bind (run row11070Orientation.signs 5 0x84b6b486b4a5b875b5a4) = box11070_8_gram21_run0 :=
  box11070_8_gram21_run0_eq

def box11070_8_gram21 : Tree 12 := .close 5 0x84b6b486b4a5b875b5a4
private theorem box11070_8_gram21_checked : box11070_8_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram21_run (by decide +kernel)

def box11070_8_gram19 : Tree 12 := .split 22 0xb5a8b875b5a8b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a98694b8a984a9b4a6a964 4 5 (45341255885944) box11070_8_gram20 box11070_8_gram21
private theorem box11070_8_gram19_checked : box11070_8_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram19_run box11070_8_gram19_left_eq box11070_8_gram19_right_eq box11070_8_gram20_checked box11070_8_gram21_checked

private def box11070_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram18_right.bind (run row11070Orientation.signs 29 0xa9b8b87587baa8b9b5a8b875b5a4a7b28742b5a8b9a6b4a68496a2969286826574b2a6b9b8a986a965a8b8a6b4a6b896a964a6b986a965a4a964))).map Grid.toRows)
private def box11070_8_gram22_run0 : Option (Grid 12) := box11070_8_gram22_run0Rows.map Grid.ofRows
private theorem box11070_8_gram22_run0_eq : (box11070_8_gram18_right.bind (run row11070Orientation.signs 29 0xa9b8b87587baa8b9b5a8b875b5a4a7b28742b5a8b9a6b4a68496a2969286826574b2a6b9b8a986a965a8b8a6b4a6b896a964a6b986a965a4a964)) = box11070_8_gram22_run0 := by decide +kernel

private theorem box11070_8_gram22_run : box11070_8_gram18_right.bind (run row11070Orientation.signs 29 0xa9b8b87587baa8b9b5a8b875b5a4a7b28742b5a8b9a6b4a68496a2969286826574b2a6b9b8a986a965a8b8a6b4a6b896a964a6b986a965a4a964) = box11070_8_gram22_run0 :=
  box11070_8_gram22_run0_eq

def box11070_8_gram22 : Tree 12 := .close 29 0xa9b8b87587baa8b9b5a8b875b5a4a7b28742b5a8b9a6b4a68496a2969286826574b2a6b9b8a986a965a8b8a6b4a6b896a964a6b986a965a4a964
private theorem box11070_8_gram22_checked : box11070_8_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram22_run (by decide +kernel)

def box11070_8_gram18 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-86859456768118) box11070_8_gram19 box11070_8_gram22
private theorem box11070_8_gram18_checked : box11070_8_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram18_run box11070_8_gram18_left_eq box11070_8_gram18_right_eq box11070_8_gram19_checked box11070_8_gram22_checked

private def box11070_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram17_right.bind (run row11070Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11070_8_gram23_run0 : Option (Grid 12) := box11070_8_gram23_run0Rows.map Grid.ofRows
private theorem box11070_8_gram23_run0_eq : (box11070_8_gram17_right.bind (run row11070Orientation.signs 1 0x74a5)) = box11070_8_gram23_run0 := by decide +kernel

private theorem box11070_8_gram23_run : box11070_8_gram17_right.bind (run row11070Orientation.signs 1 0x74a5) = box11070_8_gram23_run0 :=
  box11070_8_gram23_run0_eq

private def box11070_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram23_run0 0 0 6 10 (-86859456768118) false).map Grid.toRows)
private def box11070_8_gram23_left : Option (Grid 12) := box11070_8_gram23_leftRows.map Grid.ofRows
private theorem box11070_8_gram23_left_eq : splitChild? row11070Orientation.signs box11070_8_gram23_run0 0 0 6 10 (-86859456768118) false = box11070_8_gram23_left := by decide +kernel

private def box11070_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_8_gram23_run0 0 0 6 10 (-86859456768118) true).map Grid.toRows)
private def box11070_8_gram23_right : Option (Grid 12) := box11070_8_gram23_rightRows.map Grid.ofRows
private theorem box11070_8_gram23_right_eq : splitChild? row11070Orientation.signs box11070_8_gram23_run0 0 0 6 10 (-86859456768118) true = box11070_8_gram23_right := by decide +kernel

private def box11070_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram23_left.bind (run row11070Orientation.signs 21 0xb486b4a5b8758465b5a487ba54bab5a865a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964))).map Grid.toRows)
private def box11070_8_gram24_run0 : Option (Grid 12) := box11070_8_gram24_run0Rows.map Grid.ofRows
private theorem box11070_8_gram24_run0_eq : (box11070_8_gram23_left.bind (run row11070Orientation.signs 21 0xb486b4a5b8758465b5a487ba54bab5a865a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964)) = box11070_8_gram24_run0 := by decide +kernel

private theorem box11070_8_gram24_run : box11070_8_gram23_left.bind (run row11070Orientation.signs 21 0xb486b4a5b8758465b5a487ba54bab5a865a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964) = box11070_8_gram24_run0 :=
  box11070_8_gram24_run0_eq

def box11070_8_gram24 : Tree 12 := .close 21 0xb486b4a5b8758465b5a487ba54bab5a865a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964
private theorem box11070_8_gram24_checked : box11070_8_gram24.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11070_8_gram24_run (by decide +kernel)

private def box11070_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram23_right.bind (run row11070Orientation.signs 10 0xb9a8a8b6b896b8a5b5a4a6b986a9b9a6b4a6a964))).map Grid.toRows)
private def box11070_8_gram25_run0 : Option (Grid 12) := box11070_8_gram25_run0Rows.map Grid.ofRows
private theorem box11070_8_gram25_run0_eq : (box11070_8_gram23_right.bind (run row11070Orientation.signs 10 0xb9a8a8b6b896b8a5b5a4a6b986a9b9a6b4a6a964)) = box11070_8_gram25_run0 := by decide +kernel

private theorem box11070_8_gram25_run : box11070_8_gram23_right.bind (run row11070Orientation.signs 10 0xb9a8a8b6b896b8a5b5a4a6b986a9b9a6b4a6a964) = box11070_8_gram25_run0 :=
  box11070_8_gram25_run0_eq

def box11070_8_gram25 : Tree 12 := .close 10 0xb9a8a8b6b896b8a5b5a4a6b986a9b9a6b4a6a964
private theorem box11070_8_gram25_checked : box11070_8_gram25.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram25_run (by decide +kernel)

def box11070_8_gram23 : Tree 12 := .split 1 0x74a5 6 10 (-86859456768118) box11070_8_gram24 box11070_8_gram25
private theorem box11070_8_gram23_checked : box11070_8_gram23.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram23_run box11070_8_gram23_left_eq box11070_8_gram23_right_eq box11070_8_gram24_checked box11070_8_gram25_checked

def box11070_8_gram17 : Tree 12 := .split 0 0x0 4 5 (68451477373796) box11070_8_gram18 box11070_8_gram23
private theorem box11070_8_gram17_checked : box11070_8_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_8_gram17_run box11070_8_gram17_left_eq box11070_8_gram17_right_eq box11070_8_gram18_checked box11070_8_gram23_checked

def box11070_8_gram1 : Tree 12 := .split 0 0x0 6 10 (-126943906612381) box11070_8_gram2 box11070_8_gram17
private theorem box11070_8_gram1_checked : box11070_8_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_8_gram1_run box11070_8_gram1_left_eq box11070_8_gram1_right_eq box11070_8_gram2_checked box11070_8_gram17_checked

private def box11070_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_8_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_8_gram26_run0 : Option (Grid 12) := box11070_8_gram26_run0Rows.map Grid.ofRows
private theorem box11070_8_gram26_run0_eq : (box11070_8_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_8_gram26_run0 := by decide +kernel

private theorem box11070_8_gram26_run : box11070_8_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_8_gram26_run0 :=
  box11070_8_gram26_run0_eq

def box11070_8_gram26 : Tree 12 := .close 1 0x42a5
private theorem box11070_8_gram26_checked : box11070_8_gram26.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_8_gram26_run (by decide +kernel)

def box11070_8_gram0 : Tree 12 := .split 1 0xa6b9 4 5 (114671920349500) box11070_8_gram1 box11070_8_gram26
private theorem box11070_8_gram0_checked : box11070_8_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_8_start = true :=
  Tree.checkToFrom_split_eq box11070_8_gram0_run box11070_8_gram0_left_eq box11070_8_gram0_right_eq box11070_8_gram1_checked box11070_8_gram26_checked

def box11070_8 : CoherenceTree 12 := .box box11070_8_gram0

theorem box11070_8_checked : box11070_8.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11070_8_gram0)
    box11070_8_start_eq box11070_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
