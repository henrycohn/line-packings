module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27677Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27677 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27677_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27677Pattern row27677Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27677_8_start : Option (Grid 12) := box27677_8_startRows.map Grid.ofRows
private theorem box27677_8_start_eq : (some (angleStart row27677Pattern row27677Cuts (206743370393976, 207112806300908))) = box27677_8_start := by decide +kernel

private def box27677_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_start.bind (run row27677Orientation.signs 6 0xb2a7a2872130847243903280))).map Grid.toRows)
private def box27677_8_gram0_run0 : Option (Grid 12) := box27677_8_gram0_run0Rows.map Grid.ofRows
private theorem box27677_8_gram0_run0_eq : (box27677_8_start.bind (run row27677Orientation.signs 6 0xb2a7a2872130847243903280)) = box27677_8_gram0_run0 := by decide +kernel

private theorem box27677_8_gram0_run : box27677_8_start.bind (run row27677Orientation.signs 6 0xb2a7a2872130847243903280) = box27677_8_gram0_run0 :=
  box27677_8_gram0_run0_eq

private def box27677_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram0_run0 0 0 3 4 (126943906612381) false).map Grid.toRows)
private def box27677_8_gram0_left : Option (Grid 12) := box27677_8_gram0_leftRows.map Grid.ofRows
private theorem box27677_8_gram0_left_eq : splitChild? row27677Orientation.signs box27677_8_gram0_run0 0 0 3 4 (126943906612381) false = box27677_8_gram0_left := by decide +kernel

private def box27677_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram0_run0 0 0 3 4 (126943906612381) true).map Grid.toRows)
private def box27677_8_gram0_right : Option (Grid 12) := box27677_8_gram0_rightRows.map Grid.ofRows
private theorem box27677_8_gram0_right_eq : splitChild? row27677Orientation.signs box27677_8_gram0_run0 0 0 3 4 (126943906612381) true = box27677_8_gram0_right := by decide +kernel

private def box27677_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram0_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240))).map Grid.toRows)
private def box27677_8_gram1_run0 : Option (Grid 12) := box27677_8_gram1_run0Rows.map Grid.ofRows
private theorem box27677_8_gram1_run0_eq : (box27677_8_gram0_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240)) = box27677_8_gram1_run0 := by decide +kernel

private theorem box27677_8_gram1_run : box27677_8_gram0_left.bind (run row27677Orientation.signs 11 0x974292b7974292b79742924092319230213091433240) = box27677_8_gram1_run0 :=
  box27677_8_gram1_run0_eq

private def box27677_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram1_run0 0 0 3 4 (86859456768117) false).map Grid.toRows)
private def box27677_8_gram1_left : Option (Grid 12) := box27677_8_gram1_leftRows.map Grid.ofRows
private theorem box27677_8_gram1_left_eq : splitChild? row27677Orientation.signs box27677_8_gram1_run0 0 0 3 4 (86859456768117) false = box27677_8_gram1_left := by decide +kernel

private def box27677_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram1_run0 0 0 3 4 (86859456768117) true).map Grid.toRows)
private def box27677_8_gram1_right : Option (Grid 12) := box27677_8_gram1_rightRows.map Grid.ofRows
private theorem box27677_8_gram1_right_eq : splitChild? row27677Orientation.signs box27677_8_gram1_run0 0 0 3 4 (86859456768117) true = box27677_8_gram1_right := by decide +kernel

private def box27677_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram1_left.bind (run row27677Orientation.signs 32 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7b2757194b1745243914397429741403143909240324092b7b275719452439143904397429741403143909240324092b7b2757194524391439043543140313240))).map Grid.toRows)
private def box27677_8_gram2_run0 : Option (Grid 12) := box27677_8_gram2_run0Rows.map Grid.ofRows
private theorem box27677_8_gram2_run0_eq : (box27677_8_gram1_left.bind (run row27677Orientation.signs 32 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7b2757194b1745243914397429741403143909240324092b7b275719452439143904397429741403143909240324092b7b2757194524391439043543140313240)) = box27677_8_gram2_run0 := by decide +kernel

private def box27677_8_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram2_run0.bind (run row27677Orientation.signs 17 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7))).map Grid.toRows)
private def box27677_8_gram2_run32 : Option (Grid 12) := box27677_8_gram2_run32Rows.map Grid.ofRows
private theorem box27677_8_gram2_run32_eq : (box27677_8_gram2_run0.bind (run row27677Orientation.signs 17 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7)) = box27677_8_gram2_run32 := by decide +kernel

private theorem box27677_8_gram2_run : box27677_8_gram1_left.bind (run row27677Orientation.signs 49 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7b2757194b1745243914397429741403143909240324092b7b275719452439143904397429741403143909240324092b7b2757194524391439043543140313240) = box27677_8_gram2_run32 :=
  run_from_eq row27677Orientation.signs 32 17 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7b2757194b1745243914397429741403143909240324092b7b275719452439143904397429741403143909240324092b7b2757194524391439043543140313240 box27677_8_gram2_run0_eq (box27677_8_gram2_run32_eq)

def box27677_8_gram2 : Tree 12 := .close 49 0x21949174974242909240213092b7b25352439742b3719741734142909240324092b7b2757194b1745243914397429741403143909240324092b7b275719452439143904397429741403143909240324092b7b2757194524391439043543140313240
private theorem box27677_8_gram2_checked : box27677_8_gram2.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box27677_8_gram2_run (by decide +kernel)

private def box27677_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram1_right.bind (run row27677Orientation.signs 10 0x7194b174974292b7719497429240324091434031))).map Grid.toRows)
private def box27677_8_gram3_run0 : Option (Grid 12) := box27677_8_gram3_run0Rows.map Grid.ofRows
private theorem box27677_8_gram3_run0_eq : (box27677_8_gram1_right.bind (run row27677Orientation.signs 10 0x7194b174974292b7719497429240324091434031)) = box27677_8_gram3_run0 := by decide +kernel

private theorem box27677_8_gram3_run : box27677_8_gram1_right.bind (run row27677Orientation.signs 10 0x7194b174974292b7719497429240324091434031) = box27677_8_gram3_run0 :=
  box27677_8_gram3_run0_eq

private def box27677_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram3_run0 0 0 1 7 (-50000567406745) false).map Grid.toRows)
private def box27677_8_gram3_left : Option (Grid 12) := box27677_8_gram3_leftRows.map Grid.ofRows
private theorem box27677_8_gram3_left_eq : splitChild? row27677Orientation.signs box27677_8_gram3_run0 0 0 1 7 (-50000567406745) false = box27677_8_gram3_left := by decide +kernel

private def box27677_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram3_run0 0 0 1 7 (-50000567406745) true).map Grid.toRows)
private def box27677_8_gram3_right : Option (Grid 12) := box27677_8_gram3_rightRows.map Grid.ofRows
private theorem box27677_8_gram3_right_eq : splitChild? row27677Orientation.signs box27677_8_gram3_run0 0 0 1 7 (-50000567406745) true = box27677_8_gram3_right := by decide +kernel

private def box27677_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram3_left.bind (run row27677Orientation.signs 6 0x92b7b2535243b37197417341))).map Grid.toRows)
private def box27677_8_gram4_run0 : Option (Grid 12) := box27677_8_gram4_run0Rows.map Grid.ofRows
private theorem box27677_8_gram4_run0_eq : (box27677_8_gram3_left.bind (run row27677Orientation.signs 6 0x92b7b2535243b37197417341)) = box27677_8_gram4_run0 := by decide +kernel

private theorem box27677_8_gram4_run : box27677_8_gram3_left.bind (run row27677Orientation.signs 6 0x92b7b2535243b37197417341) = box27677_8_gram4_run0 :=
  box27677_8_gram4_run0_eq

def box27677_8_gram4 : Tree 12 := .close 6 0x92b7b2535243b37197417341
private theorem box27677_8_gram4_checked : box27677_8_gram4.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box27677_8_gram4_run (by decide +kernel)

private def box27677_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram3_right.bind (run row27677Orientation.signs 17 0x92b79742924092b797424231213092b7b2a7a287873292403240b174734242312130))).map Grid.toRows)
private def box27677_8_gram5_run0 : Option (Grid 12) := box27677_8_gram5_run0Rows.map Grid.ofRows
private theorem box27677_8_gram5_run0_eq : (box27677_8_gram3_right.bind (run row27677Orientation.signs 17 0x92b79742924092b797424231213092b7b2a7a287873292403240b174734242312130)) = box27677_8_gram5_run0 := by decide +kernel

private theorem box27677_8_gram5_run : box27677_8_gram3_right.bind (run row27677Orientation.signs 17 0x92b79742924092b797424231213092b7b2a7a287873292403240b174734242312130) = box27677_8_gram5_run0 :=
  box27677_8_gram5_run0_eq

private def box27677_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram5_run0 0 0 3 4 (106901681690249) false).map Grid.toRows)
private def box27677_8_gram5_left : Option (Grid 12) := box27677_8_gram5_leftRows.map Grid.ofRows
private theorem box27677_8_gram5_left_eq : splitChild? row27677Orientation.signs box27677_8_gram5_run0 0 0 3 4 (106901681690249) false = box27677_8_gram5_left := by decide +kernel

private def box27677_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram5_run0 0 0 3 4 (106901681690249) true).map Grid.toRows)
private def box27677_8_gram5_right : Option (Grid 12) := box27677_8_gram5_rightRows.map Grid.ofRows
private theorem box27677_8_gram5_right_eq : splitChild? row27677Orientation.signs box27677_8_gram5_run0 0 0 3 4 (106901681690249) true = box27677_8_gram5_right := by decide +kernel

private def box27677_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram5_left.bind (run row27677Orientation.signs 17 0x924092b7b294b4739742974142319240213092b7b25352439143b371734140313240))).map Grid.toRows)
private def box27677_8_gram6_run0 : Option (Grid 12) := box27677_8_gram6_run0Rows.map Grid.ofRows
private theorem box27677_8_gram6_run0_eq : (box27677_8_gram5_left.bind (run row27677Orientation.signs 17 0x924092b7b294b4739742974142319240213092b7b25352439143b371734140313240)) = box27677_8_gram6_run0 := by decide +kernel

private theorem box27677_8_gram6_run : box27677_8_gram5_left.bind (run row27677Orientation.signs 17 0x924092b7b294b4739742974142319240213092b7b25352439143b371734140313240) = box27677_8_gram6_run0 :=
  box27677_8_gram6_run0_eq

def box27677_8_gram6 : Tree 12 := .close 17 0x924092b7b294b4739742974142319240213092b7b25352439143b371734140313240
private theorem box27677_8_gram6_checked : box27677_8_gram6.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box27677_8_gram6_run (by decide +kernel)

private def box27677_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram5_right.bind (run row27677Orientation.signs 24 0x1094409391439043439290429132324192314231403143212130321092b7b2a7a2872194914397428742843242313240))).map Grid.toRows)
private def box27677_8_gram7_run0 : Option (Grid 12) := box27677_8_gram7_run0Rows.map Grid.ofRows
private theorem box27677_8_gram7_run0_eq : (box27677_8_gram5_right.bind (run row27677Orientation.signs 24 0x1094409391439043439290429132324192314231403143212130321092b7b2a7a2872194914397428742843242313240)) = box27677_8_gram7_run0 := by decide +kernel

private theorem box27677_8_gram7_run : box27677_8_gram5_right.bind (run row27677Orientation.signs 24 0x1094409391439043439290429132324192314231403143212130321092b7b2a7a2872194914397428742843242313240) = box27677_8_gram7_run0 :=
  box27677_8_gram7_run0_eq

def box27677_8_gram7 : Tree 12 := .close 24 0x1094409391439043439290429132324192314231403143212130321092b7b2a7a2872194914397428742843242313240
private theorem box27677_8_gram7_checked : box27677_8_gram7.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27677_8_gram7_run (by decide +kernel)

def box27677_8_gram5 : Tree 12 := .split 17 0x92b79742924092b797424231213092b7b2a7a287873292403240b174734242312130 3 4 (106901681690249) box27677_8_gram6 box27677_8_gram7
private theorem box27677_8_gram5_checked : box27677_8_gram5.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27677_8_gram5_run box27677_8_gram5_left_eq box27677_8_gram5_right_eq box27677_8_gram6_checked box27677_8_gram7_checked

def box27677_8_gram3 : Tree 12 := .split 10 0x7194b174974292b7719497429240324091434031 1 7 (-50000567406745) box27677_8_gram4 box27677_8_gram5
private theorem box27677_8_gram3_checked : box27677_8_gram3.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box27677_8_gram3_run box27677_8_gram3_left_eq box27677_8_gram3_right_eq box27677_8_gram4_checked box27677_8_gram5_checked

def box27677_8_gram1 : Tree 12 := .split 11 0x974292b7974292b79742924092319230213091433240 3 4 (86859456768117) box27677_8_gram2 box27677_8_gram3
private theorem box27677_8_gram1_checked : box27677_8_gram1.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box27677_8_gram1_run box27677_8_gram1_left_eq box27677_8_gram1_right_eq box27677_8_gram2_checked box27677_8_gram3_checked

private theorem box27677_8_gram8_run : box27677_8_gram0_right.bind (run row27677Orientation.signs 0 0x0) = box27677_8_gram0_right :=
  run_from_zero row27677Orientation.signs 0 box27677_8_gram0_right

private def box27677_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram0_right 0 0 1 7 (-99543973380752) false).map Grid.toRows)
private def box27677_8_gram8_left : Option (Grid 12) := box27677_8_gram8_leftRows.map Grid.ofRows
private theorem box27677_8_gram8_left_eq : splitChild? row27677Orientation.signs box27677_8_gram0_right 0 0 1 7 (-99543973380752) false = box27677_8_gram8_left := by decide +kernel

private def box27677_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram0_right 0 0 1 7 (-99543973380752) true).map Grid.toRows)
private def box27677_8_gram8_right : Option (Grid 12) := box27677_8_gram8_rightRows.map Grid.ofRows
private theorem box27677_8_gram8_right_eq : splitChild? row27677Orientation.signs box27677_8_gram0_right 0 0 1 7 (-99543973380752) true = box27677_8_gram8_right := by decide +kernel

private theorem box27677_8_gram9_run : box27677_8_gram8_left.bind (run row27677Orientation.signs 0 0x0) = box27677_8_gram8_left :=
  run_from_zero row27677Orientation.signs 0 box27677_8_gram8_left

private def box27677_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram8_left 0 0 3 4 (167028356456644) false).map Grid.toRows)
private def box27677_8_gram9_left : Option (Grid 12) := box27677_8_gram9_leftRows.map Grid.ofRows
private theorem box27677_8_gram9_left_eq : splitChild? row27677Orientation.signs box27677_8_gram8_left 0 0 3 4 (167028356456644) false = box27677_8_gram9_left := by decide +kernel

private def box27677_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram8_left 0 0 3 4 (167028356456644) true).map Grid.toRows)
private def box27677_8_gram9_right : Option (Grid 12) := box27677_8_gram9_rightRows.map Grid.ofRows
private theorem box27677_8_gram9_right_eq : splitChild? row27677Orientation.signs box27677_8_gram8_left 0 0 3 4 (167028356456644) true = box27677_8_gram9_right := by decide +kernel

private def box27677_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram9_left.bind (run row27677Orientation.signs 10 0x9074974270424231924092302130324070414031))).map Grid.toRows)
private def box27677_8_gram10_run0 : Option (Grid 12) := box27677_8_gram10_run0Rows.map Grid.ofRows
private theorem box27677_8_gram10_run0_eq : (box27677_8_gram9_left.bind (run row27677Orientation.signs 10 0x9074974270424231924092302130324070414031)) = box27677_8_gram10_run0 := by decide +kernel

private theorem box27677_8_gram10_run : box27677_8_gram9_left.bind (run row27677Orientation.signs 10 0x9074974270424231924092302130324070414031) = box27677_8_gram10_run0 :=
  box27677_8_gram10_run0_eq

def box27677_8_gram10 : Tree 12 := .close 10 0x9074974270424231924092302130324070414031
private theorem box27677_8_gram10_checked : box27677_8_gram10.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box27677_8_gram10_run (by decide +kernel)

private def box27677_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram9_right.bind (run row27677Orientation.signs 15 0x324121303210218484938432423198402130321021848072843270414031))).map Grid.toRows)
private def box27677_8_gram11_run0 : Option (Grid 12) := box27677_8_gram11_run0Rows.map Grid.ofRows
private theorem box27677_8_gram11_run0_eq : (box27677_8_gram9_right.bind (run row27677Orientation.signs 15 0x324121303210218484938432423198402130321021848072843270414031)) = box27677_8_gram11_run0 := by decide +kernel

private theorem box27677_8_gram11_run : box27677_8_gram9_right.bind (run row27677Orientation.signs 15 0x324121303210218484938432423198402130321021848072843270414031) = box27677_8_gram11_run0 :=
  box27677_8_gram11_run0_eq

def box27677_8_gram11 : Tree 12 := .close 15 0x324121303210218484938432423198402130321021848072843270414031
private theorem box27677_8_gram11_checked : box27677_8_gram11.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27677_8_gram11_run (by decide +kernel)

def box27677_8_gram9 : Tree 12 := .split 0 0x0 3 4 (167028356456644) box27677_8_gram10 box27677_8_gram11
private theorem box27677_8_gram9_checked : box27677_8_gram9.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box27677_8_gram9_run box27677_8_gram9_left_eq box27677_8_gram9_right_eq box27677_8_gram10_checked box27677_8_gram11_checked

private theorem box27677_8_gram12_run : box27677_8_gram8_right.bind (run row27677Orientation.signs 0 0x0) = box27677_8_gram8_right :=
  run_from_zero row27677Orientation.signs 0 box27677_8_gram8_right

private def box27677_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram8_right 0 0 3 4 (167028356456644) false).map Grid.toRows)
private def box27677_8_gram12_left : Option (Grid 12) := box27677_8_gram12_leftRows.map Grid.ofRows
private theorem box27677_8_gram12_left_eq : splitChild? row27677Orientation.signs box27677_8_gram8_right 0 0 3 4 (167028356456644) false = box27677_8_gram12_left := by decide +kernel

private def box27677_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27677Orientation.signs box27677_8_gram8_right 0 0 3 4 (167028356456644) true).map Grid.toRows)
private def box27677_8_gram12_right : Option (Grid 12) := box27677_8_gram12_rightRows.map Grid.ofRows
private theorem box27677_8_gram12_right_eq : splitChild? row27677Orientation.signs box27677_8_gram8_right 0 0 3 4 (167028356456644) true = box27677_8_gram12_right := by decide +kernel

private def box27677_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram12_left.bind (run row27677Orientation.signs 20 0x94323241423143219240213092b7b2a7a28797428742843232414231924092302130214332404031))).map Grid.toRows)
private def box27677_8_gram13_run0 : Option (Grid 12) := box27677_8_gram13_run0Rows.map Grid.ofRows
private theorem box27677_8_gram13_run0_eq : (box27677_8_gram12_left.bind (run row27677Orientation.signs 20 0x94323241423143219240213092b7b2a7a28797428742843232414231924092302130214332404031)) = box27677_8_gram13_run0 := by decide +kernel

private theorem box27677_8_gram13_run : box27677_8_gram12_left.bind (run row27677Orientation.signs 20 0x94323241423143219240213092b7b2a7a28797428742843232414231924092302130214332404031) = box27677_8_gram13_run0 :=
  box27677_8_gram13_run0_eq

def box27677_8_gram13 : Tree 12 := .close 20 0x94323241423143219240213092b7b2a7a28797428742843232414231924092302130214332404031
private theorem box27677_8_gram13_checked : box27677_8_gram13.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27677_8_gram13_run (by decide +kernel)

private def box27677_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27677_8_gram12_right.bind (run row27677Orientation.signs 16 0x3210218484938432324143219840213032102184843280322130321021848432))).map Grid.toRows)
private def box27677_8_gram14_run0 : Option (Grid 12) := box27677_8_gram14_run0Rows.map Grid.ofRows
private theorem box27677_8_gram14_run0_eq : (box27677_8_gram12_right.bind (run row27677Orientation.signs 16 0x3210218484938432324143219840213032102184843280322130321021848432)) = box27677_8_gram14_run0 := by decide +kernel

private theorem box27677_8_gram14_run : box27677_8_gram12_right.bind (run row27677Orientation.signs 16 0x3210218484938432324143219840213032102184843280322130321021848432) = box27677_8_gram14_run0 :=
  box27677_8_gram14_run0_eq

def box27677_8_gram14 : Tree 12 := .close 16 0x3210218484938432324143219840213032102184843280322130321021848432
private theorem box27677_8_gram14_checked : box27677_8_gram14.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27677_8_gram14_run (by decide +kernel)

def box27677_8_gram12 : Tree 12 := .split 0 0x0 3 4 (167028356456644) box27677_8_gram13 box27677_8_gram14
private theorem box27677_8_gram12_checked : box27677_8_gram12.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27677_8_gram12_run box27677_8_gram12_left_eq box27677_8_gram12_right_eq box27677_8_gram13_checked box27677_8_gram14_checked

def box27677_8_gram8 : Tree 12 := .split 0 0x0 1 7 (-99543973380752) box27677_8_gram9 box27677_8_gram12
private theorem box27677_8_gram8_checked : box27677_8_gram8.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27677_8_gram8_run box27677_8_gram8_left_eq box27677_8_gram8_right_eq box27677_8_gram9_checked box27677_8_gram12_checked

def box27677_8_gram0 : Tree 12 := .split 6 0xb2a7a2872130847243903280 3 4 (126943906612381) box27677_8_gram1 box27677_8_gram8
private theorem box27677_8_gram0_checked : box27677_8_gram0.checkToFrom row27677Orientation.signs (fun _ => false) box27677_8_start = true :=
  Tree.checkToFrom_split_eq box27677_8_gram0_run box27677_8_gram0_left_eq box27677_8_gram0_right_eq box27677_8_gram1_checked box27677_8_gram8_checked

def box27677_8 : CoherenceTree 12 := .box box27677_8_gram0

theorem box27677_8_checked : box27677_8.withAngles row27677Pattern row27677Orientation.signs row27677Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27677Pattern) (s := row27677Orientation.signs) (cuts := row27677Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27677_8_gram0)
    box27677_8_start_eq box27677_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
