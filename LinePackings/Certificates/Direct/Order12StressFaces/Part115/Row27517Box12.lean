module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27517Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27517 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27517_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27517Pattern row27517Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27517_12_start : Option (Grid 12) := box27517_12_startRows.map Grid.ofRows
private theorem box27517_12_start_eq : (some (angleStart row27517Pattern row27517Cuts (208959985835573, 209329421742506))) = box27517_12_start := by decide +kernel

private def box27517_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641))).map Grid.toRows)
private def box27517_12_gram0_run0 : Option (Grid 12) := box27517_12_gram0_run0Rows.map Grid.ofRows
private theorem box27517_12_gram0_run0_eq : (box27517_12_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641)) = box27517_12_gram0_run0 := by decide +kernel

private theorem box27517_12_gram0_run : box27517_12_start.bind (run row27517Orientation.signs 5 0xb3979853b26152618641) = box27517_12_gram0_run0 :=
  box27517_12_gram0_run0_eq

private def box27517_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram0_run0 0 0 4 10 (115860414218537) false).map Grid.toRows)
private def box27517_12_gram0_left : Option (Grid 12) := box27517_12_gram0_leftRows.map Grid.ofRows
private theorem box27517_12_gram0_left_eq : splitChild? row27517Orientation.signs box27517_12_gram0_run0 0 0 4 10 (115860414218537) false = box27517_12_gram0_left := by decide +kernel

private def box27517_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram0_run0 0 0 4 10 (115860414218537) true).map Grid.toRows)
private def box27517_12_gram0_right : Option (Grid 12) := box27517_12_gram0_rightRows.map Grid.ofRows
private theorem box27517_12_gram0_right_eq : splitChild? row27517Orientation.signs box27517_12_gram0_run0 0 0 4 10 (115860414218537) true = box27517_12_gram0_right := by decide +kernel

private theorem box27517_12_gram1_run : box27517_12_gram0_left.bind (run row27517Orientation.signs 0 0x0) = box27517_12_gram0_left :=
  run_from_zero row27517Orientation.signs 0 box27517_12_gram0_left

private def box27517_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram0_left 0 0 4 11 (-95892653116558) false).map Grid.toRows)
private def box27517_12_gram1_left : Option (Grid 12) := box27517_12_gram1_leftRows.map Grid.ofRows
private theorem box27517_12_gram1_left_eq : splitChild? row27517Orientation.signs box27517_12_gram0_left 0 0 4 11 (-95892653116558) false = box27517_12_gram1_left := by decide +kernel

private def box27517_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram0_left 0 0 4 11 (-95892653116558) true).map Grid.toRows)
private def box27517_12_gram1_right : Option (Grid 12) := box27517_12_gram1_rightRows.map Grid.ofRows
private theorem box27517_12_gram1_right_eq : splitChild? row27517Orientation.signs box27517_12_gram0_left 0 0 4 11 (-95892653116558) true = box27517_12_gram1_right := by decide +kernel

private def box27517_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b465b143b1b43143b942b6a1b5b184))).map Grid.toRows)
private def box27517_12_gram2_run0 : Option (Grid 12) := box27517_12_gram2_run0Rows.map Grid.ofRows
private theorem box27517_12_gram2_run0_eq : (box27517_12_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b465b143b1b43143b942b6a1b5b184)) = box27517_12_gram2_run0 := by decide +kernel

private theorem box27517_12_gram2_run : box27517_12_gram1_left.bind (run row27517Orientation.signs 10 0x403196b471b465b143b1b43143b942b6a1b5b184) = box27517_12_gram2_run0 :=
  box27517_12_gram2_run0_eq

private def box27517_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram2_run0 0 0 4 10 (74288966524605) false).map Grid.toRows)
private def box27517_12_gram2_left : Option (Grid 12) := box27517_12_gram2_leftRows.map Grid.ofRows
private theorem box27517_12_gram2_left_eq : splitChild? row27517Orientation.signs box27517_12_gram2_run0 0 0 4 10 (74288966524605) false = box27517_12_gram2_left := by decide +kernel

private def box27517_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram2_run0 0 0 4 10 (74288966524605) true).map Grid.toRows)
private def box27517_12_gram2_right : Option (Grid 12) := box27517_12_gram2_rightRows.map Grid.ofRows
private theorem box27517_12_gram2_right_eq : splitChild? row27517Orientation.signs box27517_12_gram2_run0 0 0 4 10 (74288966524605) true = box27517_12_gram2_right := by decide +kernel

private def box27517_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram2_left.bind (run row27517Orientation.signs 27 0x42b6b2a12130a1b5b1a5329592649253a1b2b1a2321052baa1b5968552a4a274b1742174b2648672716276425341924054ba42a782a4))).map Grid.toRows)
private def box27517_12_gram3_run0 : Option (Grid 12) := box27517_12_gram3_run0Rows.map Grid.ofRows
private theorem box27517_12_gram3_run0_eq : (box27517_12_gram2_left.bind (run row27517Orientation.signs 27 0x42b6b2a12130a1b5b1a5329592649253a1b2b1a2321052baa1b5968552a4a274b1742174b2648672716276425341924054ba42a782a4)) = box27517_12_gram3_run0 := by decide +kernel

private theorem box27517_12_gram3_run : box27517_12_gram2_left.bind (run row27517Orientation.signs 27 0x42b6b2a12130a1b5b1a5329592649253a1b2b1a2321052baa1b5968552a4a274b1742174b2648672716276425341924054ba42a782a4) = box27517_12_gram3_run0 :=
  box27517_12_gram3_run0_eq

def box27517_12_gram3 : Tree 12 := .close 27 0x42b6b2a12130a1b5b1a5329592649253a1b2b1a2321052baa1b5968552a4a274b1742174b2648672716276425341924054ba42a782a4
private theorem box27517_12_gram3_checked : box27517_12_gram3.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27517_12_gram3_run (by decide +kernel)

private def box27517_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram2_right.bind (run row27517Orientation.signs 22 0x40b940b6b094b06460a2a6b1a0514031a1b5b1a561b4b0a46094a4b1b4a14351a051504154baa1b5b1a5a1b4))).map Grid.toRows)
private def box27517_12_gram4_run0 : Option (Grid 12) := box27517_12_gram4_run0Rows.map Grid.ofRows
private theorem box27517_12_gram4_run0_eq : (box27517_12_gram2_right.bind (run row27517Orientation.signs 22 0x40b940b6b094b06460a2a6b1a0514031a1b5b1a561b4b0a46094a4b1b4a14351a051504154baa1b5b1a5a1b4)) = box27517_12_gram4_run0 := by decide +kernel

private theorem box27517_12_gram4_run : box27517_12_gram2_right.bind (run row27517Orientation.signs 22 0x40b940b6b094b06460a2a6b1a0514031a1b5b1a561b4b0a46094a4b1b4a14351a051504154baa1b5b1a5a1b4) = box27517_12_gram4_run0 :=
  box27517_12_gram4_run0_eq

def box27517_12_gram4 : Tree 12 := .close 22 0x40b940b6b094b06460a2a6b1a0514031a1b5b1a561b4b0a46094a4b1b4a14351a051504154baa1b5b1a5a1b4
private theorem box27517_12_gram4_checked : box27517_12_gram4.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram4_run (by decide +kernel)

def box27517_12_gram2 : Tree 12 := .split 10 0x403196b471b465b143b1b43143b942b6a1b5b184 4 10 (74288966524605) box27517_12_gram3 box27517_12_gram4
private theorem box27517_12_gram2_checked : box27517_12_gram2.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram2_run box27517_12_gram2_left_eq box27517_12_gram2_right_eq box27517_12_gram3_checked box27517_12_gram4_checked

private theorem box27517_12_gram5_run : box27517_12_gram1_right.bind (run row27517Orientation.signs 0 0x0) = box27517_12_gram1_right :=
  run_from_zero row27517Orientation.signs 0 box27517_12_gram1_right

private def box27517_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram1_right 0 0 4 10 (74288966524605) false).map Grid.toRows)
private def box27517_12_gram5_left : Option (Grid 12) := box27517_12_gram5_leftRows.map Grid.ofRows
private theorem box27517_12_gram5_left_eq : splitChild? row27517Orientation.signs box27517_12_gram1_right 0 0 4 10 (74288966524605) false = box27517_12_gram5_left := by decide +kernel

private def box27517_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram1_right 0 0 4 10 (74288966524605) true).map Grid.toRows)
private def box27517_12_gram5_right : Option (Grid 12) := box27517_12_gram5_rightRows.map Grid.ofRows
private theorem box27517_12_gram5_right_eq : splitChild? row27517Orientation.signs box27517_12_gram1_right 0 0 4 10 (74288966524605) true = box27517_12_gram5_right := by decide +kernel

private def box27517_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram5_left.bind (run row27517Orientation.signs 4 0x764242a742a67395))).map Grid.toRows)
private def box27517_12_gram6_run0 : Option (Grid 12) := box27517_12_gram6_run0Rows.map Grid.ofRows
private theorem box27517_12_gram6_run0_eq : (box27517_12_gram5_left.bind (run row27517Orientation.signs 4 0x764242a742a67395)) = box27517_12_gram6_run0 := by decide +kernel

private theorem box27517_12_gram6_run : box27517_12_gram5_left.bind (run row27517Orientation.signs 4 0x764242a742a67395) = box27517_12_gram6_run0 :=
  box27517_12_gram6_run0_eq

private def box27517_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram6_run0 0 0 4 11 (-62335507687634) false).map Grid.toRows)
private def box27517_12_gram6_left : Option (Grid 12) := box27517_12_gram6_leftRows.map Grid.ofRows
private theorem box27517_12_gram6_left_eq : splitChild? row27517Orientation.signs box27517_12_gram6_run0 0 0 4 11 (-62335507687634) false = box27517_12_gram6_left := by decide +kernel

private def box27517_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram6_run0 0 0 4 11 (-62335507687634) true).map Grid.toRows)
private def box27517_12_gram6_right : Option (Grid 12) := box27517_12_gram6_rightRows.map Grid.ofRows
private theorem box27517_12_gram6_right_eq : splitChild? row27517Orientation.signs box27517_12_gram6_run0 0 0 4 11 (-62335507687634) true = box27517_12_gram6_right := by decide +kernel

private def box27517_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram6_left.bind (run row27517Orientation.signs 4 0x926496b4b264b841))).map Grid.toRows)
private def box27517_12_gram7_run0 : Option (Grid 12) := box27517_12_gram7_run0Rows.map Grid.ofRows
private theorem box27517_12_gram7_run0_eq : (box27517_12_gram6_left.bind (run row27517Orientation.signs 4 0x926496b4b264b841)) = box27517_12_gram7_run0 := by decide +kernel

private theorem box27517_12_gram7_run : box27517_12_gram6_left.bind (run row27517Orientation.signs 4 0x926496b4b264b841) = box27517_12_gram7_run0 :=
  box27517_12_gram7_run0_eq

private def box27517_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram7_run0 0 0 4 10 (53503242677639) false).map Grid.toRows)
private def box27517_12_gram7_left : Option (Grid 12) := box27517_12_gram7_leftRows.map Grid.ofRows
private theorem box27517_12_gram7_left_eq : splitChild? row27517Orientation.signs box27517_12_gram7_run0 0 0 4 10 (53503242677639) false = box27517_12_gram7_left := by decide +kernel

private def box27517_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram7_run0 0 0 4 10 (53503242677639) true).map Grid.toRows)
private def box27517_12_gram7_right : Option (Grid 12) := box27517_12_gram7_rightRows.map Grid.ofRows
private theorem box27517_12_gram7_right_eq : splitChild? row27517Orientation.signs box27517_12_gram7_run0 0 0 4 10 (53503242677639) true = box27517_12_gram7_right := by decide +kernel

private def box27517_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6))).map Grid.toRows)
private def box27517_12_gram8_run0 : Option (Grid 12) := box27517_12_gram8_run0Rows.map Grid.ofRows
private theorem box27517_12_gram8_run0_eq : (box27517_12_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6)) = box27517_12_gram8_run0 := by decide +kernel

private theorem box27517_12_gram8_run : box27517_12_gram7_left.bind (run row27517Orientation.signs 2 0x42a742a6) = box27517_12_gram8_run0 :=
  box27517_12_gram8_run0_eq

def box27517_12_gram8 : Tree 12 := .close 2 0x42a742a6
private theorem box27517_12_gram8_checked : box27517_12_gram8.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27517_12_gram8_run (by decide +kernel)

private def box27517_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram7_right.bind (run row27517Orientation.signs 32 0x9732321073b8b39221303210b397329792732130321073b8b397329792732130321073b8b3973297b86486722130321073b8b39732973270213073b8b398b8649864826470928672b8a486a482a49764867284a7a28792b476a4b2a482a4a2743210))).map Grid.toRows)
private def box27517_12_gram9_run0 : Option (Grid 12) := box27517_12_gram9_run0Rows.map Grid.ofRows
private theorem box27517_12_gram9_run0_eq : (box27517_12_gram7_right.bind (run row27517Orientation.signs 32 0x9732321073b8b39221303210b397329792732130321073b8b397329792732130321073b8b3973297b86486722130321073b8b39732973270213073b8b398b8649864826470928672b8a486a482a49764867284a7a28792b476a4b2a482a4a2743210)) = box27517_12_gram9_run0 := by decide +kernel

private def box27517_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram9_run0.bind (run row27517Orientation.signs 17 0x9732321073b8b39221303210b397329792732130321073b8b3973297927321303210))).map Grid.toRows)
private def box27517_12_gram9_run32 : Option (Grid 12) := box27517_12_gram9_run32Rows.map Grid.ofRows
private theorem box27517_12_gram9_run32_eq : (box27517_12_gram9_run0.bind (run row27517Orientation.signs 17 0x9732321073b8b39221303210b397329792732130321073b8b3973297927321303210)) = box27517_12_gram9_run32 := by decide +kernel

private theorem box27517_12_gram9_run : box27517_12_gram7_right.bind (run row27517Orientation.signs 49 0x9732321073b8b39221303210b397329792732130321073b8b397329792732130321073b8b3973297b86486722130321073b8b39732973270213073b8b398b8649864826470928672b8a486a482a49764867284a7a28792b476a4b2a482a4a2743210) = box27517_12_gram9_run32 :=
  run_from_eq row27517Orientation.signs 32 17 0x9732321073b8b39221303210b397329792732130321073b8b397329792732130321073b8b3973297b86486722130321073b8b39732973270213073b8b398b8649864826470928672b8a486a482a49764867284a7a28792b476a4b2a482a4a2743210 box27517_12_gram9_run0_eq (box27517_12_gram9_run32_eq)

def box27517_12_gram9 : Tree 12 := .close 49 0x9732321073b8b39221303210b397329792732130321073b8b397329792732130321073b8b3973297b86486722130321073b8b39732973270213073b8b398b8649864826470928672b8a486a482a49764867284a7a28792b476a4b2a482a4a2743210
private theorem box27517_12_gram9_checked : box27517_12_gram9.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram9_run (by decide +kernel)

def box27517_12_gram7 : Tree 12 := .split 4 0x926496b4b264b841 4 10 (53503242677639) box27517_12_gram8 box27517_12_gram9
private theorem box27517_12_gram7_checked : box27517_12_gram7.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram7_run box27517_12_gram7_left_eq box27517_12_gram7_right_eq box27517_12_gram8_checked box27517_12_gram9_checked

private def box27517_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram6_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_12_gram10_run0 : Option (Grid 12) := box27517_12_gram10_run0Rows.map Grid.ofRows
private theorem box27517_12_gram10_run0_eq : (box27517_12_gram6_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_12_gram10_run0 := by decide +kernel

private theorem box27517_12_gram10_run : box27517_12_gram6_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_12_gram10_run0 :=
  box27517_12_gram10_run0_eq

def box27517_12_gram10 : Tree 12 := .close 1 0x96b4
private theorem box27517_12_gram10_checked : box27517_12_gram10.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram10_run (by decide +kernel)

def box27517_12_gram6 : Tree 12 := .split 4 0x764242a742a67395 4 11 (-62335507687634) box27517_12_gram7 box27517_12_gram10
private theorem box27517_12_gram6_checked : box27517_12_gram6.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram6_run box27517_12_gram6_left_eq box27517_12_gram6_right_eq box27517_12_gram7_checked box27517_12_gram10_checked

private def box27517_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram5_right.bind (run row27517Orientation.signs 6 0x65b1b1a5a1b5b1a5a18484a7))).map Grid.toRows)
private def box27517_12_gram11_run0 : Option (Grid 12) := box27517_12_gram11_run0Rows.map Grid.ofRows
private theorem box27517_12_gram11_run0_eq : (box27517_12_gram5_right.bind (run row27517Orientation.signs 6 0x65b1b1a5a1b5b1a5a18484a7)) = box27517_12_gram11_run0 := by decide +kernel

private theorem box27517_12_gram11_run : box27517_12_gram5_right.bind (run row27517Orientation.signs 6 0x65b1b1a5a1b5b1a5a18484a7) = box27517_12_gram11_run0 :=
  box27517_12_gram11_run0_eq

private def box27517_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram11_run0 0 0 4 11 (-62335507687634) false).map Grid.toRows)
private def box27517_12_gram11_left : Option (Grid 12) := box27517_12_gram11_leftRows.map Grid.ofRows
private theorem box27517_12_gram11_left_eq : splitChild? row27517Orientation.signs box27517_12_gram11_run0 0 0 4 11 (-62335507687634) false = box27517_12_gram11_left := by decide +kernel

private def box27517_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram11_run0 0 0 4 11 (-62335507687634) true).map Grid.toRows)
private def box27517_12_gram11_right : Option (Grid 12) := box27517_12_gram11_rightRows.map Grid.ofRows
private theorem box27517_12_gram11_right_eq : splitChild? row27517Orientation.signs box27517_12_gram11_run0 0 0 4 11 (-62335507687634) true = box27517_12_gram11_right := by decide +kernel

private def box27517_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram11_left.bind (run row27517Orientation.signs 3 0x6094869596b4))).map Grid.toRows)
private def box27517_12_gram12_run0 : Option (Grid 12) := box27517_12_gram12_run0Rows.map Grid.ofRows
private theorem box27517_12_gram12_run0_eq : (box27517_12_gram11_left.bind (run row27517Orientation.signs 3 0x6094869596b4)) = box27517_12_gram12_run0 := by decide +kernel

private theorem box27517_12_gram12_run : box27517_12_gram11_left.bind (run row27517Orientation.signs 3 0x6094869596b4) = box27517_12_gram12_run0 :=
  box27517_12_gram12_run0_eq

private def box27517_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram12_run0 0 0 4 10 (95074690371571) false).map Grid.toRows)
private def box27517_12_gram12_left : Option (Grid 12) := box27517_12_gram12_leftRows.map Grid.ofRows
private theorem box27517_12_gram12_left_eq : splitChild? row27517Orientation.signs box27517_12_gram12_run0 0 0 4 10 (95074690371571) false = box27517_12_gram12_left := by decide +kernel

private def box27517_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram12_run0 0 0 4 10 (95074690371571) true).map Grid.toRows)
private def box27517_12_gram12_right : Option (Grid 12) := box27517_12_gram12_rightRows.map Grid.ofRows
private theorem box27517_12_gram12_right_eq : splitChild? row27517Orientation.signs box27517_12_gram12_run0 0 0 4 10 (95074690371571) true = box27517_12_gram12_right := by decide +kernel

private def box27517_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram12_left.bind (run row27517Orientation.signs 22 0xa1b5b1a59184a1b5b1a59864a051a1b5b1a586a421a4a184a084508480545481a06184a742a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_12_gram13_run0 : Option (Grid 12) := box27517_12_gram13_run0Rows.map Grid.ofRows
private theorem box27517_12_gram13_run0_eq : (box27517_12_gram12_left.bind (run row27517Orientation.signs 22 0xa1b5b1a59184a1b5b1a59864a051a1b5b1a586a421a4a184a084508480545481a06184a742a7a1b5b1a5a184)) = box27517_12_gram13_run0 := by decide +kernel

private theorem box27517_12_gram13_run : box27517_12_gram12_left.bind (run row27517Orientation.signs 22 0xa1b5b1a59184a1b5b1a59864a051a1b5b1a586a421a4a184a084508480545481a06184a742a7a1b5b1a5a184) = box27517_12_gram13_run0 :=
  box27517_12_gram13_run0_eq

private def box27517_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram13_run0 0 0 4 11 (-79114080402096) false).map Grid.toRows)
private def box27517_12_gram13_left : Option (Grid 12) := box27517_12_gram13_leftRows.map Grid.ofRows
private theorem box27517_12_gram13_left_eq : splitChild? row27517Orientation.signs box27517_12_gram13_run0 0 0 4 11 (-79114080402096) false = box27517_12_gram13_left := by decide +kernel

private def box27517_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram13_run0 0 0 4 11 (-79114080402096) true).map Grid.toRows)
private def box27517_12_gram13_right : Option (Grid 12) := box27517_12_gram13_rightRows.map Grid.ofRows
private theorem box27517_12_gram13_right_eq : splitChild? row27517Orientation.signs box27517_12_gram13_run0 0 0 4 11 (-79114080402096) true = box27517_12_gram13_right := by decide +kernel

private def box27517_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram13_left.bind (run row27517Orientation.signs 32 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1b261b061803121a0b1a591b481a480a4986460a28672a062a6b1a051a1b5b1a576a485a450a461947684a18482648193a062a6b186b476b491b461b4b8a4b841))).map Grid.toRows)
private def box27517_12_gram14_run0 : Option (Grid 12) := box27517_12_gram14_run0Rows.map Grid.ofRows
private theorem box27517_12_gram14_run0_eq : (box27517_12_gram13_left.bind (run row27517Orientation.signs 32 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1b261b061803121a0b1a591b481a480a4986460a28672a062a6b1a051a1b5b1a576a485a450a461947684a18482648193a062a6b186b476b491b461b4b8a4b841)) = box27517_12_gram14_run0 := by decide +kernel

private def box27517_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram14_run0.bind (run row27517Orientation.signs 13 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1))).map Grid.toRows)
private def box27517_12_gram14_run32 : Option (Grid 12) := box27517_12_gram14_run32Rows.map Grid.ofRows
private theorem box27517_12_gram14_run32_eq : (box27517_12_gram14_run0.bind (run row27517Orientation.signs 13 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1)) = box27517_12_gram14_run32 := by decide +kernel

private theorem box27517_12_gram14_run : box27517_12_gram13_left.bind (run row27517Orientation.signs 45 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1b261b061803121a0b1a591b481a480a4986460a28672a062a6b1a051a1b5b1a576a485a450a461947684a18482648193a062a6b186b476b491b461b4b8a4b841) = box27517_12_gram14_run32 :=
  run_from_eq row27517Orientation.signs 32 13 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1b261b061803121a0b1a591b481a480a4986460a28672a062a6b1a051a1b5b1a576a485a450a461947684a18482648193a062a6b186b476b491b461b4b8a4b841 box27517_12_gram14_run0_eq (box27517_12_gram14_run32_eq)

def box27517_12_gram14 : Tree 12 := .close 45 0xb21021a6a1b5b1a56194b094a1848193918390839853a6b140a1b261b061803121a0b1a591b481a480a4986460a28672a062a6b1a051a1b5b1a576a485a450a461947684a18482648193a062a6b186b476b491b461b4b8a4b841
private theorem box27517_12_gram14_checked : box27517_12_gram14.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27517_12_gram14_run (by decide +kernel)

private def box27517_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram13_right.bind (run row27517Orientation.signs 32 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b154814381b841a34121a073b8b398a287a1b5b1a5438576b485a461947684a18498649264826481939853a062548185ba54ba73a842a6a6b496b486b491b4b8a4b7a4))).map Grid.toRows)
private def box27517_12_gram15_run0 : Option (Grid 12) := box27517_12_gram15_run0Rows.map Grid.ofRows
private theorem box27517_12_gram15_run0_eq : (box27517_12_gram13_right.bind (run row27517Orientation.signs 32 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b154814381b841a34121a073b8b398a287a1b5b1a5438576b485a461947684a18498649264826481939853a062548185ba54ba73a842a6a6b496b486b491b4b8a4b7a4)) = box27517_12_gram15_run0 := by decide +kernel

private def box27517_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram15_run0.bind (run row27517Orientation.signs 31 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b15481))).map Grid.toRows)
private def box27517_12_gram15_run32 : Option (Grid 12) := box27517_12_gram15_run32Rows.map Grid.ofRows
private theorem box27517_12_gram15_run32_eq : (box27517_12_gram15_run0.bind (run row27517Orientation.signs 31 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b15481)) = box27517_12_gram15_run32 := by decide +kernel

private theorem box27517_12_gram15_run : box27517_12_gram13_right.bind (run row27517Orientation.signs 63 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b154814381b841a34121a073b8b398a287a1b5b1a5438576b485a461947684a18498649264826481939853a062548185ba54ba73a842a6a6b496b486b491b4b8a4b7a4) = box27517_12_gram15_run32 :=
  run_from_eq row27517Orientation.signs 32 31 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b154814381b841a34121a073b8b398a287a1b5b1a5438576b485a461947684a18498649264826481939853a062548185ba54ba73a842a6a6b496b486b491b4b8a4b7a4 box27517_12_gram15_run0_eq (box27517_12_gram15_run32_eq)

def box27517_12_gram15 : Tree 12 := .close 63 0xa362a6b1a34163212130321063b943b9a3b8b3983297a28732a621a6a1b5b1a5b385438585a46394a1846184986497648264819398538672a6b186b154814381b841a34121a073b8b398a287a1b5b1a5438576b485a461947684a18498649264826481939853a062548185ba54ba73a842a6a6b496b486b491b4b8a4b7a4
private theorem box27517_12_gram15_checked : box27517_12_gram15.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram15_run (by decide +kernel)

def box27517_12_gram13 : Tree 12 := .split 22 0xa1b5b1a59184a1b5b1a59864a051a1b5b1a586a421a4a184a084508480545481a06184a742a7a1b5b1a5a184 4 11 (-79114080402096) box27517_12_gram14 box27517_12_gram15
private theorem box27517_12_gram13_checked : box27517_12_gram13.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram13_run box27517_12_gram13_left_eq box27517_12_gram13_right_eq box27517_12_gram14_checked box27517_12_gram15_checked

private def box27517_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram12_right.bind (run row27517Orientation.signs 21 0xa1b5b194a1848193918391b481a49184986486b1b8a1b841a1b5b1a586a481a4a18484a7a1b5b1a5a184))).map Grid.toRows)
private def box27517_12_gram16_run0 : Option (Grid 12) := box27517_12_gram16_run0Rows.map Grid.ofRows
private theorem box27517_12_gram16_run0_eq : (box27517_12_gram12_right.bind (run row27517Orientation.signs 21 0xa1b5b194a1848193918391b481a49184986486b1b8a1b841a1b5b1a586a481a4a18484a7a1b5b1a5a184)) = box27517_12_gram16_run0 := by decide +kernel

private theorem box27517_12_gram16_run : box27517_12_gram12_right.bind (run row27517Orientation.signs 21 0xa1b5b194a1848193918391b481a49184986486b1b8a1b841a1b5b1a586a481a4a18484a7a1b5b1a5a184) = box27517_12_gram16_run0 :=
  box27517_12_gram16_run0_eq

def box27517_12_gram16 : Tree 12 := .close 21 0xa1b5b194a1848193918391b481a49184986486b1b8a1b841a1b5b1a586a481a4a18484a7a1b5b1a5a184
private theorem box27517_12_gram16_checked : box27517_12_gram16.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram16_run (by decide +kernel)

def box27517_12_gram12 : Tree 12 := .split 3 0x6094869596b4 4 10 (95074690371571) box27517_12_gram13 box27517_12_gram16
private theorem box27517_12_gram12_checked : box27517_12_gram12.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram12_run box27517_12_gram12_left_eq box27517_12_gram12_right_eq box27517_12_gram13_checked box27517_12_gram16_checked

private def box27517_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram11_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_12_gram17_run0 : Option (Grid 12) := box27517_12_gram17_run0Rows.map Grid.ofRows
private theorem box27517_12_gram17_run0_eq : (box27517_12_gram11_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_12_gram17_run0 := by decide +kernel

private theorem box27517_12_gram17_run : box27517_12_gram11_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_12_gram17_run0 :=
  box27517_12_gram17_run0_eq

def box27517_12_gram17 : Tree 12 := .close 1 0x96b4
private theorem box27517_12_gram17_checked : box27517_12_gram17.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram17_run (by decide +kernel)

def box27517_12_gram11 : Tree 12 := .split 6 0x65b1b1a5a1b5b1a5a18484a7 4 11 (-62335507687634) box27517_12_gram12 box27517_12_gram17
private theorem box27517_12_gram11_checked : box27517_12_gram11.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27517_12_gram11_run box27517_12_gram11_left_eq box27517_12_gram11_right_eq box27517_12_gram12_checked box27517_12_gram17_checked

def box27517_12_gram5 : Tree 12 := .split 0 0x0 4 10 (74288966524605) box27517_12_gram6 box27517_12_gram11
private theorem box27517_12_gram5_checked : box27517_12_gram5.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27517_12_gram5_run box27517_12_gram5_left_eq box27517_12_gram5_right_eq box27517_12_gram6_checked box27517_12_gram11_checked

def box27517_12_gram1 : Tree 12 := .split 0 0x0 4 11 (-95892653116558) box27517_12_gram2 box27517_12_gram5
private theorem box27517_12_gram1_checked : box27517_12_gram1.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27517_12_gram1_run box27517_12_gram1_left_eq box27517_12_gram1_right_eq box27517_12_gram2_checked box27517_12_gram5_checked

private def box27517_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164))).map Grid.toRows)
private def box27517_12_gram18_run0 : Option (Grid 12) := box27517_12_gram18_run0Rows.map Grid.ofRows
private theorem box27517_12_gram18_run0_eq : (box27517_12_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164)) = box27517_12_gram18_run0 := by decide +kernel

private theorem box27517_12_gram18_run : box27517_12_gram0_right.bind (run row27517Orientation.signs 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164) = box27517_12_gram18_run0 :=
  box27517_12_gram18_run0_eq

private def box27517_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram18_run0 0 0 4 11 (-65912837052793) false).map Grid.toRows)
private def box27517_12_gram18_left : Option (Grid 12) := box27517_12_gram18_leftRows.map Grid.ofRows
private theorem box27517_12_gram18_left_eq : splitChild? row27517Orientation.signs box27517_12_gram18_run0 0 0 4 11 (-65912837052793) false = box27517_12_gram18_left := by decide +kernel

private def box27517_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27517Orientation.signs box27517_12_gram18_run0 0 0 4 11 (-65912837052793) true).map Grid.toRows)
private def box27517_12_gram18_right : Option (Grid 12) := box27517_12_gram18_rightRows.map Grid.ofRows
private theorem box27517_12_gram18_right_eq : splitChild? row27517Orientation.signs box27517_12_gram18_run0 0 0 4 11 (-65912837052793) true = box27517_12_gram18_right := by decide +kernel

private def box27517_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram18_left.bind (run row27517Orientation.signs 12 0xa874a4b184a1a48184a781a7a1b5b1a5a1b471b471a4a4b1))).map Grid.toRows)
private def box27517_12_gram19_run0 : Option (Grid 12) := box27517_12_gram19_run0Rows.map Grid.ofRows
private theorem box27517_12_gram19_run0_eq : (box27517_12_gram18_left.bind (run row27517Orientation.signs 12 0xa874a4b184a1a48184a781a7a1b5b1a5a1b471b471a4a4b1)) = box27517_12_gram19_run0 := by decide +kernel

private theorem box27517_12_gram19_run : box27517_12_gram18_left.bind (run row27517Orientation.signs 12 0xa874a4b184a1a48184a781a7a1b5b1a5a1b471b471a4a4b1) = box27517_12_gram19_run0 :=
  box27517_12_gram19_run0_eq

def box27517_12_gram19 : Tree 12 := .close 12 0xa874a4b184a1a48184a781a7a1b5b1a5a1b471b471a4a4b1
private theorem box27517_12_gram19_checked : box27517_12_gram19.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27517_12_gram19_run (by decide +kernel)

private def box27517_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27517_12_gram18_right.bind (run row27517Orientation.signs 1 0x96b4))).map Grid.toRows)
private def box27517_12_gram20_run0 : Option (Grid 12) := box27517_12_gram20_run0Rows.map Grid.ofRows
private theorem box27517_12_gram20_run0_eq : (box27517_12_gram18_right.bind (run row27517Orientation.signs 1 0x96b4)) = box27517_12_gram20_run0 := by decide +kernel

private theorem box27517_12_gram20_run : box27517_12_gram18_right.bind (run row27517Orientation.signs 1 0x96b4) = box27517_12_gram20_run0 :=
  box27517_12_gram20_run0_eq

def box27517_12_gram20 : Tree 12 := .close 1 0x96b4
private theorem box27517_12_gram20_checked : box27517_12_gram20.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27517_12_gram20_run (by decide +kernel)

def box27517_12_gram18 : Tree 12 := .split 8 0xa1b5b1a5a1b5b1a5a1b5b4a5b1a5a164 4 11 (-65912837052793) box27517_12_gram19 box27517_12_gram20
private theorem box27517_12_gram18_checked : box27517_12_gram18.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27517_12_gram18_run box27517_12_gram18_left_eq box27517_12_gram18_right_eq box27517_12_gram19_checked box27517_12_gram20_checked

def box27517_12_gram0 : Tree 12 := .split 5 0xb3979853b26152618641 4 10 (115860414218537) box27517_12_gram1 box27517_12_gram18
private theorem box27517_12_gram0_checked : box27517_12_gram0.checkToFrom row27517Orientation.signs (fun _ => false) box27517_12_start = true :=
  Tree.checkToFrom_split_eq box27517_12_gram0_run box27517_12_gram0_left_eq box27517_12_gram0_right_eq box27517_12_gram1_checked box27517_12_gram18_checked

def box27517_12 : CoherenceTree 12 := .box box27517_12_gram0

theorem box27517_12_checked : box27517_12.withAngles row27517Pattern row27517Orientation.signs row27517Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27517Pattern) (s := row27517Orientation.signs) (cuts := row27517Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27517_12_gram0)
    box27517_12_start_eq box27517_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
