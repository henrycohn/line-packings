module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12138_10_start : Option (Grid 12) := box12138_10_startRows.map Grid.ofRows
private theorem box12138_10_start_eq : (some (angleStart row12138Pattern row12138Cuts (208959985835573, 209329421742506))) = box12138_10_start := by decide +kernel

private def box12138_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_start.bind (run row12138Orientation.signs 8 0x64a761a7649796b5a974b083b1734031))).map Grid.toRows)
private def box12138_10_gram0_run0 : Option (Grid 12) := box12138_10_gram0_run0Rows.map Grid.ofRows
private theorem box12138_10_gram0_run0_eq : (box12138_10_start.bind (run row12138Orientation.signs 8 0x64a761a7649796b5a974b083b1734031)) = box12138_10_gram0_run0 := by decide +kernel

private theorem box12138_10_gram0_run : box12138_10_start.bind (run row12138Orientation.signs 8 0x64a761a7649796b5a974b083b1734031) = box12138_10_gram0_run0 :=
  box12138_10_gram0_run0_eq

private def box12138_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_run0 0 0 8 10 (-115280204358798) false).map Grid.toRows)
private def box12138_10_gram0_left : Option (Grid 12) := box12138_10_gram0_leftRows.map Grid.ofRows
private theorem box12138_10_gram0_left_eq : splitChild? row12138Orientation.signs box12138_10_gram0_run0 0 0 8 10 (-115280204358798) false = box12138_10_gram0_left := by decide +kernel

private def box12138_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_run0 0 0 8 10 (-115280204358798) true).map Grid.toRows)
private def box12138_10_gram0_right : Option (Grid 12) := box12138_10_gram0_rightRows.map Grid.ofRows
private theorem box12138_10_gram0_right_eq : splitChild? row12138Orientation.signs box12138_10_gram0_run0 0 0 8 10 (-115280204358798) true = box12138_10_gram0_right := by decide +kernel

private theorem box12138_10_gram1_run : box12138_10_gram0_left.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram0_left :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram0_left

private def box12138_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_left 0 0 8 11 (-82279096324385) false).map Grid.toRows)
private def box12138_10_gram1_left : Option (Grid 12) := box12138_10_gram1_leftRows.map Grid.ofRows
private theorem box12138_10_gram1_left_eq : splitChild? row12138Orientation.signs box12138_10_gram0_left 0 0 8 11 (-82279096324385) false = box12138_10_gram1_left := by decide +kernel

private def box12138_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_left 0 0 8 11 (-82279096324385) true).map Grid.toRows)
private def box12138_10_gram1_right : Option (Grid 12) := box12138_10_gram1_rightRows.map Grid.ofRows
private theorem box12138_10_gram1_right_eq : splitChild? row12138Orientation.signs box12138_10_gram0_left 0 0 8 11 (-82279096324385) true = box12138_10_gram1_right := by decide +kernel

private def box12138_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12138_10_gram2_run0 : Option (Grid 12) := box12138_10_gram2_run0Rows.map Grid.ofRows
private theorem box12138_10_gram2_run0_eq : (box12138_10_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8)) = box12138_10_gram2_run0 := by decide +kernel

private theorem box12138_10_gram2_run : box12138_10_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8) = box12138_10_gram2_run0 :=
  box12138_10_gram2_run0_eq

def box12138_10_gram2 : Tree 12 := .close 1 0xb4a8
private theorem box12138_10_gram2_checked : box12138_10_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram2_run (by decide +kernel)

private theorem box12138_10_gram3_run : box12138_10_gram1_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram1_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram1_right

private def box12138_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram1_right 0 0 8 10 (-147531361197952) false).map Grid.toRows)
private def box12138_10_gram3_left : Option (Grid 12) := box12138_10_gram3_leftRows.map Grid.ofRows
private theorem box12138_10_gram3_left_eq : splitChild? row12138Orientation.signs box12138_10_gram1_right 0 0 8 10 (-147531361197952) false = box12138_10_gram3_left := by decide +kernel

private def box12138_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram1_right 0 0 8 10 (-147531361197952) true).map Grid.toRows)
private def box12138_10_gram3_right : Option (Grid 12) := box12138_10_gram3_rightRows.map Grid.ofRows
private theorem box12138_10_gram3_right_eq : splitChild? row12138Orientation.signs box12138_10_gram1_right 0 0 8 10 (-147531361197952) true = box12138_10_gram3_right := by decide +kernel

private def box12138_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram3_left.bind (run row12138Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12138_10_gram4_run0 : Option (Grid 12) := box12138_10_gram4_run0Rows.map Grid.ofRows
private theorem box12138_10_gram4_run0_eq : (box12138_10_gram3_left.bind (run row12138Orientation.signs 1 0xa098)) = box12138_10_gram4_run0 := by decide +kernel

private theorem box12138_10_gram4_run : box12138_10_gram3_left.bind (run row12138Orientation.signs 1 0xa098) = box12138_10_gram4_run0 :=
  box12138_10_gram4_run0_eq

def box12138_10_gram4 : Tree 12 := .close 1 0xa098
private theorem box12138_10_gram4_checked : box12138_10_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram4_run (by decide +kernel)

private def box12138_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram3_right.bind (run row12138Orientation.signs 3 0x84a686a486ba))).map Grid.toRows)
private def box12138_10_gram5_run0 : Option (Grid 12) := box12138_10_gram5_run0Rows.map Grid.ofRows
private theorem box12138_10_gram5_run0_eq : (box12138_10_gram3_right.bind (run row12138Orientation.signs 3 0x84a686a486ba)) = box12138_10_gram5_run0 := by decide +kernel

private theorem box12138_10_gram5_run : box12138_10_gram3_right.bind (run row12138Orientation.signs 3 0x84a686a486ba) = box12138_10_gram5_run0 :=
  box12138_10_gram5_run0_eq

private def box12138_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram5_run0 0 0 8 11 (-55528729291548) false).map Grid.toRows)
private def box12138_10_gram5_left : Option (Grid 12) := box12138_10_gram5_leftRows.map Grid.ofRows
private theorem box12138_10_gram5_left_eq : splitChild? row12138Orientation.signs box12138_10_gram5_run0 0 0 8 11 (-55528729291548) false = box12138_10_gram5_left := by decide +kernel

private def box12138_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram5_run0 0 0 8 11 (-55528729291548) true).map Grid.toRows)
private def box12138_10_gram5_right : Option (Grid 12) := box12138_10_gram5_rightRows.map Grid.ofRows
private theorem box12138_10_gram5_right_eq : splitChild? row12138Orientation.signs box12138_10_gram5_run0 0 0 8 11 (-55528729291548) true = box12138_10_gram5_right := by decide +kernel

private def box12138_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8))).map Grid.toRows)
private def box12138_10_gram6_run0 : Option (Grid 12) := box12138_10_gram6_run0Rows.map Grid.ofRows
private theorem box12138_10_gram6_run0_eq : (box12138_10_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8)) = box12138_10_gram6_run0 := by decide +kernel

private theorem box12138_10_gram6_run : box12138_10_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8) = box12138_10_gram6_run0 :=
  box12138_10_gram6_run0_eq

def box12138_10_gram6 : Tree 12 := .close 8 0x918491748174817387ba74ba84b9b4a8
private theorem box12138_10_gram6_checked : box12138_10_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram6_run (by decide +kernel)

private theorem box12138_10_gram7_run : box12138_10_gram5_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram5_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram5_right

private def box12138_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram5_right 0 0 8 10 (-131405782778375) false).map Grid.toRows)
private def box12138_10_gram7_left : Option (Grid 12) := box12138_10_gram7_leftRows.map Grid.ofRows
private theorem box12138_10_gram7_left_eq : splitChild? row12138Orientation.signs box12138_10_gram5_right 0 0 8 10 (-131405782778375) false = box12138_10_gram7_left := by decide +kernel

private def box12138_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram5_right 0 0 8 10 (-131405782778375) true).map Grid.toRows)
private def box12138_10_gram7_right : Option (Grid 12) := box12138_10_gram7_rightRows.map Grid.ofRows
private theorem box12138_10_gram7_right_eq : splitChild? row12138Orientation.signs box12138_10_gram5_right 0 0 8 10 (-131405782778375) true = box12138_10_gram7_right := by decide +kernel

private def box12138_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram7_left.bind (run row12138Orientation.signs 16 0x8410408686a48194608491748173403187ba86ba74ba64ba43b8b4a884a686a4))).map Grid.toRows)
private def box12138_10_gram8_run0 : Option (Grid 12) := box12138_10_gram8_run0Rows.map Grid.ofRows
private theorem box12138_10_gram8_run0_eq : (box12138_10_gram7_left.bind (run row12138Orientation.signs 16 0x8410408686a48194608491748173403187ba86ba74ba64ba43b8b4a884a686a4)) = box12138_10_gram8_run0 := by decide +kernel

private theorem box12138_10_gram8_run : box12138_10_gram7_left.bind (run row12138Orientation.signs 16 0x8410408686a48194608491748173403187ba86ba74ba64ba43b8b4a884a686a4) = box12138_10_gram8_run0 :=
  box12138_10_gram8_run0_eq

def box12138_10_gram8 : Tree 12 := .close 16 0x8410408686a48194608491748173403187ba86ba74ba64ba43b8b4a884a686a4
private theorem box12138_10_gram8_checked : box12138_10_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram8_run (by decide +kernel)

private theorem box12138_10_gram9_run : box12138_10_gram7_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram7_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram7_right

private def box12138_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram7_right 0 0 8 11 (-42153545775129) false).map Grid.toRows)
private def box12138_10_gram9_left : Option (Grid 12) := box12138_10_gram9_leftRows.map Grid.ofRows
private theorem box12138_10_gram9_left_eq : splitChild? row12138Orientation.signs box12138_10_gram7_right 0 0 8 11 (-42153545775129) false = box12138_10_gram9_left := by decide +kernel

private def box12138_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram7_right 0 0 8 11 (-42153545775129) true).map Grid.toRows)
private def box12138_10_gram9_right : Option (Grid 12) := box12138_10_gram9_rightRows.map Grid.ofRows
private theorem box12138_10_gram9_right_eq : splitChild? row12138Orientation.signs box12138_10_gram7_right 0 0 8 11 (-42153545775129) true = box12138_10_gram9_right := by decide +kernel

private def box12138_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a194819491849174817387ba74bab4a9a9b8))).map Grid.toRows)
private def box12138_10_gram10_run0 : Option (Grid 12) := box12138_10_gram10_run0Rows.map Grid.ofRows
private theorem box12138_10_gram10_run0_eq : (box12138_10_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a194819491849174817387ba74bab4a9a9b8)) = box12138_10_gram10_run0 := by decide +kernel

private theorem box12138_10_gram10_run : box12138_10_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b198a194819491849174817387ba74bab4a9a9b8) = box12138_10_gram10_run0 :=
  box12138_10_gram10_run0_eq

def box12138_10_gram10 : Tree 12 := .close 12 0x81b9b1a8b198a194819491849174817387ba74bab4a9a9b8
private theorem box12138_10_gram10_checked : box12138_10_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram10_run (by decide +kernel)

private def box12138_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram9_right.bind (run row12138Orientation.signs 9 0x841040868194917486ba74ba64bab4a9a9b8))).map Grid.toRows)
private def box12138_10_gram11_run0 : Option (Grid 12) := box12138_10_gram11_run0Rows.map Grid.ofRows
private theorem box12138_10_gram11_run0_eq : (box12138_10_gram9_right.bind (run row12138Orientation.signs 9 0x841040868194917486ba74ba64bab4a9a9b8)) = box12138_10_gram11_run0 := by decide +kernel

private theorem box12138_10_gram11_run : box12138_10_gram9_right.bind (run row12138Orientation.signs 9 0x841040868194917486ba74ba64bab4a9a9b8) = box12138_10_gram11_run0 :=
  box12138_10_gram11_run0_eq

def box12138_10_gram11 : Tree 12 := .close 9 0x841040868194917486ba74ba64bab4a9a9b8
private theorem box12138_10_gram11_checked : box12138_10_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram11_run (by decide +kernel)

def box12138_10_gram9 : Tree 12 := .split 0 0x0 8 11 (-42153545775129) box12138_10_gram10 box12138_10_gram11
private theorem box12138_10_gram9_checked : box12138_10_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram9_run box12138_10_gram9_left_eq box12138_10_gram9_right_eq box12138_10_gram10_checked box12138_10_gram11_checked

def box12138_10_gram7 : Tree 12 := .split 0 0x0 8 10 (-131405782778375) box12138_10_gram8 box12138_10_gram9
private theorem box12138_10_gram7_checked : box12138_10_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram7_run box12138_10_gram7_left_eq box12138_10_gram7_right_eq box12138_10_gram8_checked box12138_10_gram9_checked

def box12138_10_gram5 : Tree 12 := .split 3 0x84a686a486ba 8 11 (-55528729291548) box12138_10_gram6 box12138_10_gram7
private theorem box12138_10_gram5_checked : box12138_10_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram5_run box12138_10_gram5_left_eq box12138_10_gram5_right_eq box12138_10_gram6_checked box12138_10_gram7_checked

def box12138_10_gram3 : Tree 12 := .split 0 0x0 8 10 (-147531361197952) box12138_10_gram4 box12138_10_gram5
private theorem box12138_10_gram3_checked : box12138_10_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram3_run box12138_10_gram3_left_eq box12138_10_gram3_right_eq box12138_10_gram4_checked box12138_10_gram5_checked

def box12138_10_gram1 : Tree 12 := .split 0 0x0 8 11 (-82279096324385) box12138_10_gram2 box12138_10_gram3
private theorem box12138_10_gram1_checked : box12138_10_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram1_run box12138_10_gram1_left_eq box12138_10_gram1_right_eq box12138_10_gram2_checked box12138_10_gram3_checked

private theorem box12138_10_gram12_run : box12138_10_gram0_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram0_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram0_right

private def box12138_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_right 0 0 8 11 (-113661356875847) false).map Grid.toRows)
private def box12138_10_gram12_left : Option (Grid 12) := box12138_10_gram12_leftRows.map Grid.ofRows
private theorem box12138_10_gram12_left_eq : splitChild? row12138Orientation.signs box12138_10_gram0_right 0 0 8 11 (-113661356875847) false = box12138_10_gram12_left := by decide +kernel

private def box12138_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram0_right 0 0 8 11 (-113661356875847) true).map Grid.toRows)
private def box12138_10_gram12_right : Option (Grid 12) := box12138_10_gram12_rightRows.map Grid.ofRows
private theorem box12138_10_gram12_right_eq : splitChild? row12138Orientation.signs box12138_10_gram0_right 0 0 8 11 (-113661356875847) true = box12138_10_gram12_right := by decide +kernel

private def box12138_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram12_left.bind (run row12138Orientation.signs 7 0x71949184817481b384b9b4a887b3))).map Grid.toRows)
private def box12138_10_gram13_run0 : Option (Grid 12) := box12138_10_gram13_run0Rows.map Grid.ofRows
private theorem box12138_10_gram13_run0_eq : (box12138_10_gram12_left.bind (run row12138Orientation.signs 7 0x71949184817481b384b9b4a887b3)) = box12138_10_gram13_run0 := by decide +kernel

private theorem box12138_10_gram13_run : box12138_10_gram12_left.bind (run row12138Orientation.signs 7 0x71949184817481b384b9b4a887b3) = box12138_10_gram13_run0 :=
  box12138_10_gram13_run0_eq

def box12138_10_gram13 : Tree 12 := .close 7 0x71949184817481b384b9b4a887b3
private theorem box12138_10_gram13_checked : box12138_10_gram13.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram13_run (by decide +kernel)

private theorem box12138_10_gram14_run : box12138_10_gram12_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram12_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram12_right

private def box12138_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram12_right 0 0 8 10 (-72029283308754) false).map Grid.toRows)
private def box12138_10_gram14_left : Option (Grid 12) := box12138_10_gram14_leftRows.map Grid.ofRows
private theorem box12138_10_gram14_left_eq : splitChild? row12138Orientation.signs box12138_10_gram12_right 0 0 8 10 (-72029283308754) false = box12138_10_gram14_left := by decide +kernel

private def box12138_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram12_right 0 0 8 10 (-72029283308754) true).map Grid.toRows)
private def box12138_10_gram14_right : Option (Grid 12) := box12138_10_gram14_rightRows.map Grid.ofRows
private theorem box12138_10_gram14_right_eq : splitChild? row12138Orientation.signs box12138_10_gram12_right 0 0 8 10 (-72029283308754) true = box12138_10_gram14_right := by decide +kernel

private theorem box12138_10_gram15_run : box12138_10_gram14_left.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram14_left :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram14_left

private def box12138_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram14_left 0 0 8 11 (-71219859567279) false).map Grid.toRows)
private def box12138_10_gram15_left : Option (Grid 12) := box12138_10_gram15_leftRows.map Grid.ofRows
private theorem box12138_10_gram15_left_eq : splitChild? row12138Orientation.signs box12138_10_gram14_left 0 0 8 11 (-71219859567279) false = box12138_10_gram15_left := by decide +kernel

private def box12138_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram14_left 0 0 8 11 (-71219859567279) true).map Grid.toRows)
private def box12138_10_gram15_right : Option (Grid 12) := box12138_10_gram15_rightRows.map Grid.ofRows
private theorem box12138_10_gram15_right_eq : splitChild? row12138Orientation.signs box12138_10_gram14_left 0 0 8 11 (-71219859567279) true = box12138_10_gram15_right := by decide +kernel

private def box12138_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8))).map Grid.toRows)
private def box12138_10_gram16_run0 : Option (Grid 12) := box12138_10_gram16_run0Rows.map Grid.ofRows
private theorem box12138_10_gram16_run0_eq : (box12138_10_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8)) = box12138_10_gram16_run0 := by decide +kernel

private theorem box12138_10_gram16_run : box12138_10_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8) = box12138_10_gram16_run0 :=
  box12138_10_gram16_run0_eq

private def box12138_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram16_run0 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12138_10_gram16_left : Option (Grid 12) := box12138_10_gram16_leftRows.map Grid.ofRows
private theorem box12138_10_gram16_left_eq : splitChild? row12138Orientation.signs box12138_10_gram16_run0 0 0 8 10 (-93654743833776) false = box12138_10_gram16_left := by decide +kernel

private def box12138_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram16_run0 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12138_10_gram16_right : Option (Grid 12) := box12138_10_gram16_rightRows.map Grid.ofRows
private theorem box12138_10_gram16_right_eq : splitChild? row12138Orientation.signs box12138_10_gram16_run0 0 0 8 10 (-93654743833776) true = box12138_10_gram16_right := by decide +kernel

private def box12138_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram16_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8))).map Grid.toRows)
private def box12138_10_gram17_run0 : Option (Grid 12) := box12138_10_gram17_run0Rows.map Grid.ofRows
private theorem box12138_10_gram17_run0_eq : (box12138_10_gram16_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8)) = box12138_10_gram17_run0 := by decide +kernel

private theorem box12138_10_gram17_run : box12138_10_gram16_left.bind (run row12138Orientation.signs 7 0x91849174817487ba74ba84b9b4a8) = box12138_10_gram17_run0 :=
  box12138_10_gram17_run0_eq

def box12138_10_gram17 : Tree 12 := .close 7 0x91849174817487ba74ba84b9b4a8
private theorem box12138_10_gram17_checked : box12138_10_gram17.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram16_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram17_run (by decide +kernel)

private def box12138_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram16_right.bind (run row12138Orientation.signs 16 0x3270723072b6b2767031723071949184817470317194918481747083817387ba))).map Grid.toRows)
private def box12138_10_gram18_run0 : Option (Grid 12) := box12138_10_gram18_run0Rows.map Grid.ofRows
private theorem box12138_10_gram18_run0_eq : (box12138_10_gram16_right.bind (run row12138Orientation.signs 16 0x3270723072b6b2767031723071949184817470317194918481747083817387ba)) = box12138_10_gram18_run0 := by decide +kernel

private theorem box12138_10_gram18_run : box12138_10_gram16_right.bind (run row12138Orientation.signs 16 0x3270723072b6b2767031723071949184817470317194918481747083817387ba) = box12138_10_gram18_run0 :=
  box12138_10_gram18_run0_eq

private def box12138_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram18_run0 0 0 8 11 (-92440608221563) false).map Grid.toRows)
private def box12138_10_gram18_left : Option (Grid 12) := box12138_10_gram18_leftRows.map Grid.ofRows
private theorem box12138_10_gram18_left_eq : splitChild? row12138Orientation.signs box12138_10_gram18_run0 0 0 8 11 (-92440608221563) false = box12138_10_gram18_left := by decide +kernel

private def box12138_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram18_run0 0 0 8 11 (-92440608221563) true).map Grid.toRows)
private def box12138_10_gram18_right : Option (Grid 12) := box12138_10_gram18_rightRows.map Grid.ofRows
private theorem box12138_10_gram18_right_eq : splitChild? row12138Orientation.signs box12138_10_gram18_run0 0 0 8 11 (-92440608221563) true = box12138_10_gram18_right := by decide +kernel

private def box12138_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram18_left.bind (run row12138Orientation.signs 3 0x7194918484b9))).map Grid.toRows)
private def box12138_10_gram19_run0 : Option (Grid 12) := box12138_10_gram19_run0Rows.map Grid.ofRows
private theorem box12138_10_gram19_run0_eq : (box12138_10_gram18_left.bind (run row12138Orientation.signs 3 0x7194918484b9)) = box12138_10_gram19_run0 := by decide +kernel

private theorem box12138_10_gram19_run : box12138_10_gram18_left.bind (run row12138Orientation.signs 3 0x7194918484b9) = box12138_10_gram19_run0 :=
  box12138_10_gram19_run0_eq

def box12138_10_gram19 : Tree 12 := .close 3 0x7194918484b9
private theorem box12138_10_gram19_checked : box12138_10_gram19.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram19_run (by decide +kernel)

private def box12138_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram18_right.bind (run row12138Orientation.signs 13 0x9174917292719741213092b571949184817487ba95b872b6b276))).map Grid.toRows)
private def box12138_10_gram20_run0 : Option (Grid 12) := box12138_10_gram20_run0Rows.map Grid.ofRows
private theorem box12138_10_gram20_run0_eq : (box12138_10_gram18_right.bind (run row12138Orientation.signs 13 0x9174917292719741213092b571949184817487ba95b872b6b276)) = box12138_10_gram20_run0 := by decide +kernel

private theorem box12138_10_gram20_run : box12138_10_gram18_right.bind (run row12138Orientation.signs 13 0x9174917292719741213092b571949184817487ba95b872b6b276) = box12138_10_gram20_run0 :=
  box12138_10_gram20_run0_eq

def box12138_10_gram20 : Tree 12 := .close 13 0x9174917292719741213092b571949184817487ba95b872b6b276
private theorem box12138_10_gram20_checked : box12138_10_gram20.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram20_run (by decide +kernel)

def box12138_10_gram18 : Tree 12 := .split 16 0x3270723072b6b2767031723071949184817470317194918481747083817387ba 8 11 (-92440608221563) box12138_10_gram19 box12138_10_gram20
private theorem box12138_10_gram18_checked : box12138_10_gram18.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram18_run box12138_10_gram18_left_eq box12138_10_gram18_right_eq box12138_10_gram19_checked box12138_10_gram20_checked

def box12138_10_gram16 : Tree 12 := .split 2 0x84b9b4a8 8 10 (-93654743833776) box12138_10_gram17 box12138_10_gram18
private theorem box12138_10_gram16_checked : box12138_10_gram16.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram15_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram16_run box12138_10_gram16_left_eq box12138_10_gram16_right_eq box12138_10_gram17_checked box12138_10_gram18_checked

private theorem box12138_10_gram21_run : box12138_10_gram15_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram15_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram15_right

private def box12138_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram15_right 0 0 8 10 (-93654743833776) false).map Grid.toRows)
private def box12138_10_gram21_left : Option (Grid 12) := box12138_10_gram21_leftRows.map Grid.ofRows
private theorem box12138_10_gram21_left_eq : splitChild? row12138Orientation.signs box12138_10_gram15_right 0 0 8 10 (-93654743833776) false = box12138_10_gram21_left := by decide +kernel

private def box12138_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram15_right 0 0 8 10 (-93654743833776) true).map Grid.toRows)
private def box12138_10_gram21_right : Option (Grid 12) := box12138_10_gram21_rightRows.map Grid.ofRows
private theorem box12138_10_gram21_right_eq : splitChild? row12138Orientation.signs box12138_10_gram15_right 0 0 8 10 (-93654743833776) true = box12138_10_gram21_right := by decide +kernel

private def box12138_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram21_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba))).map Grid.toRows)
private def box12138_10_gram22_run0 : Option (Grid 12) := box12138_10_gram22_run0Rows.map Grid.ofRows
private theorem box12138_10_gram22_run0_eq : (box12138_10_gram21_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba)) = box12138_10_gram22_run0 := by decide +kernel

private theorem box12138_10_gram22_run : box12138_10_gram21_left.bind (run row12138Orientation.signs 4 0x84a686ba86a787ba) = box12138_10_gram22_run0 :=
  box12138_10_gram22_run0_eq

private def box12138_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram22_run0 0 0 8 11 (-49999110912995) false).map Grid.toRows)
private def box12138_10_gram22_left : Option (Grid 12) := box12138_10_gram22_leftRows.map Grid.ofRows
private theorem box12138_10_gram22_left_eq : splitChild? row12138Orientation.signs box12138_10_gram22_run0 0 0 8 11 (-49999110912995) false = box12138_10_gram22_left := by decide +kernel

private def box12138_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram22_run0 0 0 8 11 (-49999110912995) true).map Grid.toRows)
private def box12138_10_gram22_right : Option (Grid 12) := box12138_10_gram22_rightRows.map Grid.ofRows
private theorem box12138_10_gram22_right_eq : splitChild? row12138Orientation.signs box12138_10_gram22_run0 0 0 8 11 (-49999110912995) true = box12138_10_gram22_right := by decide +kernel

private theorem box12138_10_gram23_run : box12138_10_gram22_left.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram22_left :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram22_left

private def box12138_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram22_left 0 0 8 10 (-104467474096287) false).map Grid.toRows)
private def box12138_10_gram23_left : Option (Grid 12) := box12138_10_gram23_leftRows.map Grid.ofRows
private theorem box12138_10_gram23_left_eq : splitChild? row12138Orientation.signs box12138_10_gram22_left 0 0 8 10 (-104467474096287) false = box12138_10_gram23_left := by decide +kernel

private def box12138_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram22_left 0 0 8 10 (-104467474096287) true).map Grid.toRows)
private def box12138_10_gram23_right : Option (Grid 12) := box12138_10_gram23_rightRows.map Grid.ofRows
private theorem box12138_10_gram23_right_eq : splitChild? row12138Orientation.signs box12138_10_gram22_left 0 0 8 10 (-104467474096287) true = box12138_10_gram23_right := by decide +kernel

private def box12138_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram23_left.bind (run row12138Orientation.signs 12 0x613063a7608463b8a38784a6817387ba86ba64baa3b8b4a8))).map Grid.toRows)
private def box12138_10_gram24_run0 : Option (Grid 12) := box12138_10_gram24_run0Rows.map Grid.ofRows
private theorem box12138_10_gram24_run0_eq : (box12138_10_gram23_left.bind (run row12138Orientation.signs 12 0x613063a7608463b8a38784a6817387ba86ba64baa3b8b4a8)) = box12138_10_gram24_run0 := by decide +kernel

private theorem box12138_10_gram24_run : box12138_10_gram23_left.bind (run row12138Orientation.signs 12 0x613063a7608463b8a38784a6817387ba86ba64baa3b8b4a8) = box12138_10_gram24_run0 :=
  box12138_10_gram24_run0_eq

private def box12138_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram24_run0 0 0 8 11 (-60609485240137) false).map Grid.toRows)
private def box12138_10_gram24_left : Option (Grid 12) := box12138_10_gram24_leftRows.map Grid.ofRows
private theorem box12138_10_gram24_left_eq : splitChild? row12138Orientation.signs box12138_10_gram24_run0 0 0 8 11 (-60609485240137) false = box12138_10_gram24_left := by decide +kernel

private def box12138_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram24_run0 0 0 8 11 (-60609485240137) true).map Grid.toRows)
private def box12138_10_gram24_right : Option (Grid 12) := box12138_10_gram24_rightRows.map Grid.ofRows
private theorem box12138_10_gram24_right_eq : splitChild? row12138Orientation.signs box12138_10_gram24_run0 0 0 8 11 (-60609485240137) true = box12138_10_gram24_right := by decide +kernel

private def box12138_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram24_left.bind (run row12138Orientation.signs 6 0x91849174817474ba84b9b4a8))).map Grid.toRows)
private def box12138_10_gram25_run0 : Option (Grid 12) := box12138_10_gram25_run0Rows.map Grid.ofRows
private theorem box12138_10_gram25_run0_eq : (box12138_10_gram24_left.bind (run row12138Orientation.signs 6 0x91849174817474ba84b9b4a8)) = box12138_10_gram25_run0 := by decide +kernel

private theorem box12138_10_gram25_run : box12138_10_gram24_left.bind (run row12138Orientation.signs 6 0x91849174817474ba84b9b4a8) = box12138_10_gram25_run0 :=
  box12138_10_gram25_run0_eq

def box12138_10_gram25 : Tree 12 := .close 6 0x91849174817474ba84b9b4a8
private theorem box12138_10_gram25_checked : box12138_10_gram25.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram25_run (by decide +kernel)

private def box12138_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram24_right.bind (run row12138Orientation.signs 9 0xb198b1868194917497ba86ba74bab4a9a9b8))).map Grid.toRows)
private def box12138_10_gram26_run0 : Option (Grid 12) := box12138_10_gram26_run0Rows.map Grid.ofRows
private theorem box12138_10_gram26_run0_eq : (box12138_10_gram24_right.bind (run row12138Orientation.signs 9 0xb198b1868194917497ba86ba74bab4a9a9b8)) = box12138_10_gram26_run0 := by decide +kernel

private theorem box12138_10_gram26_run : box12138_10_gram24_right.bind (run row12138Orientation.signs 9 0xb198b1868194917497ba86ba74bab4a9a9b8) = box12138_10_gram26_run0 :=
  box12138_10_gram26_run0_eq

def box12138_10_gram26 : Tree 12 := .close 9 0xb198b1868194917497ba86ba74bab4a9a9b8
private theorem box12138_10_gram26_checked : box12138_10_gram26.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram26_run (by decide +kernel)

def box12138_10_gram24 : Tree 12 := .split 12 0x613063a7608463b8a38784a6817387ba86ba64baa3b8b4a8 8 11 (-60609485240137) box12138_10_gram25 box12138_10_gram26
private theorem box12138_10_gram24_checked : box12138_10_gram24.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram24_run box12138_10_gram24_left_eq box12138_10_gram24_right_eq box12138_10_gram25_checked box12138_10_gram26_checked

private def box12138_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba))).map Grid.toRows)
private def box12138_10_gram27_run0 : Option (Grid 12) := box12138_10_gram27_run0Rows.map Grid.ofRows
private theorem box12138_10_gram27_run0_eq : (box12138_10_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba)) = box12138_10_gram27_run0 := by decide +kernel

private theorem box12138_10_gram27_run : box12138_10_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba) = box12138_10_gram27_run0 :=
  box12138_10_gram27_run0_eq

private def box12138_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram27_run0 0 0 8 11 (-60609485240137) false).map Grid.toRows)
private def box12138_10_gram27_left : Option (Grid 12) := box12138_10_gram27_leftRows.map Grid.ofRows
private theorem box12138_10_gram27_left_eq : splitChild? row12138Orientation.signs box12138_10_gram27_run0 0 0 8 11 (-60609485240137) false = box12138_10_gram27_left := by decide +kernel

private def box12138_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram27_run0 0 0 8 11 (-60609485240137) true).map Grid.toRows)
private def box12138_10_gram27_right : Option (Grid 12) := box12138_10_gram27_rightRows.map Grid.ofRows
private theorem box12138_10_gram27_right_eq : splitChild? row12138Orientation.signs box12138_10_gram27_run0 0 0 8 11 (-60609485240137) true = box12138_10_gram27_right := by decide +kernel

private def box12138_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram27_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8))).map Grid.toRows)
private def box12138_10_gram28_run0 : Option (Grid 12) := box12138_10_gram28_run0Rows.map Grid.ofRows
private theorem box12138_10_gram28_run0_eq : (box12138_10_gram27_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8)) = box12138_10_gram28_run0 := by decide +kernel

private theorem box12138_10_gram28_run : box12138_10_gram27_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8) = box12138_10_gram28_run0 :=
  box12138_10_gram28_run0_eq

def box12138_10_gram28 : Tree 12 := .close 8 0x91849174817497ba87ba84b9a9b8b4a8
private theorem box12138_10_gram28_checked : box12138_10_gram28.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram28_run (by decide +kernel)

private def box12138_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram27_right.bind (run row12138Orientation.signs 10 0x81b9b1a8b198a1978194917497ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_10_gram29_run0 : Option (Grid 12) := box12138_10_gram29_run0Rows.map Grid.ofRows
private theorem box12138_10_gram29_run0_eq : (box12138_10_gram27_right.bind (run row12138Orientation.signs 10 0x81b9b1a8b198a1978194917497ba84b9b4a9a9b8)) = box12138_10_gram29_run0 := by decide +kernel

private theorem box12138_10_gram29_run : box12138_10_gram27_right.bind (run row12138Orientation.signs 10 0x81b9b1a8b198a1978194917497ba84b9b4a9a9b8) = box12138_10_gram29_run0 :=
  box12138_10_gram29_run0_eq

def box12138_10_gram29 : Tree 12 := .close 10 0x81b9b1a8b198a1978194917497ba84b9b4a9a9b8
private theorem box12138_10_gram29_checked : box12138_10_gram29.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram29_run (by decide +kernel)

def box12138_10_gram27 : Tree 12 := .split 2 0x817387ba 8 11 (-60609485240137) box12138_10_gram28 box12138_10_gram29
private theorem box12138_10_gram27_checked : box12138_10_gram27.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram27_run box12138_10_gram27_left_eq box12138_10_gram27_right_eq box12138_10_gram28_checked box12138_10_gram29_checked

def box12138_10_gram23 : Tree 12 := .split 0 0x0 8 10 (-104467474096287) box12138_10_gram24 box12138_10_gram27
private theorem box12138_10_gram23_checked : box12138_10_gram23.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram23_run box12138_10_gram23_left_eq box12138_10_gram23_right_eq box12138_10_gram24_checked box12138_10_gram27_checked

private def box12138_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram22_right.bind (run row12138Orientation.signs 15 0x874343914310917474834031431084a6408687ba86ba64ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_10_gram30_run0 : Option (Grid 12) := box12138_10_gram30_run0Rows.map Grid.ofRows
private theorem box12138_10_gram30_run0_eq : (box12138_10_gram22_right.bind (run row12138Orientation.signs 15 0x874343914310917474834031431084a6408687ba86ba64ba84b9b4a9a9b8)) = box12138_10_gram30_run0 := by decide +kernel

private theorem box12138_10_gram30_run : box12138_10_gram22_right.bind (run row12138Orientation.signs 15 0x874343914310917474834031431084a6408687ba86ba64ba84b9b4a9a9b8) = box12138_10_gram30_run0 :=
  box12138_10_gram30_run0_eq

def box12138_10_gram30 : Tree 12 := .close 15 0x874343914310917474834031431084a6408687ba86ba64ba84b9b4a9a9b8
private theorem box12138_10_gram30_checked : box12138_10_gram30.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram30_run (by decide +kernel)

def box12138_10_gram22 : Tree 12 := .split 4 0x84a686ba86a787ba 8 11 (-49999110912995) box12138_10_gram23 box12138_10_gram30
private theorem box12138_10_gram22_checked : box12138_10_gram22.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram22_run box12138_10_gram22_left_eq box12138_10_gram22_right_eq box12138_10_gram23_checked box12138_10_gram30_checked

private def box12138_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085))).map Grid.toRows)
private def box12138_10_gram31_run0 : Option (Grid 12) := box12138_10_gram31_run0Rows.map Grid.ofRows
private theorem box12138_10_gram31_run0_eq : (box12138_10_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085)) = box12138_10_gram31_run0 := by decide +kernel

private theorem box12138_10_gram31_run : box12138_10_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085) = box12138_10_gram31_run0 :=
  box12138_10_gram31_run0_eq

private def box12138_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram31_run0 0 0 8 11 (-49999110912995) false).map Grid.toRows)
private def box12138_10_gram31_left : Option (Grid 12) := box12138_10_gram31_leftRows.map Grid.ofRows
private theorem box12138_10_gram31_left_eq : splitChild? row12138Orientation.signs box12138_10_gram31_run0 0 0 8 11 (-49999110912995) false = box12138_10_gram31_left := by decide +kernel

private def box12138_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram31_run0 0 0 8 11 (-49999110912995) true).map Grid.toRows)
private def box12138_10_gram31_right : Option (Grid 12) := box12138_10_gram31_rightRows.map Grid.ofRows
private theorem box12138_10_gram31_right_eq : splitChild? row12138Orientation.signs box12138_10_gram31_run0 0 0 8 11 (-49999110912995) true = box12138_10_gram31_right := by decide +kernel

private def box12138_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram31_left.bind (run row12138Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12138_10_gram32_run0 : Option (Grid 12) := box12138_10_gram32_run0Rows.map Grid.ofRows
private theorem box12138_10_gram32_run0_eq : (box12138_10_gram31_left.bind (run row12138Orientation.signs 1 0xb4a8)) = box12138_10_gram32_run0 := by decide +kernel

private theorem box12138_10_gram32_run : box12138_10_gram31_left.bind (run row12138Orientation.signs 1 0xb4a8) = box12138_10_gram32_run0 :=
  box12138_10_gram32_run0_eq

private def box12138_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram32_run0 0 0 8 10 (-82842013571265) false).map Grid.toRows)
private def box12138_10_gram32_left : Option (Grid 12) := box12138_10_gram32_leftRows.map Grid.ofRows
private theorem box12138_10_gram32_left_eq : splitChild? row12138Orientation.signs box12138_10_gram32_run0 0 0 8 10 (-82842013571265) false = box12138_10_gram32_left := by decide +kernel

private def box12138_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram32_run0 0 0 8 10 (-82842013571265) true).map Grid.toRows)
private def box12138_10_gram32_right : Option (Grid 12) := box12138_10_gram32_rightRows.map Grid.ofRows
private theorem box12138_10_gram32_right_eq : splitChild? row12138Orientation.signs box12138_10_gram32_run0 0 0 8 10 (-82842013571265) true = box12138_10_gram32_right := by decide +kernel

private def box12138_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram32_left.bind (run row12138Orientation.signs 20 0x80748064847387434031431040b8b08660b8b084403143bab0a8a38784a6a08687ba86ba64bab4a8))).map Grid.toRows)
private def box12138_10_gram33_run0 : Option (Grid 12) := box12138_10_gram33_run0Rows.map Grid.ofRows
private theorem box12138_10_gram33_run0_eq : (box12138_10_gram32_left.bind (run row12138Orientation.signs 20 0x80748064847387434031431040b8b08660b8b084403143bab0a8a38784a6a08687ba86ba64bab4a8)) = box12138_10_gram33_run0 := by decide +kernel

private theorem box12138_10_gram33_run : box12138_10_gram32_left.bind (run row12138Orientation.signs 20 0x80748064847387434031431040b8b08660b8b084403143bab0a8a38784a6a08687ba86ba64bab4a8) = box12138_10_gram33_run0 :=
  box12138_10_gram33_run0_eq

def box12138_10_gram33 : Tree 12 := .close 20 0x80748064847387434031431040b8b08660b8b084403143bab0a8a38784a6a08687ba86ba64bab4a8
private theorem box12138_10_gram33_checked : box12138_10_gram33.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram33_run (by decide +kernel)

private def box12138_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram32_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba))).map Grid.toRows)
private def box12138_10_gram34_run0 : Option (Grid 12) := box12138_10_gram34_run0Rows.map Grid.ofRows
private theorem box12138_10_gram34_run0_eq : (box12138_10_gram32_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba)) = box12138_10_gram34_run0 := by decide +kernel

private theorem box12138_10_gram34_run : box12138_10_gram32_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba) = box12138_10_gram34_run0 :=
  box12138_10_gram34_run0_eq

def box12138_10_gram34 : Tree 12 := .close 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba
private theorem box12138_10_gram34_checked : box12138_10_gram34.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram34_run (by decide +kernel)

def box12138_10_gram32 : Tree 12 := .split 1 0xb4a8 8 10 (-82842013571265) box12138_10_gram33 box12138_10_gram34
private theorem box12138_10_gram32_checked : box12138_10_gram32.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram32_run box12138_10_gram32_left_eq box12138_10_gram32_right_eq box12138_10_gram33_checked box12138_10_gram34_checked

private def box12138_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram31_right.bind (run row12138Orientation.signs 19 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8))).map Grid.toRows)
private def box12138_10_gram35_run0 : Option (Grid 12) := box12138_10_gram35_run0Rows.map Grid.ofRows
private theorem box12138_10_gram35_run0_eq : (box12138_10_gram31_right.bind (run row12138Orientation.signs 19 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8)) = box12138_10_gram35_run0 := by decide +kernel

private theorem box12138_10_gram35_run : box12138_10_gram31_right.bind (run row12138Orientation.signs 19 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8) = box12138_10_gram35_run0 :=
  box12138_10_gram35_run0_eq

def box12138_10_gram35 : Tree 12 := .close 19 0x80b4b084403184b0b480431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8
private theorem box12138_10_gram35_checked : box12138_10_gram35.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram35_run (by decide +kernel)

def box12138_10_gram31 : Tree 12 := .split 4 0x84a686ba86a7a085 8 11 (-49999110912995) box12138_10_gram32 box12138_10_gram35
private theorem box12138_10_gram31_checked : box12138_10_gram31.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram31_run box12138_10_gram31_left_eq box12138_10_gram31_right_eq box12138_10_gram32_checked box12138_10_gram35_checked

def box12138_10_gram21 : Tree 12 := .split 0 0x0 8 10 (-93654743833776) box12138_10_gram22 box12138_10_gram31
private theorem box12138_10_gram21_checked : box12138_10_gram21.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram21_run box12138_10_gram21_left_eq box12138_10_gram21_right_eq box12138_10_gram22_checked box12138_10_gram31_checked

def box12138_10_gram15 : Tree 12 := .split 0 0x0 8 11 (-71219859567279) box12138_10_gram16 box12138_10_gram21
private theorem box12138_10_gram15_checked : box12138_10_gram15.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram15_run box12138_10_gram15_left_eq box12138_10_gram15_right_eq box12138_10_gram16_checked box12138_10_gram21_checked

private def box12138_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_10_gram36_run0 : Option (Grid 12) := box12138_10_gram36_run0Rows.map Grid.ofRows
private theorem box12138_10_gram36_run0_eq : (box12138_10_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_10_gram36_run0 := by decide +kernel

private theorem box12138_10_gram36_run : box12138_10_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_10_gram36_run0 :=
  box12138_10_gram36_run0_eq

private def box12138_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram36_run0 0 0 8 11 (-71219859567279) false).map Grid.toRows)
private def box12138_10_gram36_left : Option (Grid 12) := box12138_10_gram36_leftRows.map Grid.ofRows
private theorem box12138_10_gram36_left_eq : splitChild? row12138Orientation.signs box12138_10_gram36_run0 0 0 8 11 (-71219859567279) false = box12138_10_gram36_left := by decide +kernel

private def box12138_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram36_run0 0 0 8 11 (-71219859567279) true).map Grid.toRows)
private def box12138_10_gram36_right : Option (Grid 12) := box12138_10_gram36_rightRows.map Grid.ofRows
private theorem box12138_10_gram36_right_eq : splitChild? row12138Orientation.signs box12138_10_gram36_run0 0 0 8 11 (-71219859567279) true = box12138_10_gram36_right := by decide +kernel

private theorem box12138_10_gram37_run : box12138_10_gram36_left.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram36_left :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram36_left

private def box12138_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram36_left 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12138_10_gram37_left : Option (Grid 12) := box12138_10_gram37_leftRows.map Grid.ofRows
private theorem box12138_10_gram37_left_eq : splitChild? row12138Orientation.signs box12138_10_gram36_left 0 0 8 10 (-50403822783732) false = box12138_10_gram37_left := by decide +kernel

private def box12138_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram36_left 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12138_10_gram37_right : Option (Grid 12) := box12138_10_gram37_rightRows.map Grid.ofRows
private theorem box12138_10_gram37_right_eq : splitChild? row12138Orientation.signs box12138_10_gram36_left 0 0 8 10 (-50403822783732) true = box12138_10_gram37_right := by decide +kernel

private def box12138_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7))).map Grid.toRows)
private def box12138_10_gram38_run0 : Option (Grid 12) := box12138_10_gram38_run0Rows.map Grid.ofRows
private theorem box12138_10_gram38_run0_eq : (box12138_10_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7)) = box12138_10_gram38_run0 := by decide +kernel

private theorem box12138_10_gram38_run : box12138_10_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7) = box12138_10_gram38_run0 :=
  box12138_10_gram38_run0_eq

private def box12138_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram38_run0 0 0 8 11 (-92440608221563) false).map Grid.toRows)
private def box12138_10_gram38_left : Option (Grid 12) := box12138_10_gram38_leftRows.map Grid.ofRows
private theorem box12138_10_gram38_left_eq : splitChild? row12138Orientation.signs box12138_10_gram38_run0 0 0 8 11 (-92440608221563) false = box12138_10_gram38_left := by decide +kernel

private def box12138_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram38_run0 0 0 8 11 (-92440608221563) true).map Grid.toRows)
private def box12138_10_gram38_right : Option (Grid 12) := box12138_10_gram38_rightRows.map Grid.ofRows
private theorem box12138_10_gram38_right_eq : splitChild? row12138Orientation.signs box12138_10_gram38_run0 0 0 8 11 (-92440608221563) true = box12138_10_gram38_right := by decide +kernel

private def box12138_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram38_left.bind (run row12138Orientation.signs 7 0x719491848174817387ba84b9b4a8))).map Grid.toRows)
private def box12138_10_gram39_run0 : Option (Grid 12) := box12138_10_gram39_run0Rows.map Grid.ofRows
private theorem box12138_10_gram39_run0_eq : (box12138_10_gram38_left.bind (run row12138Orientation.signs 7 0x719491848174817387ba84b9b4a8)) = box12138_10_gram39_run0 := by decide +kernel

private theorem box12138_10_gram39_run : box12138_10_gram38_left.bind (run row12138Orientation.signs 7 0x719491848174817387ba84b9b4a8) = box12138_10_gram39_run0 :=
  box12138_10_gram39_run0_eq

def box12138_10_gram39 : Tree 12 := .close 7 0x719491848174817387ba84b9b4a8
private theorem box12138_10_gram39_checked : box12138_10_gram39.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram39_run (by decide +kernel)

private theorem box12138_10_gram40_run : box12138_10_gram38_right.bind (run row12138Orientation.signs 0 0x0) = box12138_10_gram38_right :=
  run_from_zero row12138Orientation.signs 0 box12138_10_gram38_right

private def box12138_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram38_right 0 0 8 10 (-61216553046243) false).map Grid.toRows)
private def box12138_10_gram40_left : Option (Grid 12) := box12138_10_gram40_leftRows.map Grid.ofRows
private theorem box12138_10_gram40_left_eq : splitChild? row12138Orientation.signs box12138_10_gram38_right 0 0 8 10 (-61216553046243) false = box12138_10_gram40_left := by decide +kernel

private def box12138_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram38_right 0 0 8 10 (-61216553046243) true).map Grid.toRows)
private def box12138_10_gram40_right : Option (Grid 12) := box12138_10_gram40_rightRows.map Grid.ofRows
private theorem box12138_10_gram40_right_eq : splitChild? row12138Orientation.signs box12138_10_gram38_right 0 0 8 10 (-61216553046243) true = box12138_10_gram40_right := by decide +kernel

private def box12138_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba))).map Grid.toRows)
private def box12138_10_gram41_run0 : Option (Grid 12) := box12138_10_gram41_run0Rows.map Grid.ofRows
private theorem box12138_10_gram41_run0_eq : (box12138_10_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba)) = box12138_10_gram41_run0 := by decide +kernel

private theorem box12138_10_gram41_run : box12138_10_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba) = box12138_10_gram41_run0 :=
  box12138_10_gram41_run0_eq

private def box12138_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram41_run0 0 0 8 11 (-81830233894421) false).map Grid.toRows)
private def box12138_10_gram41_left : Option (Grid 12) := box12138_10_gram41_leftRows.map Grid.ofRows
private theorem box12138_10_gram41_left_eq : splitChild? row12138Orientation.signs box12138_10_gram41_run0 0 0 8 11 (-81830233894421) false = box12138_10_gram41_left := by decide +kernel

private def box12138_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram41_run0 0 0 8 11 (-81830233894421) true).map Grid.toRows)
private def box12138_10_gram41_right : Option (Grid 12) := box12138_10_gram41_rightRows.map Grid.ofRows
private theorem box12138_10_gram41_right_eq : splitChild? row12138Orientation.signs box12138_10_gram41_run0 0 0 8 11 (-81830233894421) true = box12138_10_gram41_right := by decide +kernel

private def box12138_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8))).map Grid.toRows)
private def box12138_10_gram42_run0 : Option (Grid 12) := box12138_10_gram42_run0Rows.map Grid.ofRows
private theorem box12138_10_gram42_run0_eq : (box12138_10_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8)) = box12138_10_gram42_run0 := by decide +kernel

private theorem box12138_10_gram42_run : box12138_10_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8) = box12138_10_gram42_run0 :=
  box12138_10_gram42_run0_eq

def box12138_10_gram42 : Tree 12 := .close 7 0x91849174817497ba84b9a9b8b4a8
private theorem box12138_10_gram42_checked : box12138_10_gram42.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram42_run (by decide +kernel)

private def box12138_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_10_gram43_run0 : Option (Grid 12) := box12138_10_gram43_run0Rows.map Grid.ofRows
private theorem box12138_10_gram43_run0_eq : (box12138_10_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8)) = box12138_10_gram43_run0 := by decide +kernel

private theorem box12138_10_gram43_run : box12138_10_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8) = box12138_10_gram43_run0 :=
  box12138_10_gram43_run0_eq

def box12138_10_gram43 : Tree 12 := .close 7 0x81949174817474ba84b9b4a9a9b8
private theorem box12138_10_gram43_checked : box12138_10_gram43.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram43_run (by decide +kernel)

def box12138_10_gram41 : Tree 12 := .split 2 0x817387ba 8 11 (-81830233894421) box12138_10_gram42 box12138_10_gram43
private theorem box12138_10_gram41_checked : box12138_10_gram41.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram41_run box12138_10_gram41_left_eq box12138_10_gram41_right_eq box12138_10_gram42_checked box12138_10_gram43_checked

private def box12138_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram40_right.bind (run row12138Orientation.signs 28 0x9076609590a4708450b34031431096baa9b840b890a8a986b086b084403143ba96b865a853a8b0a870a860a8a387a08687ba86ba95b8a083))).map Grid.toRows)
private def box12138_10_gram44_run0 : Option (Grid 12) := box12138_10_gram44_run0Rows.map Grid.ofRows
private theorem box12138_10_gram44_run0_eq : (box12138_10_gram40_right.bind (run row12138Orientation.signs 28 0x9076609590a4708450b34031431096baa9b840b890a8a986b086b084403143ba96b865a853a8b0a870a860a8a387a08687ba86ba95b8a083)) = box12138_10_gram44_run0 := by decide +kernel

private theorem box12138_10_gram44_run : box12138_10_gram40_right.bind (run row12138Orientation.signs 28 0x9076609590a4708450b34031431096baa9b840b890a8a986b086b084403143ba96b865a853a8b0a870a860a8a387a08687ba86ba95b8a083) = box12138_10_gram44_run0 :=
  box12138_10_gram44_run0_eq

def box12138_10_gram44 : Tree 12 := .close 28 0x9076609590a4708450b34031431096baa9b840b890a8a986b086b084403143ba96b865a853a8b0a870a860a8a387a08687ba86ba95b8a083
private theorem box12138_10_gram44_checked : box12138_10_gram44.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram44_run (by decide +kernel)

def box12138_10_gram40 : Tree 12 := .split 0 0x0 8 10 (-61216553046243) box12138_10_gram41 box12138_10_gram44
private theorem box12138_10_gram40_checked : box12138_10_gram40.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram40_run box12138_10_gram40_left_eq box12138_10_gram40_right_eq box12138_10_gram41_checked box12138_10_gram44_checked

def box12138_10_gram38 : Tree 12 := .split 3 0x84b9b4a886a7 8 11 (-92440608221563) box12138_10_gram39 box12138_10_gram40
private theorem box12138_10_gram38_checked : box12138_10_gram38.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram38_run box12138_10_gram38_left_eq box12138_10_gram38_right_eq box12138_10_gram39_checked box12138_10_gram40_checked

private def box12138_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram37_right.bind (run row12138Orientation.signs 7 0xa086817387ba86ba86a786a5a083))).map Grid.toRows)
private def box12138_10_gram45_run0 : Option (Grid 12) := box12138_10_gram45_run0Rows.map Grid.ofRows
private theorem box12138_10_gram45_run0_eq : (box12138_10_gram37_right.bind (run row12138Orientation.signs 7 0xa086817387ba86ba86a786a5a083)) = box12138_10_gram45_run0 := by decide +kernel

private theorem box12138_10_gram45_run : box12138_10_gram37_right.bind (run row12138Orientation.signs 7 0xa086817387ba86ba86a786a5a083) = box12138_10_gram45_run0 :=
  box12138_10_gram45_run0_eq

private def box12138_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram45_run0 0 0 8 11 (-92440608221563) false).map Grid.toRows)
private def box12138_10_gram45_left : Option (Grid 12) := box12138_10_gram45_leftRows.map Grid.ofRows
private theorem box12138_10_gram45_left_eq : splitChild? row12138Orientation.signs box12138_10_gram45_run0 0 0 8 11 (-92440608221563) false = box12138_10_gram45_left := by decide +kernel

private def box12138_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram45_run0 0 0 8 11 (-92440608221563) true).map Grid.toRows)
private def box12138_10_gram45_right : Option (Grid 12) := box12138_10_gram45_rightRows.map Grid.ofRows
private theorem box12138_10_gram45_right_eq : splitChild? row12138Orientation.signs box12138_10_gram45_run0 0 0 8 11 (-92440608221563) true = box12138_10_gram45_right := by decide +kernel

private def box12138_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram45_left.bind (run row12138Orientation.signs 19 0xa08484714031431040a8a08781747031403143bab4a87194918481747083817387ba84b9b4a8))).map Grid.toRows)
private def box12138_10_gram46_run0 : Option (Grid 12) := box12138_10_gram46_run0Rows.map Grid.ofRows
private theorem box12138_10_gram46_run0_eq : (box12138_10_gram45_left.bind (run row12138Orientation.signs 19 0xa08484714031431040a8a08781747031403143bab4a87194918481747083817387ba84b9b4a8)) = box12138_10_gram46_run0 := by decide +kernel

private theorem box12138_10_gram46_run : box12138_10_gram45_left.bind (run row12138Orientation.signs 19 0xa08484714031431040a8a08781747031403143bab4a87194918481747083817387ba84b9b4a8) = box12138_10_gram46_run0 :=
  box12138_10_gram46_run0_eq

def box12138_10_gram46 : Tree 12 := .close 19 0xa08484714031431040a8a08781747031403143bab4a87194918481747083817387ba84b9b4a8
private theorem box12138_10_gram46_checked : box12138_10_gram46.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram45_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram46_run (by decide +kernel)

private def box12138_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram45_right.bind (run row12138Orientation.signs 29 0x9130931090b8b098b08690869176b076907691a490a490a37083613096ba93baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8))).map Grid.toRows)
private def box12138_10_gram47_run0 : Option (Grid 12) := box12138_10_gram47_run0Rows.map Grid.ofRows
private theorem box12138_10_gram47_run0_eq : (box12138_10_gram45_right.bind (run row12138Orientation.signs 29 0x9130931090b8b098b08690869176b076907691a490a490a37083613096ba93baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8)) = box12138_10_gram47_run0 := by decide +kernel

private theorem box12138_10_gram47_run : box12138_10_gram45_right.bind (run row12138Orientation.signs 29 0x9130931090b8b098b08690869176b076907691a490a490a37083613096ba93baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8) = box12138_10_gram47_run0 :=
  box12138_10_gram47_run0_eq

def box12138_10_gram47 : Tree 12 := .close 29 0x9130931090b8b098b08690869176b076907691a490a490a37083613096ba93baa9b870a860a863a7a387a18787a6a986a08687ba86ba96b893b8
private theorem box12138_10_gram47_checked : box12138_10_gram47.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram45_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram47_run (by decide +kernel)

def box12138_10_gram45 : Tree 12 := .split 7 0xa086817387ba86ba86a786a5a083 8 11 (-92440608221563) box12138_10_gram46 box12138_10_gram47
private theorem box12138_10_gram45_checked : box12138_10_gram45.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram37_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram45_run box12138_10_gram45_left_eq box12138_10_gram45_right_eq box12138_10_gram46_checked box12138_10_gram47_checked

def box12138_10_gram37 : Tree 12 := .split 0 0x0 8 10 (-50403822783732) box12138_10_gram38 box12138_10_gram45
private theorem box12138_10_gram37_checked : box12138_10_gram37.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram37_run box12138_10_gram37_left_eq box12138_10_gram37_right_eq box12138_10_gram38_checked box12138_10_gram45_checked

private def box12138_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba))).map Grid.toRows)
private def box12138_10_gram48_run0 : Option (Grid 12) := box12138_10_gram48_run0Rows.map Grid.ofRows
private theorem box12138_10_gram48_run0_eq : (box12138_10_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba)) = box12138_10_gram48_run0 := by decide +kernel

private theorem box12138_10_gram48_run : box12138_10_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba) = box12138_10_gram48_run0 :=
  box12138_10_gram48_run0_eq

private def box12138_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram48_run0 0 0 8 10 (-50403822783732) false).map Grid.toRows)
private def box12138_10_gram48_left : Option (Grid 12) := box12138_10_gram48_leftRows.map Grid.ofRows
private theorem box12138_10_gram48_left_eq : splitChild? row12138Orientation.signs box12138_10_gram48_run0 0 0 8 10 (-50403822783732) false = box12138_10_gram48_left := by decide +kernel

private def box12138_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram48_run0 0 0 8 10 (-50403822783732) true).map Grid.toRows)
private def box12138_10_gram48_right : Option (Grid 12) := box12138_10_gram48_rightRows.map Grid.ofRows
private theorem box12138_10_gram48_right_eq : splitChild? row12138Orientation.signs box12138_10_gram48_run0 0 0 8 10 (-50403822783732) true = box12138_10_gram48_right := by decide +kernel

private def box12138_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram48_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083))).map Grid.toRows)
private def box12138_10_gram49_run0 : Option (Grid 12) := box12138_10_gram49_run0Rows.map Grid.ofRows
private theorem box12138_10_gram49_run0_eq : (box12138_10_gram48_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083)) = box12138_10_gram49_run0 := by decide +kernel

private theorem box12138_10_gram49_run : box12138_10_gram48_left.bind (run row12138Orientation.signs 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083) = box12138_10_gram49_run0 :=
  box12138_10_gram49_run0_eq

private def box12138_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram49_run0 0 0 8 11 (-49999110912995) false).map Grid.toRows)
private def box12138_10_gram49_left : Option (Grid 12) := box12138_10_gram49_leftRows.map Grid.ofRows
private theorem box12138_10_gram49_left_eq : splitChild? row12138Orientation.signs box12138_10_gram49_run0 0 0 8 11 (-49999110912995) false = box12138_10_gram49_left := by decide +kernel

private def box12138_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram49_run0 0 0 8 11 (-49999110912995) true).map Grid.toRows)
private def box12138_10_gram49_right : Option (Grid 12) := box12138_10_gram49_rightRows.map Grid.ofRows
private theorem box12138_10_gram49_right_eq : splitChild? row12138Orientation.signs box12138_10_gram49_run0 0 0 8 11 (-49999110912995) true = box12138_10_gram49_right := by decide +kernel

private def box12138_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram49_left.bind (run row12138Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12138_10_gram50_run0 : Option (Grid 12) := box12138_10_gram50_run0Rows.map Grid.ofRows
private theorem box12138_10_gram50_run0_eq : (box12138_10_gram49_left.bind (run row12138Orientation.signs 1 0xb4a8)) = box12138_10_gram50_run0 := by decide +kernel

private theorem box12138_10_gram50_run : box12138_10_gram49_left.bind (run row12138Orientation.signs 1 0xb4a8) = box12138_10_gram50_run0 :=
  box12138_10_gram50_run0_eq

private def box12138_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram50_run0 0 0 8 10 (-61216553046243) false).map Grid.toRows)
private def box12138_10_gram50_left : Option (Grid 12) := box12138_10_gram50_leftRows.map Grid.ofRows
private theorem box12138_10_gram50_left_eq : splitChild? row12138Orientation.signs box12138_10_gram50_run0 0 0 8 10 (-61216553046243) false = box12138_10_gram50_left := by decide +kernel

private def box12138_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_10_gram50_run0 0 0 8 10 (-61216553046243) true).map Grid.toRows)
private def box12138_10_gram50_right : Option (Grid 12) := box12138_10_gram50_rightRows.map Grid.ofRows
private theorem box12138_10_gram50_right_eq : splitChild? row12138Orientation.signs box12138_10_gram50_run0 0 0 8 10 (-61216553046243) true = box12138_10_gram50_right := by decide +kernel

private def box12138_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram50_left.bind (run row12138Orientation.signs 32 0x4097709690b56095908580b490a470a450a4b084a07450b34031431043ba96b840b853a8a38784a654a6b086a0867083403187ba86ba43baa9b895b8b5a865a8b4a8))).map Grid.toRows)
private def box12138_10_gram51_run0 : Option (Grid 12) := box12138_10_gram51_run0Rows.map Grid.ofRows
private theorem box12138_10_gram51_run0_eq : (box12138_10_gram50_left.bind (run row12138Orientation.signs 32 0x4097709690b56095908580b490a470a450a4b084a07450b34031431043ba96b840b853a8a38784a654a6b086a0867083403187ba86ba43baa9b895b8b5a865a8b4a8)) = box12138_10_gram51_run0 := by decide +kernel

private def box12138_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram51_run0.bind (run row12138Orientation.signs 1 0x4097))).map Grid.toRows)
private def box12138_10_gram51_run32 : Option (Grid 12) := box12138_10_gram51_run32Rows.map Grid.ofRows
private theorem box12138_10_gram51_run32_eq : (box12138_10_gram51_run0.bind (run row12138Orientation.signs 1 0x4097)) = box12138_10_gram51_run32 := by decide +kernel

private theorem box12138_10_gram51_run : box12138_10_gram50_left.bind (run row12138Orientation.signs 33 0x4097709690b56095908580b490a470a450a4b084a07450b34031431043ba96b840b853a8a38784a654a6b086a0867083403187ba86ba43baa9b895b8b5a865a8b4a8) = box12138_10_gram51_run32 :=
  run_from_eq row12138Orientation.signs 32 1 0x4097709690b56095908580b490a470a450a4b084a07450b34031431043ba96b840b853a8a38784a654a6b086a0867083403187ba86ba43baa9b895b8b5a865a8b4a8 box12138_10_gram51_run0_eq (box12138_10_gram51_run32_eq)

def box12138_10_gram51 : Tree 12 := .close 33 0x4097709690b56095908580b490a470a450a4b084a07450b34031431043ba96b840b853a8a38784a654a6b086a0867083403187ba86ba43baa9b895b8b5a865a8b4a8
private theorem box12138_10_gram51_checked : box12138_10_gram51.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box12138_10_gram51_run (by decide +kernel)

private def box12138_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram50_right.bind (run row12138Orientation.signs 13 0x431043ba40864031b480431086ba43baa3b840b884a6b08686a5))).map Grid.toRows)
private def box12138_10_gram52_run0 : Option (Grid 12) := box12138_10_gram52_run0Rows.map Grid.ofRows
private theorem box12138_10_gram52_run0_eq : (box12138_10_gram50_right.bind (run row12138Orientation.signs 13 0x431043ba40864031b480431086ba43baa3b840b884a6b08686a5)) = box12138_10_gram52_run0 := by decide +kernel

private theorem box12138_10_gram52_run : box12138_10_gram50_right.bind (run row12138Orientation.signs 13 0x431043ba40864031b480431086ba43baa3b840b884a6b08686a5) = box12138_10_gram52_run0 :=
  box12138_10_gram52_run0_eq

def box12138_10_gram52 : Tree 12 := .close 13 0x431043ba40864031b480431086ba43baa3b840b884a6b08686a5
private theorem box12138_10_gram52_checked : box12138_10_gram52.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram52_run (by decide +kernel)

def box12138_10_gram50 : Tree 12 := .split 1 0xb4a8 8 10 (-61216553046243) box12138_10_gram51 box12138_10_gram52
private theorem box12138_10_gram50_checked : box12138_10_gram50.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram50_run box12138_10_gram50_left_eq box12138_10_gram50_right_eq box12138_10_gram51_checked box12138_10_gram52_checked

private def box12138_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram49_right.bind (run row12138Orientation.signs 7 0x43104086403186ba43baa3b8b480))).map Grid.toRows)
private def box12138_10_gram53_run0 : Option (Grid 12) := box12138_10_gram53_run0Rows.map Grid.ofRows
private theorem box12138_10_gram53_run0_eq : (box12138_10_gram49_right.bind (run row12138Orientation.signs 7 0x43104086403186ba43baa3b8b480)) = box12138_10_gram53_run0 := by decide +kernel

private theorem box12138_10_gram53_run : box12138_10_gram49_right.bind (run row12138Orientation.signs 7 0x43104086403186ba43baa3b8b480) = box12138_10_gram53_run0 :=
  box12138_10_gram53_run0_eq

def box12138_10_gram53 : Tree 12 := .close 7 0x43104086403186ba43baa3b8b480
private theorem box12138_10_gram53_checked : box12138_10_gram53.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram53_run (by decide +kernel)

def box12138_10_gram49 : Tree 12 := .split 10 0xb086a3b8b0a860a8a387a08687ba86ba84a6a083 8 11 (-49999110912995) box12138_10_gram50 box12138_10_gram53
private theorem box12138_10_gram49_checked : box12138_10_gram49.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box12138_10_gram49_run box12138_10_gram49_left_eq box12138_10_gram49_right_eq box12138_10_gram50_checked box12138_10_gram53_checked

private def box12138_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_10_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5))).map Grid.toRows)
private def box12138_10_gram54_run0 : Option (Grid 12) := box12138_10_gram54_run0Rows.map Grid.ofRows
private theorem box12138_10_gram54_run0_eq : (box12138_10_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5)) = box12138_10_gram54_run0 := by decide +kernel

private theorem box12138_10_gram54_run : box12138_10_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5) = box12138_10_gram54_run0 :=
  box12138_10_gram54_run0_eq

def box12138_10_gram54 : Tree 12 := .close 3 0xa6b8b8a686a5
private theorem box12138_10_gram54_checked : box12138_10_gram54.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box12138_10_gram54_run (by decide +kernel)

def box12138_10_gram48 : Tree 12 := .split 2 0x86a787ba 8 10 (-50403822783732) box12138_10_gram49 box12138_10_gram54
private theorem box12138_10_gram48_checked : box12138_10_gram48.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram48_run box12138_10_gram48_left_eq box12138_10_gram48_right_eq box12138_10_gram49_checked box12138_10_gram54_checked

def box12138_10_gram36 : Tree 12 := .split 2 0x86a5a085 8 11 (-71219859567279) box12138_10_gram37 box12138_10_gram48
private theorem box12138_10_gram36_checked : box12138_10_gram36.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram36_run box12138_10_gram36_left_eq box12138_10_gram36_right_eq box12138_10_gram37_checked box12138_10_gram48_checked

def box12138_10_gram14 : Tree 12 := .split 0 0x0 8 10 (-72029283308754) box12138_10_gram15 box12138_10_gram36
private theorem box12138_10_gram14_checked : box12138_10_gram14.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram14_run box12138_10_gram14_left_eq box12138_10_gram14_right_eq box12138_10_gram15_checked box12138_10_gram36_checked

def box12138_10_gram12 : Tree 12 := .split 0 0x0 8 11 (-113661356875847) box12138_10_gram13 box12138_10_gram14
private theorem box12138_10_gram12_checked : box12138_10_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_10_gram12_run box12138_10_gram12_left_eq box12138_10_gram12_right_eq box12138_10_gram13_checked box12138_10_gram14_checked

def box12138_10_gram0 : Tree 12 := .split 8 0x64a761a7649796b5a974b083b1734031 8 10 (-115280204358798) box12138_10_gram1 box12138_10_gram12
private theorem box12138_10_gram0_checked : box12138_10_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_10_start = true :=
  Tree.checkToFrom_split_eq box12138_10_gram0_run box12138_10_gram0_left_eq box12138_10_gram0_right_eq box12138_10_gram1_checked box12138_10_gram12_checked

def box12138_10 : CoherenceTree 12 := .box box12138_10_gram0

theorem box12138_10_checked : box12138_10.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12138_10_gram0)
    box12138_10_start_eq box12138_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
