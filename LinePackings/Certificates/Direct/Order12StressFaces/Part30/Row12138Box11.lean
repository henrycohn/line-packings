module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box12138_11_start : Option (Grid 12) := box12138_11_startRows.map Grid.ofRows
private theorem box12138_11_start_eq : (some (angleStart row12138Pattern row12138Cuts (209329421742506, 209698857649439))) = box12138_11_start := by decide +kernel

private def box12138_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_start.bind (run row12138Orientation.signs 7 0x64a7649796b5a974b083b1734031))).map Grid.toRows)
private def box12138_11_gram0_run0 : Option (Grid 12) := box12138_11_gram0_run0Rows.map Grid.ofRows
private theorem box12138_11_gram0_run0_eq : (box12138_11_start.bind (run row12138Orientation.signs 7 0x64a7649796b5a974b083b1734031)) = box12138_11_gram0_run0 := by decide +kernel

private theorem box12138_11_gram0_run : box12138_11_start.bind (run row12138Orientation.signs 7 0x64a7649796b5a974b083b1734031) = box12138_11_gram0_run0 :=
  box12138_11_gram0_run0_eq

private def box12138_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram0_run0 0 0 8 10 (-115344141586572) false).map Grid.toRows)
private def box12138_11_gram0_left : Option (Grid 12) := box12138_11_gram0_leftRows.map Grid.ofRows
private theorem box12138_11_gram0_left_eq : splitChild? row12138Orientation.signs box12138_11_gram0_run0 0 0 8 10 (-115344141586572) false = box12138_11_gram0_left := by decide +kernel

private def box12138_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram0_run0 0 0 8 10 (-115344141586572) true).map Grid.toRows)
private def box12138_11_gram0_right : Option (Grid 12) := box12138_11_gram0_rightRows.map Grid.ofRows
private theorem box12138_11_gram0_right_eq : splitChild? row12138Orientation.signs box12138_11_gram0_run0 0 0 8 10 (-115344141586572) true = box12138_11_gram0_right := by decide +kernel

private def box12138_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram0_left.bind (run row12138Orientation.signs 2 0x64bab4a8))).map Grid.toRows)
private def box12138_11_gram1_run0 : Option (Grid 12) := box12138_11_gram1_run0Rows.map Grid.ofRows
private theorem box12138_11_gram1_run0_eq : (box12138_11_gram0_left.bind (run row12138Orientation.signs 2 0x64bab4a8)) = box12138_11_gram1_run0 := by decide +kernel

private theorem box12138_11_gram1_run : box12138_11_gram0_left.bind (run row12138Orientation.signs 2 0x64bab4a8) = box12138_11_gram1_run0 :=
  box12138_11_gram1_run0_eq

private def box12138_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram1_run0 0 0 8 11 (-81438676121367) false).map Grid.toRows)
private def box12138_11_gram1_left : Option (Grid 12) := box12138_11_gram1_leftRows.map Grid.ofRows
private theorem box12138_11_gram1_left_eq : splitChild? row12138Orientation.signs box12138_11_gram1_run0 0 0 8 11 (-81438676121367) false = box12138_11_gram1_left := by decide +kernel

private def box12138_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram1_run0 0 0 8 11 (-81438676121367) true).map Grid.toRows)
private def box12138_11_gram1_right : Option (Grid 12) := box12138_11_gram1_rightRows.map Grid.ofRows
private theorem box12138_11_gram1_right_eq : splitChild? row12138Orientation.signs box12138_11_gram1_run0 0 0 8 11 (-81438676121367) true = box12138_11_gram1_right := by decide +kernel

private def box12138_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12138_11_gram2_run0 : Option (Grid 12) := box12138_11_gram2_run0Rows.map Grid.ofRows
private theorem box12138_11_gram2_run0_eq : (box12138_11_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8)) = box12138_11_gram2_run0 := by decide +kernel

private theorem box12138_11_gram2_run : box12138_11_gram1_left.bind (run row12138Orientation.signs 1 0xb4a8) = box12138_11_gram2_run0 :=
  box12138_11_gram2_run0_eq

def box12138_11_gram2 : Tree 12 := .close 1 0xb4a8
private theorem box12138_11_gram2_checked : box12138_11_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram2_run (by decide +kernel)

private theorem box12138_11_gram3_run : box12138_11_gram1_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram1_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram1_right

private def box12138_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram1_right 0 0 8 10 (-145200620236940) false).map Grid.toRows)
private def box12138_11_gram3_left : Option (Grid 12) := box12138_11_gram3_leftRows.map Grid.ofRows
private theorem box12138_11_gram3_left_eq : splitChild? row12138Orientation.signs box12138_11_gram1_right 0 0 8 10 (-145200620236940) false = box12138_11_gram3_left := by decide +kernel

private def box12138_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram1_right 0 0 8 10 (-145200620236940) true).map Grid.toRows)
private def box12138_11_gram3_right : Option (Grid 12) := box12138_11_gram3_rightRows.map Grid.ofRows
private theorem box12138_11_gram3_right_eq : splitChild? row12138Orientation.signs box12138_11_gram1_right 0 0 8 10 (-145200620236940) true = box12138_11_gram3_right := by decide +kernel

private def box12138_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram3_left.bind (run row12138Orientation.signs 1 0xa098))).map Grid.toRows)
private def box12138_11_gram4_run0 : Option (Grid 12) := box12138_11_gram4_run0Rows.map Grid.ofRows
private theorem box12138_11_gram4_run0_eq : (box12138_11_gram3_left.bind (run row12138Orientation.signs 1 0xa098)) = box12138_11_gram4_run0 := by decide +kernel

private theorem box12138_11_gram4_run : box12138_11_gram3_left.bind (run row12138Orientation.signs 1 0xa098) = box12138_11_gram4_run0 :=
  box12138_11_gram4_run0_eq

def box12138_11_gram4 : Tree 12 := .close 1 0xa098
private theorem box12138_11_gram4_checked : box12138_11_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram4_run (by decide +kernel)

private def box12138_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram3_right.bind (run row12138Orientation.signs 3 0x86a484a686ba))).map Grid.toRows)
private def box12138_11_gram5_run0 : Option (Grid 12) := box12138_11_gram5_run0Rows.map Grid.ofRows
private theorem box12138_11_gram5_run0_eq : (box12138_11_gram3_right.bind (run row12138Orientation.signs 3 0x86a484a686ba)) = box12138_11_gram5_run0 := by decide +kernel

private theorem box12138_11_gram5_run : box12138_11_gram3_right.bind (run row12138Orientation.signs 3 0x86a484a686ba) = box12138_11_gram5_run0 :=
  box12138_11_gram5_run0_eq

private def box12138_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram5_run0 0 0 8 11 (-55657524037485) false).map Grid.toRows)
private def box12138_11_gram5_left : Option (Grid 12) := box12138_11_gram5_leftRows.map Grid.ofRows
private theorem box12138_11_gram5_left_eq : splitChild? row12138Orientation.signs box12138_11_gram5_run0 0 0 8 11 (-55657524037485) false = box12138_11_gram5_left := by decide +kernel

private def box12138_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram5_run0 0 0 8 11 (-55657524037485) true).map Grid.toRows)
private def box12138_11_gram5_right : Option (Grid 12) := box12138_11_gram5_rightRows.map Grid.ofRows
private theorem box12138_11_gram5_right_eq : splitChild? row12138Orientation.signs box12138_11_gram5_run0 0 0 8 11 (-55657524037485) true = box12138_11_gram5_right := by decide +kernel

private def box12138_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8))).map Grid.toRows)
private def box12138_11_gram6_run0 : Option (Grid 12) := box12138_11_gram6_run0Rows.map Grid.ofRows
private theorem box12138_11_gram6_run0_eq : (box12138_11_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8)) = box12138_11_gram6_run0 := by decide +kernel

private theorem box12138_11_gram6_run : box12138_11_gram5_left.bind (run row12138Orientation.signs 8 0x918491748174817387ba74ba84b9b4a8) = box12138_11_gram6_run0 :=
  box12138_11_gram6_run0_eq

def box12138_11_gram6 : Tree 12 := .close 8 0x918491748174817387ba74ba84b9b4a8
private theorem box12138_11_gram6_checked : box12138_11_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram6_run (by decide +kernel)

private theorem box12138_11_gram7_run : box12138_11_gram5_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram5_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram5_right

private def box12138_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram5_right 0 0 8 10 (-130272380911756) false).map Grid.toRows)
private def box12138_11_gram7_left : Option (Grid 12) := box12138_11_gram7_leftRows.map Grid.ofRows
private theorem box12138_11_gram7_left_eq : splitChild? row12138Orientation.signs box12138_11_gram5_right 0 0 8 10 (-130272380911756) false = box12138_11_gram7_left := by decide +kernel

private def box12138_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram5_right 0 0 8 10 (-130272380911756) true).map Grid.toRows)
private def box12138_11_gram7_right : Option (Grid 12) := box12138_11_gram7_rightRows.map Grid.ofRows
private theorem box12138_11_gram7_right_eq : splitChild? row12138Orientation.signs box12138_11_gram5_right 0 0 8 10 (-130272380911756) true = box12138_11_gram7_right := by decide +kernel

private def box12138_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram7_left.bind (run row12138Orientation.signs 9 0x918491748174817387ba74bab4a884a686a4))).map Grid.toRows)
private def box12138_11_gram8_run0 : Option (Grid 12) := box12138_11_gram8_run0Rows.map Grid.ofRows
private theorem box12138_11_gram8_run0_eq : (box12138_11_gram7_left.bind (run row12138Orientation.signs 9 0x918491748174817387ba74bab4a884a686a4)) = box12138_11_gram8_run0 := by decide +kernel

private theorem box12138_11_gram8_run : box12138_11_gram7_left.bind (run row12138Orientation.signs 9 0x918491748174817387ba74bab4a884a686a4) = box12138_11_gram8_run0 :=
  box12138_11_gram8_run0_eq

def box12138_11_gram8 : Tree 12 := .close 9 0x918491748174817387ba74bab4a884a686a4
private theorem box12138_11_gram8_checked : box12138_11_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram8_run (by decide +kernel)

private def box12138_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram7_right.bind (run row12138Orientation.signs 4 0x84a6817387ba86ba))).map Grid.toRows)
private def box12138_11_gram9_run0 : Option (Grid 12) := box12138_11_gram9_run0Rows.map Grid.ofRows
private theorem box12138_11_gram9_run0_eq : (box12138_11_gram7_right.bind (run row12138Orientation.signs 4 0x84a6817387ba86ba)) = box12138_11_gram9_run0 := by decide +kernel

private theorem box12138_11_gram9_run : box12138_11_gram7_right.bind (run row12138Orientation.signs 4 0x84a6817387ba86ba) = box12138_11_gram9_run0 :=
  box12138_11_gram9_run0_eq

private def box12138_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram9_run0 0 0 8 11 (-42766947995544) false).map Grid.toRows)
private def box12138_11_gram9_left : Option (Grid 12) := box12138_11_gram9_leftRows.map Grid.ofRows
private theorem box12138_11_gram9_left_eq : splitChild? row12138Orientation.signs box12138_11_gram9_run0 0 0 8 11 (-42766947995544) false = box12138_11_gram9_left := by decide +kernel

private def box12138_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram9_run0 0 0 8 11 (-42766947995544) true).map Grid.toRows)
private def box12138_11_gram9_right : Option (Grid 12) := box12138_11_gram9_rightRows.map Grid.ofRows
private theorem box12138_11_gram9_right_eq : splitChild? row12138Orientation.signs box12138_11_gram9_run0 0 0 8 11 (-42766947995544) true = box12138_11_gram9_right := by decide +kernel

private def box12138_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b194a194819491849174817387ba74bab4a9a9b8))).map Grid.toRows)
private def box12138_11_gram10_run0 : Option (Grid 12) := box12138_11_gram10_run0Rows.map Grid.ofRows
private theorem box12138_11_gram10_run0_eq : (box12138_11_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b194a194819491849174817387ba74bab4a9a9b8)) = box12138_11_gram10_run0 := by decide +kernel

private theorem box12138_11_gram10_run : box12138_11_gram9_left.bind (run row12138Orientation.signs 12 0x81b9b1a8b194a194819491849174817387ba74bab4a9a9b8) = box12138_11_gram10_run0 :=
  box12138_11_gram10_run0_eq

def box12138_11_gram10 : Tree 12 := .close 12 0x81b9b1a8b194a194819491849174817387ba74bab4a9a9b8
private theorem box12138_11_gram10_checked : box12138_11_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram10_run (by decide +kernel)

private def box12138_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram9_right.bind (run row12138Orientation.signs 15 0x10b8b086b076b1948194918470846084917486ba74ba64ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram11_run0 : Option (Grid 12) := box12138_11_gram11_run0Rows.map Grid.ofRows
private theorem box12138_11_gram11_run0_eq : (box12138_11_gram9_right.bind (run row12138Orientation.signs 15 0x10b8b086b076b1948194918470846084917486ba74ba64ba84b9b4a9a9b8)) = box12138_11_gram11_run0 := by decide +kernel

private theorem box12138_11_gram11_run : box12138_11_gram9_right.bind (run row12138Orientation.signs 15 0x10b8b086b076b1948194918470846084917486ba74ba64ba84b9b4a9a9b8) = box12138_11_gram11_run0 :=
  box12138_11_gram11_run0_eq

def box12138_11_gram11 : Tree 12 := .close 15 0x10b8b086b076b1948194918470846084917486ba74ba64ba84b9b4a9a9b8
private theorem box12138_11_gram11_checked : box12138_11_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram11_run (by decide +kernel)

def box12138_11_gram9 : Tree 12 := .split 4 0x84a6817387ba86ba 8 11 (-42766947995544) box12138_11_gram10 box12138_11_gram11
private theorem box12138_11_gram9_checked : box12138_11_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram9_run box12138_11_gram9_left_eq box12138_11_gram9_right_eq box12138_11_gram10_checked box12138_11_gram11_checked

def box12138_11_gram7 : Tree 12 := .split 0 0x0 8 10 (-130272380911756) box12138_11_gram8 box12138_11_gram9
private theorem box12138_11_gram7_checked : box12138_11_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram7_run box12138_11_gram7_left_eq box12138_11_gram7_right_eq box12138_11_gram8_checked box12138_11_gram9_checked

def box12138_11_gram5 : Tree 12 := .split 3 0x86a484a686ba 8 11 (-55657524037485) box12138_11_gram6 box12138_11_gram7
private theorem box12138_11_gram5_checked : box12138_11_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram5_run box12138_11_gram5_left_eq box12138_11_gram5_right_eq box12138_11_gram6_checked box12138_11_gram7_checked

def box12138_11_gram3 : Tree 12 := .split 0 0x0 8 10 (-145200620236940) box12138_11_gram4 box12138_11_gram5
private theorem box12138_11_gram3_checked : box12138_11_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram3_run box12138_11_gram3_left_eq box12138_11_gram3_right_eq box12138_11_gram4_checked box12138_11_gram5_checked

def box12138_11_gram1 : Tree 12 := .split 2 0x64bab4a8 8 11 (-81438676121367) box12138_11_gram2 box12138_11_gram3
private theorem box12138_11_gram1_checked : box12138_11_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram1_run box12138_11_gram1_left_eq box12138_11_gram1_right_eq box12138_11_gram2_checked box12138_11_gram3_checked

private theorem box12138_11_gram12_run : box12138_11_gram0_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram0_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram0_right

private def box12138_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram0_right 0 0 8 11 (-113257332742101) false).map Grid.toRows)
private def box12138_11_gram12_left : Option (Grid 12) := box12138_11_gram12_leftRows.map Grid.ofRows
private theorem box12138_11_gram12_left_eq : splitChild? row12138Orientation.signs box12138_11_gram0_right 0 0 8 11 (-113257332742101) false = box12138_11_gram12_left := by decide +kernel

private def box12138_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram0_right 0 0 8 11 (-113257332742101) true).map Grid.toRows)
private def box12138_11_gram12_right : Option (Grid 12) := box12138_11_gram12_rightRows.map Grid.ofRows
private theorem box12138_11_gram12_right_eq : splitChild? row12138Orientation.signs box12138_11_gram0_right 0 0 8 11 (-113257332742101) true = box12138_11_gram12_right := by decide +kernel

private def box12138_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram12_left.bind (run row12138Orientation.signs 8 0x974171949184817481b384b9b4a887b3))).map Grid.toRows)
private def box12138_11_gram13_run0 : Option (Grid 12) := box12138_11_gram13_run0Rows.map Grid.ofRows
private theorem box12138_11_gram13_run0_eq : (box12138_11_gram12_left.bind (run row12138Orientation.signs 8 0x974171949184817481b384b9b4a887b3)) = box12138_11_gram13_run0 := by decide +kernel

private theorem box12138_11_gram13_run : box12138_11_gram12_left.bind (run row12138Orientation.signs 8 0x974171949184817481b384b9b4a887b3) = box12138_11_gram13_run0 :=
  box12138_11_gram13_run0_eq

def box12138_11_gram13 : Tree 12 := .close 8 0x974171949184817481b384b9b4a887b3
private theorem box12138_11_gram13_checked : box12138_11_gram13.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram13_run (by decide +kernel)

private theorem box12138_11_gram14_run : box12138_11_gram12_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram12_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram12_right

private def box12138_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram12_right 0 0 8 10 (-72610256770087) false).map Grid.toRows)
private def box12138_11_gram14_left : Option (Grid 12) := box12138_11_gram14_leftRows.map Grid.ofRows
private theorem box12138_11_gram14_left_eq : splitChild? row12138Orientation.signs box12138_11_gram12_right 0 0 8 10 (-72610256770087) false = box12138_11_gram14_left := by decide +kernel

private def box12138_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram12_right 0 0 8 10 (-72610256770087) true).map Grid.toRows)
private def box12138_11_gram14_right : Option (Grid 12) := box12138_11_gram14_rightRows.map Grid.ofRows
private theorem box12138_11_gram14_right_eq : splitChild? row12138Orientation.signs box12138_11_gram12_right 0 0 8 10 (-72610256770087) true = box12138_11_gram14_right := by decide +kernel

private theorem box12138_11_gram15_run : box12138_11_gram14_left.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram14_left :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram14_left

private def box12138_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram14_left 0 0 8 11 (-71566852347852) false).map Grid.toRows)
private def box12138_11_gram15_left : Option (Grid 12) := box12138_11_gram15_leftRows.map Grid.ofRows
private theorem box12138_11_gram15_left_eq : splitChild? row12138Orientation.signs box12138_11_gram14_left 0 0 8 11 (-71566852347852) false = box12138_11_gram15_left := by decide +kernel

private def box12138_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram14_left 0 0 8 11 (-71566852347852) true).map Grid.toRows)
private def box12138_11_gram15_right : Option (Grid 12) := box12138_11_gram15_rightRows.map Grid.ofRows
private theorem box12138_11_gram15_right_eq : splitChild? row12138Orientation.signs box12138_11_gram14_left 0 0 8 11 (-71566852347852) true = box12138_11_gram15_right := by decide +kernel

private def box12138_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8))).map Grid.toRows)
private def box12138_11_gram16_run0 : Option (Grid 12) := box12138_11_gram16_run0Rows.map Grid.ofRows
private theorem box12138_11_gram16_run0_eq : (box12138_11_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8)) = box12138_11_gram16_run0 := by decide +kernel

private theorem box12138_11_gram16_run : box12138_11_gram15_left.bind (run row12138Orientation.signs 2 0x84b9b4a8) = box12138_11_gram16_run0 :=
  box12138_11_gram16_run0_eq

private def box12138_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram16_run0 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12138_11_gram16_left : Option (Grid 12) := box12138_11_gram16_leftRows.map Grid.ofRows
private theorem box12138_11_gram16_left_eq : splitChild? row12138Orientation.signs box12138_11_gram16_run0 0 0 8 10 (-93977199178330) false = box12138_11_gram16_left := by decide +kernel

private def box12138_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram16_run0 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12138_11_gram16_right : Option (Grid 12) := box12138_11_gram16_rightRows.map Grid.ofRows
private theorem box12138_11_gram16_right_eq : splitChild? row12138Orientation.signs box12138_11_gram16_run0 0 0 8 10 (-93977199178330) true = box12138_11_gram16_right := by decide +kernel

private def box12138_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram16_left.bind (run row12138Orientation.signs 7 0x71949184817487ba74ba84b9b4a8))).map Grid.toRows)
private def box12138_11_gram17_run0 : Option (Grid 12) := box12138_11_gram17_run0Rows.map Grid.ofRows
private theorem box12138_11_gram17_run0_eq : (box12138_11_gram16_left.bind (run row12138Orientation.signs 7 0x71949184817487ba74ba84b9b4a8)) = box12138_11_gram17_run0 := by decide +kernel

private theorem box12138_11_gram17_run : box12138_11_gram16_left.bind (run row12138Orientation.signs 7 0x71949184817487ba74ba84b9b4a8) = box12138_11_gram17_run0 :=
  box12138_11_gram17_run0_eq

def box12138_11_gram17 : Tree 12 := .close 7 0x71949184817487ba74ba84b9b4a8
private theorem box12138_11_gram17_checked : box12138_11_gram17.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram17_run (by decide +kernel)

private def box12138_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram16_right.bind (run row12138Orientation.signs 16 0x72b67230b2767031723072b671949184817470317194918481747083817387ba))).map Grid.toRows)
private def box12138_11_gram18_run0 : Option (Grid 12) := box12138_11_gram18_run0Rows.map Grid.ofRows
private theorem box12138_11_gram18_run0_eq : (box12138_11_gram16_right.bind (run row12138Orientation.signs 16 0x72b67230b2767031723072b671949184817470317194918481747083817387ba)) = box12138_11_gram18_run0 := by decide +kernel

private theorem box12138_11_gram18_run : box12138_11_gram16_right.bind (run row12138Orientation.signs 16 0x72b67230b2767031723072b671949184817470317194918481747083817387ba) = box12138_11_gram18_run0 :=
  box12138_11_gram18_run0_eq

private def box12138_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram18_run0 0 0 8 11 (-92412092544977) false).map Grid.toRows)
private def box12138_11_gram18_left : Option (Grid 12) := box12138_11_gram18_leftRows.map Grid.ofRows
private theorem box12138_11_gram18_left_eq : splitChild? row12138Orientation.signs box12138_11_gram18_run0 0 0 8 11 (-92412092544977) false = box12138_11_gram18_left := by decide +kernel

private def box12138_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram18_run0 0 0 8 11 (-92412092544977) true).map Grid.toRows)
private def box12138_11_gram18_right : Option (Grid 12) := box12138_11_gram18_rightRows.map Grid.ofRows
private theorem box12138_11_gram18_right_eq : splitChild? row12138Orientation.signs box12138_11_gram18_run0 0 0 8 11 (-92412092544977) true = box12138_11_gram18_right := by decide +kernel

private def box12138_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram18_left.bind (run row12138Orientation.signs 24 0x6031632121306120321061b721b763a761a772b6b276b1947194918460726370213084b9a3b8b4a872b6b27660723270))).map Grid.toRows)
private def box12138_11_gram19_run0 : Option (Grid 12) := box12138_11_gram19_run0Rows.map Grid.ofRows
private theorem box12138_11_gram19_run0_eq : (box12138_11_gram18_left.bind (run row12138Orientation.signs 24 0x6031632121306120321061b721b763a761a772b6b276b1947194918460726370213084b9a3b8b4a872b6b27660723270)) = box12138_11_gram19_run0 := by decide +kernel

private theorem box12138_11_gram19_run : box12138_11_gram18_left.bind (run row12138Orientation.signs 24 0x6031632121306120321061b721b763a761a772b6b276b1947194918460726370213084b9a3b8b4a872b6b27660723270) = box12138_11_gram19_run0 :=
  box12138_11_gram19_run0_eq

def box12138_11_gram19 : Tree 12 := .close 24 0x6031632121306120321061b721b763a761a772b6b276b1947194918460726370213084b9a3b8b4a872b6b27660723270
private theorem box12138_11_gram19_checked : box12138_11_gram19.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram19_run (by decide +kernel)

private def box12138_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram18_right.bind (run row12138Orientation.signs 29 0x97417194917272302130321072b6b27692b521737031213072b6b27671949184817432707230703172b6b27671949184817487ba95b872b6b276))).map Grid.toRows)
private def box12138_11_gram20_run0 : Option (Grid 12) := box12138_11_gram20_run0Rows.map Grid.ofRows
private theorem box12138_11_gram20_run0_eq : (box12138_11_gram18_right.bind (run row12138Orientation.signs 29 0x97417194917272302130321072b6b27692b521737031213072b6b27671949184817432707230703172b6b27671949184817487ba95b872b6b276)) = box12138_11_gram20_run0 := by decide +kernel

private theorem box12138_11_gram20_run : box12138_11_gram18_right.bind (run row12138Orientation.signs 29 0x97417194917272302130321072b6b27692b521737031213072b6b27671949184817432707230703172b6b27671949184817487ba95b872b6b276) = box12138_11_gram20_run0 :=
  box12138_11_gram20_run0_eq

def box12138_11_gram20 : Tree 12 := .close 29 0x97417194917272302130321072b6b27692b521737031213072b6b27671949184817432707230703172b6b27671949184817487ba95b872b6b276
private theorem box12138_11_gram20_checked : box12138_11_gram20.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram20_run (by decide +kernel)

def box12138_11_gram18 : Tree 12 := .split 16 0x72b67230b2767031723072b671949184817470317194918481747083817387ba 8 11 (-92412092544977) box12138_11_gram19 box12138_11_gram20
private theorem box12138_11_gram18_checked : box12138_11_gram18.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram16_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram18_run box12138_11_gram18_left_eq box12138_11_gram18_right_eq box12138_11_gram19_checked box12138_11_gram20_checked

def box12138_11_gram16 : Tree 12 := .split 2 0x84b9b4a8 8 10 (-93977199178330) box12138_11_gram17 box12138_11_gram18
private theorem box12138_11_gram16_checked : box12138_11_gram16.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram16_run box12138_11_gram16_left_eq box12138_11_gram16_right_eq box12138_11_gram17_checked box12138_11_gram18_checked

private theorem box12138_11_gram21_run : box12138_11_gram15_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram15_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram15_right

private def box12138_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram15_right 0 0 8 10 (-93977199178330) false).map Grid.toRows)
private def box12138_11_gram21_left : Option (Grid 12) := box12138_11_gram21_leftRows.map Grid.ofRows
private theorem box12138_11_gram21_left_eq : splitChild? row12138Orientation.signs box12138_11_gram15_right 0 0 8 10 (-93977199178330) false = box12138_11_gram21_left := by decide +kernel

private def box12138_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram15_right 0 0 8 10 (-93977199178330) true).map Grid.toRows)
private def box12138_11_gram21_right : Option (Grid 12) := box12138_11_gram21_rightRows.map Grid.ofRows
private theorem box12138_11_gram21_right_eq : splitChild? row12138Orientation.signs box12138_11_gram15_right 0 0 8 10 (-93977199178330) true = box12138_11_gram21_right := by decide +kernel

private def box12138_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram21_left.bind (run row12138Orientation.signs 6 0x84a686ba86a787ba64bab4a8))).map Grid.toRows)
private def box12138_11_gram22_run0 : Option (Grid 12) := box12138_11_gram22_run0Rows.map Grid.ofRows
private theorem box12138_11_gram22_run0_eq : (box12138_11_gram21_left.bind (run row12138Orientation.signs 6 0x84a686ba86a787ba64bab4a8)) = box12138_11_gram22_run0 := by decide +kernel

private theorem box12138_11_gram22_run : box12138_11_gram21_left.bind (run row12138Orientation.signs 6 0x84a686ba86a787ba64bab4a8) = box12138_11_gram22_run0 :=
  box12138_11_gram22_run0_eq

private def box12138_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram22_run0 0 0 8 11 (-50721612150727) false).map Grid.toRows)
private def box12138_11_gram22_left : Option (Grid 12) := box12138_11_gram22_leftRows.map Grid.ofRows
private theorem box12138_11_gram22_left_eq : splitChild? row12138Orientation.signs box12138_11_gram22_run0 0 0 8 11 (-50721612150727) false = box12138_11_gram22_left := by decide +kernel

private def box12138_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram22_run0 0 0 8 11 (-50721612150727) true).map Grid.toRows)
private def box12138_11_gram22_right : Option (Grid 12) := box12138_11_gram22_rightRows.map Grid.ofRows
private theorem box12138_11_gram22_right_eq : splitChild? row12138Orientation.signs box12138_11_gram22_run0 0 0 8 11 (-50721612150727) true = box12138_11_gram22_right := by decide +kernel

private theorem box12138_11_gram23_run : box12138_11_gram22_left.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram22_left :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram22_left

private def box12138_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram22_left 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box12138_11_gram23_left : Option (Grid 12) := box12138_11_gram23_leftRows.map Grid.ofRows
private theorem box12138_11_gram23_left_eq : splitChild? row12138Orientation.signs box12138_11_gram22_left 0 0 8 10 (-104660670382451) false = box12138_11_gram23_left := by decide +kernel

private def box12138_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram22_left 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box12138_11_gram23_right : Option (Grid 12) := box12138_11_gram23_rightRows.map Grid.ofRows
private theorem box12138_11_gram23_right_eq : splitChild? row12138Orientation.signs box12138_11_gram22_left 0 0 8 10 (-104660670382451) true = box12138_11_gram23_right := by decide +kernel

private def box12138_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram23_left.bind (run row12138Orientation.signs 10 0x974171949184817484a6817387ba86ba74bab4a8))).map Grid.toRows)
private def box12138_11_gram24_run0 : Option (Grid 12) := box12138_11_gram24_run0Rows.map Grid.ofRows
private theorem box12138_11_gram24_run0_eq : (box12138_11_gram23_left.bind (run row12138Orientation.signs 10 0x974171949184817484a6817387ba86ba74bab4a8)) = box12138_11_gram24_run0 := by decide +kernel

private theorem box12138_11_gram24_run : box12138_11_gram23_left.bind (run row12138Orientation.signs 10 0x974171949184817484a6817387ba86ba74bab4a8) = box12138_11_gram24_run0 :=
  box12138_11_gram24_run0_eq

def box12138_11_gram24 : Tree 12 := .close 10 0x974171949184817484a6817387ba86ba74bab4a8
private theorem box12138_11_gram24_checked : box12138_11_gram24.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram23_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram24_run (by decide +kernel)

private def box12138_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba))).map Grid.toRows)
private def box12138_11_gram25_run0 : Option (Grid 12) := box12138_11_gram25_run0Rows.map Grid.ofRows
private theorem box12138_11_gram25_run0_eq : (box12138_11_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba)) = box12138_11_gram25_run0 := by decide +kernel

private theorem box12138_11_gram25_run : box12138_11_gram23_right.bind (run row12138Orientation.signs 2 0x817387ba) = box12138_11_gram25_run0 :=
  box12138_11_gram25_run0_eq

private def box12138_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram25_run0 0 0 8 11 (-61144232249290) false).map Grid.toRows)
private def box12138_11_gram25_left : Option (Grid 12) := box12138_11_gram25_leftRows.map Grid.ofRows
private theorem box12138_11_gram25_left_eq : splitChild? row12138Orientation.signs box12138_11_gram25_run0 0 0 8 11 (-61144232249290) false = box12138_11_gram25_left := by decide +kernel

private def box12138_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram25_run0 0 0 8 11 (-61144232249290) true).map Grid.toRows)
private def box12138_11_gram25_right : Option (Grid 12) := box12138_11_gram25_rightRows.map Grid.ofRows
private theorem box12138_11_gram25_right_eq : splitChild? row12138Orientation.signs box12138_11_gram25_run0 0 0 8 11 (-61144232249290) true = box12138_11_gram25_right := by decide +kernel

private def box12138_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram25_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8))).map Grid.toRows)
private def box12138_11_gram26_run0 : Option (Grid 12) := box12138_11_gram26_run0Rows.map Grid.ofRows
private theorem box12138_11_gram26_run0_eq : (box12138_11_gram25_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8)) = box12138_11_gram26_run0 := by decide +kernel

private theorem box12138_11_gram26_run : box12138_11_gram25_left.bind (run row12138Orientation.signs 8 0x91849174817497ba87ba84b9a9b8b4a8) = box12138_11_gram26_run0 :=
  box12138_11_gram26_run0_eq

def box12138_11_gram26 : Tree 12 := .close 8 0x91849174817497ba87ba84b9a9b8b4a8
private theorem box12138_11_gram26_checked : box12138_11_gram26.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram26_run (by decide +kernel)

private def box12138_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram25_right.bind (run row12138Orientation.signs 11 0x81b991b8b1a8b198a1978194917497ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram27_run0 : Option (Grid 12) := box12138_11_gram27_run0Rows.map Grid.ofRows
private theorem box12138_11_gram27_run0_eq : (box12138_11_gram25_right.bind (run row12138Orientation.signs 11 0x81b991b8b1a8b198a1978194917497ba84b9b4a9a9b8)) = box12138_11_gram27_run0 := by decide +kernel

private theorem box12138_11_gram27_run : box12138_11_gram25_right.bind (run row12138Orientation.signs 11 0x81b991b8b1a8b198a1978194917497ba84b9b4a9a9b8) = box12138_11_gram27_run0 :=
  box12138_11_gram27_run0_eq

def box12138_11_gram27 : Tree 12 := .close 11 0x81b991b8b1a8b198a1978194917497ba84b9b4a9a9b8
private theorem box12138_11_gram27_checked : box12138_11_gram27.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram27_run (by decide +kernel)

def box12138_11_gram25 : Tree 12 := .split 2 0x817387ba 8 11 (-61144232249290) box12138_11_gram26 box12138_11_gram27
private theorem box12138_11_gram25_checked : box12138_11_gram25.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram25_run box12138_11_gram25_left_eq box12138_11_gram25_right_eq box12138_11_gram26_checked box12138_11_gram27_checked

def box12138_11_gram23 : Tree 12 := .split 0 0x0 8 10 (-104660670382451) box12138_11_gram24 box12138_11_gram25
private theorem box12138_11_gram23_checked : box12138_11_gram23.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram23_run box12138_11_gram23_left_eq box12138_11_gram23_right_eq box12138_11_gram24_checked box12138_11_gram25_checked

private def box12138_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram22_right.bind (run row12138Orientation.signs 14 0x74838743431040864031431084a6408687ba86ba64ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram28_run0 : Option (Grid 12) := box12138_11_gram28_run0Rows.map Grid.ofRows
private theorem box12138_11_gram28_run0_eq : (box12138_11_gram22_right.bind (run row12138Orientation.signs 14 0x74838743431040864031431084a6408687ba86ba64ba84b9b4a9a9b8)) = box12138_11_gram28_run0 := by decide +kernel

private theorem box12138_11_gram28_run : box12138_11_gram22_right.bind (run row12138Orientation.signs 14 0x74838743431040864031431084a6408687ba86ba64ba84b9b4a9a9b8) = box12138_11_gram28_run0 :=
  box12138_11_gram28_run0_eq

def box12138_11_gram28 : Tree 12 := .close 14 0x74838743431040864031431084a6408687ba86ba64ba84b9b4a9a9b8
private theorem box12138_11_gram28_checked : box12138_11_gram28.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram28_run (by decide +kernel)

def box12138_11_gram22 : Tree 12 := .split 6 0x84a686ba86a787ba64bab4a8 8 11 (-50721612150727) box12138_11_gram23 box12138_11_gram28
private theorem box12138_11_gram22_checked : box12138_11_gram22.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram22_run box12138_11_gram22_left_eq box12138_11_gram22_right_eq box12138_11_gram23_checked box12138_11_gram28_checked

private def box12138_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085))).map Grid.toRows)
private def box12138_11_gram29_run0 : Option (Grid 12) := box12138_11_gram29_run0Rows.map Grid.ofRows
private theorem box12138_11_gram29_run0_eq : (box12138_11_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085)) = box12138_11_gram29_run0 := by decide +kernel

private theorem box12138_11_gram29_run : box12138_11_gram21_right.bind (run row12138Orientation.signs 4 0x84a686ba86a7a085) = box12138_11_gram29_run0 :=
  box12138_11_gram29_run0_eq

private def box12138_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram29_run0 0 0 8 11 (-50721612150727) false).map Grid.toRows)
private def box12138_11_gram29_left : Option (Grid 12) := box12138_11_gram29_leftRows.map Grid.ofRows
private theorem box12138_11_gram29_left_eq : splitChild? row12138Orientation.signs box12138_11_gram29_run0 0 0 8 11 (-50721612150727) false = box12138_11_gram29_left := by decide +kernel

private def box12138_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram29_run0 0 0 8 11 (-50721612150727) true).map Grid.toRows)
private def box12138_11_gram29_right : Option (Grid 12) := box12138_11_gram29_rightRows.map Grid.ofRows
private theorem box12138_11_gram29_right_eq : splitChild? row12138Orientation.signs box12138_11_gram29_run0 0 0 8 11 (-50721612150727) true = box12138_11_gram29_right := by decide +kernel

private def box12138_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram29_left.bind (run row12138Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12138_11_gram30_run0 : Option (Grid 12) := box12138_11_gram30_run0Rows.map Grid.ofRows
private theorem box12138_11_gram30_run0_eq : (box12138_11_gram29_left.bind (run row12138Orientation.signs 1 0xb4a8)) = box12138_11_gram30_run0 := by decide +kernel

private theorem box12138_11_gram30_run : box12138_11_gram29_left.bind (run row12138Orientation.signs 1 0xb4a8) = box12138_11_gram30_run0 :=
  box12138_11_gram30_run0_eq

private def box12138_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram30_run0 0 0 8 10 (-83293727974209) false).map Grid.toRows)
private def box12138_11_gram30_left : Option (Grid 12) := box12138_11_gram30_leftRows.map Grid.ofRows
private theorem box12138_11_gram30_left_eq : splitChild? row12138Orientation.signs box12138_11_gram30_run0 0 0 8 10 (-83293727974209) false = box12138_11_gram30_left := by decide +kernel

private def box12138_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram30_run0 0 0 8 10 (-83293727974209) true).map Grid.toRows)
private def box12138_11_gram30_right : Option (Grid 12) := box12138_11_gram30_rightRows.map Grid.ofRows
private theorem box12138_11_gram30_right_eq : splitChild? row12138Orientation.signs box12138_11_gram30_run0 0 0 8 10 (-83293727974209) true = box12138_11_gram30_right := by decide +kernel

private def box12138_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram30_left.bind (run row12138Orientation.signs 5 0xb084b0a884a6a08686ba))).map Grid.toRows)
private def box12138_11_gram31_run0 : Option (Grid 12) := box12138_11_gram31_run0Rows.map Grid.ofRows
private theorem box12138_11_gram31_run0_eq : (box12138_11_gram30_left.bind (run row12138Orientation.signs 5 0xb084b0a884a6a08686ba)) = box12138_11_gram31_run0 := by decide +kernel

private theorem box12138_11_gram31_run : box12138_11_gram30_left.bind (run row12138Orientation.signs 5 0xb084b0a884a6a08686ba) = box12138_11_gram31_run0 :=
  box12138_11_gram31_run0_eq

private def box12138_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram31_run0 0 0 8 11 (-61144232249290) false).map Grid.toRows)
private def box12138_11_gram31_left : Option (Grid 12) := box12138_11_gram31_leftRows.map Grid.ofRows
private theorem box12138_11_gram31_left_eq : splitChild? row12138Orientation.signs box12138_11_gram31_run0 0 0 8 11 (-61144232249290) false = box12138_11_gram31_left := by decide +kernel

private def box12138_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram31_run0 0 0 8 11 (-61144232249290) true).map Grid.toRows)
private def box12138_11_gram31_right : Option (Grid 12) := box12138_11_gram31_rightRows.map Grid.ofRows
private theorem box12138_11_gram31_right_eq : splitChild? row12138Orientation.signs box12138_11_gram31_run0 0 0 8 11 (-61144232249290) true = box12138_11_gram31_right := by decide +kernel

private def box12138_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram31_left.bind (run row12138Orientation.signs 11 0xb1988194918491748173b13097ba87ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram32_run0 : Option (Grid 12) := box12138_11_gram32_run0Rows.map Grid.ofRows
private theorem box12138_11_gram32_run0_eq : (box12138_11_gram31_left.bind (run row12138Orientation.signs 11 0xb1988194918491748173b13097ba87ba84b9b4a9a9b8)) = box12138_11_gram32_run0 := by decide +kernel

private theorem box12138_11_gram32_run : box12138_11_gram31_left.bind (run row12138Orientation.signs 11 0xb1988194918491748173b13097ba87ba84b9b4a9a9b8) = box12138_11_gram32_run0 :=
  box12138_11_gram32_run0_eq

def box12138_11_gram32 : Tree 12 := .close 11 0xb1988194918491748173b13097ba87ba84b9b4a9a9b8
private theorem box12138_11_gram32_checked : box12138_11_gram32.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram32_run (by decide +kernel)

private def box12138_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram31_right.bind (run row12138Orientation.signs 13 0x10b8b198b086819460849174b13097ba86ba64ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram33_run0 : Option (Grid 12) := box12138_11_gram33_run0Rows.map Grid.ofRows
private theorem box12138_11_gram33_run0_eq : (box12138_11_gram31_right.bind (run row12138Orientation.signs 13 0x10b8b198b086819460849174b13097ba86ba64ba84b9b4a9a9b8)) = box12138_11_gram33_run0 := by decide +kernel

private theorem box12138_11_gram33_run : box12138_11_gram31_right.bind (run row12138Orientation.signs 13 0x10b8b198b086819460849174b13097ba86ba64ba84b9b4a9a9b8) = box12138_11_gram33_run0 :=
  box12138_11_gram33_run0_eq

def box12138_11_gram33 : Tree 12 := .close 13 0x10b8b198b086819460849174b13097ba86ba64ba84b9b4a9a9b8
private theorem box12138_11_gram33_checked : box12138_11_gram33.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram33_run (by decide +kernel)

def box12138_11_gram31 : Tree 12 := .split 5 0xb084b0a884a6a08686ba 8 11 (-61144232249290) box12138_11_gram32 box12138_11_gram33
private theorem box12138_11_gram31_checked : box12138_11_gram31.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram31_run box12138_11_gram31_left_eq box12138_11_gram31_right_eq box12138_11_gram32_checked box12138_11_gram33_checked

private def box12138_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram30_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba))).map Grid.toRows)
private def box12138_11_gram34_run0 : Option (Grid 12) := box12138_11_gram34_run0Rows.map Grid.ofRows
private theorem box12138_11_gram34_run0_eq : (box12138_11_gram30_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba)) = box12138_11_gram34_run0 := by decide +kernel

private theorem box12138_11_gram34_run : box12138_11_gram30_right.bind (run row12138Orientation.signs 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba) = box12138_11_gram34_run0 :=
  box12138_11_gram34_run0_eq

def box12138_11_gram34 : Tree 12 := .close 12 0x304140b8b0866084403143bab0a8a38784a6a08687ba86ba
private theorem box12138_11_gram34_checked : box12138_11_gram34.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram34_run (by decide +kernel)

def box12138_11_gram30 : Tree 12 := .split 1 0xb4a8 8 10 (-83293727974209) box12138_11_gram31 box12138_11_gram34
private theorem box12138_11_gram30_checked : box12138_11_gram30.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram29_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram30_run box12138_11_gram30_left_eq box12138_11_gram30_right_eq box12138_11_gram31_checked box12138_11_gram34_checked

private def box12138_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram29_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b4808460431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8))).map Grid.toRows)
private def box12138_11_gram35_run0 : Option (Grid 12) := box12138_11_gram35_run0Rows.map Grid.ofRows
private theorem box12138_11_gram35_run0_eq : (box12138_11_gram29_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b4808460431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8)) = box12138_11_gram35_run0 := by decide +kernel

private theorem box12138_11_gram35_run : box12138_11_gram29_right.bind (run row12138Orientation.signs 20 0x80b4b084403184b0b4808460431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8) = box12138_11_gram35_run0 :=
  box12138_11_gram35_run0_eq

def box12138_11_gram35 : Tree 12 := .close 20 0x80b4b084403184b0b4808460431040b8b0866084403143baa3b8b0a8a387a08687ba86bab4a9a9b8
private theorem box12138_11_gram35_checked : box12138_11_gram35.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram35_run (by decide +kernel)

def box12138_11_gram29 : Tree 12 := .split 4 0x84a686ba86a7a085 8 11 (-50721612150727) box12138_11_gram30 box12138_11_gram35
private theorem box12138_11_gram29_checked : box12138_11_gram29.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram29_run box12138_11_gram29_left_eq box12138_11_gram29_right_eq box12138_11_gram30_checked box12138_11_gram35_checked

def box12138_11_gram21 : Tree 12 := .split 0 0x0 8 10 (-93977199178330) box12138_11_gram22 box12138_11_gram29
private theorem box12138_11_gram21_checked : box12138_11_gram21.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram21_run box12138_11_gram21_left_eq box12138_11_gram21_right_eq box12138_11_gram22_checked box12138_11_gram29_checked

def box12138_11_gram15 : Tree 12 := .split 0 0x0 8 11 (-71566852347852) box12138_11_gram16 box12138_11_gram21
private theorem box12138_11_gram15_checked : box12138_11_gram15.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram15_run box12138_11_gram15_left_eq box12138_11_gram15_right_eq box12138_11_gram16_checked box12138_11_gram21_checked

private def box12138_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085))).map Grid.toRows)
private def box12138_11_gram36_run0 : Option (Grid 12) := box12138_11_gram36_run0Rows.map Grid.ofRows
private theorem box12138_11_gram36_run0_eq : (box12138_11_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085)) = box12138_11_gram36_run0 := by decide +kernel

private theorem box12138_11_gram36_run : box12138_11_gram14_right.bind (run row12138Orientation.signs 2 0x86a5a085) = box12138_11_gram36_run0 :=
  box12138_11_gram36_run0_eq

private def box12138_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram36_run0 0 0 8 11 (-71566852347852) false).map Grid.toRows)
private def box12138_11_gram36_left : Option (Grid 12) := box12138_11_gram36_leftRows.map Grid.ofRows
private theorem box12138_11_gram36_left_eq : splitChild? row12138Orientation.signs box12138_11_gram36_run0 0 0 8 11 (-71566852347852) false = box12138_11_gram36_left := by decide +kernel

private def box12138_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram36_run0 0 0 8 11 (-71566852347852) true).map Grid.toRows)
private def box12138_11_gram36_right : Option (Grid 12) := box12138_11_gram36_rightRows.map Grid.ofRows
private theorem box12138_11_gram36_right_eq : splitChild? row12138Orientation.signs box12138_11_gram36_run0 0 0 8 11 (-71566852347852) true = box12138_11_gram36_right := by decide +kernel

private theorem box12138_11_gram37_run : box12138_11_gram36_left.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram36_left :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram36_left

private def box12138_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram36_left 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12138_11_gram37_left : Option (Grid 12) := box12138_11_gram37_leftRows.map Grid.ofRows
private theorem box12138_11_gram37_left_eq : splitChild? row12138Orientation.signs box12138_11_gram36_left 0 0 8 10 (-51243314361845) false = box12138_11_gram37_left := by decide +kernel

private def box12138_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram36_left 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12138_11_gram37_right : Option (Grid 12) := box12138_11_gram37_rightRows.map Grid.ofRows
private theorem box12138_11_gram37_right_eq : splitChild? row12138Orientation.signs box12138_11_gram36_left 0 0 8 10 (-51243314361845) true = box12138_11_gram37_right := by decide +kernel

private def box12138_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7))).map Grid.toRows)
private def box12138_11_gram38_run0 : Option (Grid 12) := box12138_11_gram38_run0Rows.map Grid.ofRows
private theorem box12138_11_gram38_run0_eq : (box12138_11_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7)) = box12138_11_gram38_run0 := by decide +kernel

private theorem box12138_11_gram38_run : box12138_11_gram37_left.bind (run row12138Orientation.signs 3 0x84b9b4a886a7) = box12138_11_gram38_run0 :=
  box12138_11_gram38_run0_eq

private def box12138_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram38_run0 0 0 8 11 (-92412092544977) false).map Grid.toRows)
private def box12138_11_gram38_left : Option (Grid 12) := box12138_11_gram38_leftRows.map Grid.ofRows
private theorem box12138_11_gram38_left_eq : splitChild? row12138Orientation.signs box12138_11_gram38_run0 0 0 8 11 (-92412092544977) false = box12138_11_gram38_left := by decide +kernel

private def box12138_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram38_run0 0 0 8 11 (-92412092544977) true).map Grid.toRows)
private def box12138_11_gram38_right : Option (Grid 12) := box12138_11_gram38_rightRows.map Grid.ofRows
private theorem box12138_11_gram38_right_eq : splitChild? row12138Orientation.signs box12138_11_gram38_run0 0 0 8 11 (-92412092544977) true = box12138_11_gram38_right := by decide +kernel

private def box12138_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram38_left.bind (run row12138Orientation.signs 8 0x9741719491848174817387ba84b9b4a8))).map Grid.toRows)
private def box12138_11_gram39_run0 : Option (Grid 12) := box12138_11_gram39_run0Rows.map Grid.ofRows
private theorem box12138_11_gram39_run0_eq : (box12138_11_gram38_left.bind (run row12138Orientation.signs 8 0x9741719491848174817387ba84b9b4a8)) = box12138_11_gram39_run0 := by decide +kernel

private theorem box12138_11_gram39_run : box12138_11_gram38_left.bind (run row12138Orientation.signs 8 0x9741719491848174817387ba84b9b4a8) = box12138_11_gram39_run0 :=
  box12138_11_gram39_run0_eq

def box12138_11_gram39 : Tree 12 := .close 8 0x9741719491848174817387ba84b9b4a8
private theorem box12138_11_gram39_checked : box12138_11_gram39.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram39_run (by decide +kernel)

private theorem box12138_11_gram40_run : box12138_11_gram38_right.bind (run row12138Orientation.signs 0 0x0) = box12138_11_gram38_right :=
  run_from_zero row12138Orientation.signs 0 box12138_11_gram38_right

private def box12138_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram38_right 0 0 8 10 (-61926785565966) false).map Grid.toRows)
private def box12138_11_gram40_left : Option (Grid 12) := box12138_11_gram40_leftRows.map Grid.ofRows
private theorem box12138_11_gram40_left_eq : splitChild? row12138Orientation.signs box12138_11_gram38_right 0 0 8 10 (-61926785565966) false = box12138_11_gram40_left := by decide +kernel

private def box12138_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram38_right 0 0 8 10 (-61926785565966) true).map Grid.toRows)
private def box12138_11_gram40_right : Option (Grid 12) := box12138_11_gram40_rightRows.map Grid.ofRows
private theorem box12138_11_gram40_right_eq : splitChild? row12138Orientation.signs box12138_11_gram38_right 0 0 8 10 (-61926785565966) true = box12138_11_gram40_right := by decide +kernel

private def box12138_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba))).map Grid.toRows)
private def box12138_11_gram41_run0 : Option (Grid 12) := box12138_11_gram41_run0Rows.map Grid.ofRows
private theorem box12138_11_gram41_run0_eq : (box12138_11_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba)) = box12138_11_gram41_run0 := by decide +kernel

private theorem box12138_11_gram41_run : box12138_11_gram40_left.bind (run row12138Orientation.signs 2 0x817387ba) = box12138_11_gram41_run0 :=
  box12138_11_gram41_run0_eq

private def box12138_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram41_run0 0 0 8 11 (-81989472446415) false).map Grid.toRows)
private def box12138_11_gram41_left : Option (Grid 12) := box12138_11_gram41_leftRows.map Grid.ofRows
private theorem box12138_11_gram41_left_eq : splitChild? row12138Orientation.signs box12138_11_gram41_run0 0 0 8 11 (-81989472446415) false = box12138_11_gram41_left := by decide +kernel

private def box12138_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram41_run0 0 0 8 11 (-81989472446415) true).map Grid.toRows)
private def box12138_11_gram41_right : Option (Grid 12) := box12138_11_gram41_rightRows.map Grid.ofRows
private theorem box12138_11_gram41_right_eq : splitChild? row12138Orientation.signs box12138_11_gram41_run0 0 0 8 11 (-81989472446415) true = box12138_11_gram41_right := by decide +kernel

private def box12138_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8))).map Grid.toRows)
private def box12138_11_gram42_run0 : Option (Grid 12) := box12138_11_gram42_run0Rows.map Grid.ofRows
private theorem box12138_11_gram42_run0_eq : (box12138_11_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8)) = box12138_11_gram42_run0 := by decide +kernel

private theorem box12138_11_gram42_run : box12138_11_gram41_left.bind (run row12138Orientation.signs 7 0x91849174817497ba84b9a9b8b4a8) = box12138_11_gram42_run0 :=
  box12138_11_gram42_run0_eq

def box12138_11_gram42 : Tree 12 := .close 7 0x91849174817497ba84b9a9b8b4a8
private theorem box12138_11_gram42_checked : box12138_11_gram42.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram42_run (by decide +kernel)

private def box12138_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8))).map Grid.toRows)
private def box12138_11_gram43_run0 : Option (Grid 12) := box12138_11_gram43_run0Rows.map Grid.ofRows
private theorem box12138_11_gram43_run0_eq : (box12138_11_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8)) = box12138_11_gram43_run0 := by decide +kernel

private theorem box12138_11_gram43_run : box12138_11_gram41_right.bind (run row12138Orientation.signs 7 0x81949174817474ba84b9b4a9a9b8) = box12138_11_gram43_run0 :=
  box12138_11_gram43_run0_eq

def box12138_11_gram43 : Tree 12 := .close 7 0x81949174817474ba84b9b4a9a9b8
private theorem box12138_11_gram43_checked : box12138_11_gram43.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram43_run (by decide +kernel)

def box12138_11_gram41 : Tree 12 := .split 2 0x817387ba 8 11 (-81989472446415) box12138_11_gram42 box12138_11_gram43
private theorem box12138_11_gram41_checked : box12138_11_gram41.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram41_run box12138_11_gram41_left_eq box12138_11_gram41_right_eq box12138_11_gram42_checked box12138_11_gram43_checked

private def box12138_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram40_right.bind (run row12138Orientation.signs 32 0x10988196917690766195609590a481947084917440316120431040b890a8b0866095908591a490a450b396baa9b8a986b08451834031213043ba96b865a853a832a8b0a861a7a387a08682b5817387ba86ba95b8b5a8a083))).map Grid.toRows)
private def box12138_11_gram44_run0 : Option (Grid 12) := box12138_11_gram44_run0Rows.map Grid.ofRows
private theorem box12138_11_gram44_run0_eq : (box12138_11_gram40_right.bind (run row12138Orientation.signs 32 0x10988196917690766195609590a481947084917440316120431040b890a8b0866095908591a490a450b396baa9b8a986b08451834031213043ba96b865a853a832a8b0a861a7a387a08682b5817387ba86ba95b8b5a8a083)) = box12138_11_gram44_run0 := by decide +kernel

private def box12138_11_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram44_run0.bind (run row12138Orientation.signs 12 0x10988196917690766195609590a481947084917440316120))).map Grid.toRows)
private def box12138_11_gram44_run32 : Option (Grid 12) := box12138_11_gram44_run32Rows.map Grid.ofRows
private theorem box12138_11_gram44_run32_eq : (box12138_11_gram44_run0.bind (run row12138Orientation.signs 12 0x10988196917690766195609590a481947084917440316120)) = box12138_11_gram44_run32 := by decide +kernel

private theorem box12138_11_gram44_run : box12138_11_gram40_right.bind (run row12138Orientation.signs 44 0x10988196917690766195609590a481947084917440316120431040b890a8b0866095908591a490a450b396baa9b8a986b08451834031213043ba96b865a853a832a8b0a861a7a387a08682b5817387ba86ba95b8b5a8a083) = box12138_11_gram44_run32 :=
  run_from_eq row12138Orientation.signs 32 12 0x10988196917690766195609590a481947084917440316120431040b890a8b0866095908591a490a450b396baa9b8a986b08451834031213043ba96b865a853a832a8b0a861a7a387a08682b5817387ba86ba95b8b5a8a083 box12138_11_gram44_run0_eq (box12138_11_gram44_run32_eq)

def box12138_11_gram44 : Tree 12 := .close 44 0x10988196917690766195609590a481947084917440316120431040b890a8b0866095908591a490a450b396baa9b8a986b08451834031213043ba96b865a853a832a8b0a861a7a387a08682b5817387ba86ba95b8b5a8a083
private theorem box12138_11_gram44_checked : box12138_11_gram44.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram44_run (by decide +kernel)

def box12138_11_gram40 : Tree 12 := .split 0 0x0 8 10 (-61926785565966) box12138_11_gram41 box12138_11_gram44
private theorem box12138_11_gram40_checked : box12138_11_gram40.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram40_run box12138_11_gram40_left_eq box12138_11_gram40_right_eq box12138_11_gram41_checked box12138_11_gram44_checked

def box12138_11_gram38 : Tree 12 := .split 3 0x84b9b4a886a7 8 11 (-92412092544977) box12138_11_gram39 box12138_11_gram40
private theorem box12138_11_gram38_checked : box12138_11_gram38.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram37_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram38_run box12138_11_gram38_left_eq box12138_11_gram38_right_eq box12138_11_gram39_checked box12138_11_gram40_checked

private def box12138_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram37_right.bind (run row12138Orientation.signs 9 0xa08650b3817387ba86ba53a886a786a5a083))).map Grid.toRows)
private def box12138_11_gram45_run0 : Option (Grid 12) := box12138_11_gram45_run0Rows.map Grid.ofRows
private theorem box12138_11_gram45_run0_eq : (box12138_11_gram37_right.bind (run row12138Orientation.signs 9 0xa08650b3817387ba86ba53a886a786a5a083)) = box12138_11_gram45_run0 := by decide +kernel

private theorem box12138_11_gram45_run : box12138_11_gram37_right.bind (run row12138Orientation.signs 9 0xa08650b3817387ba86ba53a886a786a5a083) = box12138_11_gram45_run0 :=
  box12138_11_gram45_run0_eq

private def box12138_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram45_run0 0 0 8 11 (-92412092544977) false).map Grid.toRows)
private def box12138_11_gram45_left : Option (Grid 12) := box12138_11_gram45_leftRows.map Grid.ofRows
private theorem box12138_11_gram45_left_eq : splitChild? row12138Orientation.signs box12138_11_gram45_run0 0 0 8 11 (-92412092544977) false = box12138_11_gram45_left := by decide +kernel

private def box12138_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram45_run0 0 0 8 11 (-92412092544977) true).map Grid.toRows)
private def box12138_11_gram45_right : Option (Grid 12) := box12138_11_gram45_rightRows.map Grid.ofRows
private theorem box12138_11_gram45_right_eq : splitChild? row12138Orientation.signs box12138_11_gram45_run0 0 0 8 11 (-92412092544977) true = box12138_11_gram45_right := by decide +kernel

private def box12138_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram45_left.bind (run row12138Orientation.signs 20 0x80a680a4a0844031431040a8a0877031403143bab4a8a3877194918481747083817387ba84b9b4a8))).map Grid.toRows)
private def box12138_11_gram46_run0 : Option (Grid 12) := box12138_11_gram46_run0Rows.map Grid.ofRows
private theorem box12138_11_gram46_run0_eq : (box12138_11_gram45_left.bind (run row12138Orientation.signs 20 0x80a680a4a0844031431040a8a0877031403143bab4a8a3877194918481747083817387ba84b9b4a8)) = box12138_11_gram46_run0 := by decide +kernel

private theorem box12138_11_gram46_run : box12138_11_gram45_left.bind (run row12138Orientation.signs 20 0x80a680a4a0844031431040a8a0877031403143bab4a8a3877194918481747083817387ba84b9b4a8) = box12138_11_gram46_run0 :=
  box12138_11_gram46_run0_eq

def box12138_11_gram46 : Tree 12 := .close 20 0x80a680a4a0844031431040a8a0877031403143bab4a8a3877194918481747083817387ba84b9b4a8
private theorem box12138_11_gram46_checked : box12138_11_gram46.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram46_run (by decide +kernel)

private def box12138_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram45_right.bind (run row12138Orientation.signs 30 0x9130931090b8b086908691766195906591a490a490a351838173613096baa9b865a863a8b0a860a8a387a18787a6a986a08687ba86ba96b895b893b8))).map Grid.toRows)
private def box12138_11_gram47_run0 : Option (Grid 12) := box12138_11_gram47_run0Rows.map Grid.ofRows
private theorem box12138_11_gram47_run0_eq : (box12138_11_gram45_right.bind (run row12138Orientation.signs 30 0x9130931090b8b086908691766195906591a490a490a351838173613096baa9b865a863a8b0a860a8a387a18787a6a986a08687ba86ba96b895b893b8)) = box12138_11_gram47_run0 := by decide +kernel

private theorem box12138_11_gram47_run : box12138_11_gram45_right.bind (run row12138Orientation.signs 30 0x9130931090b8b086908691766195906591a490a490a351838173613096baa9b865a863a8b0a860a8a387a18787a6a986a08687ba86ba96b895b893b8) = box12138_11_gram47_run0 :=
  box12138_11_gram47_run0_eq

def box12138_11_gram47 : Tree 12 := .close 30 0x9130931090b8b086908691766195906591a490a490a351838173613096baa9b865a863a8b0a860a8a387a18787a6a986a08687ba86ba96b895b893b8
private theorem box12138_11_gram47_checked : box12138_11_gram47.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram47_run (by decide +kernel)

def box12138_11_gram45 : Tree 12 := .split 9 0xa08650b3817387ba86ba53a886a786a5a083 8 11 (-92412092544977) box12138_11_gram46 box12138_11_gram47
private theorem box12138_11_gram45_checked : box12138_11_gram45.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram37_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram45_run box12138_11_gram45_left_eq box12138_11_gram45_right_eq box12138_11_gram46_checked box12138_11_gram47_checked

def box12138_11_gram37 : Tree 12 := .split 0 0x0 8 10 (-51243314361845) box12138_11_gram38 box12138_11_gram45
private theorem box12138_11_gram37_checked : box12138_11_gram37.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram37_run box12138_11_gram37_left_eq box12138_11_gram37_right_eq box12138_11_gram38_checked box12138_11_gram45_checked

private def box12138_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba))).map Grid.toRows)
private def box12138_11_gram48_run0 : Option (Grid 12) := box12138_11_gram48_run0Rows.map Grid.ofRows
private theorem box12138_11_gram48_run0_eq : (box12138_11_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba)) = box12138_11_gram48_run0 := by decide +kernel

private theorem box12138_11_gram48_run : box12138_11_gram36_right.bind (run row12138Orientation.signs 2 0x86a787ba) = box12138_11_gram48_run0 :=
  box12138_11_gram48_run0_eq

private def box12138_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram48_run0 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12138_11_gram48_left : Option (Grid 12) := box12138_11_gram48_leftRows.map Grid.ofRows
private theorem box12138_11_gram48_left_eq : splitChild? row12138Orientation.signs box12138_11_gram48_run0 0 0 8 10 (-51243314361845) false = box12138_11_gram48_left := by decide +kernel

private def box12138_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram48_run0 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12138_11_gram48_right : Option (Grid 12) := box12138_11_gram48_rightRows.map Grid.ofRows
private theorem box12138_11_gram48_right_eq : splitChild? row12138Orientation.signs box12138_11_gram48_run0 0 0 8 10 (-51243314361845) true = box12138_11_gram48_right := by decide +kernel

private def box12138_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram48_left.bind (run row12138Orientation.signs 13 0xa3b8b0a860a8a387a086403187ba86ba43bab4a8a38784a6a083))).map Grid.toRows)
private def box12138_11_gram49_run0 : Option (Grid 12) := box12138_11_gram49_run0Rows.map Grid.ofRows
private theorem box12138_11_gram49_run0_eq : (box12138_11_gram48_left.bind (run row12138Orientation.signs 13 0xa3b8b0a860a8a387a086403187ba86ba43bab4a8a38784a6a083)) = box12138_11_gram49_run0 := by decide +kernel

private theorem box12138_11_gram49_run : box12138_11_gram48_left.bind (run row12138Orientation.signs 13 0xa3b8b0a860a8a387a086403187ba86ba43bab4a8a38784a6a083) = box12138_11_gram49_run0 :=
  box12138_11_gram49_run0_eq

private def box12138_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram49_run0 0 0 8 11 (-50721612150727) false).map Grid.toRows)
private def box12138_11_gram49_left : Option (Grid 12) := box12138_11_gram49_leftRows.map Grid.ofRows
private theorem box12138_11_gram49_left_eq : splitChild? row12138Orientation.signs box12138_11_gram49_run0 0 0 8 11 (-50721612150727) false = box12138_11_gram49_left := by decide +kernel

private def box12138_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram49_run0 0 0 8 11 (-50721612150727) true).map Grid.toRows)
private def box12138_11_gram49_right : Option (Grid 12) := box12138_11_gram49_rightRows.map Grid.ofRows
private theorem box12138_11_gram49_right_eq : splitChild? row12138Orientation.signs box12138_11_gram49_run0 0 0 8 11 (-50721612150727) true = box12138_11_gram49_right := by decide +kernel

private def box12138_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram49_left.bind (run row12138Orientation.signs 3 0xb086b4a8b0a8))).map Grid.toRows)
private def box12138_11_gram50_run0 : Option (Grid 12) := box12138_11_gram50_run0Rows.map Grid.ofRows
private theorem box12138_11_gram50_run0_eq : (box12138_11_gram49_left.bind (run row12138Orientation.signs 3 0xb086b4a8b0a8)) = box12138_11_gram50_run0 := by decide +kernel

private theorem box12138_11_gram50_run : box12138_11_gram49_left.bind (run row12138Orientation.signs 3 0xb086b4a8b0a8) = box12138_11_gram50_run0 :=
  box12138_11_gram50_run0_eq

private def box12138_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram50_run0 0 0 8 10 (-61926785565966) false).map Grid.toRows)
private def box12138_11_gram50_left : Option (Grid 12) := box12138_11_gram50_leftRows.map Grid.ofRows
private theorem box12138_11_gram50_left_eq : splitChild? row12138Orientation.signs box12138_11_gram50_run0 0 0 8 10 (-61926785565966) false = box12138_11_gram50_left := by decide +kernel

private def box12138_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_11_gram50_run0 0 0 8 10 (-61926785565966) true).map Grid.toRows)
private def box12138_11_gram50_right : Option (Grid 12) := box12138_11_gram50_rightRows.map Grid.ofRows
private theorem box12138_11_gram50_right_eq : splitChild? row12138Orientation.signs box12138_11_gram50_run0 0 0 8 10 (-61926785565966) true = box12138_11_gram50_right := by decide +kernel

private def box12138_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram50_left.bind (run row12138Orientation.signs 32 0x4097709690b56095908580b490a470a450a4b084a07450b34031b480431043ba96b840b865a853a8a38784a654a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6))).map Grid.toRows)
private def box12138_11_gram51_run0 : Option (Grid 12) := box12138_11_gram51_run0Rows.map Grid.ofRows
private theorem box12138_11_gram51_run0_eq : (box12138_11_gram50_left.bind (run row12138Orientation.signs 32 0x4097709690b56095908580b490a470a450a4b084a07450b34031b480431043ba96b840b865a853a8a38784a654a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6)) = box12138_11_gram51_run0 := by decide +kernel

private def box12138_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram51_run0.bind (run row12138Orientation.signs 6 0x4097709690b56095908580b4))).map Grid.toRows)
private def box12138_11_gram51_run32 : Option (Grid 12) := box12138_11_gram51_run32Rows.map Grid.ofRows
private theorem box12138_11_gram51_run32_eq : (box12138_11_gram51_run0.bind (run row12138Orientation.signs 6 0x4097709690b56095908580b4)) = box12138_11_gram51_run32 := by decide +kernel

private theorem box12138_11_gram51_run : box12138_11_gram50_left.bind (run row12138Orientation.signs 38 0x4097709690b56095908580b490a470a450a4b084a07450b34031b480431043ba96b840b865a853a8a38784a654a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6) = box12138_11_gram51_run32 :=
  run_from_eq row12138Orientation.signs 32 6 0x4097709690b56095908580b490a470a450a4b084a07450b34031b480431043ba96b840b865a853a8a38784a654a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6 box12138_11_gram51_run0_eq (box12138_11_gram51_run32_eq)

def box12138_11_gram51 : Tree 12 := .close 38 0x4097709690b56095908580b490a470a450a4b084a07450b34031b480431043ba96b840b865a853a8a38784a654a6b086b08470834031431087ba86ba43baa9b895b840b8b5a865a8b4a884a6
private theorem box12138_11_gram51_checked : box12138_11_gram51.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram50_left = true :=
  Tree.checkToFrom_close_eq box12138_11_gram51_run (by decide +kernel)

private def box12138_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram50_right.bind (run row12138Orientation.signs 16 0x431043baa38787a640864031b480431087ba86ba43baa3b840b884a6b08686a5))).map Grid.toRows)
private def box12138_11_gram52_run0 : Option (Grid 12) := box12138_11_gram52_run0Rows.map Grid.ofRows
private theorem box12138_11_gram52_run0_eq : (box12138_11_gram50_right.bind (run row12138Orientation.signs 16 0x431043baa38787a640864031b480431087ba86ba43baa3b840b884a6b08686a5)) = box12138_11_gram52_run0 := by decide +kernel

private theorem box12138_11_gram52_run : box12138_11_gram50_right.bind (run row12138Orientation.signs 16 0x431043baa38787a640864031b480431087ba86ba43baa3b840b884a6b08686a5) = box12138_11_gram52_run0 :=
  box12138_11_gram52_run0_eq

def box12138_11_gram52 : Tree 12 := .close 16 0x431043baa38787a640864031b480431087ba86ba43baa3b840b884a6b08686a5
private theorem box12138_11_gram52_checked : box12138_11_gram52.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram52_run (by decide +kernel)

def box12138_11_gram50 : Tree 12 := .split 3 0xb086b4a8b0a8 8 10 (-61926785565966) box12138_11_gram51 box12138_11_gram52
private theorem box12138_11_gram50_checked : box12138_11_gram50.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram49_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram50_run box12138_11_gram50_left_eq box12138_11_gram50_right_eq box12138_11_gram51_checked box12138_11_gram52_checked

private def box12138_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram49_right.bind (run row12138Orientation.signs 9 0x431043ba40864031b48086ba43baa3b8b086))).map Grid.toRows)
private def box12138_11_gram53_run0 : Option (Grid 12) := box12138_11_gram53_run0Rows.map Grid.ofRows
private theorem box12138_11_gram53_run0_eq : (box12138_11_gram49_right.bind (run row12138Orientation.signs 9 0x431043ba40864031b48086ba43baa3b8b086)) = box12138_11_gram53_run0 := by decide +kernel

private theorem box12138_11_gram53_run : box12138_11_gram49_right.bind (run row12138Orientation.signs 9 0x431043ba40864031b48086ba43baa3b8b086) = box12138_11_gram53_run0 :=
  box12138_11_gram53_run0_eq

def box12138_11_gram53 : Tree 12 := .close 9 0x431043ba40864031b48086ba43baa3b8b086
private theorem box12138_11_gram53_checked : box12138_11_gram53.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram53_run (by decide +kernel)

def box12138_11_gram49 : Tree 12 := .split 13 0xa3b8b0a860a8a387a086403187ba86ba43bab4a8a38784a6a083 8 11 (-50721612150727) box12138_11_gram50 box12138_11_gram53
private theorem box12138_11_gram49_checked : box12138_11_gram49.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box12138_11_gram49_run box12138_11_gram49_left_eq box12138_11_gram49_right_eq box12138_11_gram50_checked box12138_11_gram53_checked

private def box12138_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_11_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5))).map Grid.toRows)
private def box12138_11_gram54_run0 : Option (Grid 12) := box12138_11_gram54_run0Rows.map Grid.ofRows
private theorem box12138_11_gram54_run0_eq : (box12138_11_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5)) = box12138_11_gram54_run0 := by decide +kernel

private theorem box12138_11_gram54_run : box12138_11_gram48_right.bind (run row12138Orientation.signs 3 0xa6b8b8a686a5) = box12138_11_gram54_run0 :=
  box12138_11_gram54_run0_eq

def box12138_11_gram54 : Tree 12 := .close 3 0xa6b8b8a686a5
private theorem box12138_11_gram54_checked : box12138_11_gram54.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box12138_11_gram54_run (by decide +kernel)

def box12138_11_gram48 : Tree 12 := .split 2 0x86a787ba 8 10 (-51243314361845) box12138_11_gram49 box12138_11_gram54
private theorem box12138_11_gram48_checked : box12138_11_gram48.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram48_run box12138_11_gram48_left_eq box12138_11_gram48_right_eq box12138_11_gram49_checked box12138_11_gram54_checked

def box12138_11_gram36 : Tree 12 := .split 2 0x86a5a085 8 11 (-71566852347852) box12138_11_gram37 box12138_11_gram48
private theorem box12138_11_gram36_checked : box12138_11_gram36.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram36_run box12138_11_gram36_left_eq box12138_11_gram36_right_eq box12138_11_gram37_checked box12138_11_gram48_checked

def box12138_11_gram14 : Tree 12 := .split 0 0x0 8 10 (-72610256770087) box12138_11_gram15 box12138_11_gram36
private theorem box12138_11_gram14_checked : box12138_11_gram14.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram14_run box12138_11_gram14_left_eq box12138_11_gram14_right_eq box12138_11_gram15_checked box12138_11_gram36_checked

def box12138_11_gram12 : Tree 12 := .split 0 0x0 8 11 (-113257332742101) box12138_11_gram13 box12138_11_gram14
private theorem box12138_11_gram12_checked : box12138_11_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_11_gram12_run box12138_11_gram12_left_eq box12138_11_gram12_right_eq box12138_11_gram13_checked box12138_11_gram14_checked

def box12138_11_gram0 : Tree 12 := .split 7 0x64a7649796b5a974b083b1734031 8 10 (-115344141586572) box12138_11_gram1 box12138_11_gram12
private theorem box12138_11_gram0_checked : box12138_11_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_11_start = true :=
  Tree.checkToFrom_split_eq box12138_11_gram0_run box12138_11_gram0_left_eq box12138_11_gram0_right_eq box12138_11_gram1_checked box12138_11_gram12_checked

def box12138_11 : CoherenceTree 12 := .box box12138_11_gram0

theorem box12138_11_checked : box12138_11.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box12138_11_gram0)
    box12138_11_start_eq box12138_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
