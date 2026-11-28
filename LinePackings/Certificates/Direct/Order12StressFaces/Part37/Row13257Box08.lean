module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13257_8_start : Option (Grid 12) := box13257_8_startRows.map Grid.ofRows
private theorem box13257_8_start_eq : (some (angleStart row13257Pattern row13257Cuts (207112806300908, 207482242207841))) = box13257_8_start := by decide +kernel

private def box13257_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_start.bind (run row13257Orientation.signs 3 0x86a597b461a4))).map Grid.toRows)
private def box13257_8_gram0_run0 : Option (Grid 12) := box13257_8_gram0_run0Rows.map Grid.ofRows
private theorem box13257_8_gram0_run0_eq : (box13257_8_start.bind (run row13257Orientation.signs 3 0x86a597b461a4)) = box13257_8_gram0_run0 := by decide +kernel

private theorem box13257_8_gram0_run : box13257_8_start.bind (run row13257Orientation.signs 3 0x86a597b461a4) = box13257_8_gram0_run0 :=
  box13257_8_gram0_run0_eq

private def box13257_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram0_run0 0 0 3 9 (115399824534877) false).map Grid.toRows)
private def box13257_8_gram0_left : Option (Grid 12) := box13257_8_gram0_leftRows.map Grid.ofRows
private theorem box13257_8_gram0_left_eq : splitChild? row13257Orientation.signs box13257_8_gram0_run0 0 0 3 9 (115399824534877) false = box13257_8_gram0_left := by decide +kernel

private def box13257_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram0_run0 0 0 3 9 (115399824534877) true).map Grid.toRows)
private def box13257_8_gram0_right : Option (Grid 12) := box13257_8_gram0_rightRows.map Grid.ofRows
private theorem box13257_8_gram0_right_eq : splitChild? row13257Orientation.signs box13257_8_gram0_run0 0 0 3 9 (115399824534877) true = box13257_8_gram0_right := by decide +kernel

private def box13257_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram0_left.bind (run row13257Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box13257_8_gram1_run0 : Option (Grid 12) := box13257_8_gram1_run0Rows.map Grid.ofRows
private theorem box13257_8_gram1_run0_eq : (box13257_8_gram0_left.bind (run row13257Orientation.signs 1 0x43b9)) = box13257_8_gram1_run0 := by decide +kernel

private theorem box13257_8_gram1_run : box13257_8_gram0_left.bind (run row13257Orientation.signs 1 0x43b9) = box13257_8_gram1_run0 :=
  box13257_8_gram1_run0_eq

private def box13257_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram1_run0 0 0 3 4 (97072002424449) false).map Grid.toRows)
private def box13257_8_gram1_left : Option (Grid 12) := box13257_8_gram1_leftRows.map Grid.ofRows
private theorem box13257_8_gram1_left_eq : splitChild? row13257Orientation.signs box13257_8_gram1_run0 0 0 3 4 (97072002424449) false = box13257_8_gram1_left := by decide +kernel

private def box13257_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram1_run0 0 0 3 4 (97072002424449) true).map Grid.toRows)
private def box13257_8_gram1_right : Option (Grid 12) := box13257_8_gram1_rightRows.map Grid.ofRows
private theorem box13257_8_gram1_right_eq : splitChild? row13257Orientation.signs box13257_8_gram1_run0 0 0 3 4 (97072002424449) true = box13257_8_gram1_right := by decide +kernel

private theorem box13257_8_gram2_run : box13257_8_gram1_left.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram1_left :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram1_left

private def box13257_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram1_left 0 0 3 9 (69358615698395) false).map Grid.toRows)
private def box13257_8_gram2_left : Option (Grid 12) := box13257_8_gram2_leftRows.map Grid.ofRows
private theorem box13257_8_gram2_left_eq : splitChild? row13257Orientation.signs box13257_8_gram1_left 0 0 3 9 (69358615698395) false = box13257_8_gram2_left := by decide +kernel

private def box13257_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram1_left 0 0 3 9 (69358615698395) true).map Grid.toRows)
private def box13257_8_gram2_right : Option (Grid 12) := box13257_8_gram2_rightRows.map Grid.ofRows
private theorem box13257_8_gram2_right_eq : splitChild? row13257Orientation.signs box13257_8_gram1_left 0 0 3 9 (69358615698395) true = box13257_8_gram2_right := by decide +kernel

private def box13257_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram2_left.bind (run row13257Orientation.signs 5 0x84a9a89484a9a8948493))).map Grid.toRows)
private def box13257_8_gram3_run0 : Option (Grid 12) := box13257_8_gram3_run0Rows.map Grid.ofRows
private theorem box13257_8_gram3_run0_eq : (box13257_8_gram2_left.bind (run row13257Orientation.signs 5 0x84a9a89484a9a8948493)) = box13257_8_gram3_run0 := by decide +kernel

private theorem box13257_8_gram3_run : box13257_8_gram2_left.bind (run row13257Orientation.signs 5 0x84a9a89484a9a8948493) = box13257_8_gram3_run0 :=
  box13257_8_gram3_run0_eq

private def box13257_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram3_run0 0 0 3 4 (60194704643181) false).map Grid.toRows)
private def box13257_8_gram3_left : Option (Grid 12) := box13257_8_gram3_leftRows.map Grid.ofRows
private theorem box13257_8_gram3_left_eq : splitChild? row13257Orientation.signs box13257_8_gram3_run0 0 0 3 4 (60194704643181) false = box13257_8_gram3_left := by decide +kernel

private def box13257_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram3_run0 0 0 3 4 (60194704643181) true).map Grid.toRows)
private def box13257_8_gram3_right : Option (Grid 12) := box13257_8_gram3_rightRows.map Grid.ofRows
private theorem box13257_8_gram3_right_eq : splitChild? row13257Orientation.signs box13257_8_gram3_run0 0 0 3 4 (60194704643181) true = box13257_8_gram3_right := by decide +kernel

private def box13257_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743))).map Grid.toRows)
private def box13257_8_gram4_run0 : Option (Grid 12) := box13257_8_gram4_run0Rows.map Grid.ofRows
private theorem box13257_8_gram4_run0_eq : (box13257_8_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743)) = box13257_8_gram4_run0 := by decide +kernel

private theorem box13257_8_gram4_run : box13257_8_gram3_left.bind (run row13257Orientation.signs 4 0x6394967463749743) = box13257_8_gram4_run0 :=
  box13257_8_gram4_run0_eq

def box13257_8_gram4 : Tree 12 := .close 4 0x6394967463749743
private theorem box13257_8_gram4_checked : box13257_8_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box13257_8_gram4_run (by decide +kernel)

private def box13257_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031))).map Grid.toRows)
private def box13257_8_gram5_run0 : Option (Grid 12) := box13257_8_gram5_run0Rows.map Grid.ofRows
private theorem box13257_8_gram5_run0_eq : (box13257_8_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031)) = box13257_8_gram5_run0 := by decide +kernel

private theorem box13257_8_gram5_run : box13257_8_gram3_right.bind (run row13257Orientation.signs 10 0x87608740864084a9a89460748493804370434031) = box13257_8_gram5_run0 :=
  box13257_8_gram5_run0_eq

def box13257_8_gram5 : Tree 12 := .close 10 0x87608740864084a9a89460748493804370434031
private theorem box13257_8_gram5_checked : box13257_8_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram5_run (by decide +kernel)

def box13257_8_gram3 : Tree 12 := .split 5 0x84a9a89484a9a8948493 3 4 (60194704643181) box13257_8_gram4 box13257_8_gram5
private theorem box13257_8_gram3_checked : box13257_8_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box13257_8_gram3_run box13257_8_gram3_left_eq box13257_8_gram3_right_eq box13257_8_gram4_checked box13257_8_gram5_checked

private theorem box13257_8_gram6_run : box13257_8_gram2_right.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram2_right :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram2_right

private def box13257_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram2_right 0 0 3 4 (60194704643181) false).map Grid.toRows)
private def box13257_8_gram6_left : Option (Grid 12) := box13257_8_gram6_leftRows.map Grid.ofRows
private theorem box13257_8_gram6_left_eq : splitChild? row13257Orientation.signs box13257_8_gram2_right 0 0 3 4 (60194704643181) false = box13257_8_gram6_left := by decide +kernel

private def box13257_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram2_right 0 0 3 4 (60194704643181) true).map Grid.toRows)
private def box13257_8_gram6_right : Option (Grid 12) := box13257_8_gram6_rightRows.map Grid.ofRows
private theorem box13257_8_gram6_right_eq : splitChild? row13257Orientation.signs box13257_8_gram2_right 0 0 3 4 (60194704643181) true = box13257_8_gram6_right := by decide +kernel

private def box13257_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram6_left.bind (run row13257Orientation.signs 11 0x97647493978387639743964386439741637484939143))).map Grid.toRows)
private def box13257_8_gram7_run0 : Option (Grid 12) := box13257_8_gram7_run0Rows.map Grid.ofRows
private theorem box13257_8_gram7_run0_eq : (box13257_8_gram6_left.bind (run row13257Orientation.signs 11 0x97647493978387639743964386439741637484939143)) = box13257_8_gram7_run0 := by decide +kernel

private theorem box13257_8_gram7_run : box13257_8_gram6_left.bind (run row13257Orientation.signs 11 0x97647493978387639743964386439741637484939143) = box13257_8_gram7_run0 :=
  box13257_8_gram7_run0_eq

def box13257_8_gram7 : Tree 12 := .close 11 0x97647493978387639743964386439741637484939143
private theorem box13257_8_gram7_checked : box13257_8_gram7.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box13257_8_gram7_run (by decide +kernel)

private def box13257_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram6_right.bind (run row13257Orientation.signs 9 0x648086708470874086406074849370434031))).map Grid.toRows)
private def box13257_8_gram8_run0 : Option (Grid 12) := box13257_8_gram8_run0Rows.map Grid.ofRows
private theorem box13257_8_gram8_run0_eq : (box13257_8_gram6_right.bind (run row13257Orientation.signs 9 0x648086708470874086406074849370434031)) = box13257_8_gram8_run0 := by decide +kernel

private theorem box13257_8_gram8_run : box13257_8_gram6_right.bind (run row13257Orientation.signs 9 0x648086708470874086406074849370434031) = box13257_8_gram8_run0 :=
  box13257_8_gram8_run0_eq

def box13257_8_gram8 : Tree 12 := .close 9 0x648086708470874086406074849370434031
private theorem box13257_8_gram8_checked : box13257_8_gram8.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram8_run (by decide +kernel)

def box13257_8_gram6 : Tree 12 := .split 0 0x0 3 4 (60194704643181) box13257_8_gram7 box13257_8_gram8
private theorem box13257_8_gram6_checked : box13257_8_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box13257_8_gram6_run box13257_8_gram6_left_eq box13257_8_gram6_right_eq box13257_8_gram7_checked box13257_8_gram8_checked

def box13257_8_gram2 : Tree 12 := .split 0 0x0 3 9 (69358615698395) box13257_8_gram3 box13257_8_gram6
private theorem box13257_8_gram2_checked : box13257_8_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box13257_8_gram2_run box13257_8_gram2_left_eq box13257_8_gram2_right_eq box13257_8_gram3_checked box13257_8_gram6_checked

private def box13257_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031))).map Grid.toRows)
private def box13257_8_gram9_run0 : Option (Grid 12) := box13257_8_gram9_run0Rows.map Grid.ofRows
private theorem box13257_8_gram9_run0_eq : (box13257_8_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031)) = box13257_8_gram9_run0 := by decide +kernel

private theorem box13257_8_gram9_run : box13257_8_gram1_right.bind (run row13257Orientation.signs 8 0x60747064704340314310403143104031) = box13257_8_gram9_run0 :=
  box13257_8_gram9_run0_eq

def box13257_8_gram9 : Tree 12 := .close 8 0x60747064704340314310403143104031
private theorem box13257_8_gram9_checked : box13257_8_gram9.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram9_run (by decide +kernel)

def box13257_8_gram1 : Tree 12 := .split 1 0x43b9 3 4 (97072002424449) box13257_8_gram2 box13257_8_gram9
private theorem box13257_8_gram1_checked : box13257_8_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_8_gram1_run box13257_8_gram1_left_eq box13257_8_gram1_right_eq box13257_8_gram2_checked box13257_8_gram9_checked

private theorem box13257_8_gram10_run : box13257_8_gram0_right.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram0_right :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram0_right

private def box13257_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram0_right 0 0 3 4 (114872357371953) false).map Grid.toRows)
private def box13257_8_gram10_left : Option (Grid 12) := box13257_8_gram10_leftRows.map Grid.ofRows
private theorem box13257_8_gram10_left_eq : splitChild? row13257Orientation.signs box13257_8_gram0_right 0 0 3 4 (114872357371953) false = box13257_8_gram10_left := by decide +kernel

private def box13257_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram0_right 0 0 3 4 (114872357371953) true).map Grid.toRows)
private def box13257_8_gram10_right : Option (Grid 12) := box13257_8_gram10_rightRows.map Grid.ofRows
private theorem box13257_8_gram10_right_eq : splitChild? row13257Orientation.signs box13257_8_gram0_right 0 0 3 4 (114872357371953) true = box13257_8_gram10_right := by decide +kernel

private theorem box13257_8_gram11_run : box13257_8_gram10_left.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram10_left :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram10_left

private def box13257_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram10_left 0 0 3 9 (161441033371359) false).map Grid.toRows)
private def box13257_8_gram11_left : Option (Grid 12) := box13257_8_gram11_leftRows.map Grid.ofRows
private theorem box13257_8_gram11_left_eq : splitChild? row13257Orientation.signs box13257_8_gram10_left 0 0 3 9 (161441033371359) false = box13257_8_gram11_left := by decide +kernel

private def box13257_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram10_left 0 0 3 9 (161441033371359) true).map Grid.toRows)
private def box13257_8_gram11_right : Option (Grid 12) := box13257_8_gram11_rightRows.map Grid.ofRows
private theorem box13257_8_gram11_right_eq : splitChild? row13257Orientation.signs box13257_8_gram10_left 0 0 3 9 (161441033371359) true = box13257_8_gram11_right := by decide +kernel

private theorem box13257_8_gram12_run : box13257_8_gram11_left.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram11_left :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram11_left

private def box13257_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram11_left 0 0 3 4 (69094882116933) false).map Grid.toRows)
private def box13257_8_gram12_left : Option (Grid 12) := box13257_8_gram12_leftRows.map Grid.ofRows
private theorem box13257_8_gram12_left_eq : splitChild? row13257Orientation.signs box13257_8_gram11_left 0 0 3 4 (69094882116933) false = box13257_8_gram12_left := by decide +kernel

private def box13257_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram11_left 0 0 3 4 (69094882116933) true).map Grid.toRows)
private def box13257_8_gram12_right : Option (Grid 12) := box13257_8_gram12_rightRows.map Grid.ofRows
private theorem box13257_8_gram12_right_eq : splitChild? row13257Orientation.signs box13257_8_gram11_left 0 0 3 4 (69094882116933) true = box13257_8_gram12_right := by decide +kernel

private def box13257_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram12_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_8_gram13_run0 : Option (Grid 12) := box13257_8_gram13_run0Rows.map Grid.ofRows
private theorem box13257_8_gram13_run0_eq : (box13257_8_gram12_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_8_gram13_run0 := by decide +kernel

private theorem box13257_8_gram13_run : box13257_8_gram12_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_8_gram13_run0 :=
  box13257_8_gram13_run0_eq

def box13257_8_gram13 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_8_gram13_checked : box13257_8_gram13.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box13257_8_gram13_run (by decide +kernel)

private def box13257_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram12_right.bind (run row13257Orientation.signs 21 0x6074706474834073874070a6a076a7947084608486748764978387408640a09484939043a04190414031))).map Grid.toRows)
private def box13257_8_gram14_run0 : Option (Grid 12) := box13257_8_gram14_run0Rows.map Grid.ofRows
private theorem box13257_8_gram14_run0_eq : (box13257_8_gram12_right.bind (run row13257Orientation.signs 21 0x6074706474834073874070a6a076a7947084608486748764978387408640a09484939043a04190414031)) = box13257_8_gram14_run0 := by decide +kernel

private theorem box13257_8_gram14_run : box13257_8_gram12_right.bind (run row13257Orientation.signs 21 0x6074706474834073874070a6a076a7947084608486748764978387408640a09484939043a04190414031) = box13257_8_gram14_run0 :=
  box13257_8_gram14_run0_eq

def box13257_8_gram14 : Tree 12 := .close 21 0x6074706474834073874070a6a076a7947084608486748764978387408640a09484939043a04190414031
private theorem box13257_8_gram14_checked : box13257_8_gram14.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram14_run (by decide +kernel)

def box13257_8_gram12 : Tree 12 := .split 0 0x0 3 4 (69094882116933) box13257_8_gram13 box13257_8_gram14
private theorem box13257_8_gram12_checked : box13257_8_gram12.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box13257_8_gram12_run box13257_8_gram12_left_eq box13257_8_gram12_right_eq box13257_8_gram13_checked box13257_8_gram14_checked

private theorem box13257_8_gram15_run : box13257_8_gram11_right.bind (run row13257Orientation.signs 0 0x0) = box13257_8_gram11_right :=
  run_from_zero row13257Orientation.signs 0 box13257_8_gram11_right

private def box13257_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram11_right 0 0 3 4 (69094882116933) false).map Grid.toRows)
private def box13257_8_gram15_left : Option (Grid 12) := box13257_8_gram15_leftRows.map Grid.ofRows
private theorem box13257_8_gram15_left_eq : splitChild? row13257Orientation.signs box13257_8_gram11_right 0 0 3 4 (69094882116933) false = box13257_8_gram15_left := by decide +kernel

private def box13257_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_8_gram11_right 0 0 3 4 (69094882116933) true).map Grid.toRows)
private def box13257_8_gram15_right : Option (Grid 12) := box13257_8_gram15_rightRows.map Grid.ofRows
private theorem box13257_8_gram15_right_eq : splitChild? row13257Orientation.signs box13257_8_gram11_right 0 0 3 4 (69094882116933) true = box13257_8_gram15_right := by decide +kernel

private def box13257_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143))).map Grid.toRows)
private def box13257_8_gram16_run0 : Option (Grid 12) := box13257_8_gram16_run0Rows.map Grid.ofRows
private theorem box13257_8_gram16_run0_eq : (box13257_8_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143)) = box13257_8_gram16_run0 := by decide +kernel

private theorem box13257_8_gram16_run : box13257_8_gram15_left.bind (run row13257Orientation.signs 7 0x6194967461746173974163749143) = box13257_8_gram16_run0 :=
  box13257_8_gram16_run0_eq

def box13257_8_gram16 : Tree 12 := .close 7 0x6194967461746173974163749143
private theorem box13257_8_gram16_checked : box13257_8_gram16.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box13257_8_gram16_run (by decide +kernel)

private def box13257_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031))).map Grid.toRows)
private def box13257_8_gram17_run0 : Option (Grid 12) := box13257_8_gram17_run0Rows.map Grid.ofRows
private theorem box13257_8_gram17_run0_eq : (box13257_8_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031)) = box13257_8_gram17_run0 := by decide +kernel

private theorem box13257_8_gram17_run : box13257_8_gram15_right.bind (run row13257Orientation.signs 11 0x40766074706470846084867487648740864084934031) = box13257_8_gram17_run0 :=
  box13257_8_gram17_run0_eq

def box13257_8_gram17 : Tree 12 := .close 11 0x40766074706470846084867487648740864084934031
private theorem box13257_8_gram17_checked : box13257_8_gram17.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram17_run (by decide +kernel)

def box13257_8_gram15 : Tree 12 := .split 0 0x0 3 4 (69094882116933) box13257_8_gram16 box13257_8_gram17
private theorem box13257_8_gram15_checked : box13257_8_gram15.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box13257_8_gram15_run box13257_8_gram15_left_eq box13257_8_gram15_right_eq box13257_8_gram16_checked box13257_8_gram17_checked

def box13257_8_gram11 : Tree 12 := .split 0 0x0 3 9 (161441033371359) box13257_8_gram12 box13257_8_gram15
private theorem box13257_8_gram11_checked : box13257_8_gram11.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box13257_8_gram11_run box13257_8_gram11_left_eq box13257_8_gram11_right_eq box13257_8_gram12_checked box13257_8_gram15_checked

private def box13257_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_8_gram10_right.bind (run row13257Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13257_8_gram18_run0 : Option (Grid 12) := box13257_8_gram18_run0Rows.map Grid.ofRows
private theorem box13257_8_gram18_run0_eq : (box13257_8_gram10_right.bind (run row13257Orientation.signs 1 0x3041)) = box13257_8_gram18_run0 := by decide +kernel

private theorem box13257_8_gram18_run : box13257_8_gram10_right.bind (run row13257Orientation.signs 1 0x3041) = box13257_8_gram18_run0 :=
  box13257_8_gram18_run0_eq

def box13257_8_gram18 : Tree 12 := .close 1 0x3041
private theorem box13257_8_gram18_checked : box13257_8_gram18.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box13257_8_gram18_run (by decide +kernel)

def box13257_8_gram10 : Tree 12 := .split 0 0x0 3 4 (114872357371953) box13257_8_gram11 box13257_8_gram18
private theorem box13257_8_gram10_checked : box13257_8_gram10.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box13257_8_gram10_run box13257_8_gram10_left_eq box13257_8_gram10_right_eq box13257_8_gram11_checked box13257_8_gram18_checked

def box13257_8_gram0 : Tree 12 := .split 3 0x86a597b461a4 3 9 (115399824534877) box13257_8_gram1 box13257_8_gram10
private theorem box13257_8_gram0_checked : box13257_8_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_8_start = true :=
  Tree.checkToFrom_split_eq box13257_8_gram0_run box13257_8_gram0_left_eq box13257_8_gram0_right_eq box13257_8_gram1_checked box13257_8_gram10_checked

def box13257_8 : CoherenceTree 12 := .box box13257_8_gram0

theorem box13257_8_checked : box13257_8.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13257_8_gram0)
    box13257_8_start_eq box13257_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
