module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27074_15_start : Option (Grid 12) := box27074_15_startRows.map Grid.ofRows
private theorem box27074_15_start_eq : (some (angleStart row27074Pattern row27074Cuts (209329421742506, 209698857649439))) = box27074_15_start := by decide +kernel

private def box27074_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_start.bind (run row27074Orientation.signs 9 0xa253321021505021a573a043705254919041))).map Grid.toRows)
private def box27074_15_gram0_run0 : Option (Grid 12) := box27074_15_gram0_run0Rows.map Grid.ofRows
private theorem box27074_15_gram0_run0_eq : (box27074_15_start.bind (run row27074Orientation.signs 9 0xa253321021505021a573a043705254919041)) = box27074_15_gram0_run0 := by decide +kernel

private theorem box27074_15_gram0_run : box27074_15_start.bind (run row27074Orientation.signs 9 0xa253321021505021a573a043705254919041) = box27074_15_gram0_run0 :=
  box27074_15_gram0_run0_eq

private def box27074_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_run0 0 0 4 7 (-119787614801521) false).map Grid.toRows)
private def box27074_15_gram0_left : Option (Grid 12) := box27074_15_gram0_leftRows.map Grid.ofRows
private theorem box27074_15_gram0_left_eq : splitChild? row27074Orientation.signs box27074_15_gram0_run0 0 0 4 7 (-119787614801521) false = box27074_15_gram0_left := by decide +kernel

private def box27074_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_run0 0 0 4 7 (-119787614801521) true).map Grid.toRows)
private def box27074_15_gram0_right : Option (Grid 12) := box27074_15_gram0_rightRows.map Grid.ofRows
private theorem box27074_15_gram0_right_eq : splitChild? row27074Orientation.signs box27074_15_gram0_run0 0 0 4 7 (-119787614801521) true = box27074_15_gram0_right := by decide +kernel

private theorem box27074_15_gram1_run : box27074_15_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram0_left

private def box27074_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_left 0 0 0 7 (113967486704656) false).map Grid.toRows)
private def box27074_15_gram1_left : Option (Grid 12) := box27074_15_gram1_leftRows.map Grid.ofRows
private theorem box27074_15_gram1_left_eq : splitChild? row27074Orientation.signs box27074_15_gram0_left 0 0 0 7 (113967486704656) false = box27074_15_gram1_left := by decide +kernel

private def box27074_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_left 0 0 0 7 (113967486704656) true).map Grid.toRows)
private def box27074_15_gram1_right : Option (Grid 12) := box27074_15_gram1_rightRows.map Grid.ofRows
private theorem box27074_15_gram1_right_eq : splitChild? row27074Orientation.signs box27074_15_gram0_left 0 0 0 7 (113967486704656) true = box27074_15_gram1_right := by decide +kernel

private def box27074_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram1_left.bind (run row27074Orientation.signs 1 0x7130))).map Grid.toRows)
private def box27074_15_gram2_run0 : Option (Grid 12) := box27074_15_gram2_run0Rows.map Grid.ofRows
private theorem box27074_15_gram2_run0_eq : (box27074_15_gram1_left.bind (run row27074Orientation.signs 1 0x7130)) = box27074_15_gram2_run0 := by decide +kernel

private theorem box27074_15_gram2_run : box27074_15_gram1_left.bind (run row27074Orientation.signs 1 0x7130) = box27074_15_gram2_run0 :=
  box27074_15_gram2_run0_eq

private def box27074_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram2_run0 0 0 4 7 (-162690421224260) false).map Grid.toRows)
private def box27074_15_gram2_left : Option (Grid 12) := box27074_15_gram2_leftRows.map Grid.ofRows
private theorem box27074_15_gram2_left_eq : splitChild? row27074Orientation.signs box27074_15_gram2_run0 0 0 4 7 (-162690421224260) false = box27074_15_gram2_left := by decide +kernel

private def box27074_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram2_run0 0 0 4 7 (-162690421224260) true).map Grid.toRows)
private def box27074_15_gram2_right : Option (Grid 12) := box27074_15_gram2_rightRows.map Grid.ofRows
private theorem box27074_15_gram2_right_eq : splitChild? row27074Orientation.signs box27074_15_gram2_run0 0 0 4 7 (-162690421224260) true = box27074_15_gram2_right := by decide +kernel

private def box27074_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram2_left.bind (run row27074Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27074_15_gram3_run0 : Option (Grid 12) := box27074_15_gram3_run0Rows.map Grid.ofRows
private theorem box27074_15_gram3_run0_eq : (box27074_15_gram2_left.bind (run row27074Orientation.signs 1 0x7043)) = box27074_15_gram3_run0 := by decide +kernel

private theorem box27074_15_gram3_run : box27074_15_gram2_left.bind (run row27074Orientation.signs 1 0x7043) = box27074_15_gram3_run0 :=
  box27074_15_gram3_run0_eq

def box27074_15_gram3 : Tree 12 := .close 1 0x7043
private theorem box27074_15_gram3_checked : box27074_15_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram3_run (by decide +kernel)

private def box27074_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174))).map Grid.toRows)
private def box27074_15_gram4_run0 : Option (Grid 12) := box27074_15_gram4_run0Rows.map Grid.ofRows
private theorem box27074_15_gram4_run0_eq : (box27074_15_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174)) = box27074_15_gram4_run0 := by decide +kernel

private theorem box27074_15_gram4_run : box27074_15_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174) = box27074_15_gram4_run0 :=
  box27074_15_gram4_run0_eq

private def box27074_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram4_run0 0 0 0 7 (71921929329129) false).map Grid.toRows)
private def box27074_15_gram4_left : Option (Grid 12) := box27074_15_gram4_leftRows.map Grid.ofRows
private theorem box27074_15_gram4_left_eq : splitChild? row27074Orientation.signs box27074_15_gram4_run0 0 0 0 7 (71921929329129) false = box27074_15_gram4_left := by decide +kernel

private def box27074_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram4_run0 0 0 0 7 (71921929329129) true).map Grid.toRows)
private def box27074_15_gram4_right : Option (Grid 12) := box27074_15_gram4_rightRows.map Grid.ofRows
private theorem box27074_15_gram4_right_eq : splitChild? row27074Orientation.signs box27074_15_gram4_run0 0 0 0 7 (71921929329129) true = box27074_15_gram4_right := by decide +kernel

private def box27074_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram4_left.bind (run row27074Orientation.signs 7 0x324032104231213042a732a77340))).map Grid.toRows)
private def box27074_15_gram5_run0 : Option (Grid 12) := box27074_15_gram5_run0Rows.map Grid.ofRows
private theorem box27074_15_gram5_run0_eq : (box27074_15_gram4_left.bind (run row27074Orientation.signs 7 0x324032104231213042a732a77340)) = box27074_15_gram5_run0 := by decide +kernel

private theorem box27074_15_gram5_run : box27074_15_gram4_left.bind (run row27074Orientation.signs 7 0x324032104231213042a732a77340) = box27074_15_gram5_run0 :=
  box27074_15_gram5_run0_eq

def box27074_15_gram5 : Tree 12 := .close 7 0x324032104231213042a732a77340
private theorem box27074_15_gram5_checked : box27074_15_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram5_run (by decide +kernel)

private def box27074_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_15_gram6_run0 : Option (Grid 12) := box27074_15_gram6_run0Rows.map Grid.ofRows
private theorem box27074_15_gram6_run0_eq : (box27074_15_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_15_gram6_run0 := by decide +kernel

private theorem box27074_15_gram6_run : box27074_15_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_15_gram6_run0 :=
  box27074_15_gram6_run0_eq

def box27074_15_gram6 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_15_gram6_checked : box27074_15_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram6_run (by decide +kernel)

def box27074_15_gram4 : Tree 12 := .split 2 0xa031a174 0 7 (71921929329129) box27074_15_gram5 box27074_15_gram6
private theorem box27074_15_gram4_checked : box27074_15_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram4_run box27074_15_gram4_left_eq box27074_15_gram4_right_eq box27074_15_gram5_checked box27074_15_gram6_checked

def box27074_15_gram2 : Tree 12 := .split 1 0x7130 4 7 (-162690421224260) box27074_15_gram3 box27074_15_gram4
private theorem box27074_15_gram2_checked : box27074_15_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram2_run box27074_15_gram2_left_eq box27074_15_gram2_right_eq box27074_15_gram3_checked box27074_15_gram4_checked

private def box27074_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_15_gram7_run0 : Option (Grid 12) := box27074_15_gram7_run0Rows.map Grid.ofRows
private theorem box27074_15_gram7_run0_eq : (box27074_15_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_15_gram7_run0 := by decide +kernel

private theorem box27074_15_gram7_run : box27074_15_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_15_gram7_run0 :=
  box27074_15_gram7_run0_eq

private def box27074_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram7_run0 0 0 4 7 (-164743236225480) false).map Grid.toRows)
private def box27074_15_gram7_left : Option (Grid 12) := box27074_15_gram7_leftRows.map Grid.ofRows
private theorem box27074_15_gram7_left_eq : splitChild? row27074Orientation.signs box27074_15_gram7_run0 0 0 4 7 (-164743236225480) false = box27074_15_gram7_left := by decide +kernel

private def box27074_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram7_run0 0 0 4 7 (-164743236225480) true).map Grid.toRows)
private def box27074_15_gram7_right : Option (Grid 12) := box27074_15_gram7_rightRows.map Grid.ofRows
private theorem box27074_15_gram7_right_eq : splitChild? row27074Orientation.signs box27074_15_gram7_run0 0 0 4 7 (-164743236225480) true = box27074_15_gram7_right := by decide +kernel

private def box27074_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram7_left.bind (run row27074Orientation.signs 1 0x8074))).map Grid.toRows)
private def box27074_15_gram8_run0 : Option (Grid 12) := box27074_15_gram8_run0Rows.map Grid.ofRows
private theorem box27074_15_gram8_run0_eq : (box27074_15_gram7_left.bind (run row27074Orientation.signs 1 0x8074)) = box27074_15_gram8_run0 := by decide +kernel

private theorem box27074_15_gram8_run : box27074_15_gram7_left.bind (run row27074Orientation.signs 1 0x8074) = box27074_15_gram8_run0 :=
  box27074_15_gram8_run0_eq

def box27074_15_gram8 : Tree 12 := .close 1 0x8074
private theorem box27074_15_gram8_checked : box27074_15_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram8_run (by decide +kernel)

private def box27074_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a941a03142a7a1747140))).map Grid.toRows)
private def box27074_15_gram9_run0 : Option (Grid 12) := box27074_15_gram9_run0Rows.map Grid.ofRows
private theorem box27074_15_gram9_run0_eq : (box27074_15_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a941a03142a7a1747140)) = box27074_15_gram9_run0 := by decide +kernel

private theorem box27074_15_gram9_run : box27074_15_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a941a03142a7a1747140) = box27074_15_gram9_run0 :=
  box27074_15_gram9_run0_eq

private def box27074_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram9_run0 0 0 0 7 (156013044080183) false).map Grid.toRows)
private def box27074_15_gram9_left : Option (Grid 12) := box27074_15_gram9_leftRows.map Grid.ofRows
private theorem box27074_15_gram9_left_eq : splitChild? row27074Orientation.signs box27074_15_gram9_run0 0 0 0 7 (156013044080183) false = box27074_15_gram9_left := by decide +kernel

private def box27074_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram9_run0 0 0 0 7 (156013044080183) true).map Grid.toRows)
private def box27074_15_gram9_right : Option (Grid 12) := box27074_15_gram9_rightRows.map Grid.ofRows
private theorem box27074_15_gram9_right_eq : splitChild? row27074Orientation.signs box27074_15_gram9_run0 0 0 0 7 (156013044080183) true = box27074_15_gram9_right := by decide +kernel

private def box27074_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram9_left.bind (run row27074Orientation.signs 3 0xa140a130a072))).map Grid.toRows)
private def box27074_15_gram10_run0 : Option (Grid 12) := box27074_15_gram10_run0Rows.map Grid.ofRows
private theorem box27074_15_gram10_run0_eq : (box27074_15_gram9_left.bind (run row27074Orientation.signs 3 0xa140a130a072)) = box27074_15_gram10_run0 := by decide +kernel

private theorem box27074_15_gram10_run : box27074_15_gram9_left.bind (run row27074Orientation.signs 3 0xa140a130a072) = box27074_15_gram10_run0 :=
  box27074_15_gram10_run0_eq

def box27074_15_gram10 : Tree 12 := .close 3 0xa140a130a072
private theorem box27074_15_gram10_checked : box27074_15_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram10_run (by decide +kernel)

private def box27074_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a2967095907597a49054a2535042a9719751954153415041423154703270974073407140))).map Grid.toRows)
private def box27074_15_gram11_run0 : Option (Grid 12) := box27074_15_gram11_run0Rows.map Grid.ofRows
private theorem box27074_15_gram11_run0_eq : (box27074_15_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a2967095907597a49054a2535042a9719751954153415041423154703270974073407140)) = box27074_15_gram11_run0 := by decide +kernel

private theorem box27074_15_gram11_run : box27074_15_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a2967095907597a49054a2535042a9719751954153415041423154703270974073407140) = box27074_15_gram11_run0 :=
  box27074_15_gram11_run0_eq

def box27074_15_gram11 : Tree 12 := .close 20 0x209792a6a2967095907597a49054a2535042a9719751954153415041423154703270974073407140
private theorem box27074_15_gram11_checked : box27074_15_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram11_run (by decide +kernel)

def box27074_15_gram9 : Tree 12 := .split 7 0x429797a4a941a03142a7a1747140 0 7 (156013044080183) box27074_15_gram10 box27074_15_gram11
private theorem box27074_15_gram9_checked : box27074_15_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram9_run box27074_15_gram9_left_eq box27074_15_gram9_right_eq box27074_15_gram10_checked box27074_15_gram11_checked

def box27074_15_gram7 : Tree 12 := .split 1 0x9740 4 7 (-164743236225480) box27074_15_gram8 box27074_15_gram9
private theorem box27074_15_gram7_checked : box27074_15_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram7_run box27074_15_gram7_left_eq box27074_15_gram7_right_eq box27074_15_gram8_checked box27074_15_gram9_checked

def box27074_15_gram1 : Tree 12 := .split 0 0x0 0 7 (113967486704656) box27074_15_gram2 box27074_15_gram7
private theorem box27074_15_gram1_checked : box27074_15_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram1_run box27074_15_gram1_left_eq box27074_15_gram1_right_eq box27074_15_gram2_checked box27074_15_gram7_checked

private theorem box27074_15_gram12_run : box27074_15_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram0_right

private def box27074_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_right 0 0 0 7 (108318191478389) false).map Grid.toRows)
private def box27074_15_gram12_left : Option (Grid 12) := box27074_15_gram12_leftRows.map Grid.ofRows
private theorem box27074_15_gram12_left_eq : splitChild? row27074Orientation.signs box27074_15_gram0_right 0 0 0 7 (108318191478389) false = box27074_15_gram12_left := by decide +kernel

private def box27074_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram0_right 0 0 0 7 (108318191478389) true).map Grid.toRows)
private def box27074_15_gram12_right : Option (Grid 12) := box27074_15_gram12_rightRows.map Grid.ofRows
private theorem box27074_15_gram12_right_eq : splitChild? row27074Orientation.signs box27074_15_gram0_right 0 0 0 7 (108318191478389) true = box27074_15_gram12_right := by decide +kernel

private theorem box27074_15_gram13_run : box27074_15_gram12_left.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram12_left :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram12_left

private def box27074_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram12_left 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27074_15_gram13_left : Option (Grid 12) := box27074_15_gram13_leftRows.map Grid.ofRows
private theorem box27074_15_gram13_left_eq : splitChild? row27074Orientation.signs box27074_15_gram12_left 0 0 4 7 (-74831993377562) false = box27074_15_gram13_left := by decide +kernel

private def box27074_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram12_left 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27074_15_gram13_right : Option (Grid 12) := box27074_15_gram13_rightRows.map Grid.ofRows
private theorem box27074_15_gram13_right_eq : splitChild? row27074Orientation.signs box27074_15_gram12_left 0 0 4 7 (-74831993377562) true = box27074_15_gram13_right := by decide +kernel

private theorem box27074_15_gram14_run : box27074_15_gram13_left.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram13_left :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram13_left

private def box27074_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram13_left 0 0 0 7 (69097281715995) false).map Grid.toRows)
private def box27074_15_gram14_left : Option (Grid 12) := box27074_15_gram14_leftRows.map Grid.ofRows
private theorem box27074_15_gram14_left_eq : splitChild? row27074Orientation.signs box27074_15_gram13_left 0 0 0 7 (69097281715995) false = box27074_15_gram14_left := by decide +kernel

private def box27074_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram13_left 0 0 0 7 (69097281715995) true).map Grid.toRows)
private def box27074_15_gram14_right : Option (Grid 12) := box27074_15_gram14_rightRows.map Grid.ofRows
private theorem box27074_15_gram14_right_eq : splitChild? row27074Orientation.signs box27074_15_gram13_left 0 0 0 7 (69097281715995) true = box27074_15_gram14_right := by decide +kernel

private def box27074_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram14_left.bind (run row27074Orientation.signs 10 0x3210324021404230321042a74231213042703270))).map Grid.toRows)
private def box27074_15_gram15_run0 : Option (Grid 12) := box27074_15_gram15_run0Rows.map Grid.ofRows
private theorem box27074_15_gram15_run0_eq : (box27074_15_gram14_left.bind (run row27074Orientation.signs 10 0x3210324021404230321042a74231213042703270)) = box27074_15_gram15_run0 := by decide +kernel

private theorem box27074_15_gram15_run : box27074_15_gram14_left.bind (run row27074Orientation.signs 10 0x3210324021404230321042a74231213042703270) = box27074_15_gram15_run0 :=
  box27074_15_gram15_run0_eq

def box27074_15_gram15 : Tree 12 := .close 10 0x3210324021404230321042a74231213042703270
private theorem box27074_15_gram15_checked : box27074_15_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram15_run (by decide +kernel)

private def box27074_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram14_right.bind (run row27074Orientation.signs 5 0xa074a07274a070a4a072))).map Grid.toRows)
private def box27074_15_gram16_run0 : Option (Grid 12) := box27074_15_gram16_run0Rows.map Grid.ofRows
private theorem box27074_15_gram16_run0_eq : (box27074_15_gram14_right.bind (run row27074Orientation.signs 5 0xa074a07274a070a4a072)) = box27074_15_gram16_run0 := by decide +kernel

private theorem box27074_15_gram16_run : box27074_15_gram14_right.bind (run row27074Orientation.signs 5 0xa074a07274a070a4a072) = box27074_15_gram16_run0 :=
  box27074_15_gram16_run0_eq

def box27074_15_gram16 : Tree 12 := .close 5 0xa074a07274a070a4a072
private theorem box27074_15_gram16_checked : box27074_15_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram16_run (by decide +kernel)

def box27074_15_gram14 : Tree 12 := .split 0 0x0 0 7 (69097281715995) box27074_15_gram15 box27074_15_gram16
private theorem box27074_15_gram14_checked : box27074_15_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram14_run box27074_15_gram14_left_eq box27074_15_gram14_right_eq box27074_15_gram15_checked box27074_15_gram16_checked

private theorem box27074_15_gram17_run : box27074_15_gram13_right.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram13_right :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram13_right

private def box27074_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram13_right 0 0 0 7 (69097281715995) false).map Grid.toRows)
private def box27074_15_gram17_left : Option (Grid 12) := box27074_15_gram17_leftRows.map Grid.ofRows
private theorem box27074_15_gram17_left_eq : splitChild? row27074Orientation.signs box27074_15_gram13_right 0 0 0 7 (69097281715995) false = box27074_15_gram17_left := by decide +kernel

private def box27074_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram13_right 0 0 0 7 (69097281715995) true).map Grid.toRows)
private def box27074_15_gram17_right : Option (Grid 12) := box27074_15_gram17_rightRows.map Grid.ofRows
private theorem box27074_15_gram17_right_eq : splitChild? row27074Orientation.signs box27074_15_gram13_right 0 0 0 7 (69097281715995) true = box27074_15_gram17_right := by decide +kernel

private def box27074_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram17_left.bind (run row27074Orientation.signs 20 0x54707450541050745473547174215421532150214230713021307320321021304231427032707340))).map Grid.toRows)
private def box27074_15_gram18_run0 : Option (Grid 12) := box27074_15_gram18_run0Rows.map Grid.ofRows
private theorem box27074_15_gram18_run0_eq : (box27074_15_gram17_left.bind (run row27074Orientation.signs 20 0x54707450541050745473547174215421532150214230713021307320321021304231427032707340)) = box27074_15_gram18_run0 := by decide +kernel

private theorem box27074_15_gram18_run : box27074_15_gram17_left.bind (run row27074Orientation.signs 20 0x54707450541050745473547174215421532150214230713021307320321021304231427032707340) = box27074_15_gram18_run0 :=
  box27074_15_gram18_run0_eq

def box27074_15_gram18 : Tree 12 := .close 20 0x54707450541050745473547174215421532150214230713021307320321021304231427032707340
private theorem box27074_15_gram18_checked : box27074_15_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram18_run (by decide +kernel)

private def box27074_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram17_right.bind (run row27074Orientation.signs 9 0x42313210a25342302130a573807332707340))).map Grid.toRows)
private def box27074_15_gram19_run0 : Option (Grid 12) := box27074_15_gram19_run0Rows.map Grid.ofRows
private theorem box27074_15_gram19_run0_eq : (box27074_15_gram17_right.bind (run row27074Orientation.signs 9 0x42313210a25342302130a573807332707340)) = box27074_15_gram19_run0 := by decide +kernel

private theorem box27074_15_gram19_run : box27074_15_gram17_right.bind (run row27074Orientation.signs 9 0x42313210a25342302130a573807332707340) = box27074_15_gram19_run0 :=
  box27074_15_gram19_run0_eq

private def box27074_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram19_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27074_15_gram19_left : Option (Grid 12) := box27074_15_gram19_leftRows.map Grid.ofRows
private theorem box27074_15_gram19_left_eq : splitChild? row27074Orientation.signs box27074_15_gram19_run0 0 0 4 7 (-52354182665582) false = box27074_15_gram19_left := by decide +kernel

private def box27074_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram19_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27074_15_gram19_right : Option (Grid 12) := box27074_15_gram19_rightRows.map Grid.ofRows
private theorem box27074_15_gram19_right_eq : splitChild? row27074Orientation.signs box27074_15_gram19_run0 0 0 4 7 (-52354182665582) true = box27074_15_gram19_right := by decide +kernel

private def box27074_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7))).map Grid.toRows)
private def box27074_15_gram20_run0 : Option (Grid 12) := box27074_15_gram20_run0Rows.map Grid.ofRows
private theorem box27074_15_gram20_run0_eq : (box27074_15_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7)) = box27074_15_gram20_run0 := by decide +kernel

private theorem box27074_15_gram20_run : box27074_15_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7) = box27074_15_gram20_run0 :=
  box27074_15_gram20_run0_eq

def box27074_15_gram20 : Tree 12 := .close 2 0x742042a7
private theorem box27074_15_gram20_checked : box27074_15_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram20_run (by decide +kernel)

private def box27074_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram19_right.bind (run row27074Orientation.signs 24 0x3210a2538043847021303210804384702130321080438470213032108043a041213042a7a174a5738470327073407140))).map Grid.toRows)
private def box27074_15_gram21_run0 : Option (Grid 12) := box27074_15_gram21_run0Rows.map Grid.ofRows
private theorem box27074_15_gram21_run0_eq : (box27074_15_gram19_right.bind (run row27074Orientation.signs 24 0x3210a2538043847021303210804384702130321080438470213032108043a041213042a7a174a5738470327073407140)) = box27074_15_gram21_run0 := by decide +kernel

private theorem box27074_15_gram21_run : box27074_15_gram19_right.bind (run row27074Orientation.signs 24 0x3210a2538043847021303210804384702130321080438470213032108043a041213042a7a174a5738470327073407140) = box27074_15_gram21_run0 :=
  box27074_15_gram21_run0_eq

private def box27074_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram21_run0 0 0 0 7 (88707736597192) false).map Grid.toRows)
private def box27074_15_gram21_left : Option (Grid 12) := box27074_15_gram21_leftRows.map Grid.ofRows
private theorem box27074_15_gram21_left_eq : splitChild? row27074Orientation.signs box27074_15_gram21_run0 0 0 0 7 (88707736597192) false = box27074_15_gram21_left := by decide +kernel

private def box27074_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram21_run0 0 0 0 7 (88707736597192) true).map Grid.toRows)
private def box27074_15_gram21_right : Option (Grid 12) := box27074_15_gram21_rightRows.map Grid.ofRows
private theorem box27074_15_gram21_right_eq : splitChild? row27074Orientation.signs box27074_15_gram21_run0 0 0 0 7 (88707736597192) true = box27074_15_gram21_right := by decide +kernel

private def box27074_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram21_left.bind (run row27074Orientation.signs 31 0xa074a073a0437043a372a07270327340324074307320321042a7a273a37270424271a24142317421423071302130732032102130a1744270327073407140))).map Grid.toRows)
private def box27074_15_gram22_run0 : Option (Grid 12) := box27074_15_gram22_run0Rows.map Grid.ofRows
private theorem box27074_15_gram22_run0_eq : (box27074_15_gram21_left.bind (run row27074Orientation.signs 31 0xa074a073a0437043a372a07270327340324074307320321042a7a273a37270424271a24142317421423071302130732032102130a1744270327073407140)) = box27074_15_gram22_run0 := by decide +kernel

private theorem box27074_15_gram22_run : box27074_15_gram21_left.bind (run row27074Orientation.signs 31 0xa074a073a0437043a372a07270327340324074307320321042a7a273a37270424271a24142317421423071302130732032102130a1744270327073407140) = box27074_15_gram22_run0 :=
  box27074_15_gram22_run0_eq

def box27074_15_gram22 : Tree 12 := .close 31 0xa074a073a0437043a372a07270327340324074307320321042a7a273a37270424271a24142317421423071302130732032102130a1744270327073407140
private theorem box27074_15_gram22_checked : box27074_15_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram22_run (by decide +kernel)

private def box27074_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram21_right.bind (run row27074Orientation.signs 32 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a9402130321097b892a68143804390819031982193218470a27082702130321092a681438043a0418470a270a1402130a174b7538043a07282718470327073407140))).map Grid.toRows)
private def box27074_15_gram23_run0 : Option (Grid 12) := box27074_15_gram23_run0Rows.map Grid.ofRows
private theorem box27074_15_gram23_run0_eq : (box27074_15_gram21_right.bind (run row27074Orientation.signs 32 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a9402130321097b892a68143804390819031982193218470a27082702130321092a681438043a0418470a270a1402130a174b7538043a07282718470327073407140)) = box27074_15_gram23_run0 := by decide +kernel

private def box27074_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram23_run0.bind (run row27074Orientation.signs 32 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a940))).map Grid.toRows)
private def box27074_15_gram23_run32 : Option (Grid 12) := box27074_15_gram23_run32Rows.map Grid.ofRows
private theorem box27074_15_gram23_run32_eq : (box27074_15_gram23_run0.bind (run row27074Orientation.signs 32 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a940)) = box27074_15_gram23_run32 := by decide +kernel

private def box27074_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram23_run32.bind (run row27074Orientation.signs 20 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043))).map Grid.toRows)
private def box27074_15_gram23_run64 : Option (Grid 12) := box27074_15_gram23_run64Rows.map Grid.ofRows
private theorem box27074_15_gram23_run64_eq : (box27074_15_gram23_run32.bind (run row27074Orientation.signs 20 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043)) = box27074_15_gram23_run64 := by decide +kernel

private theorem box27074_15_gram23_run : box27074_15_gram21_right.bind (run row27074Orientation.signs 84 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a9402130321097b892a68143804390819031982193218470a27082702130321092a681438043a0418470a270a1402130a174b7538043a07282718470327073407140) = box27074_15_gram23_run64 :=
  run_from_eq row27074Orientation.signs 32 52 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a9402130321097b892a68143804390819031982193218470a27082702130321092a681438043a0418470a270a1402130a174b7538043a07282718470327073407140 box27074_15_gram23_run0_eq (run_from_eq row27074Orientation.signs 32 20 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a940 box27074_15_gram23_run32_eq (box27074_15_gram23_run64_eq))

def box27074_15_gram23 : Tree 12 := .close 84 0x31203240429692819821827064a992a6917481438043829197818470a94092a69174907490438043a9629781982197219321321092a691748143a962974297819281982184708270a9402130321092a691749074814380439742978142319821972184708270a9402130321097b892a68143804390819031982193218470a27082702130321092a681438043a0418470a270a1402130a174b7538043a07282718470327073407140
private theorem box27074_15_gram23_checked : box27074_15_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram23_run (by decide +kernel)

def box27074_15_gram21 : Tree 12 := .split 24 0x3210a2538043847021303210804384702130321080438470213032108043a041213042a7a174a5738470327073407140 0 7 (88707736597192) box27074_15_gram22 box27074_15_gram23
private theorem box27074_15_gram21_checked : box27074_15_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram21_run box27074_15_gram21_left_eq box27074_15_gram21_right_eq box27074_15_gram22_checked box27074_15_gram23_checked

def box27074_15_gram19 : Tree 12 := .split 9 0x42313210a25342302130a573807332707340 4 7 (-52354182665582) box27074_15_gram20 box27074_15_gram21
private theorem box27074_15_gram19_checked : box27074_15_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram19_run box27074_15_gram19_left_eq box27074_15_gram19_right_eq box27074_15_gram20_checked box27074_15_gram21_checked

def box27074_15_gram17 : Tree 12 := .split 0 0x0 0 7 (69097281715995) box27074_15_gram18 box27074_15_gram19
private theorem box27074_15_gram17_checked : box27074_15_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram17_run box27074_15_gram17_left_eq box27074_15_gram17_right_eq box27074_15_gram18_checked box27074_15_gram19_checked

def box27074_15_gram13 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box27074_15_gram14 box27074_15_gram17
private theorem box27074_15_gram13_checked : box27074_15_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram12_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram13_run box27074_15_gram13_left_eq box27074_15_gram13_right_eq box27074_15_gram14_checked box27074_15_gram17_checked

private theorem box27074_15_gram24_run : box27074_15_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_15_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_15_gram12_right

private def box27074_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram12_right 0 0 4 7 (-74831993377562) false).map Grid.toRows)
private def box27074_15_gram24_left : Option (Grid 12) := box27074_15_gram24_leftRows.map Grid.ofRows
private theorem box27074_15_gram24_left_eq : splitChild? row27074Orientation.signs box27074_15_gram12_right 0 0 4 7 (-74831993377562) false = box27074_15_gram24_left := by decide +kernel

private def box27074_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram12_right 0 0 4 7 (-74831993377562) true).map Grid.toRows)
private def box27074_15_gram24_right : Option (Grid 12) := box27074_15_gram24_rightRows.map Grid.ofRows
private theorem box27074_15_gram24_right_eq : splitChild? row27074Orientation.signs box27074_15_gram12_right 0 0 4 7 (-74831993377562) true = box27074_15_gram24_right := by decide +kernel

private def box27074_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram24_left.bind (run row27074Orientation.signs 4 0xa031a17471407041))).map Grid.toRows)
private def box27074_15_gram25_run0 : Option (Grid 12) := box27074_15_gram25_run0Rows.map Grid.ofRows
private theorem box27074_15_gram25_run0_eq : (box27074_15_gram24_left.bind (run row27074Orientation.signs 4 0xa031a17471407041)) = box27074_15_gram25_run0 := by decide +kernel

private theorem box27074_15_gram25_run : box27074_15_gram24_left.bind (run row27074Orientation.signs 4 0xa031a17471407041) = box27074_15_gram25_run0 :=
  box27074_15_gram25_run0_eq

private def box27074_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram25_run0 0 0 0 7 (145308685872726) false).map Grid.toRows)
private def box27074_15_gram25_left : Option (Grid 12) := box27074_15_gram25_leftRows.map Grid.ofRows
private theorem box27074_15_gram25_left_eq : splitChild? row27074Orientation.signs box27074_15_gram25_run0 0 0 0 7 (145308685872726) false = box27074_15_gram25_left := by decide +kernel

private def box27074_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram25_run0 0 0 0 7 (145308685872726) true).map Grid.toRows)
private def box27074_15_gram25_right : Option (Grid 12) := box27074_15_gram25_rightRows.map Grid.ofRows
private theorem box27074_15_gram25_right_eq : splitChild? row27074Orientation.signs box27074_15_gram25_run0 0 0 0 7 (145308685872726) true = box27074_15_gram25_right := by decide +kernel

private def box27074_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram25_left.bind (run row27074Orientation.signs 13 0x42a042808470a2708270427042a770a480a3a253a07232707340))).map Grid.toRows)
private def box27074_15_gram26_run0 : Option (Grid 12) := box27074_15_gram26_run0Rows.map Grid.ofRows
private theorem box27074_15_gram26_run0_eq : (box27074_15_gram25_left.bind (run row27074Orientation.signs 13 0x42a042808470a2708270427042a770a480a3a253a07232707340)) = box27074_15_gram26_run0 := by decide +kernel

private theorem box27074_15_gram26_run : box27074_15_gram25_left.bind (run row27074Orientation.signs 13 0x42a042808470a2708270427042a770a480a3a253a07232707340) = box27074_15_gram26_run0 :=
  box27074_15_gram26_run0_eq

def box27074_15_gram26 : Tree 12 := .close 13 0x42a042808470a2708270427042a770a480a3a253a07232707340
private theorem box27074_15_gram26_checked : box27074_15_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram26_run (by decide +kernel)

private def box27074_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram25_right.bind (run row27074Orientation.signs 13 0x70424231214042302130321042a721a7a174a253327073407140))).map Grid.toRows)
private def box27074_15_gram27_run0 : Option (Grid 12) := box27074_15_gram27_run0Rows.map Grid.ofRows
private theorem box27074_15_gram27_run0_eq : (box27074_15_gram25_right.bind (run row27074Orientation.signs 13 0x70424231214042302130321042a721a7a174a253327073407140)) = box27074_15_gram27_run0 := by decide +kernel

private theorem box27074_15_gram27_run : box27074_15_gram25_right.bind (run row27074Orientation.signs 13 0x70424231214042302130321042a721a7a174a253327073407140) = box27074_15_gram27_run0 :=
  box27074_15_gram27_run0_eq

def box27074_15_gram27 : Tree 12 := .close 13 0x70424231214042302130321042a721a7a174a253327073407140
private theorem box27074_15_gram27_checked : box27074_15_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram27_run (by decide +kernel)

def box27074_15_gram25 : Tree 12 := .split 4 0xa031a17471407041 0 7 (145308685872726) box27074_15_gram26 box27074_15_gram27
private theorem box27074_15_gram25_checked : box27074_15_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram25_run box27074_15_gram25_left_eq box27074_15_gram25_right_eq box27074_15_gram26_checked box27074_15_gram27_checked

private def box27074_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram24_right.bind (run row27074Orientation.signs 5 0xa253a573734170417140))).map Grid.toRows)
private def box27074_15_gram28_run0 : Option (Grid 12) := box27074_15_gram28_run0Rows.map Grid.ofRows
private theorem box27074_15_gram28_run0_eq : (box27074_15_gram24_right.bind (run row27074Orientation.signs 5 0xa253a573734170417140)) = box27074_15_gram28_run0 := by decide +kernel

private theorem box27074_15_gram28_run : box27074_15_gram24_right.bind (run row27074Orientation.signs 5 0xa253a573734170417140) = box27074_15_gram28_run0 :=
  box27074_15_gram28_run0_eq

private def box27074_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram28_run0 0 0 0 7 (133077430807083) false).map Grid.toRows)
private def box27074_15_gram28_left : Option (Grid 12) := box27074_15_gram28_leftRows.map Grid.ofRows
private theorem box27074_15_gram28_left_eq : splitChild? row27074Orientation.signs box27074_15_gram28_run0 0 0 0 7 (133077430807083) false = box27074_15_gram28_left := by decide +kernel

private def box27074_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram28_run0 0 0 0 7 (133077430807083) true).map Grid.toRows)
private def box27074_15_gram28_right : Option (Grid 12) := box27074_15_gram28_rightRows.map Grid.ofRows
private theorem box27074_15_gram28_right_eq : splitChild? row27074Orientation.signs box27074_15_gram28_run0 0 0 0 7 (133077430807083) true = box27074_15_gram28_right := by decide +kernel

private def box27074_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram28_left.bind (run row27074Orientation.signs 19 0xa270a14080a3a253a072a041a140a1303210a253a041a1302130a174a573a072327073407140))).map Grid.toRows)
private def box27074_15_gram29_run0 : Option (Grid 12) := box27074_15_gram29_run0Rows.map Grid.ofRows
private theorem box27074_15_gram29_run0_eq : (box27074_15_gram28_left.bind (run row27074Orientation.signs 19 0xa270a14080a3a253a072a041a140a1303210a253a041a1302130a174a573a072327073407140)) = box27074_15_gram29_run0 := by decide +kernel

private theorem box27074_15_gram29_run : box27074_15_gram28_left.bind (run row27074Orientation.signs 19 0xa270a14080a3a253a072a041a140a1303210a253a041a1302130a174a573a072327073407140) = box27074_15_gram29_run0 :=
  box27074_15_gram29_run0_eq

private def box27074_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram29_run0 0 0 4 7 (-52354182665582) false).map Grid.toRows)
private def box27074_15_gram29_left : Option (Grid 12) := box27074_15_gram29_leftRows.map Grid.ofRows
private theorem box27074_15_gram29_left_eq : splitChild? row27074Orientation.signs box27074_15_gram29_run0 0 0 4 7 (-52354182665582) false = box27074_15_gram29_left := by decide +kernel

private def box27074_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram29_run0 0 0 4 7 (-52354182665582) true).map Grid.toRows)
private def box27074_15_gram29_right : Option (Grid 12) := box27074_15_gram29_rightRows.map Grid.ofRows
private theorem box27074_15_gram29_right_eq : splitChild? row27074Orientation.signs box27074_15_gram29_run0 0 0 4 7 (-52354182665582) true = box27074_15_gram29_right := by decide +kernel

private def box27074_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram29_left.bind (run row27074Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27074_15_gram30_run0 : Option (Grid 12) := box27074_15_gram30_run0Rows.map Grid.ofRows
private theorem box27074_15_gram30_run0_eq : (box27074_15_gram29_left.bind (run row27074Orientation.signs 1 0xa174)) = box27074_15_gram30_run0 := by decide +kernel

private theorem box27074_15_gram30_run : box27074_15_gram29_left.bind (run row27074Orientation.signs 1 0xa174) = box27074_15_gram30_run0 :=
  box27074_15_gram30_run0_eq

def box27074_15_gram30 : Tree 12 := .close 1 0xa174
private theorem box27074_15_gram30_checked : box27074_15_gram30.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram30_run (by decide +kernel)

private def box27074_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram29_right.bind (run row27074Orientation.signs 19 0x97b898212130321092a6a2708270a940a041213042a7a174b753804384719751327073407140))).map Grid.toRows)
private def box27074_15_gram31_run0 : Option (Grid 12) := box27074_15_gram31_run0Rows.map Grid.ofRows
private theorem box27074_15_gram31_run0_eq : (box27074_15_gram29_right.bind (run row27074Orientation.signs 19 0x97b898212130321092a6a2708270a940a041213042a7a174b753804384719751327073407140)) = box27074_15_gram31_run0 := by decide +kernel

private theorem box27074_15_gram31_run : box27074_15_gram29_right.bind (run row27074Orientation.signs 19 0x97b898212130321092a6a2708270a940a041213042a7a174b753804384719751327073407140) = box27074_15_gram31_run0 :=
  box27074_15_gram31_run0_eq

private def box27074_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram31_run0 0 0 0 7 (120697811142736) false).map Grid.toRows)
private def box27074_15_gram31_left : Option (Grid 12) := box27074_15_gram31_leftRows.map Grid.ofRows
private theorem box27074_15_gram31_left_eq : splitChild? row27074Orientation.signs box27074_15_gram31_run0 0 0 0 7 (120697811142736) false = box27074_15_gram31_left := by decide +kernel

private def box27074_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_15_gram31_run0 0 0 0 7 (120697811142736) true).map Grid.toRows)
private def box27074_15_gram31_right : Option (Grid 12) := box27074_15_gram31_rightRows.map Grid.ofRows
private theorem box27074_15_gram31_right_eq : splitChild? row27074Orientation.signs box27074_15_gram31_run0 0 0 0 7 (120697811142736) true = box27074_15_gram31_right := by decide +kernel

private def box27074_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram31_left.bind (run row27074Orientation.signs 32 0x907660a476949074647260729742764276919781982164a0647061a760a792a6429661a4917460748143a962764297819281a04198218470a2708270a940a1402130321064a7a17480738143804376a2a07297218470a27042703270217073407140))).map Grid.toRows)
private def box27074_15_gram32_run0 : Option (Grid 12) := box27074_15_gram32_run0Rows.map Grid.ofRows
private theorem box27074_15_gram32_run0_eq : (box27074_15_gram31_left.bind (run row27074Orientation.signs 32 0x907660a476949074647260729742764276919781982164a0647061a760a792a6429661a4917460748143a962764297819281a04198218470a2708270a940a1402130321064a7a17480738143804376a2a07297218470a27042703270217073407140)) = box27074_15_gram32_run0 := by decide +kernel

private def box27074_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram32_run0.bind (run row27074Orientation.signs 17 0x907660a476949074647260729742764276919781982164a0647061a760a792a64296))).map Grid.toRows)
private def box27074_15_gram32_run32 : Option (Grid 12) := box27074_15_gram32_run32Rows.map Grid.ofRows
private theorem box27074_15_gram32_run32_eq : (box27074_15_gram32_run0.bind (run row27074Orientation.signs 17 0x907660a476949074647260729742764276919781982164a0647061a760a792a64296)) = box27074_15_gram32_run32 := by decide +kernel

private theorem box27074_15_gram32_run : box27074_15_gram31_left.bind (run row27074Orientation.signs 49 0x907660a476949074647260729742764276919781982164a0647061a760a792a6429661a4917460748143a962764297819281a04198218470a2708270a940a1402130321064a7a17480738143804376a2a07297218470a27042703270217073407140) = box27074_15_gram32_run32 :=
  run_from_eq row27074Orientation.signs 32 17 0x907660a476949074647260729742764276919781982164a0647061a760a792a6429661a4917460748143a962764297819281a04198218470a2708270a940a1402130321064a7a17480738143804376a2a07297218470a27042703270217073407140 box27074_15_gram32_run0_eq (box27074_15_gram32_run32_eq)

def box27074_15_gram32 : Tree 12 := .close 49 0x907660a476949074647260729742764276919781982164a0647061a760a792a6429661a4917460748143a962764297819281a04198218470a2708270a940a1402130321064a7a17480738143804376a2a07297218470a27042703270217073407140
private theorem box27074_15_gram32_checked : box27074_15_gram32.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box27074_15_gram32_run (by decide +kernel)

private def box27074_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram31_right.bind (run row27074Orientation.signs 29 0x5420541052a742a75087a296927497819281982185a054a0a94091749074807381439781a5718571847150719821847082704270217073407140))).map Grid.toRows)
private def box27074_15_gram33_run0 : Option (Grid 12) := box27074_15_gram33_run0Rows.map Grid.ofRows
private theorem box27074_15_gram33_run0_eq : (box27074_15_gram31_right.bind (run row27074Orientation.signs 29 0x5420541052a742a75087a296927497819281982185a054a0a94091749074807381439781a5718571847150719821847082704270217073407140)) = box27074_15_gram33_run0 := by decide +kernel

private theorem box27074_15_gram33_run : box27074_15_gram31_right.bind (run row27074Orientation.signs 29 0x5420541052a742a75087a296927497819281982185a054a0a94091749074807381439781a5718571847150719821847082704270217073407140) = box27074_15_gram33_run0 :=
  box27074_15_gram33_run0_eq

def box27074_15_gram33 : Tree 12 := .close 29 0x5420541052a742a75087a296927497819281982185a054a0a94091749074807381439781a5718571847150719821847082704270217073407140
private theorem box27074_15_gram33_checked : box27074_15_gram33.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram33_run (by decide +kernel)

def box27074_15_gram31 : Tree 12 := .split 19 0x97b898212130321092a6a2708270a940a041213042a7a174b753804384719751327073407140 0 7 (120697811142736) box27074_15_gram32 box27074_15_gram33
private theorem box27074_15_gram31_checked : box27074_15_gram31.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram29_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram31_run box27074_15_gram31_left_eq box27074_15_gram31_right_eq box27074_15_gram32_checked box27074_15_gram33_checked

def box27074_15_gram29 : Tree 12 := .split 19 0xa270a14080a3a253a072a041a140a1303210a253a041a1302130a174a573a072327073407140 4 7 (-52354182665582) box27074_15_gram30 box27074_15_gram31
private theorem box27074_15_gram29_checked : box27074_15_gram29.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27074_15_gram29_run box27074_15_gram29_left_eq box27074_15_gram29_right_eq box27074_15_gram30_checked box27074_15_gram31_checked

private def box27074_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_15_gram28_right.bind (run row27074Orientation.signs 17 0x1075504154a0a07254a1a571a041a140a130a174a253a053a0725071327071407410))).map Grid.toRows)
private def box27074_15_gram34_run0 : Option (Grid 12) := box27074_15_gram34_run0Rows.map Grid.ofRows
private theorem box27074_15_gram34_run0_eq : (box27074_15_gram28_right.bind (run row27074Orientation.signs 17 0x1075504154a0a07254a1a571a041a140a130a174a253a053a0725071327071407410)) = box27074_15_gram34_run0 := by decide +kernel

private theorem box27074_15_gram34_run : box27074_15_gram28_right.bind (run row27074Orientation.signs 17 0x1075504154a0a07254a1a571a041a140a130a174a253a053a0725071327071407410) = box27074_15_gram34_run0 :=
  box27074_15_gram34_run0_eq

def box27074_15_gram34 : Tree 12 := .close 17 0x1075504154a0a07254a1a571a041a140a130a174a253a053a0725071327071407410
private theorem box27074_15_gram34_checked : box27074_15_gram34.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27074_15_gram34_run (by decide +kernel)

def box27074_15_gram28 : Tree 12 := .split 5 0xa253a573734170417140 0 7 (133077430807083) box27074_15_gram29 box27074_15_gram34
private theorem box27074_15_gram28_checked : box27074_15_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram28_run box27074_15_gram28_left_eq box27074_15_gram28_right_eq box27074_15_gram29_checked box27074_15_gram34_checked

def box27074_15_gram24 : Tree 12 := .split 0 0x0 4 7 (-74831993377562) box27074_15_gram25 box27074_15_gram28
private theorem box27074_15_gram24_checked : box27074_15_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram24_run box27074_15_gram24_left_eq box27074_15_gram24_right_eq box27074_15_gram25_checked box27074_15_gram28_checked

def box27074_15_gram12 : Tree 12 := .split 0 0x0 0 7 (108318191478389) box27074_15_gram13 box27074_15_gram24
private theorem box27074_15_gram12_checked : box27074_15_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_15_gram12_run box27074_15_gram12_left_eq box27074_15_gram12_right_eq box27074_15_gram13_checked box27074_15_gram24_checked

def box27074_15_gram0 : Tree 12 := .split 9 0xa253321021505021a573a043705254919041 4 7 (-119787614801521) box27074_15_gram1 box27074_15_gram12
private theorem box27074_15_gram0_checked : box27074_15_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_15_start = true :=
  Tree.checkToFrom_split_eq box27074_15_gram0_run box27074_15_gram0_left_eq box27074_15_gram0_right_eq box27074_15_gram1_checked box27074_15_gram12_checked

def box27074_15 : CoherenceTree 12 := .box box27074_15_gram0

theorem box27074_15_checked : box27074_15.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27074_15_gram0)
    box27074_15_start_eq box27074_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
