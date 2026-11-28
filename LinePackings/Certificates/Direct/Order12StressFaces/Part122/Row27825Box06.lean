module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27825Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27825 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27825_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27825Pattern row27825Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27825_6_start : Option (Grid 12) := box27825_6_startRows.map Grid.ofRows
private theorem box27825_6_start_eq : (some (angleStart row27825Pattern row27825Cuts (206004498580110, 206373934487043))) = box27825_6_start := by decide +kernel

private def box27825_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_start.bind (run row27825Orientation.signs 10 0xa341a04121503210a18491847052827150212150))).map Grid.toRows)
private def box27825_6_gram0_run0 : Option (Grid 12) := box27825_6_gram0_run0Rows.map Grid.ofRows
private theorem box27825_6_gram0_run0_eq : (box27825_6_start.bind (run row27825Orientation.signs 10 0xa341a04121503210a18491847052827150212150)) = box27825_6_gram0_run0 := by decide +kernel

private theorem box27825_6_gram0_run : box27825_6_start.bind (run row27825Orientation.signs 10 0xa341a04121503210a18491847052827150212150) = box27825_6_gram0_run0 :=
  box27825_6_gram0_run0_eq

private def box27825_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_run0 0 0 0 7 (113065928756824) false).map Grid.toRows)
private def box27825_6_gram0_left : Option (Grid 12) := box27825_6_gram0_leftRows.map Grid.ofRows
private theorem box27825_6_gram0_left_eq : splitChild? row27825Orientation.signs box27825_6_gram0_run0 0 0 0 7 (113065928756824) false = box27825_6_gram0_left := by decide +kernel

private def box27825_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_run0 0 0 0 7 (113065928756824) true).map Grid.toRows)
private def box27825_6_gram0_right : Option (Grid 12) := box27825_6_gram0_rightRows.map Grid.ofRows
private theorem box27825_6_gram0_right_eq : splitChild? row27825Orientation.signs box27825_6_gram0_run0 0 0 0 7 (113065928756824) true = box27825_6_gram0_right := by decide +kernel

private theorem box27825_6_gram1_run : box27825_6_gram0_left.bind (run row27825Orientation.signs 0 0x0) = box27825_6_gram0_left :=
  run_from_zero row27825Orientation.signs 0 box27825_6_gram0_left

private def box27825_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_left 0 0 0 8 (115447380884958) false).map Grid.toRows)
private def box27825_6_gram1_left : Option (Grid 12) := box27825_6_gram1_leftRows.map Grid.ofRows
private theorem box27825_6_gram1_left_eq : splitChild? row27825Orientation.signs box27825_6_gram0_left 0 0 0 8 (115447380884958) false = box27825_6_gram1_left := by decide +kernel

private def box27825_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_left 0 0 0 8 (115447380884958) true).map Grid.toRows)
private def box27825_6_gram1_right : Option (Grid 12) := box27825_6_gram1_rightRows.map Grid.ofRows
private theorem box27825_6_gram1_right_eq : splitChild? row27825Orientation.signs box27825_6_gram0_left 0 0 0 8 (115447380884958) true = box27825_6_gram1_right := by decide +kernel

private def box27825_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram1_left.bind (run row27825Orientation.signs 1 0xa081))).map Grid.toRows)
private def box27825_6_gram2_run0 : Option (Grid 12) := box27825_6_gram2_run0Rows.map Grid.ofRows
private theorem box27825_6_gram2_run0_eq : (box27825_6_gram1_left.bind (run row27825Orientation.signs 1 0xa081)) = box27825_6_gram2_run0 := by decide +kernel

private theorem box27825_6_gram2_run : box27825_6_gram1_left.bind (run row27825Orientation.signs 1 0xa081) = box27825_6_gram2_run0 :=
  box27825_6_gram2_run0_eq

private def box27825_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram2_run0 0 0 0 7 (66565018421401) false).map Grid.toRows)
private def box27825_6_gram2_left : Option (Grid 12) := box27825_6_gram2_leftRows.map Grid.ofRows
private theorem box27825_6_gram2_left_eq : splitChild? row27825Orientation.signs box27825_6_gram2_run0 0 0 0 7 (66565018421401) false = box27825_6_gram2_left := by decide +kernel

private def box27825_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram2_run0 0 0 0 7 (66565018421401) true).map Grid.toRows)
private def box27825_6_gram2_right : Option (Grid 12) := box27825_6_gram2_rightRows.map Grid.ofRows
private theorem box27825_6_gram2_right_eq : splitChild? row27825Orientation.signs box27825_6_gram2_run0 0 0 0 7 (66565018421401) true = box27825_6_gram2_right := by decide +kernel

private def box27825_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram2_left.bind (run row27825Orientation.signs 7 0xa82182302130a81080a4a0723270))).map Grid.toRows)
private def box27825_6_gram3_run0 : Option (Grid 12) := box27825_6_gram3_run0Rows.map Grid.ofRows
private theorem box27825_6_gram3_run0_eq : (box27825_6_gram2_left.bind (run row27825Orientation.signs 7 0xa82182302130a81080a4a0723270)) = box27825_6_gram3_run0 := by decide +kernel

private theorem box27825_6_gram3_run : box27825_6_gram2_left.bind (run row27825Orientation.signs 7 0xa82182302130a81080a4a0723270) = box27825_6_gram3_run0 :=
  box27825_6_gram3_run0_eq

def box27825_6_gram3 : Tree 12 := .close 7 0xa82182302130a81080a4a0723270
private theorem box27825_6_gram3_checked : box27825_6_gram3.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27825_6_gram3_run (by decide +kernel)

private def box27825_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281))).map Grid.toRows)
private def box27825_6_gram4_run0 : Option (Grid 12) := box27825_6_gram4_run0Rows.map Grid.ofRows
private theorem box27825_6_gram4_run0_eq : (box27825_6_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281)) = box27825_6_gram4_run0 := by decide +kernel

private theorem box27825_6_gram4_run : box27825_6_gram2_right.bind (run row27825Orientation.signs 2 0xa072a281) = box27825_6_gram4_run0 :=
  box27825_6_gram4_run0_eq

def box27825_6_gram4 : Tree 12 := .close 2 0xa072a281
private theorem box27825_6_gram4_checked : box27825_6_gram4.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box27825_6_gram4_run (by decide +kernel)

def box27825_6_gram2 : Tree 12 := .split 1 0xa081 0 7 (66565018421401) box27825_6_gram3 box27825_6_gram4
private theorem box27825_6_gram2_checked : box27825_6_gram2.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box27825_6_gram2_run box27825_6_gram2_left_eq box27825_6_gram2_right_eq box27825_6_gram3_checked box27825_6_gram4_checked

private theorem box27825_6_gram5_run : box27825_6_gram1_right.bind (run row27825Orientation.signs 0 0x0) = box27825_6_gram1_right :=
  run_from_zero row27825Orientation.signs 0 box27825_6_gram1_right

private def box27825_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram1_right 0 0 0 7 (66565018421401) false).map Grid.toRows)
private def box27825_6_gram5_left : Option (Grid 12) := box27825_6_gram5_leftRows.map Grid.ofRows
private theorem box27825_6_gram5_left_eq : splitChild? row27825Orientation.signs box27825_6_gram1_right 0 0 0 7 (66565018421401) false = box27825_6_gram5_left := by decide +kernel

private def box27825_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram1_right 0 0 0 7 (66565018421401) true).map Grid.toRows)
private def box27825_6_gram5_right : Option (Grid 12) := box27825_6_gram5_rightRows.map Grid.ofRows
private theorem box27825_6_gram5_right_eq : splitChild? row27825Orientation.signs box27825_6_gram1_right 0 0 0 7 (66565018421401) true = box27825_6_gram5_right := by decide +kernel

private def box27825_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram5_left.bind (run row27825Orientation.signs 12 0x80a7a0848073a03173203210a372a2812130a07232707320))).map Grid.toRows)
private def box27825_6_gram6_run0 : Option (Grid 12) := box27825_6_gram6_run0Rows.map Grid.ofRows
private theorem box27825_6_gram6_run0_eq : (box27825_6_gram5_left.bind (run row27825Orientation.signs 12 0x80a7a0848073a03173203210a372a2812130a07232707320)) = box27825_6_gram6_run0 := by decide +kernel

private theorem box27825_6_gram6_run : box27825_6_gram5_left.bind (run row27825Orientation.signs 12 0x80a7a0848073a03173203210a372a2812130a07232707320) = box27825_6_gram6_run0 :=
  box27825_6_gram6_run0_eq

private def box27825_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram6_run0 0 0 0 8 (149430881824183) false).map Grid.toRows)
private def box27825_6_gram6_left : Option (Grid 12) := box27825_6_gram6_leftRows.map Grid.ofRows
private theorem box27825_6_gram6_left_eq : splitChild? row27825Orientation.signs box27825_6_gram6_run0 0 0 0 8 (149430881824183) false = box27825_6_gram6_left := by decide +kernel

private def box27825_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram6_run0 0 0 0 8 (149430881824183) true).map Grid.toRows)
private def box27825_6_gram6_right : Option (Grid 12) := box27825_6_gram6_rightRows.map Grid.ofRows
private theorem box27825_6_gram6_right_eq : splitChild? row27825Orientation.signs box27825_6_gram6_run0 0 0 0 8 (149430881824183) true = box27825_6_gram6_right := by decide +kernel

private def box27825_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram6_left.bind (run row27825Orientation.signs 4 0x80a4a08484a0a840))).map Grid.toRows)
private def box27825_6_gram7_run0 : Option (Grid 12) := box27825_6_gram7_run0Rows.map Grid.ofRows
private theorem box27825_6_gram7_run0_eq : (box27825_6_gram6_left.bind (run row27825Orientation.signs 4 0x80a4a08484a0a840)) = box27825_6_gram7_run0 := by decide +kernel

private theorem box27825_6_gram7_run : box27825_6_gram6_left.bind (run row27825Orientation.signs 4 0x80a4a08484a0a840) = box27825_6_gram7_run0 :=
  box27825_6_gram7_run0_eq

def box27825_6_gram7 : Tree 12 := .close 4 0x80a4a08484a0a840
private theorem box27825_6_gram7_checked : box27825_6_gram7.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box27825_6_gram7_run (by decide +kernel)

private def box27825_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram6_right.bind (run row27825Orientation.signs 6 0xa84040a880a7a087a084a870))).map Grid.toRows)
private def box27825_6_gram8_run0 : Option (Grid 12) := box27825_6_gram8_run0Rows.map Grid.ofRows
private theorem box27825_6_gram8_run0_eq : (box27825_6_gram6_right.bind (run row27825Orientation.signs 6 0xa84040a880a7a087a084a870)) = box27825_6_gram8_run0 := by decide +kernel

private theorem box27825_6_gram8_run : box27825_6_gram6_right.bind (run row27825Orientation.signs 6 0xa84040a880a7a087a084a870) = box27825_6_gram8_run0 :=
  box27825_6_gram8_run0_eq

def box27825_6_gram8 : Tree 12 := .close 6 0xa84040a880a7a087a084a870
private theorem box27825_6_gram8_checked : box27825_6_gram8.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box27825_6_gram8_run (by decide +kernel)

def box27825_6_gram6 : Tree 12 := .split 12 0x80a7a0848073a03173203210a372a2812130a07232707320 0 8 (149430881824183) box27825_6_gram7 box27825_6_gram8
private theorem box27825_6_gram6_checked : box27825_6_gram6.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27825_6_gram6_run box27825_6_gram6_left_eq box27825_6_gram6_right_eq box27825_6_gram7_checked box27825_6_gram8_checked

private def box27825_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram5_right.bind (run row27825Orientation.signs 6 0x908191a0a94080a4a072a281))).map Grid.toRows)
private def box27825_6_gram9_run0 : Option (Grid 12) := box27825_6_gram9_run0Rows.map Grid.ofRows
private theorem box27825_6_gram9_run0_eq : (box27825_6_gram5_right.bind (run row27825Orientation.signs 6 0x908191a0a94080a4a072a281)) = box27825_6_gram9_run0 := by decide +kernel

private theorem box27825_6_gram9_run : box27825_6_gram5_right.bind (run row27825Orientation.signs 6 0x908191a0a94080a4a072a281) = box27825_6_gram9_run0 :=
  box27825_6_gram9_run0_eq

def box27825_6_gram9 : Tree 12 := .close 6 0x908191a0a94080a4a072a281
private theorem box27825_6_gram9_checked : box27825_6_gram9.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27825_6_gram9_run (by decide +kernel)

def box27825_6_gram5 : Tree 12 := .split 0 0x0 0 7 (66565018421401) box27825_6_gram6 box27825_6_gram9
private theorem box27825_6_gram5_checked : box27825_6_gram5.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27825_6_gram5_run box27825_6_gram5_left_eq box27825_6_gram5_right_eq box27825_6_gram6_checked box27825_6_gram9_checked

def box27825_6_gram1 : Tree 12 := .split 0 0x0 0 8 (115447380884958) box27825_6_gram2 box27825_6_gram5
private theorem box27825_6_gram1_checked : box27825_6_gram1.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27825_6_gram1_run box27825_6_gram1_left_eq box27825_6_gram1_right_eq box27825_6_gram2_checked box27825_6_gram5_checked

private theorem box27825_6_gram10_run : box27825_6_gram0_right.bind (run row27825Orientation.signs 0 0x0) = box27825_6_gram0_right :=
  run_from_zero row27825Orientation.signs 0 box27825_6_gram0_right

private def box27825_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_right 0 0 0 8 (115447380884958) false).map Grid.toRows)
private def box27825_6_gram10_left : Option (Grid 12) := box27825_6_gram10_leftRows.map Grid.ofRows
private theorem box27825_6_gram10_left_eq : splitChild? row27825Orientation.signs box27825_6_gram0_right 0 0 0 8 (115447380884958) false = box27825_6_gram10_left := by decide +kernel

private def box27825_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram0_right 0 0 0 8 (115447380884958) true).map Grid.toRows)
private def box27825_6_gram10_right : Option (Grid 12) := box27825_6_gram10_rightRows.map Grid.ofRows
private theorem box27825_6_gram10_right_eq : splitChild? row27825Orientation.signs box27825_6_gram0_right 0 0 0 8 (115447380884958) true = box27825_6_gram10_right := by decide +kernel

private def box27825_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram10_left.bind (run row27825Orientation.signs 16 0xa82182a081a0a18021808230a810321080a4a072a281215050a7a072a281a081))).map Grid.toRows)
private def box27825_6_gram11_run0 : Option (Grid 12) := box27825_6_gram11_run0Rows.map Grid.ofRows
private theorem box27825_6_gram11_run0_eq : (box27825_6_gram10_left.bind (run row27825Orientation.signs 16 0xa82182a081a0a18021808230a810321080a4a072a281215050a7a072a281a081)) = box27825_6_gram11_run0 := by decide +kernel

private theorem box27825_6_gram11_run : box27825_6_gram10_left.bind (run row27825Orientation.signs 16 0xa82182a081a0a18021808230a810321080a4a072a281215050a7a072a281a081) = box27825_6_gram11_run0 :=
  box27825_6_gram11_run0_eq

def box27825_6_gram11 : Tree 12 := .close 16 0xa82182a081a0a18021808230a810321080a4a072a281215050a7a072a281a081
private theorem box27825_6_gram11_checked : box27825_6_gram11.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27825_6_gram11_run (by decide +kernel)

private theorem box27825_6_gram12_run : box27825_6_gram10_right.bind (run row27825Orientation.signs 0 0x0) = box27825_6_gram10_right :=
  run_from_zero row27825Orientation.signs 0 box27825_6_gram10_right

private def box27825_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram10_right 0 0 0 7 (159566839092247) false).map Grid.toRows)
private def box27825_6_gram12_left : Option (Grid 12) := box27825_6_gram12_leftRows.map Grid.ofRows
private theorem box27825_6_gram12_left_eq : splitChild? row27825Orientation.signs box27825_6_gram10_right 0 0 0 7 (159566839092247) false = box27825_6_gram12_left := by decide +kernel

private def box27825_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27825Orientation.signs box27825_6_gram10_right 0 0 0 7 (159566839092247) true).map Grid.toRows)
private def box27825_6_gram12_right : Option (Grid 12) := box27825_6_gram12_rightRows.map Grid.ofRows
private theorem box27825_6_gram12_right_eq : splitChild? row27825Orientation.signs box27825_6_gram10_right 0 0 0 7 (159566839092247) true = box27825_6_gram12_right := by decide +kernel

private def box27825_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram12_left.bind (run row27825Orientation.signs 8 0x90a1908191a09180a94080a4a072a281))).map Grid.toRows)
private def box27825_6_gram13_run0 : Option (Grid 12) := box27825_6_gram13_run0Rows.map Grid.ofRows
private theorem box27825_6_gram13_run0_eq : (box27825_6_gram12_left.bind (run row27825Orientation.signs 8 0x90a1908191a09180a94080a4a072a281)) = box27825_6_gram13_run0 := by decide +kernel

private theorem box27825_6_gram13_run : box27825_6_gram12_left.bind (run row27825Orientation.signs 8 0x90a1908191a09180a94080a4a072a281) = box27825_6_gram13_run0 :=
  box27825_6_gram13_run0_eq

def box27825_6_gram13 : Tree 12 := .close 8 0x90a1908191a09180a94080a4a072a281
private theorem box27825_6_gram13_checked : box27825_6_gram13.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box27825_6_gram13_run (by decide +kernel)

private def box27825_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27825_6_gram12_right.bind (run row27825Orientation.signs 16 0x1093908380729152705282a192318231923021305210321021a7a28171908270))).map Grid.toRows)
private def box27825_6_gram14_run0 : Option (Grid 12) := box27825_6_gram14_run0Rows.map Grid.ofRows
private theorem box27825_6_gram14_run0_eq : (box27825_6_gram12_right.bind (run row27825Orientation.signs 16 0x1093908380729152705282a192318231923021305210321021a7a28171908270)) = box27825_6_gram14_run0 := by decide +kernel

private theorem box27825_6_gram14_run : box27825_6_gram12_right.bind (run row27825Orientation.signs 16 0x1093908380729152705282a192318231923021305210321021a7a28171908270) = box27825_6_gram14_run0 :=
  box27825_6_gram14_run0_eq

def box27825_6_gram14 : Tree 12 := .close 16 0x1093908380729152705282a192318231923021305210321021a7a28171908270
private theorem box27825_6_gram14_checked : box27825_6_gram14.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box27825_6_gram14_run (by decide +kernel)

def box27825_6_gram12 : Tree 12 := .split 0 0x0 0 7 (159566839092247) box27825_6_gram13 box27825_6_gram14
private theorem box27825_6_gram12_checked : box27825_6_gram12.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box27825_6_gram12_run box27825_6_gram12_left_eq box27825_6_gram12_right_eq box27825_6_gram13_checked box27825_6_gram14_checked

def box27825_6_gram10 : Tree 12 := .split 0 0x0 0 8 (115447380884958) box27825_6_gram11 box27825_6_gram12
private theorem box27825_6_gram10_checked : box27825_6_gram10.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27825_6_gram10_run box27825_6_gram10_left_eq box27825_6_gram10_right_eq box27825_6_gram11_checked box27825_6_gram12_checked

def box27825_6_gram0 : Tree 12 := .split 10 0xa341a04121503210a18491847052827150212150 0 7 (113065928756824) box27825_6_gram1 box27825_6_gram10
private theorem box27825_6_gram0_checked : box27825_6_gram0.checkToFrom row27825Orientation.signs (fun _ => false) box27825_6_start = true :=
  Tree.checkToFrom_split_eq box27825_6_gram0_run box27825_6_gram0_left_eq box27825_6_gram0_right_eq box27825_6_gram1_checked box27825_6_gram10_checked

def box27825_6 : CoherenceTree 12 := .box box27825_6_gram0

theorem box27825_6_checked : box27825_6.withAngles row27825Pattern row27825Orientation.signs row27825Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27825Pattern) (s := row27825Orientation.signs) (cuts := row27825Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27825_6_gram0)
    box27825_6_start_eq box27825_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
