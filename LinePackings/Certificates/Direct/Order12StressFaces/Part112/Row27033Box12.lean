module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27033Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27033 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27033_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27033Pattern row27033Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27033_12_start : Option (Grid 12) := box27033_12_startRows.map Grid.ofRows
private theorem box27033_12_start_eq : (some (angleStart row27033Pattern row27033Cuts (208221114021707, 208590549928640))) = box27033_12_start := by decide +kernel

private def box27033_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2))).map Grid.toRows)
private def box27033_12_gram0_run0 : Option (Grid 12) := box27033_12_gram0_run0Rows.map Grid.ofRows
private theorem box27033_12_gram0_run0_eq : (box27033_12_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2)) = box27033_12_gram0_run0 := by decide +kernel

private theorem box27033_12_gram0_run : box27033_12_start.bind (run row27033Orientation.signs 13 0x504121303210b194915454912130321092b774957195915476b2) = box27033_12_gram0_run0 :=
  box27033_12_gram0_run0_eq

private def box27033_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram0_run0 0 0 0 7 (117589355706549) false).map Grid.toRows)
private def box27033_12_gram0_left : Option (Grid 12) := box27033_12_gram0_leftRows.map Grid.ofRows
private theorem box27033_12_gram0_left_eq : splitChild? row27033Orientation.signs box27033_12_gram0_run0 0 0 0 7 (117589355706549) false = box27033_12_gram0_left := by decide +kernel

private def box27033_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram0_run0 0 0 0 7 (117589355706549) true).map Grid.toRows)
private def box27033_12_gram0_right : Option (Grid 12) := box27033_12_gram0_rightRows.map Grid.ofRows
private theorem box27033_12_gram0_right_eq : splitChild? row27033Orientation.signs box27033_12_gram0_run0 0 0 0 7 (117589355706549) true = box27033_12_gram0_right := by decide +kernel

private theorem box27033_12_gram1_run : box27033_12_gram0_left.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram0_left :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram0_left

private def box27033_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram0_left 0 0 4 7 (-125949288388826) false).map Grid.toRows)
private def box27033_12_gram1_left : Option (Grid 12) := box27033_12_gram1_leftRows.map Grid.ofRows
private theorem box27033_12_gram1_left_eq : splitChild? row27033Orientation.signs box27033_12_gram0_left 0 0 4 7 (-125949288388826) false = box27033_12_gram1_left := by decide +kernel

private def box27033_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram0_left 0 0 4 7 (-125949288388826) true).map Grid.toRows)
private def box27033_12_gram1_right : Option (Grid 12) := box27033_12_gram1_rightRows.map Grid.ofRows
private theorem box27033_12_gram1_right_eq : splitChild? row27033Orientation.signs box27033_12_gram0_left 0 0 4 7 (-125949288388826) true = box27033_12_gram1_right := by decide +kernel

private theorem box27033_12_gram2_run : box27033_12_gram1_left.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram1_left :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram1_left

private def box27033_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram1_left 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27033_12_gram2_left : Option (Grid 12) := box27033_12_gram2_leftRows.map Grid.ofRows
private theorem box27033_12_gram2_left_eq : splitChild? row27033Orientation.signs box27033_12_gram1_left 0 0 0 7 (72088758595503) false = box27033_12_gram2_left := by decide +kernel

private def box27033_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram1_left 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27033_12_gram2_right : Option (Grid 12) := box27033_12_gram2_rightRows.map Grid.ofRows
private theorem box27033_12_gram2_right_eq : splitChild? row27033Orientation.signs box27033_12_gram1_left 0 0 0 7 (72088758595503) true = box27033_12_gram2_right := by decide +kernel

private theorem box27033_12_gram3_run : box27033_12_gram2_left.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram2_left :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram2_left

private def box27033_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram2_left 0 0 4 7 (-167269919158733) false).map Grid.toRows)
private def box27033_12_gram3_left : Option (Grid 12) := box27033_12_gram3_leftRows.map Grid.ofRows
private theorem box27033_12_gram3_left_eq : splitChild? row27033Orientation.signs box27033_12_gram2_left 0 0 4 7 (-167269919158733) false = box27033_12_gram3_left := by decide +kernel

private def box27033_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram2_left 0 0 4 7 (-167269919158733) true).map Grid.toRows)
private def box27033_12_gram3_right : Option (Grid 12) := box27033_12_gram3_rightRows.map Grid.ofRows
private theorem box27033_12_gram3_right_eq : splitChild? row27033Orientation.signs box27033_12_gram2_left 0 0 4 7 (-167269919158733) true = box27033_12_gram3_right := by decide +kernel

private def box27033_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram3_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_12_gram4_run0 : Option (Grid 12) := box27033_12_gram4_run0Rows.map Grid.ofRows
private theorem box27033_12_gram4_run0_eq : (box27033_12_gram3_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_12_gram4_run0 := by decide +kernel

private theorem box27033_12_gram4_run : box27033_12_gram3_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_12_gram4_run0 :=
  box27033_12_gram4_run0_eq

private def box27033_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram4_run0 0 0 0 7 (49338460039980) false).map Grid.toRows)
private def box27033_12_gram4_left : Option (Grid 12) := box27033_12_gram4_leftRows.map Grid.ofRows
private theorem box27033_12_gram4_left_eq : splitChild? row27033Orientation.signs box27033_12_gram4_run0 0 0 0 7 (49338460039980) false = box27033_12_gram4_left := by decide +kernel

private def box27033_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram4_run0 0 0 0 7 (49338460039980) true).map Grid.toRows)
private def box27033_12_gram4_right : Option (Grid 12) := box27033_12_gram4_rightRows.map Grid.ofRows
private theorem box27033_12_gram4_right_eq : splitChild? row27033Orientation.signs box27033_12_gram4_run0 0 0 0 7 (49338460039980) true = box27033_12_gram4_right := by decide +kernel

private def box27033_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram4_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_12_gram5_run0 : Option (Grid 12) := box27033_12_gram5_run0Rows.map Grid.ofRows
private theorem box27033_12_gram5_run0_eq : (box27033_12_gram4_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_12_gram5_run0 := by decide +kernel

private theorem box27033_12_gram5_run : box27033_12_gram4_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_12_gram5_run0 :=
  box27033_12_gram5_run0_eq

private def box27033_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram5_run0 0 0 4 7 (-187930234543687) false).map Grid.toRows)
private def box27033_12_gram5_left : Option (Grid 12) := box27033_12_gram5_leftRows.map Grid.ofRows
private theorem box27033_12_gram5_left_eq : splitChild? row27033Orientation.signs box27033_12_gram5_run0 0 0 4 7 (-187930234543687) false = box27033_12_gram5_left := by decide +kernel

private def box27033_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram5_run0 0 0 4 7 (-187930234543687) true).map Grid.toRows)
private def box27033_12_gram5_right : Option (Grid 12) := box27033_12_gram5_rightRows.map Grid.ofRows
private theorem box27033_12_gram5_right_eq : splitChild? row27033Orientation.signs box27033_12_gram5_run0 0 0 4 7 (-187930234543687) true = box27033_12_gram5_right := by decide +kernel

private def box27033_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140))).map Grid.toRows)
private def box27033_12_gram6_run0 : Option (Grid 12) := box27033_12_gram6_run0Rows.map Grid.ofRows
private theorem box27033_12_gram6_run0_eq : (box27033_12_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140)) = box27033_12_gram6_run0 := by decide +kernel

private theorem box27033_12_gram6_run : box27033_12_gram5_left.bind (run row27033Orientation.signs 6 0x709490749041917471947140) = box27033_12_gram6_run0 :=
  box27033_12_gram6_run0_eq

def box27033_12_gram6 : Tree 12 := .close 6 0x709490749041917471947140
private theorem box27033_12_gram6_checked : box27033_12_gram6.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram6_run (by decide +kernel)

private def box27033_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram5_right.bind (run row27033Orientation.signs 17 0x70647653637260727640754073406340321060745073607275627341217076407140))).map Grid.toRows)
private def box27033_12_gram7_run0 : Option (Grid 12) := box27033_12_gram7_run0Rows.map Grid.ofRows
private theorem box27033_12_gram7_run0_eq : (box27033_12_gram5_right.bind (run row27033Orientation.signs 17 0x70647653637260727640754073406340321060745073607275627341217076407140)) = box27033_12_gram7_run0 := by decide +kernel

private theorem box27033_12_gram7_run : box27033_12_gram5_right.bind (run row27033Orientation.signs 17 0x70647653637260727640754073406340321060745073607275627341217076407140) = box27033_12_gram7_run0 :=
  box27033_12_gram7_run0_eq

def box27033_12_gram7 : Tree 12 := .close 17 0x70647653637260727640754073406340321060745073607275627341217076407140
private theorem box27033_12_gram7_checked : box27033_12_gram7.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram7_run (by decide +kernel)

def box27033_12_gram5 : Tree 12 := .split 1 0x9072 4 7 (-187930234543687) box27033_12_gram6 box27033_12_gram7
private theorem box27033_12_gram5_checked : box27033_12_gram5.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram5_run box27033_12_gram5_left_eq box27033_12_gram5_right_eq box27033_12_gram6_checked box27033_12_gram7_checked

private def box27033_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram4_right.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_12_gram8_run0 : Option (Grid 12) := box27033_12_gram8_run0Rows.map Grid.ofRows
private theorem box27033_12_gram8_run0_eq : (box27033_12_gram4_right.bind (run row27033Orientation.signs 1 0x9072)) = box27033_12_gram8_run0 := by decide +kernel

private theorem box27033_12_gram8_run : box27033_12_gram4_right.bind (run row27033Orientation.signs 1 0x9072) = box27033_12_gram8_run0 :=
  box27033_12_gram8_run0_eq

private def box27033_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram8_run0 0 0 4 7 (-187930234543687) false).map Grid.toRows)
private def box27033_12_gram8_left : Option (Grid 12) := box27033_12_gram8_leftRows.map Grid.ofRows
private theorem box27033_12_gram8_left_eq : splitChild? row27033Orientation.signs box27033_12_gram8_run0 0 0 4 7 (-187930234543687) false = box27033_12_gram8_left := by decide +kernel

private def box27033_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram8_run0 0 0 4 7 (-187930234543687) true).map Grid.toRows)
private def box27033_12_gram8_right : Option (Grid 12) := box27033_12_gram8_rightRows.map Grid.ofRows
private theorem box27033_12_gram8_right_eq : splitChild? row27033Orientation.signs box27033_12_gram8_run0 0 0 4 7 (-187930234543687) true = box27033_12_gram8_right := by decide +kernel

private def box27033_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194))).map Grid.toRows)
private def box27033_12_gram9_run0 : Option (Grid 12) := box27033_12_gram9_run0Rows.map Grid.ofRows
private theorem box27033_12_gram9_run0_eq : (box27033_12_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194)) = box27033_12_gram9_run0 := by decide +kernel

private theorem box27033_12_gram9_run : box27033_12_gram8_left.bind (run row27033Orientation.signs 6 0x709490749041917471407194) = box27033_12_gram9_run0 :=
  box27033_12_gram9_run0_eq

def box27033_12_gram9 : Tree 12 := .close 6 0x709490749041917471407194
private theorem box27033_12_gram9_checked : box27033_12_gram9.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram9_run (by decide +kernel)

private def box27033_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_12_gram10_run0 : Option (Grid 12) := box27033_12_gram10_run0Rows.map Grid.ofRows
private theorem box27033_12_gram10_run0_eq : (box27033_12_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_12_gram10_run0 := by decide +kernel

private theorem box27033_12_gram10_run : box27033_12_gram8_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_12_gram10_run0 :=
  box27033_12_gram10_run0_eq

def box27033_12_gram10 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_12_gram10_checked : box27033_12_gram10.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram8_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram10_run (by decide +kernel)

def box27033_12_gram8 : Tree 12 := .split 1 0x9072 4 7 (-187930234543687) box27033_12_gram9 box27033_12_gram10
private theorem box27033_12_gram8_checked : box27033_12_gram8.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram8_run box27033_12_gram8_left_eq box27033_12_gram8_right_eq box27033_12_gram9_checked box27033_12_gram10_checked

def box27033_12_gram4 : Tree 12 := .split 1 0x7194 0 7 (49338460039980) box27033_12_gram5 box27033_12_gram8
private theorem box27033_12_gram4_checked : box27033_12_gram4.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram4_run box27033_12_gram4_left_eq box27033_12_gram4_right_eq box27033_12_gram5_checked box27033_12_gram8_checked

private def box27033_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram3_right.bind (run row27033Orientation.signs 9 0x706464707640607460727640607460727640))).map Grid.toRows)
private def box27033_12_gram11_run0 : Option (Grid 12) := box27033_12_gram11_run0Rows.map Grid.ofRows
private theorem box27033_12_gram11_run0_eq : (box27033_12_gram3_right.bind (run row27033Orientation.signs 9 0x706464707640607460727640607460727640)) = box27033_12_gram11_run0 := by decide +kernel

private theorem box27033_12_gram11_run : box27033_12_gram3_right.bind (run row27033Orientation.signs 9 0x706464707640607460727640607460727640) = box27033_12_gram11_run0 :=
  box27033_12_gram11_run0_eq

def box27033_12_gram11 : Tree 12 := .close 9 0x706464707640607460727640607460727640
private theorem box27033_12_gram11_checked : box27033_12_gram11.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram11_run (by decide +kernel)

def box27033_12_gram3 : Tree 12 := .split 0 0x0 4 7 (-167269919158733) box27033_12_gram4 box27033_12_gram11
private theorem box27033_12_gram3_checked : box27033_12_gram3.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram3_run box27033_12_gram3_left_eq box27033_12_gram3_right_eq box27033_12_gram4_checked box27033_12_gram11_checked

private def box27033_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram2_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_12_gram12_run0 : Option (Grid 12) := box27033_12_gram12_run0Rows.map Grid.ofRows
private theorem box27033_12_gram12_run0_eq : (box27033_12_gram2_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_12_gram12_run0 := by decide +kernel

private theorem box27033_12_gram12_run : box27033_12_gram2_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_12_gram12_run0 :=
  box27033_12_gram12_run0_eq

private def box27033_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram12_run0 0 0 4 7 (-167269919158733) false).map Grid.toRows)
private def box27033_12_gram12_left : Option (Grid 12) := box27033_12_gram12_leftRows.map Grid.ofRows
private theorem box27033_12_gram12_left_eq : splitChild? row27033Orientation.signs box27033_12_gram12_run0 0 0 4 7 (-167269919158733) false = box27033_12_gram12_left := by decide +kernel

private def box27033_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram12_run0 0 0 4 7 (-167269919158733) true).map Grid.toRows)
private def box27033_12_gram12_right : Option (Grid 12) := box27033_12_gram12_rightRows.map Grid.ofRows
private theorem box27033_12_gram12_right_eq : splitChild? row27033Orientation.signs box27033_12_gram12_run0 0 0 4 7 (-167269919158733) true = box27033_12_gram12_right := by decide +kernel

private def box27033_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram12_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_12_gram13_run0 : Option (Grid 12) := box27033_12_gram13_run0Rows.map Grid.ofRows
private theorem box27033_12_gram13_run0_eq : (box27033_12_gram12_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_12_gram13_run0 := by decide +kernel

private theorem box27033_12_gram13_run : box27033_12_gram12_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_12_gram13_run0 :=
  box27033_12_gram13_run0_eq

private def box27033_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram13_run0 0 0 0 7 (94839057151026) false).map Grid.toRows)
private def box27033_12_gram13_left : Option (Grid 12) := box27033_12_gram13_leftRows.map Grid.ofRows
private theorem box27033_12_gram13_left_eq : splitChild? row27033Orientation.signs box27033_12_gram13_run0 0 0 0 7 (94839057151026) false = box27033_12_gram13_left := by decide +kernel

private def box27033_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram13_run0 0 0 0 7 (94839057151026) true).map Grid.toRows)
private def box27033_12_gram13_right : Option (Grid 12) := box27033_12_gram13_rightRows.map Grid.ofRows
private theorem box27033_12_gram13_right_eq : splitChild? row27033Orientation.signs box27033_12_gram13_run0 0 0 0 7 (94839057151026) true = box27033_12_gram13_right := by decide +kernel

private def box27033_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram13_left.bind (run row27033Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27033_12_gram14_run0 : Option (Grid 12) := box27033_12_gram14_run0Rows.map Grid.ofRows
private theorem box27033_12_gram14_run0_eq : (box27033_12_gram13_left.bind (run row27033Orientation.signs 1 0x9072)) = box27033_12_gram14_run0 := by decide +kernel

private theorem box27033_12_gram14_run : box27033_12_gram13_left.bind (run row27033Orientation.signs 1 0x9072) = box27033_12_gram14_run0 :=
  box27033_12_gram14_run0_eq

private def box27033_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram14_run0 0 0 4 7 (-187930234543687) false).map Grid.toRows)
private def box27033_12_gram14_left : Option (Grid 12) := box27033_12_gram14_leftRows.map Grid.ofRows
private theorem box27033_12_gram14_left_eq : splitChild? row27033Orientation.signs box27033_12_gram14_run0 0 0 4 7 (-187930234543687) false = box27033_12_gram14_left := by decide +kernel

private def box27033_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram14_run0 0 0 4 7 (-187930234543687) true).map Grid.toRows)
private def box27033_12_gram14_right : Option (Grid 12) := box27033_12_gram14_rightRows.map Grid.ofRows
private theorem box27033_12_gram14_right_eq : splitChild? row27033Orientation.signs box27033_12_gram14_run0 0 0 4 7 (-187930234543687) true = box27033_12_gram14_right := by decide +kernel

private def box27033_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram14_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140))).map Grid.toRows)
private def box27033_12_gram15_run0 : Option (Grid 12) := box27033_12_gram15_run0Rows.map Grid.ofRows
private theorem box27033_12_gram15_run0_eq : (box27033_12_gram14_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140)) = box27033_12_gram15_run0 := by decide +kernel

private theorem box27033_12_gram15_run : box27033_12_gram14_left.bind (run row27033Orientation.signs 10 0x7094907490319174907193417140719491747140) = box27033_12_gram15_run0 :=
  box27033_12_gram15_run0_eq

def box27033_12_gram15 : Tree 12 := .close 10 0x7094907490319174907193417140719491747140
private theorem box27033_12_gram15_checked : box27033_12_gram15.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram15_run (by decide +kernel)

private def box27033_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140))).map Grid.toRows)
private def box27033_12_gram16_run0 : Option (Grid 12) := box27033_12_gram16_run0Rows.map Grid.ofRows
private theorem box27033_12_gram16_run0_eq : (box27033_12_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140)) = box27033_12_gram16_run0 := by decide +kernel

private theorem box27033_12_gram16_run : box27033_12_gram14_right.bind (run row27033Orientation.signs 4 0x1094917490747140) = box27033_12_gram16_run0 :=
  box27033_12_gram16_run0_eq

def box27033_12_gram16 : Tree 12 := .close 4 0x1094917490747140
private theorem box27033_12_gram16_checked : box27033_12_gram16.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram16_run (by decide +kernel)

def box27033_12_gram14 : Tree 12 := .split 1 0x9072 4 7 (-187930234543687) box27033_12_gram15 box27033_12_gram16
private theorem box27033_12_gram14_checked : box27033_12_gram14.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram14_run box27033_12_gram14_left_eq box27033_12_gram14_right_eq box27033_12_gram15_checked box27033_12_gram16_checked

private def box27033_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram13_right.bind (run row27033Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27033_12_gram17_run0 : Option (Grid 12) := box27033_12_gram17_run0Rows.map Grid.ofRows
private theorem box27033_12_gram17_run0_eq : (box27033_12_gram13_right.bind (run row27033Orientation.signs 1 0x6072)) = box27033_12_gram17_run0 := by decide +kernel

private theorem box27033_12_gram17_run : box27033_12_gram13_right.bind (run row27033Orientation.signs 1 0x6072) = box27033_12_gram17_run0 :=
  box27033_12_gram17_run0_eq

private def box27033_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram17_run0 0 0 4 7 (-187930234543687) false).map Grid.toRows)
private def box27033_12_gram17_left : Option (Grid 12) := box27033_12_gram17_leftRows.map Grid.ofRows
private theorem box27033_12_gram17_left_eq : splitChild? row27033Orientation.signs box27033_12_gram17_run0 0 0 4 7 (-187930234543687) false = box27033_12_gram17_left := by decide +kernel

private def box27033_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram17_run0 0 0 4 7 (-187930234543687) true).map Grid.toRows)
private def box27033_12_gram17_right : Option (Grid 12) := box27033_12_gram17_rightRows.map Grid.ofRows
private theorem box27033_12_gram17_right_eq : splitChild? row27033Orientation.signs box27033_12_gram17_run0 0 0 4 7 (-187930234543687) true = box27033_12_gram17_right := by decide +kernel

private def box27033_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram17_left.bind (run row27033Orientation.signs 9 0x974090749072903193419174907171947140))).map Grid.toRows)
private def box27033_12_gram18_run0 : Option (Grid 12) := box27033_12_gram18_run0Rows.map Grid.ofRows
private theorem box27033_12_gram18_run0_eq : (box27033_12_gram17_left.bind (run row27033Orientation.signs 9 0x974090749072903193419174907171947140)) = box27033_12_gram18_run0 := by decide +kernel

private theorem box27033_12_gram18_run : box27033_12_gram17_left.bind (run row27033Orientation.signs 9 0x974090749072903193419174907171947140) = box27033_12_gram18_run0 :=
  box27033_12_gram18_run0_eq

def box27033_12_gram18 : Tree 12 := .close 9 0x974090749072903193419174907171947140
private theorem box27033_12_gram18_checked : box27033_12_gram18.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram18_run (by decide +kernel)

private def box27033_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram17_right.bind (run row27033Orientation.signs 18 0x763276916371763132706170716076407340634061406310917460727341617076407140))).map Grid.toRows)
private def box27033_12_gram19_run0 : Option (Grid 12) := box27033_12_gram19_run0Rows.map Grid.ofRows
private theorem box27033_12_gram19_run0_eq : (box27033_12_gram17_right.bind (run row27033Orientation.signs 18 0x763276916371763132706170716076407340634061406310917460727341617076407140)) = box27033_12_gram19_run0 := by decide +kernel

private theorem box27033_12_gram19_run : box27033_12_gram17_right.bind (run row27033Orientation.signs 18 0x763276916371763132706170716076407340634061406310917460727341617076407140) = box27033_12_gram19_run0 :=
  box27033_12_gram19_run0_eq

def box27033_12_gram19 : Tree 12 := .close 18 0x763276916371763132706170716076407340634061406310917460727341617076407140
private theorem box27033_12_gram19_checked : box27033_12_gram19.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram19_run (by decide +kernel)

def box27033_12_gram17 : Tree 12 := .split 1 0x6072 4 7 (-187930234543687) box27033_12_gram18 box27033_12_gram19
private theorem box27033_12_gram17_checked : box27033_12_gram17.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram17_run box27033_12_gram17_left_eq box27033_12_gram17_right_eq box27033_12_gram18_checked box27033_12_gram19_checked

def box27033_12_gram13 : Tree 12 := .split 1 0x7194 0 7 (94839057151026) box27033_12_gram14 box27033_12_gram17
private theorem box27033_12_gram13_checked : box27033_12_gram13.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram13_run box27033_12_gram13_left_eq box27033_12_gram13_right_eq box27033_12_gram14_checked box27033_12_gram17_checked

private def box27033_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram12_right.bind (run row27033Orientation.signs 7 0x7065507475607640607460727640))).map Grid.toRows)
private def box27033_12_gram20_run0 : Option (Grid 12) := box27033_12_gram20_run0Rows.map Grid.ofRows
private theorem box27033_12_gram20_run0_eq : (box27033_12_gram12_right.bind (run row27033Orientation.signs 7 0x7065507475607640607460727640)) = box27033_12_gram20_run0 := by decide +kernel

private theorem box27033_12_gram20_run : box27033_12_gram12_right.bind (run row27033Orientation.signs 7 0x7065507475607640607460727640) = box27033_12_gram20_run0 :=
  box27033_12_gram20_run0_eq

def box27033_12_gram20 : Tree 12 := .close 7 0x7065507475607640607460727640
private theorem box27033_12_gram20_checked : box27033_12_gram20.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram20_run (by decide +kernel)

def box27033_12_gram12 : Tree 12 := .split 1 0x6072 4 7 (-167269919158733) box27033_12_gram13 box27033_12_gram20
private theorem box27033_12_gram12_checked : box27033_12_gram12.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram12_run box27033_12_gram12_left_eq box27033_12_gram12_right_eq box27033_12_gram13_checked box27033_12_gram20_checked

def box27033_12_gram2 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box27033_12_gram3 box27033_12_gram12
private theorem box27033_12_gram2_checked : box27033_12_gram2.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram2_run box27033_12_gram2_left_eq box27033_12_gram2_right_eq box27033_12_gram3_checked box27033_12_gram12_checked

private theorem box27033_12_gram21_run : box27033_12_gram1_right.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram1_right :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram1_right

private def box27033_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram1_right 0 0 0 7 (72088758595503) false).map Grid.toRows)
private def box27033_12_gram21_left : Option (Grid 12) := box27033_12_gram21_leftRows.map Grid.ofRows
private theorem box27033_12_gram21_left_eq : splitChild? row27033Orientation.signs box27033_12_gram1_right 0 0 0 7 (72088758595503) false = box27033_12_gram21_left := by decide +kernel

private def box27033_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram1_right 0 0 0 7 (72088758595503) true).map Grid.toRows)
private def box27033_12_gram21_right : Option (Grid 12) := box27033_12_gram21_rightRows.map Grid.ofRows
private theorem box27033_12_gram21_right_eq : splitChild? row27033Orientation.signs box27033_12_gram1_right 0 0 0 7 (72088758595503) true = box27033_12_gram21_right := by decide +kernel

private def box27033_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram21_left.bind (run row27033Orientation.signs 6 0x706460727640607460727640))).map Grid.toRows)
private def box27033_12_gram22_run0 : Option (Grid 12) := box27033_12_gram22_run0Rows.map Grid.ofRows
private theorem box27033_12_gram22_run0_eq : (box27033_12_gram21_left.bind (run row27033Orientation.signs 6 0x706460727640607460727640)) = box27033_12_gram22_run0 := by decide +kernel

private theorem box27033_12_gram22_run : box27033_12_gram21_left.bind (run row27033Orientation.signs 6 0x706460727640607460727640) = box27033_12_gram22_run0 :=
  box27033_12_gram22_run0_eq

def box27033_12_gram22 : Tree 12 := .close 6 0x706460727640607460727640
private theorem box27033_12_gram22_checked : box27033_12_gram22.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram22_run (by decide +kernel)

private def box27033_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram21_right.bind (run row27033Orientation.signs 4 0x7640762060746072))).map Grid.toRows)
private def box27033_12_gram23_run0 : Option (Grid 12) := box27033_12_gram23_run0Rows.map Grid.ofRows
private theorem box27033_12_gram23_run0_eq : (box27033_12_gram21_right.bind (run row27033Orientation.signs 4 0x7640762060746072)) = box27033_12_gram23_run0 := by decide +kernel

private theorem box27033_12_gram23_run : box27033_12_gram21_right.bind (run row27033Orientation.signs 4 0x7640762060746072) = box27033_12_gram23_run0 :=
  box27033_12_gram23_run0_eq

def box27033_12_gram23 : Tree 12 := .close 4 0x7640762060746072
private theorem box27033_12_gram23_checked : box27033_12_gram23.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram23_run (by decide +kernel)

def box27033_12_gram21 : Tree 12 := .split 0 0x0 0 7 (72088758595503) box27033_12_gram22 box27033_12_gram23
private theorem box27033_12_gram21_checked : box27033_12_gram21.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram21_run box27033_12_gram21_left_eq box27033_12_gram21_right_eq box27033_12_gram22_checked box27033_12_gram23_checked

def box27033_12_gram1 : Tree 12 := .split 0 0x0 4 7 (-125949288388826) box27033_12_gram2 box27033_12_gram21
private theorem box27033_12_gram1_checked : box27033_12_gram1.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram1_run box27033_12_gram1_left_eq box27033_12_gram1_right_eq box27033_12_gram2_checked box27033_12_gram21_checked

private def box27033_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320))).map Grid.toRows)
private def box27033_12_gram24_run0 : Option (Grid 12) := box27033_12_gram24_run0Rows.map Grid.ofRows
private theorem box27033_12_gram24_run0_eq : (box27033_12_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320)) = box27033_12_gram24_run0 := by decide +kernel

private theorem box27033_12_gram24_run : box27033_12_gram0_right.bind (run row27033Orientation.signs 9 0x76536340b1406310b072b062614060727320) = box27033_12_gram24_run0 :=
  box27033_12_gram24_run0_eq

private def box27033_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram24_run0 0 0 4 7 (-125949288388826) false).map Grid.toRows)
private def box27033_12_gram24_left : Option (Grid 12) := box27033_12_gram24_leftRows.map Grid.ofRows
private theorem box27033_12_gram24_left_eq : splitChild? row27033Orientation.signs box27033_12_gram24_run0 0 0 4 7 (-125949288388826) false = box27033_12_gram24_left := by decide +kernel

private def box27033_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram24_run0 0 0 4 7 (-125949288388826) true).map Grid.toRows)
private def box27033_12_gram24_right : Option (Grid 12) := box27033_12_gram24_rightRows.map Grid.ofRows
private theorem box27033_12_gram24_right_eq : splitChild? row27033Orientation.signs box27033_12_gram24_run0 0 0 4 7 (-125949288388826) true = box27033_12_gram24_right := by decide +kernel

private def box27033_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram24_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_12_gram25_run0 : Option (Grid 12) := box27033_12_gram25_run0Rows.map Grid.ofRows
private theorem box27033_12_gram25_run0_eq : (box27033_12_gram24_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_12_gram25_run0 := by decide +kernel

private theorem box27033_12_gram25_run : box27033_12_gram24_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_12_gram25_run0 :=
  box27033_12_gram25_run0_eq

private def box27033_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram25_run0 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27033_12_gram25_left : Option (Grid 12) := box27033_12_gram25_leftRows.map Grid.ofRows
private theorem box27033_12_gram25_left_eq : splitChild? row27033Orientation.signs box27033_12_gram25_run0 0 0 0 7 (163089952817594) false = box27033_12_gram25_left := by decide +kernel

private def box27033_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram25_run0 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27033_12_gram25_right : Option (Grid 12) := box27033_12_gram25_rightRows.map Grid.ofRows
private theorem box27033_12_gram25_right_eq : splitChild? row27033Orientation.signs box27033_12_gram25_run0 0 0 0 7 (163089952817594) true = box27033_12_gram25_right := by decide +kernel

private theorem box27033_12_gram26_run : box27033_12_gram25_left.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram25_left :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram25_left

private def box27033_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram25_left 0 0 4 7 (-167269919158733) false).map Grid.toRows)
private def box27033_12_gram26_left : Option (Grid 12) := box27033_12_gram26_leftRows.map Grid.ofRows
private theorem box27033_12_gram26_left_eq : splitChild? row27033Orientation.signs box27033_12_gram25_left 0 0 4 7 (-167269919158733) false = box27033_12_gram26_left := by decide +kernel

private def box27033_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram25_left 0 0 4 7 (-167269919158733) true).map Grid.toRows)
private def box27033_12_gram26_right : Option (Grid 12) := box27033_12_gram26_rightRows.map Grid.ofRows
private theorem box27033_12_gram26_right_eq : splitChild? row27033Orientation.signs box27033_12_gram25_left 0 0 4 7 (-167269919158733) true = box27033_12_gram26_right := by decide +kernel

private def box27033_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram26_left.bind (run row27033Orientation.signs 1 0x7194))).map Grid.toRows)
private def box27033_12_gram27_run0 : Option (Grid 12) := box27033_12_gram27_run0Rows.map Grid.ofRows
private theorem box27033_12_gram27_run0_eq : (box27033_12_gram26_left.bind (run row27033Orientation.signs 1 0x7194)) = box27033_12_gram27_run0 := by decide +kernel

private theorem box27033_12_gram27_run : box27033_12_gram26_left.bind (run row27033Orientation.signs 1 0x7194) = box27033_12_gram27_run0 :=
  box27033_12_gram27_run0_eq

private def box27033_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram27_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27033_12_gram27_left : Option (Grid 12) := box27033_12_gram27_leftRows.map Grid.ofRows
private theorem box27033_12_gram27_left_eq : splitChild? row27033Orientation.signs box27033_12_gram27_run0 0 0 0 7 (140339654262071) false = box27033_12_gram27_left := by decide +kernel

private def box27033_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram27_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27033_12_gram27_right : Option (Grid 12) := box27033_12_gram27_rightRows.map Grid.ofRows
private theorem box27033_12_gram27_right_eq : splitChild? row27033Orientation.signs box27033_12_gram27_run0 0 0 0 7 (140339654262071) true = box27033_12_gram27_right := by decide +kernel

private def box27033_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram27_left.bind (run row27033Orientation.signs 16 0xb083b073807373b2b372321021b7b1302130b0838073b372b072327073407140))).map Grid.toRows)
private def box27033_12_gram28_run0 : Option (Grid 12) := box27033_12_gram28_run0Rows.map Grid.ofRows
private theorem box27033_12_gram28_run0_eq : (box27033_12_gram27_left.bind (run row27033Orientation.signs 16 0xb083b073807373b2b372321021b7b1302130b0838073b372b072327073407140)) = box27033_12_gram28_run0 := by decide +kernel

private theorem box27033_12_gram28_run : box27033_12_gram27_left.bind (run row27033Orientation.signs 16 0xb083b073807373b2b372321021b7b1302130b0838073b372b072327073407140) = box27033_12_gram28_run0 :=
  box27033_12_gram28_run0_eq

def box27033_12_gram28 : Tree 12 := .close 16 0xb083b073807373b2b372321021b7b1302130b0838073b372b072327073407140
private theorem box27033_12_gram28_checked : box27033_12_gram28.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram28_run (by decide +kernel)

private def box27033_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram27_right.bind (run row27033Orientation.signs 8 0xb083807373b2b372b072327073407320))).map Grid.toRows)
private def box27033_12_gram29_run0 : Option (Grid 12) := box27033_12_gram29_run0Rows.map Grid.ofRows
private theorem box27033_12_gram29_run0_eq : (box27033_12_gram27_right.bind (run row27033Orientation.signs 8 0xb083807373b2b372b072327073407320)) = box27033_12_gram29_run0 := by decide +kernel

private theorem box27033_12_gram29_run : box27033_12_gram27_right.bind (run row27033Orientation.signs 8 0xb083807373b2b372b072327073407320) = box27033_12_gram29_run0 :=
  box27033_12_gram29_run0_eq

def box27033_12_gram29 : Tree 12 := .close 8 0xb083807373b2b372b072327073407320
private theorem box27033_12_gram29_checked : box27033_12_gram29.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram29_run (by decide +kernel)

def box27033_12_gram27 : Tree 12 := .split 1 0x7194 0 7 (140339654262071) box27033_12_gram28 box27033_12_gram29
private theorem box27033_12_gram27_checked : box27033_12_gram27.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram26_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram27_run box27033_12_gram27_left_eq box27033_12_gram27_right_eq box27033_12_gram28_checked box27033_12_gram29_checked

private theorem box27033_12_gram30_run : box27033_12_gram26_right.bind (run row27033Orientation.signs 0 0x0) = box27033_12_gram26_right :=
  run_from_zero row27033Orientation.signs 0 box27033_12_gram26_right

private def box27033_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram26_right 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27033_12_gram30_left : Option (Grid 12) := box27033_12_gram30_leftRows.map Grid.ofRows
private theorem box27033_12_gram30_left_eq : splitChild? row27033Orientation.signs box27033_12_gram26_right 0 0 0 7 (140339654262071) false = box27033_12_gram30_left := by decide +kernel

private def box27033_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram26_right 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27033_12_gram30_right : Option (Grid 12) := box27033_12_gram30_rightRows.map Grid.ofRows
private theorem box27033_12_gram30_right_eq : splitChild? row27033Orientation.signs box27033_12_gram26_right 0 0 0 7 (140339654262071) true = box27033_12_gram30_right := by decide +kernel

private def box27033_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram30_left.bind (run row27033Orientation.signs 6 0x547075605460507660727640))).map Grid.toRows)
private def box27033_12_gram31_run0 : Option (Grid 12) := box27033_12_gram31_run0Rows.map Grid.ofRows
private theorem box27033_12_gram31_run0_eq : (box27033_12_gram30_left.bind (run row27033Orientation.signs 6 0x547075605460507660727640)) = box27033_12_gram31_run0 := by decide +kernel

private theorem box27033_12_gram31_run : box27033_12_gram30_left.bind (run row27033Orientation.signs 6 0x547075605460507660727640) = box27033_12_gram31_run0 :=
  box27033_12_gram31_run0_eq

def box27033_12_gram31 : Tree 12 := .close 6 0x547075605460507660727640
private theorem box27033_12_gram31_checked : box27033_12_gram31.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram31_run (by decide +kernel)

private def box27033_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram30_right.bind (run row27033Orientation.signs 16 0xb430b410b4724231216061404230b1302130b083b372b0726072327073407320))).map Grid.toRows)
private def box27033_12_gram32_run0 : Option (Grid 12) := box27033_12_gram32_run0Rows.map Grid.ofRows
private theorem box27033_12_gram32_run0_eq : (box27033_12_gram30_right.bind (run row27033Orientation.signs 16 0xb430b410b4724231216061404230b1302130b083b372b0726072327073407320)) = box27033_12_gram32_run0 := by decide +kernel

private theorem box27033_12_gram32_run : box27033_12_gram30_right.bind (run row27033Orientation.signs 16 0xb430b410b4724231216061404230b1302130b083b372b0726072327073407320) = box27033_12_gram32_run0 :=
  box27033_12_gram32_run0_eq

def box27033_12_gram32 : Tree 12 := .close 16 0xb430b410b4724231216061404230b1302130b083b372b0726072327073407320
private theorem box27033_12_gram32_checked : box27033_12_gram32.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram32_run (by decide +kernel)

def box27033_12_gram30 : Tree 12 := .split 0 0x0 0 7 (140339654262071) box27033_12_gram31 box27033_12_gram32
private theorem box27033_12_gram30_checked : box27033_12_gram30.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram26_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram30_run box27033_12_gram30_left_eq box27033_12_gram30_right_eq box27033_12_gram31_checked box27033_12_gram32_checked

def box27033_12_gram26 : Tree 12 := .split 0 0x0 4 7 (-167269919158733) box27033_12_gram27 box27033_12_gram30
private theorem box27033_12_gram26_checked : box27033_12_gram26.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram26_run box27033_12_gram26_left_eq box27033_12_gram26_right_eq box27033_12_gram27_checked box27033_12_gram30_checked

private def box27033_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram25_right.bind (run row27033Orientation.signs 31 0xb732b271b7217160b1406140b1302130321021b77364b0837653b14373b271b2b3726072b490634071302130321021b79075736476536072756071307320))).map Grid.toRows)
private def box27033_12_gram33_run0 : Option (Grid 12) := box27033_12_gram33_run0Rows.map Grid.ofRows
private theorem box27033_12_gram33_run0_eq : (box27033_12_gram25_right.bind (run row27033Orientation.signs 31 0xb732b271b7217160b1406140b1302130321021b77364b0837653b14373b271b2b3726072b490634071302130321021b79075736476536072756071307320)) = box27033_12_gram33_run0 := by decide +kernel

private theorem box27033_12_gram33_run : box27033_12_gram25_right.bind (run row27033Orientation.signs 31 0xb732b271b7217160b1406140b1302130321021b77364b0837653b14373b271b2b3726072b490634071302130321021b79075736476536072756071307320) = box27033_12_gram33_run0 :=
  box27033_12_gram33_run0_eq

def box27033_12_gram33 : Tree 12 := .close 31 0xb732b271b7217160b1406140b1302130321021b77364b0837653b14373b271b2b3726072b490634071302130321021b79075736476536072756071307320
private theorem box27033_12_gram33_checked : box27033_12_gram33.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram33_run (by decide +kernel)

def box27033_12_gram25 : Tree 12 := .split 1 0x7194 0 7 (163089952817594) box27033_12_gram26 box27033_12_gram33
private theorem box27033_12_gram25_checked : box27033_12_gram25.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27033_12_gram25_run box27033_12_gram25_left_eq box27033_12_gram25_right_eq box27033_12_gram26_checked box27033_12_gram33_checked

private def box27033_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram24_right.bind (run row27033Orientation.signs 1 0x4297))).map Grid.toRows)
private def box27033_12_gram34_run0 : Option (Grid 12) := box27033_12_gram34_run0Rows.map Grid.ofRows
private theorem box27033_12_gram34_run0_eq : (box27033_12_gram24_right.bind (run row27033Orientation.signs 1 0x4297)) = box27033_12_gram34_run0 := by decide +kernel

private theorem box27033_12_gram34_run : box27033_12_gram24_right.bind (run row27033Orientation.signs 1 0x4297) = box27033_12_gram34_run0 :=
  box27033_12_gram34_run0_eq

private def box27033_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram34_run0 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27033_12_gram34_left : Option (Grid 12) := box27033_12_gram34_leftRows.map Grid.ofRows
private theorem box27033_12_gram34_left_eq : splitChild? row27033Orientation.signs box27033_12_gram34_run0 0 0 0 7 (163089952817594) false = box27033_12_gram34_left := by decide +kernel

private def box27033_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27033Orientation.signs box27033_12_gram34_run0 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27033_12_gram34_right : Option (Grid 12) := box27033_12_gram34_rightRows.map Grid.ofRows
private theorem box27033_12_gram34_right_eq : splitChild? row27033Orientation.signs box27033_12_gram34_run0 0 0 0 7 (163089952817594) true = box27033_12_gram34_right := by decide +kernel

private def box27033_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram34_left.bind (run row27033Orientation.signs 5 0x70657064607264707640))).map Grid.toRows)
private def box27033_12_gram35_run0 : Option (Grid 12) := box27033_12_gram35_run0Rows.map Grid.ofRows
private theorem box27033_12_gram35_run0_eq : (box27033_12_gram34_left.bind (run row27033Orientation.signs 5 0x70657064607264707640)) = box27033_12_gram35_run0 := by decide +kernel

private theorem box27033_12_gram35_run : box27033_12_gram34_left.bind (run row27033Orientation.signs 5 0x70657064607264707640) = box27033_12_gram35_run0 :=
  box27033_12_gram35_run0_eq

def box27033_12_gram35 : Tree 12 := .close 5 0x70657064607264707640
private theorem box27033_12_gram35_checked : box27033_12_gram35.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box27033_12_gram35_run (by decide +kernel)

private def box27033_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27033_12_gram34_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140))).map Grid.toRows)
private def box27033_12_gram36_run0 : Option (Grid 12) := box27033_12_gram36_run0Rows.map Grid.ofRows
private theorem box27033_12_gram36_run0_eq : (box27033_12_gram34_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140)) = box27033_12_gram36_run0 := by decide +kernel

private theorem box27033_12_gram36_run : box27033_12_gram34_right.bind (run row27033Orientation.signs 13 0x421042b721b742b6b17471b2b472423142302130321021b77140) = box27033_12_gram36_run0 :=
  box27033_12_gram36_run0_eq

def box27033_12_gram36 : Tree 12 := .close 13 0x421042b721b742b6b17471b2b472423142302130321021b77140
private theorem box27033_12_gram36_checked : box27033_12_gram36.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box27033_12_gram36_run (by decide +kernel)

def box27033_12_gram34 : Tree 12 := .split 1 0x4297 0 7 (163089952817594) box27033_12_gram35 box27033_12_gram36
private theorem box27033_12_gram34_checked : box27033_12_gram34.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram34_run box27033_12_gram34_left_eq box27033_12_gram34_right_eq box27033_12_gram35_checked box27033_12_gram36_checked

def box27033_12_gram24 : Tree 12 := .split 9 0x76536340b1406310b072b062614060727320 4 7 (-125949288388826) box27033_12_gram25 box27033_12_gram34
private theorem box27033_12_gram24_checked : box27033_12_gram24.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27033_12_gram24_run box27033_12_gram24_left_eq box27033_12_gram24_right_eq box27033_12_gram25_checked box27033_12_gram34_checked

def box27033_12_gram0 : Tree 12 := .split 13 0x504121303210b194915454912130321092b774957195915476b2 0 7 (117589355706549) box27033_12_gram1 box27033_12_gram24
private theorem box27033_12_gram0_checked : box27033_12_gram0.checkToFrom row27033Orientation.signs (fun _ => false) box27033_12_start = true :=
  Tree.checkToFrom_split_eq box27033_12_gram0_run box27033_12_gram0_left_eq box27033_12_gram0_right_eq box27033_12_gram1_checked box27033_12_gram24_checked

def box27033_12 : CoherenceTree 12 := .box box27033_12_gram0

theorem box27033_12_checked : box27033_12.withAngles row27033Pattern row27033Orientation.signs row27033Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27033Pattern) (s := row27033Orientation.signs) (cuts := row27033Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27033_12_gram0)
    box27033_12_start_eq box27033_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
