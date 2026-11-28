module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (198516384590305, 198946249656300)))).map Grid.toRows)
def box36647_10_start : Option (Grid 11) := box36647_10_startRows.map Grid.ofRows
theorem box36647_10_start_eq : (some (angleStart row36647Pattern row36647Cuts (198516384590305, 198946249656300))) = box36647_10_start := by decide +kernel

def box36647_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_start.bind (run row36647Orientation.signs 2 0x92763270))).map Grid.toRows)
def box36647_10_gram0_run0 : Option (Grid 11) := box36647_10_gram0_run0Rows.map Grid.ofRows
theorem box36647_10_gram0_run0_eq : (box36647_10_start.bind (run row36647Orientation.signs 2 0x92763270)) = box36647_10_gram0_run0 := by decide +kernel

theorem box36647_10_gram0_run : box36647_10_start.bind (run row36647Orientation.signs 2 0x92763270) = box36647_10_gram0_run0 :=
  box36647_10_gram0_run0_eq

def box36647_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram0_run0 0 0 4 5 (98743659251047) false).map Grid.toRows)
def box36647_10_gram0_left : Option (Grid 11) := box36647_10_gram0_leftRows.map Grid.ofRows
theorem box36647_10_gram0_left_eq : splitChild? row36647Orientation.signs box36647_10_gram0_run0 0 0 4 5 (98743659251047) false = box36647_10_gram0_left := by decide +kernel

def box36647_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram0_run0 0 0 4 5 (98743659251047) true).map Grid.toRows)
def box36647_10_gram0_right : Option (Grid 11) := box36647_10_gram0_rightRows.map Grid.ofRows
theorem box36647_10_gram0_right_eq : splitChild? row36647Orientation.signs box36647_10_gram0_run0 0 0 4 5 (98743659251047) true = box36647_10_gram0_right := by decide +kernel

theorem box36647_10_gram1_run : box36647_10_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram0_left

def box36647_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram0_left 0 0 4 6 (-98743659251047) false).map Grid.toRows)
def box36647_10_gram1_left : Option (Grid 11) := box36647_10_gram1_leftRows.map Grid.ofRows
theorem box36647_10_gram1_left_eq : splitChild? row36647Orientation.signs box36647_10_gram0_left 0 0 4 6 (-98743659251047) false = box36647_10_gram1_left := by decide +kernel

def box36647_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram0_left 0 0 4 6 (-98743659251047) true).map Grid.toRows)
def box36647_10_gram1_right : Option (Grid 11) := box36647_10_gram1_rightRows.map Grid.ofRows
theorem box36647_10_gram1_right_eq : splitChild? row36647Orientation.signs box36647_10_gram0_left 0 0 4 6 (-98743659251047) true = box36647_10_gram1_right := by decide +kernel

theorem box36647_10_gram2_run : box36647_10_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram1_left

def box36647_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram1_left 0 0 5 6 (98743659251047) false).map Grid.toRows)
def box36647_10_gram2_left : Option (Grid 11) := box36647_10_gram2_leftRows.map Grid.ofRows
theorem box36647_10_gram2_left_eq : splitChild? row36647Orientation.signs box36647_10_gram1_left 0 0 5 6 (98743659251047) false = box36647_10_gram2_left := by decide +kernel

def box36647_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram1_left 0 0 5 6 (98743659251047) true).map Grid.toRows)
def box36647_10_gram2_right : Option (Grid 11) := box36647_10_gram2_rightRows.map Grid.ofRows
theorem box36647_10_gram2_right_eq : splitChild? row36647Orientation.signs box36647_10_gram1_left 0 0 5 6 (98743659251047) true = box36647_10_gram2_right := by decide +kernel

def box36647_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_10_gram3_run0 : Option (Grid 11) := box36647_10_gram3_run0Rows.map Grid.ofRows
theorem box36647_10_gram3_run0_eq : (box36647_10_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_10_gram3_run0 := by decide +kernel

theorem box36647_10_gram3_run : box36647_10_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_10_gram3_run0 :=
  box36647_10_gram3_run0_eq

def box36647_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_run0 0 0 4 5 (48642364048420) false).map Grid.toRows)
def box36647_10_gram3_left : Option (Grid 11) := box36647_10_gram3_leftRows.map Grid.ofRows
theorem box36647_10_gram3_left_eq : splitChild? row36647Orientation.signs box36647_10_gram3_run0 0 0 4 5 (48642364048420) false = box36647_10_gram3_left := by decide +kernel

def box36647_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_run0 0 0 4 5 (48642364048420) true).map Grid.toRows)
def box36647_10_gram3_right : Option (Grid 11) := box36647_10_gram3_rightRows.map Grid.ofRows
theorem box36647_10_gram3_right_eq : splitChild? row36647Orientation.signs box36647_10_gram3_run0 0 0 4 5 (48642364048420) true = box36647_10_gram3_right := by decide +kernel

theorem box36647_10_gram4_run : box36647_10_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram3_left

def box36647_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_left 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram4_left : Option (Grid 11) := box36647_10_gram4_leftRows.map Grid.ofRows
theorem box36647_10_gram4_left_eq : splitChild? row36647Orientation.signs box36647_10_gram3_left 0 0 4 6 (-148844954453674) false = box36647_10_gram4_left := by decide +kernel

def box36647_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_left 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram4_right : Option (Grid 11) := box36647_10_gram4_rightRows.map Grid.ofRows
theorem box36647_10_gram4_right_eq : splitChild? row36647Orientation.signs box36647_10_gram3_left 0 0 4 6 (-148844954453674) true = box36647_10_gram4_right := by decide +kernel

def box36647_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
def box36647_10_gram5_run0 : Option (Grid 11) := box36647_10_gram5_run0Rows.map Grid.ofRows
theorem box36647_10_gram5_run0_eq : (box36647_10_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_10_gram5_run0 := by decide +kernel

theorem box36647_10_gram5_run : box36647_10_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_10_gram5_run0 :=
  box36647_10_gram5_run0_eq

def box36647_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram5_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
def box36647_10_gram5_left : Option (Grid 11) := box36647_10_gram5_leftRows.map Grid.ofRows
theorem box36647_10_gram5_left_eq : splitChild? row36647Orientation.signs box36647_10_gram5_run0 0 0 5 6 (48642364048420) false = box36647_10_gram5_left := by decide +kernel

def box36647_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram5_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
def box36647_10_gram5_right : Option (Grid 11) := box36647_10_gram5_rightRows.map Grid.ofRows
theorem box36647_10_gram5_right_eq : splitChild? row36647Orientation.signs box36647_10_gram5_run0 0 0 5 6 (48642364048420) true = box36647_10_gram5_right := by decide +kernel

def box36647_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram5_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
def box36647_10_gram19_run0 : Option (Grid 11) := box36647_10_gram19_run0Rows.map Grid.ofRows
theorem box36647_10_gram19_run0_eq : (box36647_10_gram5_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_10_gram19_run0 := by decide +kernel

theorem box36647_10_gram19_run : box36647_10_gram5_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_10_gram19_run0 :=
  box36647_10_gram19_run0_eq

def box36647_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram19_run0 0 0 5 6 (73693011649733) false).map Grid.toRows)
def box36647_10_gram19_left : Option (Grid 11) := box36647_10_gram19_leftRows.map Grid.ofRows
theorem box36647_10_gram19_left_eq : splitChild? row36647Orientation.signs box36647_10_gram19_run0 0 0 5 6 (73693011649733) false = box36647_10_gram19_left := by decide +kernel

def box36647_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram19_run0 0 0 5 6 (73693011649733) true).map Grid.toRows)
def box36647_10_gram19_right : Option (Grid 11) := box36647_10_gram19_rightRows.map Grid.ofRows
theorem box36647_10_gram19_right_eq : splitChild? row36647Orientation.signs box36647_10_gram19_run0 0 0 5 6 (73693011649733) true = box36647_10_gram19_right := by decide +kernel

def box36647_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram19_right.bind (run row36647Orientation.signs 4 0x615242a621a6a265))).map Grid.toRows)
def box36647_10_gram51_run0 : Option (Grid 11) := box36647_10_gram51_run0Rows.map Grid.ofRows
theorem box36647_10_gram51_run0_eq : (box36647_10_gram19_right.bind (run row36647Orientation.signs 4 0x615242a621a6a265)) = box36647_10_gram51_run0 := by decide +kernel

theorem box36647_10_gram51_run : box36647_10_gram19_right.bind (run row36647Orientation.signs 4 0x615242a621a6a265) = box36647_10_gram51_run0 :=
  box36647_10_gram51_run0_eq

def box36647_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram51_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
def box36647_10_gram51_left : Option (Grid 11) := box36647_10_gram51_leftRows.map Grid.ofRows
theorem box36647_10_gram51_left_eq : splitChild? row36647Orientation.signs box36647_10_gram51_run0 0 0 4 5 (23591716447107) false = box36647_10_gram51_left := by decide +kernel

def box36647_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram51_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
def box36647_10_gram51_right : Option (Grid 11) := box36647_10_gram51_rightRows.map Grid.ofRows
theorem box36647_10_gram51_right_eq : splitChild? row36647Orientation.signs box36647_10_gram51_run0 0 0 4 5 (23591716447107) true = box36647_10_gram51_right := by decide +kernel

theorem box36647_10_gram107_run : box36647_10_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram3_right

def box36647_10_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_right 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram107_left : Option (Grid 11) := box36647_10_gram107_leftRows.map Grid.ofRows
theorem box36647_10_gram107_left_eq : splitChild? row36647Orientation.signs box36647_10_gram3_right 0 0 4 6 (-148844954453674) false = box36647_10_gram107_left := by decide +kernel

def box36647_10_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram3_right 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram107_right : Option (Grid 11) := box36647_10_gram107_rightRows.map Grid.ofRows
theorem box36647_10_gram107_right_eq : splitChild? row36647Orientation.signs box36647_10_gram3_right 0 0 4 6 (-148844954453674) true = box36647_10_gram107_right := by decide +kernel

def box36647_10_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram107_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_10_gram108_run0 : Option (Grid 11) := box36647_10_gram108_run0Rows.map Grid.ofRows
theorem box36647_10_gram108_run0_eq : (box36647_10_gram107_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram108_run0 := by decide +kernel

theorem box36647_10_gram108_run : box36647_10_gram107_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram108_run0 :=
  box36647_10_gram108_run0_eq

def box36647_10_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram108_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
def box36647_10_gram108_left : Option (Grid 11) := box36647_10_gram108_leftRows.map Grid.ofRows
theorem box36647_10_gram108_left_eq : splitChild? row36647Orientation.signs box36647_10_gram108_run0 0 0 5 6 (48642364048420) false = box36647_10_gram108_left := by decide +kernel

def box36647_10_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram108_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
def box36647_10_gram108_right : Option (Grid 11) := box36647_10_gram108_rightRows.map Grid.ofRows
theorem box36647_10_gram108_right_eq : splitChild? row36647Orientation.signs box36647_10_gram108_run0 0 0 5 6 (48642364048420) true = box36647_10_gram108_right := by decide +kernel

theorem box36647_10_gram124_run : box36647_10_gram108_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram108_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram108_right

def box36647_10_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram108_right 0 0 4 5 (73693011649733) false).map Grid.toRows)
def box36647_10_gram124_left : Option (Grid 11) := box36647_10_gram124_leftRows.map Grid.ofRows
theorem box36647_10_gram124_left_eq : splitChild? row36647Orientation.signs box36647_10_gram108_right 0 0 4 5 (73693011649733) false = box36647_10_gram124_left := by decide +kernel

def box36647_10_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram108_right 0 0 4 5 (73693011649733) true).map Grid.toRows)
def box36647_10_gram124_right : Option (Grid 11) := box36647_10_gram124_rightRows.map Grid.ofRows
theorem box36647_10_gram124_right_eq : splitChild? row36647Orientation.signs box36647_10_gram108_right 0 0 4 5 (73693011649733) true = box36647_10_gram124_right := by decide +kernel

def box36647_10_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_10_gram198_run0 : Option (Grid 11) := box36647_10_gram198_run0Rows.map Grid.ofRows
theorem box36647_10_gram198_run0_eq : (box36647_10_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_10_gram198_run0 := by decide +kernel

theorem box36647_10_gram198_run : box36647_10_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_10_gram198_run0 :=
  box36647_10_gram198_run0_eq

def box36647_10_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram198_run0 0 0 4 5 (48642364048420) false).map Grid.toRows)
def box36647_10_gram198_left : Option (Grid 11) := box36647_10_gram198_leftRows.map Grid.ofRows
theorem box36647_10_gram198_left_eq : splitChild? row36647Orientation.signs box36647_10_gram198_run0 0 0 4 5 (48642364048420) false = box36647_10_gram198_left := by decide +kernel

def box36647_10_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram198_run0 0 0 4 5 (48642364048420) true).map Grid.toRows)
def box36647_10_gram198_right : Option (Grid 11) := box36647_10_gram198_rightRows.map Grid.ofRows
theorem box36647_10_gram198_right_eq : splitChild? row36647Orientation.signs box36647_10_gram198_run0 0 0 4 5 (48642364048420) true = box36647_10_gram198_right := by decide +kernel

def box36647_10_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram198_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_10_gram199_run0 : Option (Grid 11) := box36647_10_gram199_run0Rows.map Grid.ofRows
theorem box36647_10_gram199_run0_eq : (box36647_10_gram198_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_10_gram199_run0 := by decide +kernel

theorem box36647_10_gram199_run : box36647_10_gram198_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_10_gram199_run0 :=
  box36647_10_gram199_run0_eq

def box36647_10_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram199_run0 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram199_left : Option (Grid 11) := box36647_10_gram199_leftRows.map Grid.ofRows
theorem box36647_10_gram199_left_eq : splitChild? row36647Orientation.signs box36647_10_gram199_run0 0 0 4 6 (-148844954453674) false = box36647_10_gram199_left := by decide +kernel

def box36647_10_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram199_run0 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram199_right : Option (Grid 11) := box36647_10_gram199_rightRows.map Grid.ofRows
theorem box36647_10_gram199_right_eq : splitChild? row36647Orientation.signs box36647_10_gram199_run0 0 0 4 6 (-148844954453674) true = box36647_10_gram199_right := by decide +kernel

def box36647_10_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram199_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_10_gram200_run0 : Option (Grid 11) := box36647_10_gram200_run0Rows.map Grid.ofRows
theorem box36647_10_gram200_run0_eq : (box36647_10_gram199_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_10_gram200_run0 := by decide +kernel

theorem box36647_10_gram200_run : box36647_10_gram199_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_10_gram200_run0 :=
  box36647_10_gram200_run0_eq

def box36647_10_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram200_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
def box36647_10_gram200_left : Option (Grid 11) := box36647_10_gram200_leftRows.map Grid.ofRows
theorem box36647_10_gram200_left_eq : splitChild? row36647Orientation.signs box36647_10_gram200_run0 0 0 5 6 (148844954453673) false = box36647_10_gram200_left := by decide +kernel

def box36647_10_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram200_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
def box36647_10_gram200_right : Option (Grid 11) := box36647_10_gram200_rightRows.map Grid.ofRows
theorem box36647_10_gram200_right_eq : splitChild? row36647Orientation.signs box36647_10_gram200_run0 0 0 5 6 (148844954453673) true = box36647_10_gram200_right := by decide +kernel

def box36647_10_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram200_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_10_gram201_run0 : Option (Grid 11) := box36647_10_gram201_run0Rows.map Grid.ofRows
theorem box36647_10_gram201_run0_eq : (box36647_10_gram200_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_10_gram201_run0 := by decide +kernel

theorem box36647_10_gram201_run : box36647_10_gram200_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_10_gram201_run0 :=
  box36647_10_gram201_run0_eq

def box36647_10_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram201_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
def box36647_10_gram201_left : Option (Grid 11) := box36647_10_gram201_leftRows.map Grid.ofRows
theorem box36647_10_gram201_left_eq : splitChild? row36647Orientation.signs box36647_10_gram201_run0 0 0 4 5 (23591716447107) false = box36647_10_gram201_left := by decide +kernel

def box36647_10_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram201_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
def box36647_10_gram201_right : Option (Grid 11) := box36647_10_gram201_rightRows.map Grid.ofRows
theorem box36647_10_gram201_right_eq : splitChild? row36647Orientation.signs box36647_10_gram201_run0 0 0 4 5 (23591716447107) true = box36647_10_gram201_right := by decide +kernel

def box36647_10_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram201_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_10_gram202_run0 : Option (Grid 11) := box36647_10_gram202_run0Rows.map Grid.ofRows
theorem box36647_10_gram202_run0_eq : (box36647_10_gram201_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_10_gram202_run0 := by decide +kernel

theorem box36647_10_gram202_run : box36647_10_gram201_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_10_gram202_run0 :=
  box36647_10_gram202_run0_eq

def box36647_10_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram202_run0 0 0 4 6 (-173895602054987) false).map Grid.toRows)
def box36647_10_gram202_left : Option (Grid 11) := box36647_10_gram202_leftRows.map Grid.ofRows
theorem box36647_10_gram202_left_eq : splitChild? row36647Orientation.signs box36647_10_gram202_run0 0 0 4 6 (-173895602054987) false = box36647_10_gram202_left := by decide +kernel

def box36647_10_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram202_run0 0 0 4 6 (-173895602054987) true).map Grid.toRows)
def box36647_10_gram202_right : Option (Grid 11) := box36647_10_gram202_rightRows.map Grid.ofRows
theorem box36647_10_gram202_right_eq : splitChild? row36647Orientation.signs box36647_10_gram202_run0 0 0 4 6 (-173895602054987) true = box36647_10_gram202_right := by decide +kernel

theorem box36647_10_gram239_run : box36647_10_gram201_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram201_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram201_right

def box36647_10_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram201_right 0 0 4 6 (-173895602054987) false).map Grid.toRows)
def box36647_10_gram239_left : Option (Grid 11) := box36647_10_gram239_leftRows.map Grid.ofRows
theorem box36647_10_gram239_left_eq : splitChild? row36647Orientation.signs box36647_10_gram201_right 0 0 4 6 (-173895602054987) false = box36647_10_gram239_left := by decide +kernel

def box36647_10_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram201_right 0 0 4 6 (-173895602054987) true).map Grid.toRows)
def box36647_10_gram239_right : Option (Grid 11) := box36647_10_gram239_rightRows.map Grid.ofRows
theorem box36647_10_gram239_right_eq : splitChild? row36647Orientation.signs box36647_10_gram201_right 0 0 4 6 (-173895602054987) true = box36647_10_gram239_right := by decide +kernel

def box36647_10_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram239_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_10_gram240_run0 : Option (Grid 11) := box36647_10_gram240_run0Rows.map Grid.ofRows
theorem box36647_10_gram240_run0_eq : (box36647_10_gram239_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_10_gram240_run0 := by decide +kernel

theorem box36647_10_gram240_run : box36647_10_gram239_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_10_gram240_run0 :=
  box36647_10_gram240_run0_eq

def box36647_10_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram240_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
def box36647_10_gram240_left : Option (Grid 11) := box36647_10_gram240_leftRows.map Grid.ofRows
theorem box36647_10_gram240_left_eq : splitChild? row36647Orientation.signs box36647_10_gram240_run0 0 0 5 6 (123794306852360) false = box36647_10_gram240_left := by decide +kernel

def box36647_10_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram240_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
def box36647_10_gram240_right : Option (Grid 11) := box36647_10_gram240_rightRows.map Grid.ofRows
theorem box36647_10_gram240_right_eq : splitChild? row36647Orientation.signs box36647_10_gram240_run0 0 0 5 6 (123794306852360) true = box36647_10_gram240_right := by decide +kernel

def box36647_10_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram200_right.bind (run row36647Orientation.signs 4 0x9276506276526052))).map Grid.toRows)
def box36647_10_gram280_run0 : Option (Grid 11) := box36647_10_gram280_run0Rows.map Grid.ofRows
theorem box36647_10_gram280_run0_eq : (box36647_10_gram200_right.bind (run row36647Orientation.signs 4 0x9276506276526052)) = box36647_10_gram280_run0 := by decide +kernel

theorem box36647_10_gram280_run : box36647_10_gram200_right.bind (run row36647Orientation.signs 4 0x9276506276526052) = box36647_10_gram280_run0 :=
  box36647_10_gram280_run0_eq

def box36647_10_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram280_run0 0 0 5 6 (173895602054986) false).map Grid.toRows)
def box36647_10_gram280_left : Option (Grid 11) := box36647_10_gram280_leftRows.map Grid.ofRows
theorem box36647_10_gram280_left_eq : splitChild? row36647Orientation.signs box36647_10_gram280_run0 0 0 5 6 (173895602054986) false = box36647_10_gram280_left := by decide +kernel

def box36647_10_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram280_run0 0 0 5 6 (173895602054986) true).map Grid.toRows)
def box36647_10_gram280_right : Option (Grid 11) := box36647_10_gram280_rightRows.map Grid.ofRows
theorem box36647_10_gram280_right_eq : splitChild? row36647Orientation.signs box36647_10_gram280_run0 0 0 5 6 (173895602054986) true = box36647_10_gram280_right := by decide +kernel

def box36647_10_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram280_left.bind (run row36647Orientation.signs 3 0xa06221a5a265))).map Grid.toRows)
def box36647_10_gram281_run0 : Option (Grid 11) := box36647_10_gram281_run0Rows.map Grid.ofRows
theorem box36647_10_gram281_run0_eq : (box36647_10_gram280_left.bind (run row36647Orientation.signs 3 0xa06221a5a265)) = box36647_10_gram281_run0 := by decide +kernel

theorem box36647_10_gram281_run : box36647_10_gram280_left.bind (run row36647Orientation.signs 3 0xa06221a5a265) = box36647_10_gram281_run0 :=
  box36647_10_gram281_run0_eq

def box36647_10_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram281_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
def box36647_10_gram281_left : Option (Grid 11) := box36647_10_gram281_leftRows.map Grid.ofRows
theorem box36647_10_gram281_left_eq : splitChild? row36647Orientation.signs box36647_10_gram281_run0 0 0 4 5 (23591716447107) false = box36647_10_gram281_left := by decide +kernel

def box36647_10_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram281_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
def box36647_10_gram281_right : Option (Grid 11) := box36647_10_gram281_rightRows.map Grid.ofRows
theorem box36647_10_gram281_right_eq : splitChild? row36647Orientation.signs box36647_10_gram281_run0 0 0 4 5 (23591716447107) true = box36647_10_gram281_right := by decide +kernel

def box36647_10_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram280_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265))).map Grid.toRows)
def box36647_10_gram340_run0 : Option (Grid 11) := box36647_10_gram340_run0Rows.map Grid.ofRows
theorem box36647_10_gram340_run0_eq : (box36647_10_gram280_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265)) = box36647_10_gram340_run0 := by decide +kernel

theorem box36647_10_gram340_run : box36647_10_gram280_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265) = box36647_10_gram340_run0 :=
  box36647_10_gram340_run0_eq

def box36647_10_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram340_run0 0 0 4 5 (23591716447107) false).map Grid.toRows)
def box36647_10_gram340_left : Option (Grid 11) := box36647_10_gram340_leftRows.map Grid.ofRows
theorem box36647_10_gram340_left_eq : splitChild? row36647Orientation.signs box36647_10_gram340_run0 0 0 4 5 (23591716447107) false = box36647_10_gram340_left := by decide +kernel

def box36647_10_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram340_run0 0 0 4 5 (23591716447107) true).map Grid.toRows)
def box36647_10_gram340_right : Option (Grid 11) := box36647_10_gram340_rightRows.map Grid.ofRows
theorem box36647_10_gram340_right_eq : splitChild? row36647Orientation.signs box36647_10_gram340_run0 0 0 4 5 (23591716447107) true = box36647_10_gram340_right := by decide +kernel

theorem box36647_10_gram418_run : box36647_10_gram198_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram198_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram198_right

def box36647_10_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram198_right 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram418_left : Option (Grid 11) := box36647_10_gram418_leftRows.map Grid.ofRows
theorem box36647_10_gram418_left_eq : splitChild? row36647Orientation.signs box36647_10_gram198_right 0 0 4 6 (-148844954453674) false = box36647_10_gram418_left := by decide +kernel

def box36647_10_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram198_right 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram418_right : Option (Grid 11) := box36647_10_gram418_rightRows.map Grid.ofRows
theorem box36647_10_gram418_right_eq : splitChild? row36647Orientation.signs box36647_10_gram198_right 0 0 4 6 (-148844954453674) true = box36647_10_gram418_right := by decide +kernel

def box36647_10_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram418_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_10_gram419_run0 : Option (Grid 11) := box36647_10_gram419_run0Rows.map Grid.ofRows
theorem box36647_10_gram419_run0_eq : (box36647_10_gram418_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram419_run0 := by decide +kernel

theorem box36647_10_gram419_run : box36647_10_gram418_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram419_run0 :=
  box36647_10_gram419_run0_eq

def box36647_10_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram419_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
def box36647_10_gram419_left : Option (Grid 11) := box36647_10_gram419_leftRows.map Grid.ofRows
theorem box36647_10_gram419_left_eq : splitChild? row36647Orientation.signs box36647_10_gram419_run0 0 0 5 6 (148844954453673) false = box36647_10_gram419_left := by decide +kernel

def box36647_10_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram419_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
def box36647_10_gram419_right : Option (Grid 11) := box36647_10_gram419_rightRows.map Grid.ofRows
theorem box36647_10_gram419_right_eq : splitChild? row36647Orientation.signs box36647_10_gram419_run0 0 0 5 6 (148844954453673) true = box36647_10_gram419_right := by decide +kernel

theorem box36647_10_gram420_run : box36647_10_gram419_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram419_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram419_left

def box36647_10_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram419_left 0 0 4 5 (73693011649733) false).map Grid.toRows)
def box36647_10_gram420_left : Option (Grid 11) := box36647_10_gram420_leftRows.map Grid.ofRows
theorem box36647_10_gram420_left_eq : splitChild? row36647Orientation.signs box36647_10_gram419_left 0 0 4 5 (73693011649733) false = box36647_10_gram420_left := by decide +kernel

def box36647_10_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram419_left 0 0 4 5 (73693011649733) true).map Grid.toRows)
def box36647_10_gram420_right : Option (Grid 11) := box36647_10_gram420_rightRows.map Grid.ofRows
theorem box36647_10_gram420_right_eq : splitChild? row36647Orientation.signs box36647_10_gram419_left 0 0 4 5 (73693011649733) true = box36647_10_gram420_right := by decide +kernel

theorem box36647_10_gram421_run : box36647_10_gram420_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram420_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram420_left

def box36647_10_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram420_left 0 0 4 6 (-173895602054987) false).map Grid.toRows)
def box36647_10_gram421_left : Option (Grid 11) := box36647_10_gram421_leftRows.map Grid.ofRows
theorem box36647_10_gram421_left_eq : splitChild? row36647Orientation.signs box36647_10_gram420_left 0 0 4 6 (-173895602054987) false = box36647_10_gram421_left := by decide +kernel

def box36647_10_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram420_left 0 0 4 6 (-173895602054987) true).map Grid.toRows)
def box36647_10_gram421_right : Option (Grid 11) := box36647_10_gram421_rightRows.map Grid.ofRows
theorem box36647_10_gram421_right_eq : splitChild? row36647Orientation.signs box36647_10_gram420_left 0 0 4 6 (-173895602054987) true = box36647_10_gram421_right := by decide +kernel

def box36647_10_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_10_gram422_run0 : Option (Grid 11) := box36647_10_gram422_run0Rows.map Grid.ofRows
theorem box36647_10_gram422_run0_eq : (box36647_10_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_10_gram422_run0 := by decide +kernel

theorem box36647_10_gram422_run : box36647_10_gram421_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_10_gram422_run0 :=
  box36647_10_gram422_run0_eq

def box36647_10_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram422_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
def box36647_10_gram422_left : Option (Grid 11) := box36647_10_gram422_leftRows.map Grid.ofRows
theorem box36647_10_gram422_left_eq : splitChild? row36647Orientation.signs box36647_10_gram422_run0 0 0 5 6 (123794306852360) false = box36647_10_gram422_left := by decide +kernel

def box36647_10_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram422_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
def box36647_10_gram422_right : Option (Grid 11) := box36647_10_gram422_rightRows.map Grid.ofRows
theorem box36647_10_gram422_right_eq : splitChild? row36647Orientation.signs box36647_10_gram422_run0 0 0 5 6 (123794306852360) true = box36647_10_gram422_right := by decide +kernel

theorem box36647_10_gram464_run : box36647_10_gram420_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram420_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram420_right

def box36647_10_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram420_right 0 0 4 6 (-173895602054987) false).map Grid.toRows)
def box36647_10_gram464_left : Option (Grid 11) := box36647_10_gram464_leftRows.map Grid.ofRows
theorem box36647_10_gram464_left_eq : splitChild? row36647Orientation.signs box36647_10_gram420_right 0 0 4 6 (-173895602054987) false = box36647_10_gram464_left := by decide +kernel

def box36647_10_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram420_right 0 0 4 6 (-173895602054987) true).map Grid.toRows)
def box36647_10_gram464_right : Option (Grid 11) := box36647_10_gram464_rightRows.map Grid.ofRows
theorem box36647_10_gram464_right_eq : splitChild? row36647Orientation.signs box36647_10_gram420_right 0 0 4 6 (-173895602054987) true = box36647_10_gram464_right := by decide +kernel

def box36647_10_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram464_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_10_gram465_run0 : Option (Grid 11) := box36647_10_gram465_run0Rows.map Grid.ofRows
theorem box36647_10_gram465_run0_eq : (box36647_10_gram464_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram465_run0 := by decide +kernel

theorem box36647_10_gram465_run : box36647_10_gram464_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram465_run0 :=
  box36647_10_gram465_run0_eq

def box36647_10_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram465_run0 0 0 5 6 (123794306852360) false).map Grid.toRows)
def box36647_10_gram465_left : Option (Grid 11) := box36647_10_gram465_leftRows.map Grid.ofRows
theorem box36647_10_gram465_left_eq : splitChild? row36647Orientation.signs box36647_10_gram465_run0 0 0 5 6 (123794306852360) false = box36647_10_gram465_left := by decide +kernel

def box36647_10_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram465_run0 0 0 5 6 (123794306852360) true).map Grid.toRows)
def box36647_10_gram465_right : Option (Grid 11) := box36647_10_gram465_rightRows.map Grid.ofRows
theorem box36647_10_gram465_right_eq : splitChild? row36647Orientation.signs box36647_10_gram465_run0 0 0 5 6 (123794306852360) true = box36647_10_gram465_right := by decide +kernel

def box36647_10_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_10_gram570_run0 : Option (Grid 11) := box36647_10_gram570_run0Rows.map Grid.ofRows
theorem box36647_10_gram570_run0_eq : (box36647_10_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_10_gram570_run0 := by decide +kernel

theorem box36647_10_gram570_run : box36647_10_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_10_gram570_run0 :=
  box36647_10_gram570_run0_eq

def box36647_10_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_run0 0 0 4 6 (-98743659251047) false).map Grid.toRows)
def box36647_10_gram570_left : Option (Grid 11) := box36647_10_gram570_leftRows.map Grid.ofRows
theorem box36647_10_gram570_left_eq : splitChild? row36647Orientation.signs box36647_10_gram570_run0 0 0 4 6 (-98743659251047) false = box36647_10_gram570_left := by decide +kernel

def box36647_10_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_run0 0 0 4 6 (-98743659251047) true).map Grid.toRows)
def box36647_10_gram570_right : Option (Grid 11) := box36647_10_gram570_rightRows.map Grid.ofRows
theorem box36647_10_gram570_right_eq : splitChild? row36647Orientation.signs box36647_10_gram570_run0 0 0 4 6 (-98743659251047) true = box36647_10_gram570_right := by decide +kernel

theorem box36647_10_gram571_run : box36647_10_gram570_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram570_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram570_left

def box36647_10_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_left 0 0 5 6 (98743659251047) false).map Grid.toRows)
def box36647_10_gram571_left : Option (Grid 11) := box36647_10_gram571_leftRows.map Grid.ofRows
theorem box36647_10_gram571_left_eq : splitChild? row36647Orientation.signs box36647_10_gram570_left 0 0 5 6 (98743659251047) false = box36647_10_gram571_left := by decide +kernel

def box36647_10_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram570_left 0 0 5 6 (98743659251047) true).map Grid.toRows)
def box36647_10_gram571_right : Option (Grid 11) := box36647_10_gram571_rightRows.map Grid.ofRows
theorem box36647_10_gram571_right_eq : splitChild? row36647Orientation.signs box36647_10_gram570_left 0 0 5 6 (98743659251047) true = box36647_10_gram571_right := by decide +kernel

theorem box36647_10_gram572_run : box36647_10_gram571_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram571_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram571_left

def box36647_10_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram571_left 0 0 4 5 (148844954453673) false).map Grid.toRows)
def box36647_10_gram572_left : Option (Grid 11) := box36647_10_gram572_leftRows.map Grid.ofRows
theorem box36647_10_gram572_left_eq : splitChild? row36647Orientation.signs box36647_10_gram571_left 0 0 4 5 (148844954453673) false = box36647_10_gram572_left := by decide +kernel

def box36647_10_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram571_left 0 0 4 5 (148844954453673) true).map Grid.toRows)
def box36647_10_gram572_right : Option (Grid 11) := box36647_10_gram572_rightRows.map Grid.ofRows
theorem box36647_10_gram572_right_eq : splitChild? row36647Orientation.signs box36647_10_gram571_left 0 0 4 5 (148844954453673) true = box36647_10_gram572_right := by decide +kernel

def box36647_10_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram572_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_10_gram573_run0 : Option (Grid 11) := box36647_10_gram573_run0Rows.map Grid.ofRows
theorem box36647_10_gram573_run0_eq : (box36647_10_gram572_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_10_gram573_run0 := by decide +kernel

theorem box36647_10_gram573_run : box36647_10_gram572_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_10_gram573_run0 :=
  box36647_10_gram573_run0_eq

def box36647_10_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram573_run0 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram573_left : Option (Grid 11) := box36647_10_gram573_leftRows.map Grid.ofRows
theorem box36647_10_gram573_left_eq : splitChild? row36647Orientation.signs box36647_10_gram573_run0 0 0 4 6 (-148844954453674) false = box36647_10_gram573_left := by decide +kernel

def box36647_10_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram573_run0 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram573_right : Option (Grid 11) := box36647_10_gram573_rightRows.map Grid.ofRows
theorem box36647_10_gram573_right_eq : splitChild? row36647Orientation.signs box36647_10_gram573_run0 0 0 4 6 (-148844954453674) true = box36647_10_gram573_right := by decide +kernel

def box36647_10_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram573_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_10_gram574_run0 : Option (Grid 11) := box36647_10_gram574_run0Rows.map Grid.ofRows
theorem box36647_10_gram574_run0_eq : (box36647_10_gram573_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram574_run0 := by decide +kernel

theorem box36647_10_gram574_run : box36647_10_gram573_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram574_run0 :=
  box36647_10_gram574_run0_eq

def box36647_10_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram574_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
def box36647_10_gram574_left : Option (Grid 11) := box36647_10_gram574_leftRows.map Grid.ofRows
theorem box36647_10_gram574_left_eq : splitChild? row36647Orientation.signs box36647_10_gram574_run0 0 0 5 6 (48642364048420) false = box36647_10_gram574_left := by decide +kernel

def box36647_10_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram574_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
def box36647_10_gram574_right : Option (Grid 11) := box36647_10_gram574_rightRows.map Grid.ofRows
theorem box36647_10_gram574_right_eq : splitChild? row36647Orientation.signs box36647_10_gram574_run0 0 0 5 6 (48642364048420) true = box36647_10_gram574_right := by decide +kernel

theorem box36647_10_gram586_run : box36647_10_gram574_right.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram574_right :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram574_right

def box36647_10_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram574_right 0 0 5 6 (73693011649733) false).map Grid.toRows)
def box36647_10_gram586_left : Option (Grid 11) := box36647_10_gram586_leftRows.map Grid.ofRows
theorem box36647_10_gram586_left_eq : splitChild? row36647Orientation.signs box36647_10_gram574_right 0 0 5 6 (73693011649733) false = box36647_10_gram586_left := by decide +kernel

def box36647_10_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram574_right 0 0 5 6 (73693011649733) true).map Grid.toRows)
def box36647_10_gram586_right : Option (Grid 11) := box36647_10_gram586_rightRows.map Grid.ofRows
theorem box36647_10_gram586_right_eq : splitChild? row36647Orientation.signs box36647_10_gram574_right 0 0 5 6 (73693011649733) true = box36647_10_gram586_right := by decide +kernel

def box36647_10_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram586_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_10_gram616_run0 : Option (Grid 11) := box36647_10_gram616_run0Rows.map Grid.ofRows
theorem box36647_10_gram616_run0_eq : (box36647_10_gram586_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_10_gram616_run0 := by decide +kernel

theorem box36647_10_gram616_run : box36647_10_gram586_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_10_gram616_run0 :=
  box36647_10_gram616_run0_eq

def box36647_10_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram616_run0 0 0 4 5 (123794306852360) false).map Grid.toRows)
def box36647_10_gram616_left : Option (Grid 11) := box36647_10_gram616_leftRows.map Grid.ofRows
theorem box36647_10_gram616_left_eq : splitChild? row36647Orientation.signs box36647_10_gram616_run0 0 0 4 5 (123794306852360) false = box36647_10_gram616_left := by decide +kernel

def box36647_10_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram616_run0 0 0 4 5 (123794306852360) true).map Grid.toRows)
def box36647_10_gram616_right : Option (Grid 11) := box36647_10_gram616_rightRows.map Grid.ofRows
theorem box36647_10_gram616_right_eq : splitChild? row36647Orientation.signs box36647_10_gram616_run0 0 0 4 5 (123794306852360) true = box36647_10_gram616_right := by decide +kernel

def box36647_10_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram572_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541))).map Grid.toRows)
def box36647_10_gram664_run0 : Option (Grid 11) := box36647_10_gram664_run0Rows.map Grid.ofRows
theorem box36647_10_gram664_run0_eq : (box36647_10_gram572_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541)) = box36647_10_gram664_run0 := by decide +kernel

theorem box36647_10_gram664_run : box36647_10_gram572_right.bind (run row36647Orientation.signs 8 0x2150915471545041a451745140519541) = box36647_10_gram664_run0 :=
  box36647_10_gram664_run0_eq

def box36647_10_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram664_run0 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram664_left : Option (Grid 11) := box36647_10_gram664_leftRows.map Grid.ofRows
theorem box36647_10_gram664_left_eq : splitChild? row36647Orientation.signs box36647_10_gram664_run0 0 0 4 6 (-148844954453674) false = box36647_10_gram664_left := by decide +kernel

def box36647_10_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram664_run0 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram664_right : Option (Grid 11) := box36647_10_gram664_rightRows.map Grid.ofRows
theorem box36647_10_gram664_right_eq : splitChild? row36647Orientation.signs box36647_10_gram664_run0 0 0 4 6 (-148844954453674) true = box36647_10_gram664_right := by decide +kernel

def box36647_10_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram664_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_10_gram665_run0 : Option (Grid 11) := box36647_10_gram665_run0Rows.map Grid.ofRows
theorem box36647_10_gram665_run0_eq : (box36647_10_gram664_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_10_gram665_run0 := by decide +kernel

theorem box36647_10_gram665_run : box36647_10_gram664_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_10_gram665_run0 :=
  box36647_10_gram665_run0_eq

def box36647_10_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram665_run0 0 0 5 6 (48642364048420) false).map Grid.toRows)
def box36647_10_gram665_left : Option (Grid 11) := box36647_10_gram665_leftRows.map Grid.ofRows
theorem box36647_10_gram665_left_eq : splitChild? row36647Orientation.signs box36647_10_gram665_run0 0 0 5 6 (48642364048420) false = box36647_10_gram665_left := by decide +kernel

def box36647_10_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram665_run0 0 0 5 6 (48642364048420) true).map Grid.toRows)
def box36647_10_gram665_right : Option (Grid 11) := box36647_10_gram665_rightRows.map Grid.ofRows
theorem box36647_10_gram665_right_eq : splitChild? row36647Orientation.signs box36647_10_gram665_run0 0 0 5 6 (48642364048420) true = box36647_10_gram665_right := by decide +kernel

def box36647_10_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram665_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
def box36647_10_gram671_run0 : Option (Grid 11) := box36647_10_gram671_run0Rows.map Grid.ofRows
theorem box36647_10_gram671_run0_eq : (box36647_10_gram665_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_10_gram671_run0 := by decide +kernel

theorem box36647_10_gram671_run : box36647_10_gram665_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_10_gram671_run0 :=
  box36647_10_gram671_run0_eq

def box36647_10_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram671_run0 0 0 4 5 (173895602054986) false).map Grid.toRows)
def box36647_10_gram671_left : Option (Grid 11) := box36647_10_gram671_leftRows.map Grid.ofRows
theorem box36647_10_gram671_left_eq : splitChild? row36647Orientation.signs box36647_10_gram671_run0 0 0 4 5 (173895602054986) false = box36647_10_gram671_left := by decide +kernel

def box36647_10_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram671_run0 0 0 4 5 (173895602054986) true).map Grid.toRows)
def box36647_10_gram671_right : Option (Grid 11) := box36647_10_gram671_rightRows.map Grid.ofRows
theorem box36647_10_gram671_right_eq : splitChild? row36647Orientation.signs box36647_10_gram671_run0 0 0 4 5 (173895602054986) true = box36647_10_gram671_right := by decide +kernel

def box36647_10_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram571_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_10_gram701_run0 : Option (Grid 11) := box36647_10_gram701_run0Rows.map Grid.ofRows
theorem box36647_10_gram701_run0_eq : (box36647_10_gram571_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_10_gram701_run0 := by decide +kernel

theorem box36647_10_gram701_run : box36647_10_gram571_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_10_gram701_run0 :=
  box36647_10_gram701_run0_eq

def box36647_10_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram701_run0 0 0 4 5 (148844954453673) false).map Grid.toRows)
def box36647_10_gram701_left : Option (Grid 11) := box36647_10_gram701_leftRows.map Grid.ofRows
theorem box36647_10_gram701_left_eq : splitChild? row36647Orientation.signs box36647_10_gram701_run0 0 0 4 5 (148844954453673) false = box36647_10_gram701_left := by decide +kernel

def box36647_10_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram701_run0 0 0 4 5 (148844954453673) true).map Grid.toRows)
def box36647_10_gram701_right : Option (Grid 11) := box36647_10_gram701_rightRows.map Grid.ofRows
theorem box36647_10_gram701_right_eq : splitChild? row36647Orientation.signs box36647_10_gram701_run0 0 0 4 5 (148844954453673) true = box36647_10_gram701_right := by decide +kernel

theorem box36647_10_gram702_run : box36647_10_gram701_left.bind (run row36647Orientation.signs 0 0x0) = box36647_10_gram701_left :=
  run_from_zero row36647Orientation.signs 0 box36647_10_gram701_left

def box36647_10_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram701_left 0 0 4 6 (-148844954453674) false).map Grid.toRows)
def box36647_10_gram702_left : Option (Grid 11) := box36647_10_gram702_leftRows.map Grid.ofRows
theorem box36647_10_gram702_left_eq : splitChild? row36647Orientation.signs box36647_10_gram701_left 0 0 4 6 (-148844954453674) false = box36647_10_gram702_left := by decide +kernel

def box36647_10_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram701_left 0 0 4 6 (-148844954453674) true).map Grid.toRows)
def box36647_10_gram702_right : Option (Grid 11) := box36647_10_gram702_rightRows.map Grid.ofRows
theorem box36647_10_gram702_right_eq : splitChild? row36647Orientation.signs box36647_10_gram701_left 0 0 4 6 (-148844954453674) true = box36647_10_gram702_right := by decide +kernel

def box36647_10_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_10_gram702_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_10_gram703_run0 : Option (Grid 11) := box36647_10_gram703_run0Rows.map Grid.ofRows
theorem box36647_10_gram703_run0_eq : (box36647_10_gram702_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_10_gram703_run0 := by decide +kernel

theorem box36647_10_gram703_run : box36647_10_gram702_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_10_gram703_run0 :=
  box36647_10_gram703_run0_eq

def box36647_10_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram703_run0 0 0 5 6 (148844954453673) false).map Grid.toRows)
def box36647_10_gram703_left : Option (Grid 11) := box36647_10_gram703_leftRows.map Grid.ofRows
theorem box36647_10_gram703_left_eq : splitChild? row36647Orientation.signs box36647_10_gram703_run0 0 0 5 6 (148844954453673) false = box36647_10_gram703_left := by decide +kernel

def box36647_10_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_10_gram703_run0 0 0 5 6 (148844954453673) true).map Grid.toRows)
def box36647_10_gram703_right : Option (Grid 11) := box36647_10_gram703_rightRows.map Grid.ofRows
theorem box36647_10_gram703_right_eq : splitChild? row36647Orientation.signs box36647_10_gram703_run0 0 0 5 6 (148844954453673) true = box36647_10_gram703_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
