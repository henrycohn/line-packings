module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
def box36647_9_start : Option (Grid 11) := box36647_9_startRows.map Grid.ofRows
theorem box36647_9_start_eq : (some (angleStart row36647Pattern row36647Cuts (198086519524310, 198516384590305))) = box36647_9_start := by decide +kernel

def box36647_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_start.bind (run row36647Orientation.signs 1 0x3270))).map Grid.toRows)
def box36647_9_gram0_run0 : Option (Grid 11) := box36647_9_gram0_run0Rows.map Grid.ofRows
theorem box36647_9_gram0_run0_eq : (box36647_9_start.bind (run row36647Orientation.signs 1 0x3270)) = box36647_9_gram0_run0 := by decide +kernel

theorem box36647_9_gram0_run : box36647_9_start.bind (run row36647Orientation.signs 1 0x3270) = box36647_9_gram0_run0 :=
  box36647_9_gram0_run0_eq

def box36647_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram0_run0 0 0 4 5 (97923039720421) false).map Grid.toRows)
def box36647_9_gram0_left : Option (Grid 11) := box36647_9_gram0_leftRows.map Grid.ofRows
theorem box36647_9_gram0_left_eq : splitChild? row36647Orientation.signs box36647_9_gram0_run0 0 0 4 5 (97923039720421) false = box36647_9_gram0_left := by decide +kernel

def box36647_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram0_run0 0 0 4 5 (97923039720421) true).map Grid.toRows)
def box36647_9_gram0_right : Option (Grid 11) := box36647_9_gram0_rightRows.map Grid.ofRows
theorem box36647_9_gram0_right_eq : splitChild? row36647Orientation.signs box36647_9_gram0_run0 0 0 4 5 (97923039720421) true = box36647_9_gram0_right := by decide +kernel

def box36647_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram0_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_9_gram1_run0 : Option (Grid 11) := box36647_9_gram1_run0Rows.map Grid.ofRows
theorem box36647_9_gram1_run0_eq : (box36647_9_gram0_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram1_run0 := by decide +kernel

theorem box36647_9_gram1_run : box36647_9_gram0_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram1_run0 :=
  box36647_9_gram1_run0_eq

def box36647_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_run0 0 0 4 6 (-97923039720422) false).map Grid.toRows)
def box36647_9_gram1_left : Option (Grid 11) := box36647_9_gram1_leftRows.map Grid.ofRows
theorem box36647_9_gram1_left_eq : splitChild? row36647Orientation.signs box36647_9_gram1_run0 0 0 4 6 (-97923039720422) false = box36647_9_gram1_left := by decide +kernel

def box36647_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_run0 0 0 4 6 (-97923039720422) true).map Grid.toRows)
def box36647_9_gram1_right : Option (Grid 11) := box36647_9_gram1_rightRows.map Grid.ofRows
theorem box36647_9_gram1_right_eq : splitChild? row36647Orientation.signs box36647_9_gram1_run0 0 0 4 6 (-97923039720422) true = box36647_9_gram1_right := by decide +kernel

theorem box36647_9_gram2_run : box36647_9_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram1_left

def box36647_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_left 0 0 5 6 (97923039720421) false).map Grid.toRows)
def box36647_9_gram2_left : Option (Grid 11) := box36647_9_gram2_leftRows.map Grid.ofRows
theorem box36647_9_gram2_left_eq : splitChild? row36647Orientation.signs box36647_9_gram1_left 0 0 5 6 (97923039720421) false = box36647_9_gram2_left := by decide +kernel

def box36647_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram1_left 0 0 5 6 (97923039720421) true).map Grid.toRows)
def box36647_9_gram2_right : Option (Grid 11) := box36647_9_gram2_rightRows.map Grid.ofRows
theorem box36647_9_gram2_right_eq : splitChild? row36647Orientation.signs box36647_9_gram1_left 0 0 5 6 (97923039720421) true = box36647_9_gram2_right := by decide +kernel

def box36647_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_9_gram3_run0 : Option (Grid 11) := box36647_9_gram3_run0Rows.map Grid.ofRows
theorem box36647_9_gram3_run0_eq : (box36647_9_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_9_gram3_run0 := by decide +kernel

theorem box36647_9_gram3_run : box36647_9_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_9_gram3_run0 :=
  box36647_9_gram3_run0_eq

def box36647_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram3_run0 0 0 4 5 (47626367285479) false).map Grid.toRows)
def box36647_9_gram3_left : Option (Grid 11) := box36647_9_gram3_leftRows.map Grid.ofRows
theorem box36647_9_gram3_left_eq : splitChild? row36647Orientation.signs box36647_9_gram3_run0 0 0 4 5 (47626367285479) false = box36647_9_gram3_left := by decide +kernel

def box36647_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram3_run0 0 0 4 5 (47626367285479) true).map Grid.toRows)
def box36647_9_gram3_right : Option (Grid 11) := box36647_9_gram3_rightRows.map Grid.ofRows
theorem box36647_9_gram3_right_eq : splitChild? row36647Orientation.signs box36647_9_gram3_run0 0 0 4 5 (47626367285479) true = box36647_9_gram3_right := by decide +kernel

def box36647_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram3_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_9_gram4_run0 : Option (Grid 11) := box36647_9_gram4_run0Rows.map Grid.ofRows
theorem box36647_9_gram4_run0_eq : (box36647_9_gram3_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram4_run0 := by decide +kernel

theorem box36647_9_gram4_run : box36647_9_gram3_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram4_run0 :=
  box36647_9_gram4_run0_eq

def box36647_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram4_run0 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram4_left : Option (Grid 11) := box36647_9_gram4_leftRows.map Grid.ofRows
theorem box36647_9_gram4_left_eq : splitChild? row36647Orientation.signs box36647_9_gram4_run0 0 0 4 6 (-148219712155364) false = box36647_9_gram4_left := by decide +kernel

def box36647_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram4_run0 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram4_right : Option (Grid 11) := box36647_9_gram4_rightRows.map Grid.ofRows
theorem box36647_9_gram4_right_eq : splitChild? row36647Orientation.signs box36647_9_gram4_run0 0 0 4 6 (-148219712155364) true = box36647_9_gram4_right := by decide +kernel

def box36647_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
def box36647_9_gram5_run0 : Option (Grid 11) := box36647_9_gram5_run0Rows.map Grid.ofRows
theorem box36647_9_gram5_run0_eq : (box36647_9_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_9_gram5_run0 := by decide +kernel

theorem box36647_9_gram5_run : box36647_9_gram4_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_9_gram5_run0 :=
  box36647_9_gram5_run0_eq

def box36647_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram5_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
def box36647_9_gram5_left : Option (Grid 11) := box36647_9_gram5_leftRows.map Grid.ofRows
theorem box36647_9_gram5_left_eq : splitChild? row36647Orientation.signs box36647_9_gram5_run0 0 0 5 6 (47626367285479) false = box36647_9_gram5_left := by decide +kernel

def box36647_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram5_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
def box36647_9_gram5_right : Option (Grid 11) := box36647_9_gram5_rightRows.map Grid.ofRows
theorem box36647_9_gram5_right_eq : splitChild? row36647Orientation.signs box36647_9_gram5_run0 0 0 5 6 (47626367285479) true = box36647_9_gram5_right := by decide +kernel

def box36647_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram5_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
def box36647_9_gram17_run0 : Option (Grid 11) := box36647_9_gram17_run0Rows.map Grid.ofRows
theorem box36647_9_gram17_run0_eq : (box36647_9_gram5_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_9_gram17_run0 := by decide +kernel

theorem box36647_9_gram17_run : box36647_9_gram5_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_9_gram17_run0 :=
  box36647_9_gram17_run0_eq

def box36647_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram17_run0 0 0 5 6 (72774703502950) false).map Grid.toRows)
def box36647_9_gram17_left : Option (Grid 11) := box36647_9_gram17_leftRows.map Grid.ofRows
theorem box36647_9_gram17_left_eq : splitChild? row36647Orientation.signs box36647_9_gram17_run0 0 0 5 6 (72774703502950) false = box36647_9_gram17_left := by decide +kernel

def box36647_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram17_run0 0 0 5 6 (72774703502950) true).map Grid.toRows)
def box36647_9_gram17_right : Option (Grid 11) := box36647_9_gram17_rightRows.map Grid.ofRows
theorem box36647_9_gram17_right_eq : splitChild? row36647Orientation.signs box36647_9_gram17_run0 0 0 5 6 (72774703502950) true = box36647_9_gram17_right := by decide +kernel

theorem box36647_9_gram91_run : box36647_9_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram3_right

def box36647_9_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram3_right 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram91_left : Option (Grid 11) := box36647_9_gram91_leftRows.map Grid.ofRows
theorem box36647_9_gram91_left_eq : splitChild? row36647Orientation.signs box36647_9_gram3_right 0 0 4 6 (-148219712155364) false = box36647_9_gram91_left := by decide +kernel

def box36647_9_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram3_right 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram91_right : Option (Grid 11) := box36647_9_gram91_rightRows.map Grid.ofRows
theorem box36647_9_gram91_right_eq : splitChild? row36647Orientation.signs box36647_9_gram3_right 0 0 4 6 (-148219712155364) true = box36647_9_gram91_right := by decide +kernel

def box36647_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram91_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_9_gram92_run0 : Option (Grid 11) := box36647_9_gram92_run0Rows.map Grid.ofRows
theorem box36647_9_gram92_run0_eq : (box36647_9_gram91_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_9_gram92_run0 := by decide +kernel

theorem box36647_9_gram92_run : box36647_9_gram91_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_9_gram92_run0 :=
  box36647_9_gram92_run0_eq

def box36647_9_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram92_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
def box36647_9_gram92_left : Option (Grid 11) := box36647_9_gram92_leftRows.map Grid.ofRows
theorem box36647_9_gram92_left_eq : splitChild? row36647Orientation.signs box36647_9_gram92_run0 0 0 5 6 (47626367285479) false = box36647_9_gram92_left := by decide +kernel

def box36647_9_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram92_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
def box36647_9_gram92_right : Option (Grid 11) := box36647_9_gram92_rightRows.map Grid.ofRows
theorem box36647_9_gram92_right_eq : splitChild? row36647Orientation.signs box36647_9_gram92_run0 0 0 5 6 (47626367285479) true = box36647_9_gram92_right := by decide +kernel

theorem box36647_9_gram104_run : box36647_9_gram92_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram92_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram92_right

def box36647_9_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram92_right 0 0 4 5 (72774703502950) false).map Grid.toRows)
def box36647_9_gram104_left : Option (Grid 11) := box36647_9_gram104_leftRows.map Grid.ofRows
theorem box36647_9_gram104_left_eq : splitChild? row36647Orientation.signs box36647_9_gram92_right 0 0 4 5 (72774703502950) false = box36647_9_gram104_left := by decide +kernel

def box36647_9_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram92_right 0 0 4 5 (72774703502950) true).map Grid.toRows)
def box36647_9_gram104_right : Option (Grid 11) := box36647_9_gram104_rightRows.map Grid.ofRows
theorem box36647_9_gram104_right_eq : splitChild? row36647Orientation.signs box36647_9_gram92_right 0 0 4 5 (72774703502950) true = box36647_9_gram104_right := by decide +kernel

theorem box36647_9_gram178_run : box36647_9_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram2_right

def box36647_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram2_right 0 0 5 6 (148219712155363) false).map Grid.toRows)
def box36647_9_gram178_left : Option (Grid 11) := box36647_9_gram178_leftRows.map Grid.ofRows
theorem box36647_9_gram178_left_eq : splitChild? row36647Orientation.signs box36647_9_gram2_right 0 0 5 6 (148219712155363) false = box36647_9_gram178_left := by decide +kernel

def box36647_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram2_right 0 0 5 6 (148219712155363) true).map Grid.toRows)
def box36647_9_gram178_right : Option (Grid 11) := box36647_9_gram178_rightRows.map Grid.ofRows
theorem box36647_9_gram178_right_eq : splitChild? row36647Orientation.signs box36647_9_gram2_right 0 0 5 6 (148219712155363) true = box36647_9_gram178_right := by decide +kernel

def box36647_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram178_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_9_gram179_run0 : Option (Grid 11) := box36647_9_gram179_run0Rows.map Grid.ofRows
theorem box36647_9_gram179_run0_eq : (box36647_9_gram178_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_9_gram179_run0 := by decide +kernel

theorem box36647_9_gram179_run : box36647_9_gram178_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_9_gram179_run0 :=
  box36647_9_gram179_run0_eq

def box36647_9_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram179_run0 0 0 4 5 (47626367285479) false).map Grid.toRows)
def box36647_9_gram179_left : Option (Grid 11) := box36647_9_gram179_leftRows.map Grid.ofRows
theorem box36647_9_gram179_left_eq : splitChild? row36647Orientation.signs box36647_9_gram179_run0 0 0 4 5 (47626367285479) false = box36647_9_gram179_left := by decide +kernel

def box36647_9_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram179_run0 0 0 4 5 (47626367285479) true).map Grid.toRows)
def box36647_9_gram179_right : Option (Grid 11) := box36647_9_gram179_rightRows.map Grid.ofRows
theorem box36647_9_gram179_right_eq : splitChild? row36647Orientation.signs box36647_9_gram179_run0 0 0 4 5 (47626367285479) true = box36647_9_gram179_right := by decide +kernel

def box36647_9_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram179_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
def box36647_9_gram180_run0 : Option (Grid 11) := box36647_9_gram180_run0Rows.map Grid.ofRows
theorem box36647_9_gram180_run0_eq : (box36647_9_gram179_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_9_gram180_run0 := by decide +kernel

theorem box36647_9_gram180_run : box36647_9_gram179_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_9_gram180_run0 :=
  box36647_9_gram180_run0_eq

def box36647_9_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram180_run0 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram180_left : Option (Grid 11) := box36647_9_gram180_leftRows.map Grid.ofRows
theorem box36647_9_gram180_left_eq : splitChild? row36647Orientation.signs box36647_9_gram180_run0 0 0 4 6 (-148219712155364) false = box36647_9_gram180_left := by decide +kernel

def box36647_9_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram180_run0 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram180_right : Option (Grid 11) := box36647_9_gram180_rightRows.map Grid.ofRows
theorem box36647_9_gram180_right_eq : splitChild? row36647Orientation.signs box36647_9_gram180_run0 0 0 4 6 (-148219712155364) true = box36647_9_gram180_right := by decide +kernel

def box36647_9_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram180_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_9_gram181_run0 : Option (Grid 11) := box36647_9_gram181_run0Rows.map Grid.ofRows
theorem box36647_9_gram181_run0_eq : (box36647_9_gram180_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_9_gram181_run0 := by decide +kernel

theorem box36647_9_gram181_run : box36647_9_gram180_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_9_gram181_run0 :=
  box36647_9_gram181_run0_eq

def box36647_9_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram181_run0 0 0 5 6 (123071375937892) false).map Grid.toRows)
def box36647_9_gram181_left : Option (Grid 11) := box36647_9_gram181_leftRows.map Grid.ofRows
theorem box36647_9_gram181_left_eq : splitChild? row36647Orientation.signs box36647_9_gram181_run0 0 0 5 6 (123071375937892) false = box36647_9_gram181_left := by decide +kernel

def box36647_9_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram181_run0 0 0 5 6 (123071375937892) true).map Grid.toRows)
def box36647_9_gram181_right : Option (Grid 11) := box36647_9_gram181_rightRows.map Grid.ofRows
theorem box36647_9_gram181_right_eq : splitChild? row36647Orientation.signs box36647_9_gram181_run0 0 0 5 6 (123071375937892) true = box36647_9_gram181_right := by decide +kernel

def box36647_9_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram181_right.bind (run row36647Orientation.signs 2 0xa2655062))).map Grid.toRows)
def box36647_9_gram217_run0 : Option (Grid 11) := box36647_9_gram217_run0Rows.map Grid.ofRows
theorem box36647_9_gram217_run0_eq : (box36647_9_gram181_right.bind (run row36647Orientation.signs 2 0xa2655062)) = box36647_9_gram217_run0 := by decide +kernel

theorem box36647_9_gram217_run : box36647_9_gram181_right.bind (run row36647Orientation.signs 2 0xa2655062) = box36647_9_gram217_run0 :=
  box36647_9_gram217_run0_eq

def box36647_9_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram217_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
def box36647_9_gram217_left : Option (Grid 11) := box36647_9_gram217_leftRows.map Grid.ofRows
theorem box36647_9_gram217_left_eq : splitChild? row36647Orientation.signs box36647_9_gram217_run0 0 0 4 5 (22478031068008) false = box36647_9_gram217_left := by decide +kernel

def box36647_9_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram217_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
def box36647_9_gram217_right : Option (Grid 11) := box36647_9_gram217_rightRows.map Grid.ofRows
theorem box36647_9_gram217_right_eq : splitChild? row36647Orientation.signs box36647_9_gram217_run0 0 0 4 5 (22478031068008) true = box36647_9_gram217_right := by decide +kernel

theorem box36647_9_gram273_run : box36647_9_gram179_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram179_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram179_right

def box36647_9_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram179_right 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram273_left : Option (Grid 11) := box36647_9_gram273_leftRows.map Grid.ofRows
theorem box36647_9_gram273_left_eq : splitChild? row36647Orientation.signs box36647_9_gram179_right 0 0 4 6 (-148219712155364) false = box36647_9_gram273_left := by decide +kernel

def box36647_9_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram179_right 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram273_right : Option (Grid 11) := box36647_9_gram273_rightRows.map Grid.ofRows
theorem box36647_9_gram273_right_eq : splitChild? row36647Orientation.signs box36647_9_gram179_right 0 0 4 6 (-148219712155364) true = box36647_9_gram273_right := by decide +kernel

def box36647_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram273_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_9_gram274_run0 : Option (Grid 11) := box36647_9_gram274_run0Rows.map Grid.ofRows
theorem box36647_9_gram274_run0_eq : (box36647_9_gram273_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_9_gram274_run0 := by decide +kernel

theorem box36647_9_gram274_run : box36647_9_gram273_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_9_gram274_run0 :=
  box36647_9_gram274_run0_eq

def box36647_9_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_run0 0 0 4 5 (72774703502950) false).map Grid.toRows)
def box36647_9_gram274_left : Option (Grid 11) := box36647_9_gram274_leftRows.map Grid.ofRows
theorem box36647_9_gram274_left_eq : splitChild? row36647Orientation.signs box36647_9_gram274_run0 0 0 4 5 (72774703502950) false = box36647_9_gram274_left := by decide +kernel

def box36647_9_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_run0 0 0 4 5 (72774703502950) true).map Grid.toRows)
def box36647_9_gram274_right : Option (Grid 11) := box36647_9_gram274_rightRows.map Grid.ofRows
theorem box36647_9_gram274_right_eq : splitChild? row36647Orientation.signs box36647_9_gram274_run0 0 0 4 5 (72774703502950) true = box36647_9_gram274_right := by decide +kernel

theorem box36647_9_gram275_run : box36647_9_gram274_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram274_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram274_left

def box36647_9_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_left 0 0 5 6 (123071375937892) false).map Grid.toRows)
def box36647_9_gram275_left : Option (Grid 11) := box36647_9_gram275_leftRows.map Grid.ofRows
theorem box36647_9_gram275_left_eq : splitChild? row36647Orientation.signs box36647_9_gram274_left 0 0 5 6 (123071375937892) false = box36647_9_gram275_left := by decide +kernel

def box36647_9_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram274_left 0 0 5 6 (123071375937892) true).map Grid.toRows)
def box36647_9_gram275_right : Option (Grid 11) := box36647_9_gram275_rightRows.map Grid.ofRows
theorem box36647_9_gram275_right_eq : splitChild? row36647Orientation.signs box36647_9_gram274_left 0 0 5 6 (123071375937892) true = box36647_9_gram275_right := by decide +kernel

def box36647_9_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram178_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a26550627652))).map Grid.toRows)
def box36647_9_gram354_run0 : Option (Grid 11) := box36647_9_gram354_run0Rows.map Grid.ofRows
theorem box36647_9_gram354_run0_eq : (box36647_9_gram178_right.bind (run row36647Orientation.signs 8 0x215050626052506260529276a26550627652)) = box36647_9_gram354_run0 := by decide +kernel

def box36647_9_gram354_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram354_run0.bind (run row36647Orientation.signs 1 0x2150))).map Grid.toRows)
def box36647_9_gram354_run8 : Option (Grid 11) := box36647_9_gram354_run8Rows.map Grid.ofRows
theorem box36647_9_gram354_run8_eq : (box36647_9_gram354_run0.bind (run row36647Orientation.signs 1 0x2150)) = box36647_9_gram354_run8 := by decide +kernel

theorem box36647_9_gram354_run : box36647_9_gram178_right.bind (run row36647Orientation.signs 9 0x215050626052506260529276a26550627652) = box36647_9_gram354_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x215050626052506260529276a26550627652 box36647_9_gram354_run0_eq (box36647_9_gram354_run8_eq)

def box36647_9_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_run8 0 0 4 5 (47626367285479) false).map Grid.toRows)
def box36647_9_gram354_left : Option (Grid 11) := box36647_9_gram354_leftRows.map Grid.ofRows
theorem box36647_9_gram354_left_eq : splitChild? row36647Orientation.signs box36647_9_gram354_run8 0 0 4 5 (47626367285479) false = box36647_9_gram354_left := by decide +kernel

def box36647_9_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_run8 0 0 4 5 (47626367285479) true).map Grid.toRows)
def box36647_9_gram354_right : Option (Grid 11) := box36647_9_gram354_rightRows.map Grid.ofRows
theorem box36647_9_gram354_right_eq : splitChild? row36647Orientation.signs box36647_9_gram354_run8 0 0 4 5 (47626367285479) true = box36647_9_gram354_right := by decide +kernel

theorem box36647_9_gram355_run : box36647_9_gram354_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram354_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram354_left

def box36647_9_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_left 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram355_left : Option (Grid 11) := box36647_9_gram355_leftRows.map Grid.ofRows
theorem box36647_9_gram355_left_eq : splitChild? row36647Orientation.signs box36647_9_gram354_left 0 0 4 6 (-148219712155364) false = box36647_9_gram355_left := by decide +kernel

def box36647_9_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram354_left 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram355_right : Option (Grid 11) := box36647_9_gram355_rightRows.map Grid.ofRows
theorem box36647_9_gram355_right_eq : splitChild? row36647Orientation.signs box36647_9_gram354_left 0 0 4 6 (-148219712155364) true = box36647_9_gram355_right := by decide +kernel

def box36647_9_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram355_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_9_gram356_run0 : Option (Grid 11) := box36647_9_gram356_run0Rows.map Grid.ofRows
theorem box36647_9_gram356_run0_eq : (box36647_9_gram355_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_9_gram356_run0 := by decide +kernel

theorem box36647_9_gram356_run : box36647_9_gram355_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_9_gram356_run0 :=
  box36647_9_gram356_run0_eq

def box36647_9_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram356_run0 0 0 5 6 (173368048372834) false).map Grid.toRows)
def box36647_9_gram356_left : Option (Grid 11) := box36647_9_gram356_leftRows.map Grid.ofRows
theorem box36647_9_gram356_left_eq : splitChild? row36647Orientation.signs box36647_9_gram356_run0 0 0 5 6 (173368048372834) false = box36647_9_gram356_left := by decide +kernel

def box36647_9_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram356_run0 0 0 5 6 (173368048372834) true).map Grid.toRows)
def box36647_9_gram356_right : Option (Grid 11) := box36647_9_gram356_rightRows.map Grid.ofRows
theorem box36647_9_gram356_right_eq : splitChild? row36647Orientation.signs box36647_9_gram356_run0 0 0 5 6 (173368048372834) true = box36647_9_gram356_right := by decide +kernel

def box36647_9_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram356_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
def box36647_9_gram357_run0 : Option (Grid 11) := box36647_9_gram357_run0Rows.map Grid.ofRows
theorem box36647_9_gram357_run0_eq : (box36647_9_gram356_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_9_gram357_run0 := by decide +kernel

theorem box36647_9_gram357_run : box36647_9_gram356_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_9_gram357_run0 :=
  box36647_9_gram357_run0_eq

def box36647_9_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram357_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
def box36647_9_gram357_left : Option (Grid 11) := box36647_9_gram357_leftRows.map Grid.ofRows
theorem box36647_9_gram357_left_eq : splitChild? row36647Orientation.signs box36647_9_gram357_run0 0 0 4 5 (22478031068008) false = box36647_9_gram357_left := by decide +kernel

def box36647_9_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram357_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
def box36647_9_gram357_right : Option (Grid 11) := box36647_9_gram357_rightRows.map Grid.ofRows
theorem box36647_9_gram357_right_eq : splitChild? row36647Orientation.signs box36647_9_gram357_run0 0 0 4 5 (22478031068008) true = box36647_9_gram357_right := by decide +kernel

def box36647_9_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram356_right.bind (run row36647Orientation.signs 5 0x76a5a752a05221a5a265))).map Grid.toRows)
def box36647_9_gram418_run0 : Option (Grid 11) := box36647_9_gram418_run0Rows.map Grid.ofRows
theorem box36647_9_gram418_run0_eq : (box36647_9_gram356_right.bind (run row36647Orientation.signs 5 0x76a5a752a05221a5a265)) = box36647_9_gram418_run0 := by decide +kernel

theorem box36647_9_gram418_run : box36647_9_gram356_right.bind (run row36647Orientation.signs 5 0x76a5a752a05221a5a265) = box36647_9_gram418_run0 :=
  box36647_9_gram418_run0_eq

def box36647_9_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram418_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
def box36647_9_gram418_left : Option (Grid 11) := box36647_9_gram418_leftRows.map Grid.ofRows
theorem box36647_9_gram418_left_eq : splitChild? row36647Orientation.signs box36647_9_gram418_run0 0 0 4 5 (22478031068008) false = box36647_9_gram418_left := by decide +kernel

def box36647_9_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram418_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
def box36647_9_gram418_right : Option (Grid 11) := box36647_9_gram418_rightRows.map Grid.ofRows
theorem box36647_9_gram418_right_eq : splitChild? row36647Orientation.signs box36647_9_gram418_run0 0 0 4 5 (22478031068008) true = box36647_9_gram418_right := by decide +kernel

def box36647_9_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041))).map Grid.toRows)
def box36647_9_gram546_run0 : Option (Grid 11) := box36647_9_gram546_run0Rows.map Grid.ofRows
theorem box36647_9_gram546_run0_eq : (box36647_9_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041)) = box36647_9_gram546_run0 := by decide +kernel

theorem box36647_9_gram546_run : box36647_9_gram0_right.bind (run row36647Orientation.signs 2 0xa4515041) = box36647_9_gram546_run0 :=
  box36647_9_gram546_run0_eq

def box36647_9_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_run0 0 0 4 6 (-97923039720422) false).map Grid.toRows)
def box36647_9_gram546_left : Option (Grid 11) := box36647_9_gram546_leftRows.map Grid.ofRows
theorem box36647_9_gram546_left_eq : splitChild? row36647Orientation.signs box36647_9_gram546_run0 0 0 4 6 (-97923039720422) false = box36647_9_gram546_left := by decide +kernel

def box36647_9_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_run0 0 0 4 6 (-97923039720422) true).map Grid.toRows)
def box36647_9_gram546_right : Option (Grid 11) := box36647_9_gram546_rightRows.map Grid.ofRows
theorem box36647_9_gram546_right_eq : splitChild? row36647Orientation.signs box36647_9_gram546_run0 0 0 4 6 (-97923039720422) true = box36647_9_gram546_right := by decide +kernel

theorem box36647_9_gram547_run : box36647_9_gram546_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram546_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram546_left

def box36647_9_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_left 0 0 5 6 (97923039720421) false).map Grid.toRows)
def box36647_9_gram547_left : Option (Grid 11) := box36647_9_gram547_leftRows.map Grid.ofRows
theorem box36647_9_gram547_left_eq : splitChild? row36647Orientation.signs box36647_9_gram546_left 0 0 5 6 (97923039720421) false = box36647_9_gram547_left := by decide +kernel

def box36647_9_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram546_left 0 0 5 6 (97923039720421) true).map Grid.toRows)
def box36647_9_gram547_right : Option (Grid 11) := box36647_9_gram547_rightRows.map Grid.ofRows
theorem box36647_9_gram547_right_eq : splitChild? row36647Orientation.signs box36647_9_gram546_left 0 0 5 6 (97923039720421) true = box36647_9_gram547_right := by decide +kernel

def box36647_9_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram547_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_9_gram548_run0 : Option (Grid 11) := box36647_9_gram548_run0Rows.map Grid.ofRows
theorem box36647_9_gram548_run0_eq : (box36647_9_gram547_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_9_gram548_run0 := by decide +kernel

theorem box36647_9_gram548_run : box36647_9_gram547_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_9_gram548_run0 :=
  box36647_9_gram548_run0_eq

def box36647_9_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram548_run0 0 0 4 5 (148219712155363) false).map Grid.toRows)
def box36647_9_gram548_left : Option (Grid 11) := box36647_9_gram548_leftRows.map Grid.ofRows
theorem box36647_9_gram548_left_eq : splitChild? row36647Orientation.signs box36647_9_gram548_run0 0 0 4 5 (148219712155363) false = box36647_9_gram548_left := by decide +kernel

def box36647_9_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram548_run0 0 0 4 5 (148219712155363) true).map Grid.toRows)
def box36647_9_gram548_right : Option (Grid 11) := box36647_9_gram548_rightRows.map Grid.ofRows
theorem box36647_9_gram548_right_eq : splitChild? row36647Orientation.signs box36647_9_gram548_run0 0 0 4 5 (148219712155363) true = box36647_9_gram548_right := by decide +kernel

theorem box36647_9_gram549_run : box36647_9_gram548_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram548_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram548_left

def box36647_9_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram548_left 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram549_left : Option (Grid 11) := box36647_9_gram549_leftRows.map Grid.ofRows
theorem box36647_9_gram549_left_eq : splitChild? row36647Orientation.signs box36647_9_gram548_left 0 0 4 6 (-148219712155364) false = box36647_9_gram549_left := by decide +kernel

def box36647_9_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram548_left 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram549_right : Option (Grid 11) := box36647_9_gram549_rightRows.map Grid.ofRows
theorem box36647_9_gram549_right_eq : splitChild? row36647Orientation.signs box36647_9_gram548_left 0 0 4 6 (-148219712155364) true = box36647_9_gram549_right := by decide +kernel

def box36647_9_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram549_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_9_gram550_run0 : Option (Grid 11) := box36647_9_gram550_run0Rows.map Grid.ofRows
theorem box36647_9_gram550_run0_eq : (box36647_9_gram549_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_9_gram550_run0 := by decide +kernel

theorem box36647_9_gram550_run : box36647_9_gram549_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_9_gram550_run0 :=
  box36647_9_gram550_run0_eq

def box36647_9_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram550_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
def box36647_9_gram550_left : Option (Grid 11) := box36647_9_gram550_leftRows.map Grid.ofRows
theorem box36647_9_gram550_left_eq : splitChild? row36647Orientation.signs box36647_9_gram550_run0 0 0 5 6 (47626367285479) false = box36647_9_gram550_left := by decide +kernel

def box36647_9_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram550_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
def box36647_9_gram550_right : Option (Grid 11) := box36647_9_gram550_rightRows.map Grid.ofRows
theorem box36647_9_gram550_right_eq : splitChild? row36647Orientation.signs box36647_9_gram550_run0 0 0 5 6 (47626367285479) true = box36647_9_gram550_right := by decide +kernel

theorem box36647_9_gram558_run : box36647_9_gram550_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram550_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram550_right

def box36647_9_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram550_right 0 0 4 5 (123071375937892) false).map Grid.toRows)
def box36647_9_gram558_left : Option (Grid 11) := box36647_9_gram558_leftRows.map Grid.ofRows
theorem box36647_9_gram558_left_eq : splitChild? row36647Orientation.signs box36647_9_gram550_right 0 0 4 5 (123071375937892) false = box36647_9_gram558_left := by decide +kernel

def box36647_9_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram550_right 0 0 4 5 (123071375937892) true).map Grid.toRows)
def box36647_9_gram558_right : Option (Grid 11) := box36647_9_gram558_rightRows.map Grid.ofRows
theorem box36647_9_gram558_right_eq : splitChild? row36647Orientation.signs box36647_9_gram550_right 0 0 4 5 (123071375937892) true = box36647_9_gram558_right := by decide +kernel

def box36647_9_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram548_right.bind (run row36647Orientation.signs 7 0x2150405195415041a45140515041))).map Grid.toRows)
def box36647_9_gram626_run0 : Option (Grid 11) := box36647_9_gram626_run0Rows.map Grid.ofRows
theorem box36647_9_gram626_run0_eq : (box36647_9_gram548_right.bind (run row36647Orientation.signs 7 0x2150405195415041a45140515041)) = box36647_9_gram626_run0 := by decide +kernel

theorem box36647_9_gram626_run : box36647_9_gram548_right.bind (run row36647Orientation.signs 7 0x2150405195415041a45140515041) = box36647_9_gram626_run0 :=
  box36647_9_gram626_run0_eq

def box36647_9_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram626_run0 0 0 4 6 (-148219712155364) false).map Grid.toRows)
def box36647_9_gram626_left : Option (Grid 11) := box36647_9_gram626_leftRows.map Grid.ofRows
theorem box36647_9_gram626_left_eq : splitChild? row36647Orientation.signs box36647_9_gram626_run0 0 0 4 6 (-148219712155364) false = box36647_9_gram626_left := by decide +kernel

def box36647_9_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram626_run0 0 0 4 6 (-148219712155364) true).map Grid.toRows)
def box36647_9_gram626_right : Option (Grid 11) := box36647_9_gram626_rightRows.map Grid.ofRows
theorem box36647_9_gram626_right_eq : splitChild? row36647Orientation.signs box36647_9_gram626_run0 0 0 4 6 (-148219712155364) true = box36647_9_gram626_right := by decide +kernel

def box36647_9_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram626_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_9_gram627_run0 : Option (Grid 11) := box36647_9_gram627_run0Rows.map Grid.ofRows
theorem box36647_9_gram627_run0_eq : (box36647_9_gram626_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_9_gram627_run0 := by decide +kernel

theorem box36647_9_gram627_run : box36647_9_gram626_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_9_gram627_run0 :=
  box36647_9_gram627_run0_eq

def box36647_9_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram627_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
def box36647_9_gram627_left : Option (Grid 11) := box36647_9_gram627_leftRows.map Grid.ofRows
theorem box36647_9_gram627_left_eq : splitChild? row36647Orientation.signs box36647_9_gram627_run0 0 0 5 6 (47626367285479) false = box36647_9_gram627_left := by decide +kernel

def box36647_9_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram627_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
def box36647_9_gram627_right : Option (Grid 11) := box36647_9_gram627_rightRows.map Grid.ofRows
theorem box36647_9_gram627_right_eq : splitChild? row36647Orientation.signs box36647_9_gram627_run0 0 0 5 6 (47626367285479) true = box36647_9_gram627_right := by decide +kernel

def box36647_9_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram547_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_9_gram663_run0 : Option (Grid 11) := box36647_9_gram663_run0Rows.map Grid.ofRows
theorem box36647_9_gram663_run0_eq : (box36647_9_gram547_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_9_gram663_run0 := by decide +kernel

theorem box36647_9_gram663_run : box36647_9_gram547_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_9_gram663_run0 :=
  box36647_9_gram663_run0_eq

def box36647_9_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram663_run0 0 0 4 5 (148219712155363) false).map Grid.toRows)
def box36647_9_gram663_left : Option (Grid 11) := box36647_9_gram663_leftRows.map Grid.ofRows
theorem box36647_9_gram663_left_eq : splitChild? row36647Orientation.signs box36647_9_gram663_run0 0 0 4 5 (148219712155363) false = box36647_9_gram663_left := by decide +kernel

def box36647_9_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram663_run0 0 0 4 5 (148219712155363) true).map Grid.toRows)
def box36647_9_gram663_right : Option (Grid 11) := box36647_9_gram663_rightRows.map Grid.ofRows
theorem box36647_9_gram663_right_eq : splitChild? row36647Orientation.signs box36647_9_gram663_run0 0 0 4 5 (148219712155363) true = box36647_9_gram663_right := by decide +kernel

theorem box36647_9_gram664_run : box36647_9_gram663_left.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram663_left :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram663_left

def box36647_9_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram663_left 0 0 5 6 (148219712155363) false).map Grid.toRows)
def box36647_9_gram664_left : Option (Grid 11) := box36647_9_gram664_leftRows.map Grid.ofRows
theorem box36647_9_gram664_left_eq : splitChild? row36647Orientation.signs box36647_9_gram663_left 0 0 5 6 (148219712155363) false = box36647_9_gram664_left := by decide +kernel

def box36647_9_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram663_left 0 0 5 6 (148219712155363) true).map Grid.toRows)
def box36647_9_gram664_right : Option (Grid 11) := box36647_9_gram664_rightRows.map Grid.ofRows
theorem box36647_9_gram664_right_eq : splitChild? row36647Orientation.signs box36647_9_gram663_left 0 0 5 6 (148219712155363) true = box36647_9_gram664_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
