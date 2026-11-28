module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22006_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box22006_12_start : Option (Grid 12) := box22006_12_startRows.map Grid.ofRows
theorem box22006_12_start_eq : (some (angleStart row22006Pattern row22006Cuts (208959985835573, 209329421742506))) = box22006_12_start := by decide +kernel

def box22006_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_start.bind (run row22006Orientation.signs 16 0x213032102153b7628051502121303210a3977385b28561852185658121303210))).map Grid.toRows)
def box22006_12_gram0_run0 : Option (Grid 12) := box22006_12_gram0_run0Rows.map Grid.ofRows
theorem box22006_12_gram0_run0_eq : (box22006_12_start.bind (run row22006Orientation.signs 16 0x213032102153b7628051502121303210a3977385b28561852185658121303210)) = box22006_12_gram0_run0 := by decide +kernel

theorem box22006_12_gram0_run : box22006_12_start.bind (run row22006Orientation.signs 16 0x213032102153b7628051502121303210a3977385b28561852185658121303210) = box22006_12_gram0_run0 :=
  box22006_12_gram0_run0_eq

def box22006_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram0_run0 0 0 7 11 (-114810394951943) false).map Grid.toRows)
def box22006_12_gram0_left : Option (Grid 12) := box22006_12_gram0_leftRows.map Grid.ofRows
theorem box22006_12_gram0_left_eq : splitChild? row22006Orientation.signs box22006_12_gram0_run0 0 0 7 11 (-114810394951943) false = box22006_12_gram0_left := by decide +kernel

def box22006_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram0_run0 0 0 7 11 (-114810394951943) true).map Grid.toRows)
def box22006_12_gram0_right : Option (Grid 12) := box22006_12_gram0_rightRows.map Grid.ofRows
theorem box22006_12_gram0_right_eq : splitChild? row22006Orientation.signs box22006_12_gram0_run0 0 0 7 11 (-114810394951943) true = box22006_12_gram0_right := by decide +kernel

def box22006_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram0_right.bind (run row22006Orientation.signs 16 0x2130321082532153213032102153213032102153213032102130321021533210))).map Grid.toRows)
def box22006_12_gram2_run0 : Option (Grid 12) := box22006_12_gram2_run0Rows.map Grid.ofRows
theorem box22006_12_gram2_run0_eq : (box22006_12_gram0_right.bind (run row22006Orientation.signs 16 0x2130321082532153213032102153213032102153213032102130321021533210)) = box22006_12_gram2_run0 := by decide +kernel

theorem box22006_12_gram2_run : box22006_12_gram0_right.bind (run row22006Orientation.signs 16 0x2130321082532153213032102153213032102153213032102130321021533210) = box22006_12_gram2_run0 :=
  box22006_12_gram2_run0_eq

def box22006_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_run0 0 0 6 11 (95823737067911) false).map Grid.toRows)
def box22006_12_gram2_left : Option (Grid 12) := box22006_12_gram2_leftRows.map Grid.ofRows
theorem box22006_12_gram2_left_eq : splitChild? row22006Orientation.signs box22006_12_gram2_run0 0 0 6 11 (95823737067911) false = box22006_12_gram2_left := by decide +kernel

def box22006_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_run0 0 0 6 11 (95823737067911) true).map Grid.toRows)
def box22006_12_gram2_right : Option (Grid 12) := box22006_12_gram2_rightRows.map Grid.ofRows
theorem box22006_12_gram2_right_eq : splitChild? row22006Orientation.signs box22006_12_gram2_run0 0 0 6 11 (95823737067911) true = box22006_12_gram2_right := by decide +kernel

theorem box22006_12_gram3_run : box22006_12_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_12_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_12_gram2_left

def box22006_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_left 0 0 7 11 (-71794378605327) false).map Grid.toRows)
def box22006_12_gram3_left : Option (Grid 12) := box22006_12_gram3_leftRows.map Grid.ofRows
theorem box22006_12_gram3_left_eq : splitChild? row22006Orientation.signs box22006_12_gram2_left 0 0 7 11 (-71794378605327) false = box22006_12_gram3_left := by decide +kernel

def box22006_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram2_left 0 0 7 11 (-71794378605327) true).map Grid.toRows)
def box22006_12_gram3_right : Option (Grid 12) := box22006_12_gram3_rightRows.map Grid.ofRows
theorem box22006_12_gram3_right_eq : splitChild? row22006Orientation.signs box22006_12_gram2_left 0 0 7 11 (-71794378605327) true = box22006_12_gram3_right := by decide +kernel

def box22006_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_12_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397))).map Grid.toRows)
def box22006_12_gram4_run0 : Option (Grid 12) := box22006_12_gram4_run0Rows.map Grid.ofRows
theorem box22006_12_gram4_run0_eq : (box22006_12_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397)) = box22006_12_gram4_run0 := by decide +kernel

theorem box22006_12_gram4_run : box22006_12_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397) = box22006_12_gram4_run0 :=
  box22006_12_gram4_run0_eq

def box22006_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_run0 0 0 6 11 (62301049663310) false).map Grid.toRows)
def box22006_12_gram4_left : Option (Grid 12) := box22006_12_gram4_leftRows.map Grid.ofRows
theorem box22006_12_gram4_left_eq : splitChild? row22006Orientation.signs box22006_12_gram4_run0 0 0 6 11 (62301049663310) false = box22006_12_gram4_left := by decide +kernel

def box22006_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_12_gram4_run0 0 0 6 11 (62301049663310) true).map Grid.toRows)
def box22006_12_gram4_right : Option (Grid 12) := box22006_12_gram4_rightRows.map Grid.ofRows
theorem box22006_12_gram4_right_eq : splitChild? row22006Orientation.signs box22006_12_gram4_run0 0 0 6 11 (62301049663310) true = box22006_12_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
