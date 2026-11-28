module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30502_12_start : Option (Grid 12) := box30502_12_startRows.map Grid.ofRows
theorem box30502_12_start_eq : (some (angleStart row30502Pattern row30502Cuts (208221114021707, 208590549928640))) = box30502_12_start := by decide +kernel

def box30502_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_start.bind (run row30502Orientation.signs 3 0x74957692b682))).map Grid.toRows)
def box30502_12_gram0_run0 : Option (Grid 12) := box30502_12_gram0_run0Rows.map Grid.ofRows
theorem box30502_12_gram0_run0_eq : (box30502_12_start.bind (run row30502Orientation.signs 3 0x74957692b682)) = box30502_12_gram0_run0 := by decide +kernel

theorem box30502_12_gram0_run : box30502_12_start.bind (run row30502Orientation.signs 3 0x74957692b682) = box30502_12_gram0_run0 :=
  box30502_12_gram0_run0_eq

def box30502_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram0_run0 0 0 2 3 (113718984572452) false).map Grid.toRows)
def box30502_12_gram0_left : Option (Grid 12) := box30502_12_gram0_leftRows.map Grid.ofRows
theorem box30502_12_gram0_left_eq : splitChild? row30502Orientation.signs box30502_12_gram0_run0 0 0 2 3 (113718984572452) false = box30502_12_gram0_left := by decide +kernel

def box30502_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram0_run0 0 0 2 3 (113718984572452) true).map Grid.toRows)
def box30502_12_gram0_right : Option (Grid 12) := box30502_12_gram0_rightRows.map Grid.ofRows
theorem box30502_12_gram0_right_eq : splitChild? row30502Orientation.signs box30502_12_gram0_run0 0 0 2 3 (113718984572452) true = box30502_12_gram0_right := by decide +kernel

theorem box30502_12_gram1_run : box30502_12_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_12_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_12_gram0_left

def box30502_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram0_left 0 0 0 5 (131919912123289) false).map Grid.toRows)
def box30502_12_gram1_left : Option (Grid 12) := box30502_12_gram1_leftRows.map Grid.ofRows
theorem box30502_12_gram1_left_eq : splitChild? row30502Orientation.signs box30502_12_gram0_left 0 0 0 5 (131919912123289) false = box30502_12_gram1_left := by decide +kernel

def box30502_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram0_left 0 0 0 5 (131919912123289) true).map Grid.toRows)
def box30502_12_gram1_right : Option (Grid 12) := box30502_12_gram1_rightRows.map Grid.ofRows
theorem box30502_12_gram1_right_eq : splitChild? row30502Orientation.signs box30502_12_gram0_left 0 0 0 5 (131919912123289) true = box30502_12_gram1_right := by decide +kernel

theorem box30502_12_gram7_run : box30502_12_gram1_right.bind (run row30502Orientation.signs 0 0x0) = box30502_12_gram1_right :=
  run_from_zero row30502Orientation.signs 0 box30502_12_gram1_right

def box30502_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram1_right 0 0 2 3 (70153573028455) false).map Grid.toRows)
def box30502_12_gram7_left : Option (Grid 12) := box30502_12_gram7_leftRows.map Grid.ofRows
theorem box30502_12_gram7_left_eq : splitChild? row30502Orientation.signs box30502_12_gram1_right 0 0 2 3 (70153573028455) false = box30502_12_gram7_left := by decide +kernel

def box30502_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram1_right 0 0 2 3 (70153573028455) true).map Grid.toRows)
def box30502_12_gram7_right : Option (Grid 12) := box30502_12_gram7_rightRows.map Grid.ofRows
theorem box30502_12_gram7_right_eq : splitChild? row30502Orientation.signs box30502_12_gram1_right 0 0 2 3 (70153573028455) true = box30502_12_gram7_right := by decide +kernel

def box30502_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
def box30502_12_gram9_run0 : Option (Grid 12) := box30502_12_gram9_run0Rows.map Grid.ofRows
theorem box30502_12_gram9_run0_eq : (box30502_12_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_12_gram9_run0 := by decide +kernel

theorem box30502_12_gram9_run : box30502_12_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_12_gram9_run0 :=
  box30502_12_gram9_run0_eq

def box30502_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram9_run0 0 0 0 5 (170255231025964) false).map Grid.toRows)
def box30502_12_gram9_left : Option (Grid 12) := box30502_12_gram9_leftRows.map Grid.ofRows
theorem box30502_12_gram9_left_eq : splitChild? row30502Orientation.signs box30502_12_gram9_run0 0 0 0 5 (170255231025964) false = box30502_12_gram9_left := by decide +kernel

def box30502_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram9_run0 0 0 0 5 (170255231025964) true).map Grid.toRows)
def box30502_12_gram9_right : Option (Grid 12) := box30502_12_gram9_rightRows.map Grid.ofRows
theorem box30502_12_gram9_right_eq : splitChild? row30502Orientation.signs box30502_12_gram9_run0 0 0 0 5 (170255231025964) true = box30502_12_gram9_right := by decide +kernel

def box30502_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150))).map Grid.toRows)
def box30502_12_gram19_run0 : Option (Grid 12) := box30502_12_gram19_run0Rows.map Grid.ofRows
theorem box30502_12_gram19_run0_eq : (box30502_12_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150)) = box30502_12_gram19_run0 := by decide +kernel

theorem box30502_12_gram19_run : box30502_12_gram9_right.bind (run row30502Orientation.signs 5 0x91757120216060522150) = box30502_12_gram19_run0 :=
  box30502_12_gram19_run0_eq

def box30502_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram19_run0 0 0 2 3 (91936278800453) false).map Grid.toRows)
def box30502_12_gram19_left : Option (Grid 12) := box30502_12_gram19_leftRows.map Grid.ofRows
theorem box30502_12_gram19_left_eq : splitChild? row30502Orientation.signs box30502_12_gram19_run0 0 0 2 3 (91936278800453) false = box30502_12_gram19_left := by decide +kernel

def box30502_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram19_run0 0 0 2 3 (91936278800453) true).map Grid.toRows)
def box30502_12_gram19_right : Option (Grid 12) := box30502_12_gram19_rightRows.map Grid.ofRows
theorem box30502_12_gram19_right_eq : splitChild? row30502Orientation.signs box30502_12_gram19_run0 0 0 2 3 (91936278800453) true = box30502_12_gram19_right := by decide +kernel

def box30502_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_12_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832))).map Grid.toRows)
def box30502_12_gram46_run0 : Option (Grid 12) := box30502_12_gram46_run0Rows.map Grid.ofRows
theorem box30502_12_gram46_run0_eq : (box30502_12_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832)) = box30502_12_gram46_run0 := by decide +kernel

theorem box30502_12_gram46_run : box30502_12_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832) = box30502_12_gram46_run0 :=
  box30502_12_gram46_run0_eq

def box30502_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram46_run0 0 0 0 5 (131919912123289) false).map Grid.toRows)
def box30502_12_gram46_left : Option (Grid 12) := box30502_12_gram46_leftRows.map Grid.ofRows
theorem box30502_12_gram46_left_eq : splitChild? row30502Orientation.signs box30502_12_gram46_run0 0 0 0 5 (131919912123289) false = box30502_12_gram46_left := by decide +kernel

def box30502_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_12_gram46_run0 0 0 0 5 (131919912123289) true).map Grid.toRows)
def box30502_12_gram46_right : Option (Grid 12) := box30502_12_gram46_rightRows.map Grid.ofRows
theorem box30502_12_gram46_right_eq : splitChild? row30502Orientation.signs box30502_12_gram46_run0 0 0 0 5 (131919912123289) true = box30502_12_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
