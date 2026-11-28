module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11104 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11104_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11104Pattern row11104Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11104_14_start : Option (Grid 12) := box11104_14_startRows.map Grid.ofRows
theorem box11104_14_start_eq : (some (angleStart row11104Pattern row11104Cuts (208959985835573, 209329421742506))) = box11104_14_start := by decide +kernel

def box11104_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_start.bind (run row11104Orientation.signs 4 0xa7b9b5a95142a042))).map Grid.toRows)
def box11104_14_gram0_run0 : Option (Grid 12) := box11104_14_gram0_run0Rows.map Grid.ofRows
theorem box11104_14_gram0_run0_eq : (box11104_14_start.bind (run row11104Orientation.signs 4 0xa7b9b5a95142a042)) = box11104_14_gram0_run0 := by decide +kernel

theorem box11104_14_gram0_run : box11104_14_start.bind (run row11104Orientation.signs 4 0xa7b9b5a95142a042) = box11104_14_gram0_run0 :=
  box11104_14_gram0_run0_eq

def box11104_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram0_run0 0 0 3 6 (111162802764817) false).map Grid.toRows)
def box11104_14_gram0_left : Option (Grid 12) := box11104_14_gram0_leftRows.map Grid.ofRows
theorem box11104_14_gram0_left_eq : splitChild? row11104Orientation.signs box11104_14_gram0_run0 0 0 3 6 (111162802764817) false = box11104_14_gram0_left := by decide +kernel

def box11104_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram0_run0 0 0 3 6 (111162802764817) true).map Grid.toRows)
def box11104_14_gram0_right : Option (Grid 12) := box11104_14_gram0_rightRows.map Grid.ofRows
theorem box11104_14_gram0_right_eq : splitChild? row11104Orientation.signs box11104_14_gram0_run0 0 0 3 6 (111162802764817) true = box11104_14_gram0_right := by decide +kernel

theorem box11104_14_gram1_run : box11104_14_gram0_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram0_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram0_left

def box11104_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram0_left 0 0 3 4 (105567968823889) false).map Grid.toRows)
def box11104_14_gram1_left : Option (Grid 12) := box11104_14_gram1_leftRows.map Grid.ofRows
theorem box11104_14_gram1_left_eq : splitChild? row11104Orientation.signs box11104_14_gram0_left 0 0 3 4 (105567968823889) false = box11104_14_gram1_left := by decide +kernel

def box11104_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram0_left 0 0 3 4 (105567968823889) true).map Grid.toRows)
def box11104_14_gram1_right : Option (Grid 12) := box11104_14_gram1_rightRows.map Grid.ofRows
theorem box11104_14_gram1_right_eq : splitChild? row11104Orientation.signs box11104_14_gram0_left 0 0 3 4 (105567968823889) true = box11104_14_gram1_right := by decide +kernel

def box11104_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram1_left.bind (run row11104Orientation.signs 1 0x3210))).map Grid.toRows)
def box11104_14_gram2_run0 : Option (Grid 12) := box11104_14_gram2_run0Rows.map Grid.ofRows
theorem box11104_14_gram2_run0_eq : (box11104_14_gram1_left.bind (run row11104Orientation.signs 1 0x3210)) = box11104_14_gram2_run0 := by decide +kernel

theorem box11104_14_gram2_run : box11104_14_gram1_left.bind (run row11104Orientation.signs 1 0x3210) = box11104_14_gram2_run0 :=
  box11104_14_gram2_run0_eq

def box11104_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_run0 0 0 3 6 (69970582511763) false).map Grid.toRows)
def box11104_14_gram2_left : Option (Grid 12) := box11104_14_gram2_leftRows.map Grid.ofRows
theorem box11104_14_gram2_left_eq : splitChild? row11104Orientation.signs box11104_14_gram2_run0 0 0 3 6 (69970582511763) false = box11104_14_gram2_left := by decide +kernel

def box11104_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_run0 0 0 3 6 (69970582511763) true).map Grid.toRows)
def box11104_14_gram2_right : Option (Grid 12) := box11104_14_gram2_rightRows.map Grid.ofRows
theorem box11104_14_gram2_right_eq : splitChild? row11104Orientation.signs box11104_14_gram2_run0 0 0 3 6 (69970582511763) true = box11104_14_gram2_right := by decide +kernel

theorem box11104_14_gram3_run : box11104_14_gram2_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram2_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram2_left

def box11104_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_left 0 0 3 4 (67173165541299) false).map Grid.toRows)
def box11104_14_gram3_left : Option (Grid 12) := box11104_14_gram3_leftRows.map Grid.ofRows
theorem box11104_14_gram3_left_eq : splitChild? row11104Orientation.signs box11104_14_gram2_left 0 0 3 4 (67173165541299) false = box11104_14_gram3_left := by decide +kernel

def box11104_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_left 0 0 3 4 (67173165541299) true).map Grid.toRows)
def box11104_14_gram3_right : Option (Grid 12) := box11104_14_gram3_rightRows.map Grid.ofRows
theorem box11104_14_gram3_right_eq : splitChild? row11104Orientation.signs box11104_14_gram2_left 0 0 3 4 (67173165541299) true = box11104_14_gram3_right := by decide +kernel

def box11104_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_14_gram3_right.bind (run row11104Orientation.signs 2 0x32404031))).map Grid.toRows)
def box11104_14_gram33_run0 : Option (Grid 12) := box11104_14_gram33_run0Rows.map Grid.ofRows
theorem box11104_14_gram33_run0_eq : (box11104_14_gram3_right.bind (run row11104Orientation.signs 2 0x32404031)) = box11104_14_gram33_run0 := by decide +kernel

theorem box11104_14_gram33_run : box11104_14_gram3_right.bind (run row11104Orientation.signs 2 0x32404031) = box11104_14_gram33_run0 :=
  box11104_14_gram33_run0_eq

def box11104_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram33_run0 0 0 3 6 (49374472385236) false).map Grid.toRows)
def box11104_14_gram33_left : Option (Grid 12) := box11104_14_gram33_leftRows.map Grid.ofRows
theorem box11104_14_gram33_left_eq : splitChild? row11104Orientation.signs box11104_14_gram33_run0 0 0 3 6 (49374472385236) false = box11104_14_gram33_left := by decide +kernel

def box11104_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram33_run0 0 0 3 6 (49374472385236) true).map Grid.toRows)
def box11104_14_gram33_right : Option (Grid 12) := box11104_14_gram33_rightRows.map Grid.ofRows
theorem box11104_14_gram33_right_eq : splitChild? row11104Orientation.signs box11104_14_gram33_run0 0 0 3 6 (49374472385236) true = box11104_14_gram33_right := by decide +kernel

theorem box11104_14_gram58_run : box11104_14_gram2_right.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram2_right :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram2_right

def box11104_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_right 0 0 3 4 (67173165541299) false).map Grid.toRows)
def box11104_14_gram58_left : Option (Grid 12) := box11104_14_gram58_leftRows.map Grid.ofRows
theorem box11104_14_gram58_left_eq : splitChild? row11104Orientation.signs box11104_14_gram2_right 0 0 3 4 (67173165541299) false = box11104_14_gram58_left := by decide +kernel

def box11104_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram2_right 0 0 3 4 (67173165541299) true).map Grid.toRows)
def box11104_14_gram58_right : Option (Grid 12) := box11104_14_gram58_rightRows.map Grid.ofRows
theorem box11104_14_gram58_right_eq : splitChild? row11104Orientation.signs box11104_14_gram2_right 0 0 3 4 (67173165541299) true = box11104_14_gram58_right := by decide +kernel

theorem box11104_14_gram59_run : box11104_14_gram58_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram58_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram58_left

def box11104_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram58_left 0 0 3 6 (90566692638290) false).map Grid.toRows)
def box11104_14_gram59_left : Option (Grid 12) := box11104_14_gram59_leftRows.map Grid.ofRows
theorem box11104_14_gram59_left_eq : splitChild? row11104Orientation.signs box11104_14_gram58_left 0 0 3 6 (90566692638290) false = box11104_14_gram59_left := by decide +kernel

def box11104_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram58_left 0 0 3 6 (90566692638290) true).map Grid.toRows)
def box11104_14_gram59_right : Option (Grid 12) := box11104_14_gram59_rightRows.map Grid.ofRows
theorem box11104_14_gram59_right_eq : splitChild? row11104Orientation.signs box11104_14_gram58_left 0 0 3 6 (90566692638290) true = box11104_14_gram59_right := by decide +kernel

theorem box11104_14_gram60_run : box11104_14_gram59_left.bind (run row11104Orientation.signs 0 0x0) = box11104_14_gram59_left :=
  run_from_zero row11104Orientation.signs 0 box11104_14_gram59_left

def box11104_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram59_left 0 0 3 4 (47975763900004) false).map Grid.toRows)
def box11104_14_gram60_left : Option (Grid 12) := box11104_14_gram60_leftRows.map Grid.ofRows
theorem box11104_14_gram60_left_eq : splitChild? row11104Orientation.signs box11104_14_gram59_left 0 0 3 4 (47975763900004) false = box11104_14_gram60_left := by decide +kernel

def box11104_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_14_gram59_left 0 0 3 4 (47975763900004) true).map Grid.toRows)
def box11104_14_gram60_right : Option (Grid 12) := box11104_14_gram60_rightRows.map Grid.ofRows
theorem box11104_14_gram60_right_eq : splitChild? row11104Orientation.signs box11104_14_gram59_left 0 0 3 4 (47975763900004) true = box11104_14_gram60_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
