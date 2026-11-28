module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12134_14_start : Option (Grid 12) := box12134_14_startRows.map Grid.ofRows
theorem box12134_14_start_eq : (some (angleStart row12134Pattern row12134Cuts (208959985835573, 209329421742506))) = box12134_14_start := by decide +kernel

def box12134_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_start.bind (run row12134Orientation.signs 17 0xb89565b22130321095b8b895b26565b240312130321095b896b592b5b76543712130))).map Grid.toRows)
def box12134_14_gram0_run0 : Option (Grid 12) := box12134_14_gram0_run0Rows.map Grid.ofRows
theorem box12134_14_gram0_run0_eq : (box12134_14_start.bind (run row12134Orientation.signs 17 0xb89565b22130321095b8b895b26565b240312130321095b896b592b5b76543712130)) = box12134_14_gram0_run0 := by decide +kernel

theorem box12134_14_gram0_run : box12134_14_start.bind (run row12134Orientation.signs 17 0xb89565b22130321095b8b895b26565b240312130321095b896b592b5b76543712130) = box12134_14_gram0_run0 :=
  box12134_14_gram0_run0_eq

def box12134_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_run0 0 0 3 9 (119053892000608) false).map Grid.toRows)
def box12134_14_gram0_left : Option (Grid 12) := box12134_14_gram0_leftRows.map Grid.ofRows
theorem box12134_14_gram0_left_eq : splitChild? row12134Orientation.signs box12134_14_gram0_run0 0 0 3 9 (119053892000608) false = box12134_14_gram0_left := by decide +kernel

def box12134_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_run0 0 0 3 9 (119053892000608) true).map Grid.toRows)
def box12134_14_gram0_right : Option (Grid 12) := box12134_14_gram0_rightRows.map Grid.ofRows
theorem box12134_14_gram0_right_eq : splitChild? row12134Orientation.signs box12134_14_gram0_run0 0 0 3 9 (119053892000608) true = box12134_14_gram0_right := by decide +kernel

theorem box12134_14_gram1_run : box12134_14_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram0_left

def box12134_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_left 0 0 3 10 (-119053892000608) false).map Grid.toRows)
def box12134_14_gram1_left : Option (Grid 12) := box12134_14_gram1_leftRows.map Grid.ofRows
theorem box12134_14_gram1_left_eq : splitChild? row12134Orientation.signs box12134_14_gram0_left 0 0 3 10 (-119053892000608) false = box12134_14_gram1_left := by decide +kernel

def box12134_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_left 0 0 3 10 (-119053892000608) true).map Grid.toRows)
def box12134_14_gram1_right : Option (Grid 12) := box12134_14_gram1_rightRows.map Grid.ofRows
theorem box12134_14_gram1_right_eq : splitChild? row12134Orientation.signs box12134_14_gram0_left 0 0 3 10 (-119053892000608) true = box12134_14_gram1_right := by decide +kernel

theorem box12134_14_gram39_run : box12134_14_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram1_right

def box12134_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram1_right 0 0 9 10 (119053892000608) false).map Grid.toRows)
def box12134_14_gram39_left : Option (Grid 12) := box12134_14_gram39_leftRows.map Grid.ofRows
theorem box12134_14_gram39_left_eq : splitChild? row12134Orientation.signs box12134_14_gram1_right 0 0 9 10 (119053892000608) false = box12134_14_gram39_left := by decide +kernel

def box12134_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram1_right 0 0 9 10 (119053892000608) true).map Grid.toRows)
def box12134_14_gram39_right : Option (Grid 12) := box12134_14_gram39_rightRows.map Grid.ofRows
theorem box12134_14_gram39_right_eq : splitChild? row12134Orientation.signs box12134_14_gram1_right 0 0 9 10 (119053892000608) true = box12134_14_gram39_right := by decide +kernel

def box12134_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_14_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9))).map Grid.toRows)
def box12134_14_gram40_run0 : Option (Grid 12) := box12134_14_gram40_run0Rows.map Grid.ofRows
theorem box12134_14_gram40_run0_eq : (box12134_14_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9)) = box12134_14_gram40_run0 := by decide +kernel

theorem box12134_14_gram40_run : box12134_14_gram39_left.bind (run row12134Orientation.signs 1 0xb4a9) = box12134_14_gram40_run0 :=
  box12134_14_gram40_run0_eq

def box12134_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram40_run0 0 0 3 9 (73916127129659) false).map Grid.toRows)
def box12134_14_gram40_left : Option (Grid 12) := box12134_14_gram40_leftRows.map Grid.ofRows
theorem box12134_14_gram40_left_eq : splitChild? row12134Orientation.signs box12134_14_gram40_run0 0 0 3 9 (73916127129659) false = box12134_14_gram40_left := by decide +kernel

def box12134_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram40_run0 0 0 3 9 (73916127129659) true).map Grid.toRows)
def box12134_14_gram40_right : Option (Grid 12) := box12134_14_gram40_rightRows.map Grid.ofRows
theorem box12134_14_gram40_right_eq : splitChild? row12134Orientation.signs box12134_14_gram40_run0 0 0 3 9 (73916127129659) true = box12134_14_gram40_right := by decide +kernel

theorem box12134_14_gram122_run : box12134_14_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram0_right

def box12134_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_right 0 0 3 10 (-119053892000608) false).map Grid.toRows)
def box12134_14_gram122_left : Option (Grid 12) := box12134_14_gram122_leftRows.map Grid.ofRows
theorem box12134_14_gram122_left_eq : splitChild? row12134Orientation.signs box12134_14_gram0_right 0 0 3 10 (-119053892000608) false = box12134_14_gram122_left := by decide +kernel

def box12134_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram0_right 0 0 3 10 (-119053892000608) true).map Grid.toRows)
def box12134_14_gram122_right : Option (Grid 12) := box12134_14_gram122_rightRows.map Grid.ofRows
theorem box12134_14_gram122_right_eq : splitChild? row12134Orientation.signs box12134_14_gram0_right 0 0 3 10 (-119053892000608) true = box12134_14_gram122_right := by decide +kernel

theorem box12134_14_gram152_run : box12134_14_gram122_right.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram122_right :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram122_right

def box12134_14_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram122_right 0 0 9 10 (119053892000608) false).map Grid.toRows)
def box12134_14_gram152_left : Option (Grid 12) := box12134_14_gram152_leftRows.map Grid.ofRows
theorem box12134_14_gram152_left_eq : splitChild? row12134Orientation.signs box12134_14_gram122_right 0 0 9 10 (119053892000608) false = box12134_14_gram152_left := by decide +kernel

def box12134_14_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram122_right 0 0 9 10 (119053892000608) true).map Grid.toRows)
def box12134_14_gram152_right : Option (Grid 12) := box12134_14_gram152_rightRows.map Grid.ofRows
theorem box12134_14_gram152_right_eq : splitChild? row12134Orientation.signs box12134_14_gram122_right 0 0 9 10 (119053892000608) true = box12134_14_gram152_right := by decide +kernel

theorem box12134_14_gram153_run : box12134_14_gram152_left.bind (run row12134Orientation.signs 0 0x0) = box12134_14_gram152_left :=
  run_from_zero row12134Orientation.signs 0 box12134_14_gram152_left

def box12134_14_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram152_left 0 0 3 9 (164191656871557) false).map Grid.toRows)
def box12134_14_gram153_left : Option (Grid 12) := box12134_14_gram153_leftRows.map Grid.ofRows
theorem box12134_14_gram153_left_eq : splitChild? row12134Orientation.signs box12134_14_gram152_left 0 0 3 9 (164191656871557) false = box12134_14_gram153_left := by decide +kernel

def box12134_14_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_14_gram152_left 0 0 3 9 (164191656871557) true).map Grid.toRows)
def box12134_14_gram153_right : Option (Grid 12) := box12134_14_gram153_rightRows.map Grid.ofRows
theorem box12134_14_gram153_right_eq : splitChild? row12134Orientation.signs box12134_14_gram152_left 0 0 3 9 (164191656871557) true = box12134_14_gram153_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
