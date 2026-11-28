module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12898_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12898_14_start : Option (Grid 12) := box12898_14_startRows.map Grid.ofRows
theorem box12898_14_start_eq : (some (angleStart row12898Pattern row12898Cuts (208959985835573, 209329421742506))) = box12898_14_start := by decide +kernel

def box12898_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_start.bind (run row12898Orientation.signs 8 0x3260213060323260a9426032b295a263))).map Grid.toRows)
def box12898_14_gram0_run0 : Option (Grid 12) := box12898_14_gram0_run0Rows.map Grid.ofRows
theorem box12898_14_gram0_run0_eq : (box12898_14_start.bind (run row12898Orientation.signs 8 0x3260213060323260a9426032b295a263)) = box12898_14_gram0_run0 := by decide +kernel

theorem box12898_14_gram0_run : box12898_14_start.bind (run row12898Orientation.signs 8 0x3260213060323260a9426032b295a263) = box12898_14_gram0_run0 :=
  box12898_14_gram0_run0_eq

def box12898_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram0_run0 0 0 6 7 (119053892000608) false).map Grid.toRows)
def box12898_14_gram0_left : Option (Grid 12) := box12898_14_gram0_leftRows.map Grid.ofRows
theorem box12898_14_gram0_left_eq : splitChild? row12898Orientation.signs box12898_14_gram0_run0 0 0 6 7 (119053892000608) false = box12898_14_gram0_left := by decide +kernel

def box12898_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram0_run0 0 0 6 7 (119053892000608) true).map Grid.toRows)
def box12898_14_gram0_right : Option (Grid 12) := box12898_14_gram0_rightRows.map Grid.ofRows
theorem box12898_14_gram0_right_eq : splitChild? row12898Orientation.signs box12898_14_gram0_run0 0 0 6 7 (119053892000608) true = box12898_14_gram0_right := by decide +kernel

theorem box12898_14_gram1_run : box12898_14_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram0_left

def box12898_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram0_left 0 0 7 8 (117249782644779) false).map Grid.toRows)
def box12898_14_gram1_left : Option (Grid 12) := box12898_14_gram1_leftRows.map Grid.ofRows
theorem box12898_14_gram1_left_eq : splitChild? row12898Orientation.signs box12898_14_gram0_left 0 0 7 8 (117249782644779) false = box12898_14_gram1_left := by decide +kernel

def box12898_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram0_left 0 0 7 8 (117249782644779) true).map Grid.toRows)
def box12898_14_gram1_right : Option (Grid 12) := box12898_14_gram1_rightRows.map Grid.ofRows
theorem box12898_14_gram1_right_eq : splitChild? row12898Orientation.signs box12898_14_gram0_left 0 0 7 8 (117249782644779) true = box12898_14_gram1_right := by decide +kernel

theorem box12898_14_gram41_run : box12898_14_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram1_right

def box12898_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram1_right 0 0 6 7 (73916127129659) false).map Grid.toRows)
def box12898_14_gram41_left : Option (Grid 12) := box12898_14_gram41_leftRows.map Grid.ofRows
theorem box12898_14_gram41_left_eq : splitChild? row12898Orientation.signs box12898_14_gram1_right 0 0 6 7 (73916127129659) false = box12898_14_gram41_left := by decide +kernel

def box12898_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram1_right 0 0 6 7 (73916127129659) true).map Grid.toRows)
def box12898_14_gram41_right : Option (Grid 12) := box12898_14_gram41_rightRows.map Grid.ofRows
theorem box12898_14_gram41_right_eq : splitChild? row12898Orientation.signs box12898_14_gram1_right 0 0 6 7 (73916127129659) true = box12898_14_gram41_right := by decide +kernel

theorem box12898_14_gram42_run : box12898_14_gram41_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram41_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram41_left

def box12898_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram41_left 0 0 7 8 (159515914551832) false).map Grid.toRows)
def box12898_14_gram42_left : Option (Grid 12) := box12898_14_gram42_leftRows.map Grid.ofRows
theorem box12898_14_gram42_left_eq : splitChild? row12898Orientation.signs box12898_14_gram41_left 0 0 7 8 (159515914551832) false = box12898_14_gram42_left := by decide +kernel

def box12898_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram41_left 0 0 7 8 (159515914551832) true).map Grid.toRows)
def box12898_14_gram42_right : Option (Grid 12) := box12898_14_gram42_rightRows.map Grid.ofRows
theorem box12898_14_gram42_right_eq : splitChild? row12898Orientation.signs box12898_14_gram41_left 0 0 7 8 (159515914551832) true = box12898_14_gram42_right := by decide +kernel

theorem box12898_14_gram43_run : box12898_14_gram42_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram42_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram42_left

def box12898_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram42_left 0 0 6 7 (51347244694184) false).map Grid.toRows)
def box12898_14_gram43_left : Option (Grid 12) := box12898_14_gram43_leftRows.map Grid.ofRows
theorem box12898_14_gram43_left_eq : splitChild? row12898Orientation.signs box12898_14_gram42_left 0 0 6 7 (51347244694184) false = box12898_14_gram43_left := by decide +kernel

def box12898_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram42_left 0 0 6 7 (51347244694184) true).map Grid.toRows)
def box12898_14_gram43_right : Option (Grid 12) := box12898_14_gram43_rightRows.map Grid.ofRows
theorem box12898_14_gram43_right_eq : splitChild? row12898Orientation.signs box12898_14_gram42_left 0 0 6 7 (51347244694184) true = box12898_14_gram43_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
