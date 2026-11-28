module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27031_14_start : Option (Grid 12) := box27031_14_startRows.map Grid.ofRows
theorem box27031_14_start_eq : (some (angleStart row27031Pattern row27031Cuts (208959985835573, 209329421742506))) = box27031_14_start := by decide +kernel

def box27031_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083))).map Grid.toRows)
def box27031_14_gram0_run0 : Option (Grid 12) := box27031_14_gram0_run0Rows.map Grid.ofRows
theorem box27031_14_gram0_run0_eq : (box27031_14_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083)) = box27031_14_gram0_run0 := by decide +kernel

theorem box27031_14_gram0_run : box27031_14_start.bind (run row27031Orientation.signs 7 0x423021303210213032102130a083) = box27031_14_gram0_run0 :=
  box27031_14_gram0_run0_eq

def box27031_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_run0 0 0 0 10 (-23486909718070) false).map Grid.toRows)
def box27031_14_gram0_left : Option (Grid 12) := box27031_14_gram0_leftRows.map Grid.ofRows
theorem box27031_14_gram0_left_eq : splitChild? row27031Orientation.signs box27031_14_gram0_run0 0 0 0 10 (-23486909718070) false = box27031_14_gram0_left := by decide +kernel

def box27031_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_run0 0 0 0 10 (-23486909718070) true).map Grid.toRows)
def box27031_14_gram0_right : Option (Grid 12) := box27031_14_gram0_rightRows.map Grid.ofRows
theorem box27031_14_gram0_right_eq : splitChild? row27031Orientation.signs box27031_14_gram0_run0 0 0 0 10 (-23486909718070) true = box27031_14_gram0_right := by decide +kernel

theorem box27031_14_gram1_run : box27031_14_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram0_left

def box27031_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_left 0 0 0 10 (-116408165730288) false).map Grid.toRows)
def box27031_14_gram1_left : Option (Grid 12) := box27031_14_gram1_leftRows.map Grid.ofRows
theorem box27031_14_gram1_left_eq : splitChild? row27031Orientation.signs box27031_14_gram0_left 0 0 0 10 (-116408165730288) false = box27031_14_gram1_left := by decide +kernel

def box27031_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_left 0 0 0 10 (-116408165730288) true).map Grid.toRows)
def box27031_14_gram1_right : Option (Grid 12) := box27031_14_gram1_rightRows.map Grid.ofRows
theorem box27031_14_gram1_right_eq : splitChild? row27031Orientation.signs box27031_14_gram0_left 0 0 0 10 (-116408165730288) true = box27031_14_gram1_right := by decide +kernel

theorem box27031_14_gram105_run : box27031_14_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram1_right

def box27031_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram1_right 0 0 0 7 (119053892000608) false).map Grid.toRows)
def box27031_14_gram105_left : Option (Grid 12) := box27031_14_gram105_leftRows.map Grid.ofRows
theorem box27031_14_gram105_left_eq : splitChild? row27031Orientation.signs box27031_14_gram1_right 0 0 0 7 (119053892000608) false = box27031_14_gram105_left := by decide +kernel

def box27031_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram1_right 0 0 0 7 (119053892000608) true).map Grid.toRows)
def box27031_14_gram105_right : Option (Grid 12) := box27031_14_gram105_rightRows.map Grid.ofRows
theorem box27031_14_gram105_right_eq : splitChild? row27031Orientation.signs box27031_14_gram1_right 0 0 0 7 (119053892000608) true = box27031_14_gram105_right := by decide +kernel

def box27031_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_14_gram105_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_14_gram203_run0 : Option (Grid 12) := box27031_14_gram203_run0Rows.map Grid.ofRows
theorem box27031_14_gram203_run0_eq : (box27031_14_gram105_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_14_gram203_run0 := by decide +kernel

theorem box27031_14_gram203_run : box27031_14_gram105_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_14_gram203_run0 :=
  box27031_14_gram203_run0_eq

def box27031_14_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram203_run0 0 0 4 7 (-119053892000608) false).map Grid.toRows)
def box27031_14_gram203_left : Option (Grid 12) := box27031_14_gram203_leftRows.map Grid.ofRows
theorem box27031_14_gram203_left_eq : splitChild? row27031Orientation.signs box27031_14_gram203_run0 0 0 4 7 (-119053892000608) false = box27031_14_gram203_left := by decide +kernel

def box27031_14_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram203_run0 0 0 4 7 (-119053892000608) true).map Grid.toRows)
def box27031_14_gram203_right : Option (Grid 12) := box27031_14_gram203_rightRows.map Grid.ofRows
theorem box27031_14_gram203_right_eq : splitChild? row27031Orientation.signs box27031_14_gram203_run0 0 0 4 7 (-119053892000608) true = box27031_14_gram203_right := by decide +kernel

theorem box27031_14_gram344_run : box27031_14_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram0_right

def box27031_14_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_right 0 0 0 10 (69434346294148) false).map Grid.toRows)
def box27031_14_gram344_left : Option (Grid 12) := box27031_14_gram344_leftRows.map Grid.ofRows
theorem box27031_14_gram344_left_eq : splitChild? row27031Orientation.signs box27031_14_gram0_right 0 0 0 10 (69434346294148) false = box27031_14_gram344_left := by decide +kernel

def box27031_14_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram0_right 0 0 0 10 (69434346294148) true).map Grid.toRows)
def box27031_14_gram344_right : Option (Grid 12) := box27031_14_gram344_rightRows.map Grid.ofRows
theorem box27031_14_gram344_right_eq : splitChild? row27031Orientation.signs box27031_14_gram0_right 0 0 0 10 (69434346294148) true = box27031_14_gram344_right := by decide +kernel

theorem box27031_14_gram345_run : box27031_14_gram344_left.bind (run row27031Orientation.signs 0 0x0) = box27031_14_gram344_left :=
  run_from_zero row27031Orientation.signs 0 box27031_14_gram344_left

def box27031_14_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram344_left 0 0 4 7 (-119053892000608) false).map Grid.toRows)
def box27031_14_gram345_left : Option (Grid 12) := box27031_14_gram345_leftRows.map Grid.ofRows
theorem box27031_14_gram345_left_eq : splitChild? row27031Orientation.signs box27031_14_gram344_left 0 0 4 7 (-119053892000608) false = box27031_14_gram345_left := by decide +kernel

def box27031_14_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_14_gram344_left 0 0 4 7 (-119053892000608) true).map Grid.toRows)
def box27031_14_gram345_right : Option (Grid 12) := box27031_14_gram345_rightRows.map Grid.ofRows
theorem box27031_14_gram345_right_eq : splitChild? row27031Orientation.signs box27031_14_gram344_left 0 0 4 7 (-119053892000608) true = box27031_14_gram345_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
