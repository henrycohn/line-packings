module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27034_14_start : Option (Grid 12) := box27034_14_startRows.map Grid.ofRows
theorem box27034_14_start_eq : (some (angleStart row27034Pattern row27034Cuts (208959985835573, 209329421742506))) = box27034_14_start := by decide +kernel

def box27034_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_start.bind (run row27034Orientation.signs 9 0x4230213032102130321021303210b0512130))).map Grid.toRows)
def box27034_14_gram0_run0 : Option (Grid 12) := box27034_14_gram0_run0Rows.map Grid.ofRows
theorem box27034_14_gram0_run0_eq : (box27034_14_start.bind (run row27034Orientation.signs 9 0x4230213032102130321021303210b0512130)) = box27034_14_gram0_run0 := by decide +kernel

theorem box27034_14_gram0_run : box27034_14_start.bind (run row27034Orientation.signs 9 0x4230213032102130321021303210b0512130) = box27034_14_gram0_run0 :=
  box27034_14_gram0_run0_eq

def box27034_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_run0 0 0 0 11 (23486909718069) false).map Grid.toRows)
def box27034_14_gram0_left : Option (Grid 12) := box27034_14_gram0_leftRows.map Grid.ofRows
theorem box27034_14_gram0_left_eq : splitChild? row27034Orientation.signs box27034_14_gram0_run0 0 0 0 11 (23486909718069) false = box27034_14_gram0_left := by decide +kernel

def box27034_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_run0 0 0 0 11 (23486909718069) true).map Grid.toRows)
def box27034_14_gram0_right : Option (Grid 12) := box27034_14_gram0_rightRows.map Grid.ofRows
theorem box27034_14_gram0_right_eq : splitChild? row27034Orientation.signs box27034_14_gram0_run0 0 0 0 11 (23486909718069) true = box27034_14_gram0_right := by decide +kernel

theorem box27034_14_gram1_run : box27034_14_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram0_left

def box27034_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_left 0 0 0 11 (-69434346294149) false).map Grid.toRows)
def box27034_14_gram1_left : Option (Grid 12) := box27034_14_gram1_leftRows.map Grid.ofRows
theorem box27034_14_gram1_left_eq : splitChild? row27034Orientation.signs box27034_14_gram0_left 0 0 0 11 (-69434346294149) false = box27034_14_gram1_left := by decide +kernel

def box27034_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_left 0 0 0 11 (-69434346294149) true).map Grid.toRows)
def box27034_14_gram1_right : Option (Grid 12) := box27034_14_gram1_rightRows.map Grid.ofRows
theorem box27034_14_gram1_right_eq : splitChild? row27034Orientation.signs box27034_14_gram0_left 0 0 0 11 (-69434346294149) true = box27034_14_gram1_right := by decide +kernel

theorem box27034_14_gram5_run : box27034_14_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram1_right

def box27034_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram1_right 0 0 4 6 (-119053892000608) false).map Grid.toRows)
def box27034_14_gram5_left : Option (Grid 12) := box27034_14_gram5_leftRows.map Grid.ofRows
theorem box27034_14_gram5_left_eq : splitChild? row27034Orientation.signs box27034_14_gram1_right 0 0 4 6 (-119053892000608) false = box27034_14_gram5_left := by decide +kernel

def box27034_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram1_right 0 0 4 6 (-119053892000608) true).map Grid.toRows)
def box27034_14_gram5_right : Option (Grid 12) := box27034_14_gram5_rightRows.map Grid.ofRows
theorem box27034_14_gram5_right_eq : splitChild? row27034Orientation.signs box27034_14_gram1_right 0 0 4 6 (-119053892000608) true = box27034_14_gram5_right := by decide +kernel

theorem box27034_14_gram148_run : box27034_14_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram0_right

def box27034_14_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_right 0 0 0 11 (116408165730287) false).map Grid.toRows)
def box27034_14_gram148_left : Option (Grid 12) := box27034_14_gram148_leftRows.map Grid.ofRows
theorem box27034_14_gram148_left_eq : splitChild? row27034Orientation.signs box27034_14_gram0_right 0 0 0 11 (116408165730287) false = box27034_14_gram148_left := by decide +kernel

def box27034_14_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram0_right 0 0 0 11 (116408165730287) true).map Grid.toRows)
def box27034_14_gram148_right : Option (Grid 12) := box27034_14_gram148_rightRows.map Grid.ofRows
theorem box27034_14_gram148_right_eq : splitChild? row27034Orientation.signs box27034_14_gram0_right 0 0 0 11 (116408165730287) true = box27034_14_gram148_right := by decide +kernel

theorem box27034_14_gram149_run : box27034_14_gram148_left.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram148_left :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram148_left

def box27034_14_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram148_left 0 0 0 6 (119053892000608) false).map Grid.toRows)
def box27034_14_gram149_left : Option (Grid 12) := box27034_14_gram149_leftRows.map Grid.ofRows
theorem box27034_14_gram149_left_eq : splitChild? row27034Orientation.signs box27034_14_gram148_left 0 0 0 6 (119053892000608) false = box27034_14_gram149_left := by decide +kernel

def box27034_14_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram148_left 0 0 0 6 (119053892000608) true).map Grid.toRows)
def box27034_14_gram149_right : Option (Grid 12) := box27034_14_gram149_rightRows.map Grid.ofRows
theorem box27034_14_gram149_right_eq : splitChild? row27034Orientation.signs box27034_14_gram148_left 0 0 0 6 (119053892000608) true = box27034_14_gram149_right := by decide +kernel

def box27034_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_14_gram149_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_14_gram247_run0 : Option (Grid 12) := box27034_14_gram247_run0Rows.map Grid.ofRows
theorem box27034_14_gram247_run0_eq : (box27034_14_gram149_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_14_gram247_run0 := by decide +kernel

theorem box27034_14_gram247_run : box27034_14_gram149_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_14_gram247_run0 :=
  box27034_14_gram247_run0_eq

def box27034_14_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram247_run0 0 0 4 6 (-119053892000608) false).map Grid.toRows)
def box27034_14_gram247_left : Option (Grid 12) := box27034_14_gram247_leftRows.map Grid.ofRows
theorem box27034_14_gram247_left_eq : splitChild? row27034Orientation.signs box27034_14_gram247_run0 0 0 4 6 (-119053892000608) false = box27034_14_gram247_left := by decide +kernel

def box27034_14_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram247_run0 0 0 4 6 (-119053892000608) true).map Grid.toRows)
def box27034_14_gram247_right : Option (Grid 12) := box27034_14_gram247_rightRows.map Grid.ofRows
theorem box27034_14_gram247_right_eq : splitChild? row27034Orientation.signs box27034_14_gram247_run0 0 0 4 6 (-119053892000608) true = box27034_14_gram247_right := by decide +kernel

theorem box27034_14_gram388_run : box27034_14_gram148_right.bind (run row27034Orientation.signs 0 0x0) = box27034_14_gram148_right :=
  run_from_zero row27034Orientation.signs 0 box27034_14_gram148_right

def box27034_14_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram148_right 0 0 0 6 (119053892000608) false).map Grid.toRows)
def box27034_14_gram388_left : Option (Grid 12) := box27034_14_gram388_leftRows.map Grid.ofRows
theorem box27034_14_gram388_left_eq : splitChild? row27034Orientation.signs box27034_14_gram148_right 0 0 0 6 (119053892000608) false = box27034_14_gram388_left := by decide +kernel

def box27034_14_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_14_gram148_right 0 0 0 6 (119053892000608) true).map Grid.toRows)
def box27034_14_gram388_right : Option (Grid 12) := box27034_14_gram388_rightRows.map Grid.ofRows
theorem box27034_14_gram388_right_eq : splitChild? row27034Orientation.signs box27034_14_gram148_right 0 0 0 6 (119053892000608) true = box27034_14_gram388_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
