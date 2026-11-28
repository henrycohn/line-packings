module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box12077_5_start : Option (Grid 12) := box12077_5_startRows.map Grid.ofRows
theorem box12077_5_start_eq : (some (angleStart row12077Pattern row12077Cuts (205635062673177, 206004498580110))) = box12077_5_start := by decide +kernel

def box12077_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_5_start.bind (run row12077Orientation.signs 15 0x6130213060323260603293b853b8b598429682957263b063659240313260))).map Grid.toRows)
def box12077_5_gram0_run0 : Option (Grid 12) := box12077_5_gram0_run0Rows.map Grid.ofRows
theorem box12077_5_gram0_run0_eq : (box12077_5_start.bind (run row12077Orientation.signs 15 0x6130213060323260603293b853b8b598429682957263b063659240313260)) = box12077_5_gram0_run0 := by decide +kernel

theorem box12077_5_gram0_run : box12077_5_start.bind (run row12077Orientation.signs 15 0x6130213060323260603293b853b8b598429682957263b063659240313260) = box12077_5_gram0_run0 :=
  box12077_5_gram0_run0_eq

def box12077_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram0_run0 0 0 8 10 (-112494026408898) false).map Grid.toRows)
def box12077_5_gram0_left : Option (Grid 12) := box12077_5_gram0_leftRows.map Grid.ofRows
theorem box12077_5_gram0_left_eq : splitChild? row12077Orientation.signs box12077_5_gram0_run0 0 0 8 10 (-112494026408898) false = box12077_5_gram0_left := by decide +kernel

def box12077_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram0_run0 0 0 8 10 (-112494026408898) true).map Grid.toRows)
def box12077_5_gram0_right : Option (Grid 12) := box12077_5_gram0_rightRows.map Grid.ofRows
theorem box12077_5_gram0_right_eq : splitChild? row12077Orientation.signs box12077_5_gram0_run0 0 0 8 10 (-112494026408898) true = box12077_5_gram0_right := by decide +kernel

theorem box12077_5_gram16_run : box12077_5_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_5_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_5_gram0_right

def box12077_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram0_right 0 0 10 11 (-112494026408898) false).map Grid.toRows)
def box12077_5_gram16_left : Option (Grid 12) := box12077_5_gram16_leftRows.map Grid.ofRows
theorem box12077_5_gram16_left_eq : splitChild? row12077Orientation.signs box12077_5_gram0_right 0 0 10 11 (-112494026408898) false = box12077_5_gram16_left := by decide +kernel

def box12077_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_5_gram0_right 0 0 10 11 (-112494026408898) true).map Grid.toRows)
def box12077_5_gram16_right : Option (Grid 12) := box12077_5_gram16_rightRows.map Grid.ofRows
theorem box12077_5_gram16_right_eq : splitChild? row12077Orientation.signs box12077_5_gram0_right 0 0 10 11 (-112494026408898) true = box12077_5_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
