module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12077 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12077_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12077Pattern row12077Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box12077_8_start : Option (Grid 12) := box12077_8_startRows.map Grid.ofRows
theorem box12077_8_start_eq : (some (angleStart row12077Pattern row12077Cuts (206743370393976, 207112806300908))) = box12077_8_start := by decide +kernel

def box12077_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_8_start.bind (run row12077Orientation.signs 15 0x21303260613060323260603293b853b8b598b396429682957263b0636592))).map Grid.toRows)
def box12077_8_gram0_run0 : Option (Grid 12) := box12077_8_gram0_run0Rows.map Grid.ofRows
theorem box12077_8_gram0_run0_eq : (box12077_8_start.bind (run row12077Orientation.signs 15 0x21303260613060323260603293b853b8b598b396429682957263b0636592)) = box12077_8_gram0_run0 := by decide +kernel

theorem box12077_8_gram0_run : box12077_8_start.bind (run row12077Orientation.signs 15 0x21303260613060323260603293b853b8b598b396429682957263b0636592) = box12077_8_gram0_run0 :=
  box12077_8_gram0_run0_eq

def box12077_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram0_run0 0 0 8 10 (-114671920349500) false).map Grid.toRows)
def box12077_8_gram0_left : Option (Grid 12) := box12077_8_gram0_leftRows.map Grid.ofRows
theorem box12077_8_gram0_left_eq : splitChild? row12077Orientation.signs box12077_8_gram0_run0 0 0 8 10 (-114671920349500) false = box12077_8_gram0_left := by decide +kernel

def box12077_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram0_run0 0 0 8 10 (-114671920349500) true).map Grid.toRows)
def box12077_8_gram0_right : Option (Grid 12) := box12077_8_gram0_rightRows.map Grid.ofRows
theorem box12077_8_gram0_right_eq : splitChild? row12077Orientation.signs box12077_8_gram0_run0 0 0 8 10 (-114671920349500) true = box12077_8_gram0_right := by decide +kernel

theorem box12077_8_gram18_run : box12077_8_gram0_right.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram0_right :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram0_right

def box12077_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram0_right 0 0 10 11 (-114671920349500) false).map Grid.toRows)
def box12077_8_gram18_left : Option (Grid 12) := box12077_8_gram18_leftRows.map Grid.ofRows
theorem box12077_8_gram18_left_eq : splitChild? row12077Orientation.signs box12077_8_gram0_right 0 0 10 11 (-114671920349500) false = box12077_8_gram18_left := by decide +kernel

def box12077_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram0_right 0 0 10 11 (-114671920349500) true).map Grid.toRows)
def box12077_8_gram18_right : Option (Grid 12) := box12077_8_gram18_rightRows.map Grid.ofRows
theorem box12077_8_gram18_right_eq : splitChild? row12077Orientation.signs box12077_8_gram0_right 0 0 10 11 (-114671920349500) true = box12077_8_gram18_right := by decide +kernel

theorem box12077_8_gram19_run : box12077_8_gram18_left.bind (run row12077Orientation.signs 0 0x0) = box12077_8_gram18_left :=
  run_from_zero row12077Orientation.signs 0 box12077_8_gram18_left

def box12077_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram18_left 0 0 8 10 (-68451477373796) false).map Grid.toRows)
def box12077_8_gram19_left : Option (Grid 12) := box12077_8_gram19_leftRows.map Grid.ofRows
theorem box12077_8_gram19_left_eq : splitChild? row12077Orientation.signs box12077_8_gram18_left 0 0 8 10 (-68451477373796) false = box12077_8_gram19_left := by decide +kernel

def box12077_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_8_gram18_left 0 0 8 10 (-68451477373796) true).map Grid.toRows)
def box12077_8_gram19_right : Option (Grid 12) := box12077_8_gram19_rightRows.map Grid.ofRows
theorem box12077_8_gram19_right_eq : splitChild? row12077Orientation.signs box12077_8_gram18_left 0 0 8 10 (-68451477373796) true = box12077_8_gram19_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
