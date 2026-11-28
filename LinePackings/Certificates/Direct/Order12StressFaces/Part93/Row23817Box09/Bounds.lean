module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box23817_9_start : Option (Grid 12) := box23817_9_startRows.map Grid.ofRows
theorem box23817_9_start_eq : (some (angleStart row23817Pattern row23817Cuts (207112806300908, 207482242207841))) = box23817_9_start := by decide +kernel

def box23817_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_9_start.bind (run row23817Orientation.signs 2 0xb0628531))).map Grid.toRows)
def box23817_9_gram0_run0 : Option (Grid 12) := box23817_9_gram0_run0Rows.map Grid.ofRows
theorem box23817_9_gram0_run0_eq : (box23817_9_start.bind (run row23817Orientation.signs 2 0xb0628531)) = box23817_9_gram0_run0 := by decide +kernel

theorem box23817_9_gram0_run : box23817_9_start.bind (run row23817Orientation.signs 2 0xb0628531) = box23817_9_gram0_run0 :=
  box23817_9_gram0_run0_eq

def box23817_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram0_run0 0 0 0 7 (133829611746269) false).map Grid.toRows)
def box23817_9_gram0_left : Option (Grid 12) := box23817_9_gram0_leftRows.map Grid.ofRows
theorem box23817_9_gram0_left_eq : splitChild? row23817Orientation.signs box23817_9_gram0_run0 0 0 0 7 (133829611746269) false = box23817_9_gram0_left := by decide +kernel

def box23817_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram0_run0 0 0 0 7 (133829611746269) true).map Grid.toRows)
def box23817_9_gram0_right : Option (Grid 12) := box23817_9_gram0_rightRows.map Grid.ofRows
theorem box23817_9_gram0_right_eq : splitChild? row23817Orientation.signs box23817_9_gram0_run0 0 0 0 7 (133829611746269) true = box23817_9_gram0_right := by decide +kernel

theorem box23817_9_gram10_run : box23817_9_gram0_right.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram0_right :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram0_right

def box23817_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram0_right 0 0 0 7 (170655926977055) false).map Grid.toRows)
def box23817_9_gram10_left : Option (Grid 12) := box23817_9_gram10_leftRows.map Grid.ofRows
theorem box23817_9_gram10_left_eq : splitChild? row23817Orientation.signs box23817_9_gram0_right 0 0 0 7 (170655926977055) false = box23817_9_gram10_left := by decide +kernel

def box23817_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram0_right 0 0 0 7 (170655926977055) true).map Grid.toRows)
def box23817_9_gram10_right : Option (Grid 12) := box23817_9_gram10_rightRows.map Grid.ofRows
theorem box23817_9_gram10_right_eq : splitChild? row23817Orientation.signs box23817_9_gram0_right 0 0 0 7 (170655926977055) true = box23817_9_gram10_right := by decide +kernel

theorem box23817_9_gram11_run : box23817_9_gram10_left.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram10_left :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram10_left

def box23817_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram10_left 0 0 1 2 (84572268921192) false).map Grid.toRows)
def box23817_9_gram11_left : Option (Grid 12) := box23817_9_gram11_leftRows.map Grid.ofRows
theorem box23817_9_gram11_left_eq : splitChild? row23817Orientation.signs box23817_9_gram10_left 0 0 1 2 (84572268921192) false = box23817_9_gram11_left := by decide +kernel

def box23817_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram10_left 0 0 1 2 (84572268921192) true).map Grid.toRows)
def box23817_9_gram11_right : Option (Grid 12) := box23817_9_gram11_rightRows.map Grid.ofRows
theorem box23817_9_gram11_right_eq : splitChild? row23817Orientation.signs box23817_9_gram10_left 0 0 1 2 (84572268921192) true = box23817_9_gram11_right := by decide +kernel

theorem box23817_9_gram38_run : box23817_9_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_9_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_9_gram10_right

def box23817_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram10_right 0 0 1 2 (84572268921192) false).map Grid.toRows)
def box23817_9_gram38_left : Option (Grid 12) := box23817_9_gram38_leftRows.map Grid.ofRows
theorem box23817_9_gram38_left_eq : splitChild? row23817Orientation.signs box23817_9_gram10_right 0 0 1 2 (84572268921192) false = box23817_9_gram38_left := by decide +kernel

def box23817_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_9_gram10_right 0 0 1 2 (84572268921192) true).map Grid.toRows)
def box23817_9_gram38_right : Option (Grid 12) := box23817_9_gram38_rightRows.map Grid.ofRows
theorem box23817_9_gram38_right_eq : splitChild? row23817Orientation.signs box23817_9_gram10_right 0 0 1 2 (84572268921192) true = box23817_9_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
