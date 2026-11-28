module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23791_11_start : Option (Grid 12) := box23791_11_startRows.map Grid.ofRows
theorem box23791_11_start_eq : (some (angleStart row23791Pattern row23791Cuts (207851678114774, 208221114021707))) = box23791_11_start := by decide +kernel

def box23791_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_start.bind (run row23791Orientation.signs 1 0x7382))).map Grid.toRows)
def box23791_11_gram0_run0 : Option (Grid 12) := box23791_11_gram0_run0Rows.map Grid.ofRows
theorem box23791_11_gram0_run0_eq : (box23791_11_start.bind (run row23791Orientation.signs 1 0x7382)) = box23791_11_gram0_run0 := by decide +kernel

theorem box23791_11_gram0_run : box23791_11_start.bind (run row23791Orientation.signs 1 0x7382) = box23791_11_gram0_run0 :=
  box23791_11_gram0_run0_eq

def box23791_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram0_run0 0 0 0 7 (124203948692660) false).map Grid.toRows)
def box23791_11_gram0_left : Option (Grid 12) := box23791_11_gram0_leftRows.map Grid.ofRows
theorem box23791_11_gram0_left_eq : splitChild? row23791Orientation.signs box23791_11_gram0_run0 0 0 0 7 (124203948692660) false = box23791_11_gram0_left := by decide +kernel

def box23791_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram0_run0 0 0 0 7 (124203948692660) true).map Grid.toRows)
def box23791_11_gram0_right : Option (Grid 12) := box23791_11_gram0_rightRows.map Grid.ofRows
theorem box23791_11_gram0_right_eq : splitChild? row23791Orientation.signs box23791_11_gram0_run0 0 0 0 7 (124203948692660) true = box23791_11_gram0_right := by decide +kernel

def box23791_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_11_gram0_left.bind (run row23791Orientation.signs 7 0x8061615221303210213032102160))).map Grid.toRows)
def box23791_11_gram1_run0 : Option (Grid 12) := box23791_11_gram1_run0Rows.map Grid.ofRows
theorem box23791_11_gram1_run0_eq : (box23791_11_gram0_left.bind (run row23791Orientation.signs 7 0x8061615221303210213032102160)) = box23791_11_gram1_run0 := by decide +kernel

theorem box23791_11_gram1_run : box23791_11_gram0_left.bind (run row23791Orientation.signs 7 0x8061615221303210213032102160) = box23791_11_gram1_run0 :=
  box23791_11_gram1_run0_eq

def box23791_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram1_run0 0 0 0 7 (82195407696213) false).map Grid.toRows)
def box23791_11_gram1_left : Option (Grid 12) := box23791_11_gram1_leftRows.map Grid.ofRows
theorem box23791_11_gram1_left_eq : splitChild? row23791Orientation.signs box23791_11_gram1_run0 0 0 0 7 (82195407696213) false = box23791_11_gram1_left := by decide +kernel

def box23791_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram1_run0 0 0 0 7 (82195407696213) true).map Grid.toRows)
def box23791_11_gram1_right : Option (Grid 12) := box23791_11_gram1_rightRows.map Grid.ofRows
theorem box23791_11_gram1_right_eq : splitChild? row23791Orientation.signs box23791_11_gram1_run0 0 0 0 7 (82195407696213) true = box23791_11_gram1_right := by decide +kernel

theorem box23791_11_gram5_run : box23791_11_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram1_right

def box23791_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram1_right 0 0 1 2 (86181868693196) false).map Grid.toRows)
def box23791_11_gram5_left : Option (Grid 12) := box23791_11_gram5_leftRows.map Grid.ofRows
theorem box23791_11_gram5_left_eq : splitChild? row23791Orientation.signs box23791_11_gram1_right 0 0 1 2 (86181868693196) false = box23791_11_gram5_left := by decide +kernel

def box23791_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram1_right 0 0 1 2 (86181868693196) true).map Grid.toRows)
def box23791_11_gram5_right : Option (Grid 12) := box23791_11_gram5_rightRows.map Grid.ofRows
theorem box23791_11_gram5_right_eq : splitChild? row23791Orientation.signs box23791_11_gram1_right 0 0 1 2 (86181868693196) true = box23791_11_gram5_right := by decide +kernel

theorem box23791_11_gram36_run : box23791_11_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_11_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_11_gram0_right

def box23791_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram0_right 0 0 0 7 (166212531357183) false).map Grid.toRows)
def box23791_11_gram36_left : Option (Grid 12) := box23791_11_gram36_leftRows.map Grid.ofRows
theorem box23791_11_gram36_left_eq : splitChild? row23791Orientation.signs box23791_11_gram0_right 0 0 0 7 (166212531357183) false = box23791_11_gram36_left := by decide +kernel

def box23791_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_11_gram0_right 0 0 0 7 (166212531357183) true).map Grid.toRows)
def box23791_11_gram36_right : Option (Grid 12) := box23791_11_gram36_rightRows.map Grid.ofRows
theorem box23791_11_gram36_right_eq : splitChild? row23791Orientation.signs box23791_11_gram0_right 0 0 0 7 (166212531357183) true = box23791_11_gram36_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
