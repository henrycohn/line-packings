module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box21110_9_start : Option (Grid 12) := box21110_9_startRows.map Grid.ofRows
theorem box21110_9_start_eq : (some (angleStart row21110Pattern row21110Cuts (207112806300908, 207482242207841))) = box21110_9_start := by decide +kernel

def box21110_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_start.bind (run row21110Orientation.signs 11 0x54323210215390438531426032606340213063103210))).map Grid.toRows)
def box21110_9_gram0_run0 : Option (Grid 12) := box21110_9_gram0_run0Rows.map Grid.ofRows
theorem box21110_9_gram0_run0_eq : (box21110_9_start.bind (run row21110Orientation.signs 11 0x54323210215390438531426032606340213063103210)) = box21110_9_gram0_run0 := by decide +kernel

theorem box21110_9_gram0_run : box21110_9_start.bind (run row21110Orientation.signs 11 0x54323210215390438531426032606340213063103210) = box21110_9_gram0_run0 :=
  box21110_9_gram0_run0_eq

def box21110_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram0_run0 0 0 0 7 (127833438743278) false).map Grid.toRows)
def box21110_9_gram0_left : Option (Grid 12) := box21110_9_gram0_leftRows.map Grid.ofRows
theorem box21110_9_gram0_left_eq : splitChild? row21110Orientation.signs box21110_9_gram0_run0 0 0 0 7 (127833438743278) false = box21110_9_gram0_left := by decide +kernel

def box21110_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram0_run0 0 0 0 7 (127833438743278) true).map Grid.toRows)
def box21110_9_gram0_right : Option (Grid 12) := box21110_9_gram0_rightRows.map Grid.ofRows
theorem box21110_9_gram0_right_eq : splitChild? row21110Orientation.signs box21110_9_gram0_run0 0 0 0 7 (127833438743278) true = box21110_9_gram0_right := by decide +kernel

def box21110_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram0_right.bind (run row21110Orientation.signs 1 0x2130))).map Grid.toRows)
def box21110_9_gram4_run0 : Option (Grid 12) := box21110_9_gram4_run0Rows.map Grid.ofRows
theorem box21110_9_gram4_run0_eq : (box21110_9_gram0_right.bind (run row21110Orientation.signs 1 0x2130)) = box21110_9_gram4_run0 := by decide +kernel

theorem box21110_9_gram4_run : box21110_9_gram0_right.bind (run row21110Orientation.signs 1 0x2130) = box21110_9_gram4_run0 :=
  box21110_9_gram4_run0_eq

def box21110_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_run0 0 0 0 7 (167657840475559) false).map Grid.toRows)
def box21110_9_gram4_left : Option (Grid 12) := box21110_9_gram4_leftRows.map Grid.ofRows
theorem box21110_9_gram4_left_eq : splitChild? row21110Orientation.signs box21110_9_gram4_run0 0 0 0 7 (167657840475559) false = box21110_9_gram4_left := by decide +kernel

def box21110_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_run0 0 0 0 7 (167657840475559) true).map Grid.toRows)
def box21110_9_gram4_right : Option (Grid 12) := box21110_9_gram4_rightRows.map Grid.ofRows
theorem box21110_9_gram4_right_eq : splitChild? row21110Orientation.signs box21110_9_gram4_run0 0 0 0 7 (167657840475559) true = box21110_9_gram4_right := by decide +kernel

theorem box21110_9_gram22_run : box21110_9_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_9_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_9_gram4_right

def box21110_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_right 0 0 1 2 (83508573173160) false).map Grid.toRows)
def box21110_9_gram22_left : Option (Grid 12) := box21110_9_gram22_leftRows.map Grid.ofRows
theorem box21110_9_gram22_left_eq : splitChild? row21110Orientation.signs box21110_9_gram4_right 0 0 1 2 (83508573173160) false = box21110_9_gram22_left := by decide +kernel

def box21110_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram4_right 0 0 1 2 (83508573173160) true).map Grid.toRows)
def box21110_9_gram22_right : Option (Grid 12) := box21110_9_gram22_rightRows.map Grid.ofRows
theorem box21110_9_gram22_right_eq : splitChild? row21110Orientation.signs box21110_9_gram4_right 0 0 1 2 (83508573173160) true = box21110_9_gram22_right := by decide +kernel

def box21110_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_9_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021))).map Grid.toRows)
def box21110_9_gram23_run0 : Option (Grid 12) := box21110_9_gram23_run0Rows.map Grid.ofRows
theorem box21110_9_gram23_run0_eq : (box21110_9_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021)) = box21110_9_gram23_run0 := by decide +kernel

theorem box21110_9_gram23_run : box21110_9_gram22_left.bind (run row21110Orientation.signs 4 0x5410925353215021) = box21110_9_gram23_run0 :=
  box21110_9_gram23_run0_eq

def box21110_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram23_run0 0 0 0 7 (187570041341700) false).map Grid.toRows)
def box21110_9_gram23_left : Option (Grid 12) := box21110_9_gram23_leftRows.map Grid.ofRows
theorem box21110_9_gram23_left_eq : splitChild? row21110Orientation.signs box21110_9_gram23_run0 0 0 0 7 (187570041341700) false = box21110_9_gram23_left := by decide +kernel

def box21110_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_9_gram23_run0 0 0 0 7 (187570041341700) true).map Grid.toRows)
def box21110_9_gram23_right : Option (Grid 12) := box21110_9_gram23_rightRows.map Grid.ofRows
theorem box21110_9_gram23_right_eq : splitChild? row21110Orientation.signs box21110_9_gram23_run0 0 0 0 7 (187570041341700) true = box21110_9_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
