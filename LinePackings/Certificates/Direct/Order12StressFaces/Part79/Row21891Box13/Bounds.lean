module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21891 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21891_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21891Pattern row21891Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21891_13_start : Option (Grid 12) := box21891_13_startRows.map Grid.ofRows
theorem box21891_13_start_eq : (some (angleStart row21891Pattern row21891Cuts (208590549928640, 208959985835573))) = box21891_13_start := by decide +kernel

def box21891_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_start.bind (run row21891Orientation.signs 2 0x95628531))).map Grid.toRows)
def box21891_13_gram0_run0 : Option (Grid 12) := box21891_13_gram0_run0Rows.map Grid.ofRows
theorem box21891_13_gram0_run0_eq : (box21891_13_start.bind (run row21891Orientation.signs 2 0x95628531)) = box21891_13_gram0_run0 := by decide +kernel

theorem box21891_13_gram0_run : box21891_13_start.bind (run row21891Orientation.signs 2 0x95628531) = box21891_13_gram0_run0 :=
  box21891_13_gram0_run0_eq

def box21891_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram0_run0 0 0 2 4 (-106341499657662) false).map Grid.toRows)
def box21891_13_gram0_left : Option (Grid 12) := box21891_13_gram0_leftRows.map Grid.ofRows
theorem box21891_13_gram0_left_eq : splitChild? row21891Orientation.signs box21891_13_gram0_run0 0 0 2 4 (-106341499657662) false = box21891_13_gram0_left := by decide +kernel

def box21891_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram0_run0 0 0 2 4 (-106341499657662) true).map Grid.toRows)
def box21891_13_gram0_right : Option (Grid 12) := box21891_13_gram0_rightRows.map Grid.ofRows
theorem box21891_13_gram0_right_eq : splitChild? row21891Orientation.signs box21891_13_gram0_run0 0 0 2 4 (-106341499657662) true = box21891_13_gram0_right := by decide +kernel

theorem box21891_13_gram8_run : box21891_13_gram0_right.bind (run row21891Orientation.signs 0 0x0) = box21891_13_gram0_right :=
  run_from_zero row21891Orientation.signs 0 box21891_13_gram0_right

def box21891_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram0_right 0 0 2 4 (-67011895879995) false).map Grid.toRows)
def box21891_13_gram8_left : Option (Grid 12) := box21891_13_gram8_leftRows.map Grid.ofRows
theorem box21891_13_gram8_left_eq : splitChild? row21891Orientation.signs box21891_13_gram0_right 0 0 2 4 (-67011895879995) false = box21891_13_gram8_left := by decide +kernel

def box21891_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram0_right 0 0 2 4 (-67011895879995) true).map Grid.toRows)
def box21891_13_gram8_right : Option (Grid 12) := box21891_13_gram8_rightRows.map Grid.ofRows
theorem box21891_13_gram8_right_eq : splitChild? row21891Orientation.signs box21891_13_gram0_right 0 0 2 4 (-67011895879995) true = box21891_13_gram8_right := by decide +kernel

theorem box21891_13_gram9_run : box21891_13_gram8_left.bind (run row21891Orientation.signs 0 0x0) = box21891_13_gram8_left :=
  run_from_zero row21891Orientation.signs 0 box21891_13_gram8_left

def box21891_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram8_left 0 0 1 2 (86924766619247) false).map Grid.toRows)
def box21891_13_gram9_left : Option (Grid 12) := box21891_13_gram9_leftRows.map Grid.ofRows
theorem box21891_13_gram9_left_eq : splitChild? row21891Orientation.signs box21891_13_gram8_left 0 0 1 2 (86924766619247) false = box21891_13_gram9_left := by decide +kernel

def box21891_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram8_left 0 0 1 2 (86924766619247) true).map Grid.toRows)
def box21891_13_gram9_right : Option (Grid 12) := box21891_13_gram9_rightRows.map Grid.ofRows
theorem box21891_13_gram9_right_eq : splitChild? row21891Orientation.signs box21891_13_gram8_left 0 0 1 2 (86924766619247) true = box21891_13_gram9_right := by decide +kernel

def box21891_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_13_gram9_left.bind (run row21891Orientation.signs 7 0x2153437270323210215332102153))).map Grid.toRows)
def box21891_13_gram10_run0 : Option (Grid 12) := box21891_13_gram10_run0Rows.map Grid.ofRows
theorem box21891_13_gram10_run0_eq : (box21891_13_gram9_left.bind (run row21891Orientation.signs 7 0x2153437270323210215332102153)) = box21891_13_gram10_run0 := by decide +kernel

theorem box21891_13_gram10_run : box21891_13_gram9_left.bind (run row21891Orientation.signs 7 0x2153437270323210215332102153) = box21891_13_gram10_run0 :=
  box21891_13_gram10_run0_eq

def box21891_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram10_run0 0 0 2 4 (-86676697768829) false).map Grid.toRows)
def box21891_13_gram10_left : Option (Grid 12) := box21891_13_gram10_leftRows.map Grid.ofRows
theorem box21891_13_gram10_left_eq : splitChild? row21891Orientation.signs box21891_13_gram10_run0 0 0 2 4 (-86676697768829) false = box21891_13_gram10_left := by decide +kernel

def box21891_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_13_gram10_run0 0 0 2 4 (-86676697768829) true).map Grid.toRows)
def box21891_13_gram10_right : Option (Grid 12) := box21891_13_gram10_rightRows.map Grid.ofRows
theorem box21891_13_gram10_right_eq : splitChild? row21891Orientation.signs box21891_13_gram10_run0 0 0 2 4 (-86676697768829) true = box21891_13_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
