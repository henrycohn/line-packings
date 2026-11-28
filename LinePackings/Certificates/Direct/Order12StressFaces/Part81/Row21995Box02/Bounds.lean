module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box21995_2_start : Option (Grid 12) := box21995_2_startRows.map Grid.ofRows
theorem box21995_2_start_eq : (some (angleStart row21995Pattern row21995Cuts (204526754952379, 204896190859312))) = box21995_2_start := by decide +kernel

def box21995_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_start.bind (run row21995Orientation.signs 8 0x71838051502121303210738521539460))).map Grid.toRows)
def box21995_2_gram0_run0 : Option (Grid 12) := box21995_2_gram0_run0Rows.map Grid.ofRows
theorem box21995_2_gram0_run0_eq : (box21995_2_start.bind (run row21995Orientation.signs 8 0x71838051502121303210738521539460)) = box21995_2_gram0_run0 := by decide +kernel

theorem box21995_2_gram0_run : box21995_2_start.bind (run row21995Orientation.signs 8 0x71838051502121303210738521539460) = box21995_2_gram0_run0 :=
  box21995_2_gram0_run0_eq

def box21995_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram0_run0 0 0 1 11 (110324860391599) false).map Grid.toRows)
def box21995_2_gram0_left : Option (Grid 12) := box21995_2_gram0_leftRows.map Grid.ofRows
theorem box21995_2_gram0_left_eq : splitChild? row21995Orientation.signs box21995_2_gram0_run0 0 0 1 11 (110324860391599) false = box21995_2_gram0_left := by decide +kernel

def box21995_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram0_run0 0 0 1 11 (110324860391599) true).map Grid.toRows)
def box21995_2_gram0_right : Option (Grid 12) := box21995_2_gram0_rightRows.map Grid.ofRows
theorem box21995_2_gram0_right_eq : splitChild? row21995Orientation.signs box21995_2_gram0_run0 0 0 1 11 (110324860391599) true = box21995_2_gram0_right := by decide +kernel

def box21995_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_2_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box21995_2_gram1_run0 : Option (Grid 12) := box21995_2_gram1_run0Rows.map Grid.ofRows
theorem box21995_2_gram1_run0_eq : (box21995_2_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box21995_2_gram1_run0 := by decide +kernel

theorem box21995_2_gram1_run : box21995_2_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box21995_2_gram1_run0 :=
  box21995_2_gram1_run0_eq

def box21995_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_run0 0 0 1 11 (63039195157742) false).map Grid.toRows)
def box21995_2_gram1_left : Option (Grid 12) := box21995_2_gram1_leftRows.map Grid.ofRows
theorem box21995_2_gram1_left_eq : splitChild? row21995Orientation.signs box21995_2_gram1_run0 0 0 1 11 (63039195157742) false = box21995_2_gram1_left := by decide +kernel

def box21995_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_run0 0 0 1 11 (63039195157742) true).map Grid.toRows)
def box21995_2_gram1_right : Option (Grid 12) := box21995_2_gram1_rightRows.map Grid.ofRows
theorem box21995_2_gram1_right_eq : splitChild? row21995Orientation.signs box21995_2_gram1_run0 0 0 1 11 (63039195157742) true = box21995_2_gram1_right := by decide +kernel

theorem box21995_2_gram9_run : box21995_2_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram1_right

def box21995_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_right 0 0 0 5 (161737369898638) false).map Grid.toRows)
def box21995_2_gram9_left : Option (Grid 12) := box21995_2_gram9_leftRows.map Grid.ofRows
theorem box21995_2_gram9_left_eq : splitChild? row21995Orientation.signs box21995_2_gram1_right 0 0 0 5 (161737369898638) false = box21995_2_gram9_left := by decide +kernel

def box21995_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram1_right 0 0 0 5 (161737369898638) true).map Grid.toRows)
def box21995_2_gram9_right : Option (Grid 12) := box21995_2_gram9_rightRows.map Grid.ofRows
theorem box21995_2_gram9_right_eq : splitChild? row21995Orientation.signs box21995_2_gram1_right 0 0 0 5 (161737369898638) true = box21995_2_gram9_right := by decide +kernel

theorem box21995_2_gram11_run : box21995_2_gram9_right.bind (run row21995Orientation.signs 0 0x0) = box21995_2_gram9_right :=
  run_from_zero row21995Orientation.signs 0 box21995_2_gram9_right

def box21995_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram9_right 0 0 1 11 (86682027774670) false).map Grid.toRows)
def box21995_2_gram11_left : Option (Grid 12) := box21995_2_gram11_leftRows.map Grid.ofRows
theorem box21995_2_gram11_left_eq : splitChild? row21995Orientation.signs box21995_2_gram9_right 0 0 1 11 (86682027774670) false = box21995_2_gram11_left := by decide +kernel

def box21995_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_2_gram9_right 0 0 1 11 (86682027774670) true).map Grid.toRows)
def box21995_2_gram11_right : Option (Grid 12) := box21995_2_gram11_rightRows.map Grid.ofRows
theorem box21995_2_gram11_right_eq : splitChild? row21995Orientation.signs box21995_2_gram9_right 0 0 1 11 (86682027774670) true = box21995_2_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
