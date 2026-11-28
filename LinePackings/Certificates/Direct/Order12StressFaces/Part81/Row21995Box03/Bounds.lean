module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box21995_3_start : Option (Grid 12) := box21995_3_startRows.map Grid.ofRows
theorem box21995_3_start_eq : (some (angleStart row21995Pattern row21995Cuts (204896190859312, 205265626766245))) = box21995_3_start := by decide +kernel

def box21995_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_start.bind (run row21995Orientation.signs 18 0x215321303210215321303210805150212130321071857183738521533251946021303210))).map Grid.toRows)
def box21995_3_gram0_run0 : Option (Grid 12) := box21995_3_gram0_run0Rows.map Grid.ofRows
theorem box21995_3_gram0_run0_eq : (box21995_3_start.bind (run row21995Orientation.signs 18 0x215321303210215321303210805150212130321071857183738521533251946021303210)) = box21995_3_gram0_run0 := by decide +kernel

theorem box21995_3_gram0_run : box21995_3_start.bind (run row21995Orientation.signs 18 0x215321303210215321303210805150212130321071857183738521533251946021303210) = box21995_3_gram0_run0 :=
  box21995_3_gram0_run0_eq

def box21995_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram0_run0 0 0 1 11 (111046945961443) false).map Grid.toRows)
def box21995_3_gram0_left : Option (Grid 12) := box21995_3_gram0_leftRows.map Grid.ofRows
theorem box21995_3_gram0_left_eq : splitChild? row21995Orientation.signs box21995_3_gram0_run0 0 0 1 11 (111046945961443) false = box21995_3_gram0_left := by decide +kernel

def box21995_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram0_run0 0 0 1 11 (111046945961443) true).map Grid.toRows)
def box21995_3_gram0_right : Option (Grid 12) := box21995_3_gram0_rightRows.map Grid.ofRows
theorem box21995_3_gram0_right_eq : splitChild? row21995Orientation.signs box21995_3_gram0_run0 0 0 1 11 (111046945961443) true = box21995_3_gram0_right := by decide +kernel

def box21995_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_3_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box21995_3_gram1_run0 : Option (Grid 12) := box21995_3_gram1_run0Rows.map Grid.ofRows
theorem box21995_3_gram1_run0_eq : (box21995_3_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box21995_3_gram1_run0 := by decide +kernel

theorem box21995_3_gram1_run : box21995_3_gram0_left.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box21995_3_gram1_run0 :=
  box21995_3_gram1_run0_eq

def box21995_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_run0 0 0 1 11 (63937605559042) false).map Grid.toRows)
def box21995_3_gram1_left : Option (Grid 12) := box21995_3_gram1_leftRows.map Grid.ofRows
theorem box21995_3_gram1_left_eq : splitChild? row21995Orientation.signs box21995_3_gram1_run0 0 0 1 11 (63937605559042) false = box21995_3_gram1_left := by decide +kernel

def box21995_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_run0 0 0 1 11 (63937605559042) true).map Grid.toRows)
def box21995_3_gram1_right : Option (Grid 12) := box21995_3_gram1_rightRows.map Grid.ofRows
theorem box21995_3_gram1_right_eq : splitChild? row21995Orientation.signs box21995_3_gram1_run0 0 0 1 11 (63937605559042) true = box21995_3_gram1_right := by decide +kernel

theorem box21995_3_gram11_run : box21995_3_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram1_right

def box21995_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_right 0 0 0 5 (162140989275806) false).map Grid.toRows)
def box21995_3_gram11_left : Option (Grid 12) := box21995_3_gram11_leftRows.map Grid.ofRows
theorem box21995_3_gram11_left_eq : splitChild? row21995Orientation.signs box21995_3_gram1_right 0 0 0 5 (162140989275806) false = box21995_3_gram11_left := by decide +kernel

def box21995_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram1_right 0 0 0 5 (162140989275806) true).map Grid.toRows)
def box21995_3_gram11_right : Option (Grid 12) := box21995_3_gram11_rightRows.map Grid.ofRows
theorem box21995_3_gram11_right_eq : splitChild? row21995Orientation.signs box21995_3_gram1_right 0 0 0 5 (162140989275806) true = box21995_3_gram11_right := by decide +kernel

theorem box21995_3_gram13_run : box21995_3_gram11_right.bind (run row21995Orientation.signs 0 0x0) = box21995_3_gram11_right :=
  run_from_zero row21995Orientation.signs 0 box21995_3_gram11_right

def box21995_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram11_right 0 0 1 11 (87492275760242) false).map Grid.toRows)
def box21995_3_gram13_left : Option (Grid 12) := box21995_3_gram13_leftRows.map Grid.ofRows
theorem box21995_3_gram13_left_eq : splitChild? row21995Orientation.signs box21995_3_gram11_right 0 0 1 11 (87492275760242) false = box21995_3_gram13_left := by decide +kernel

def box21995_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_3_gram11_right 0 0 1 11 (87492275760242) true).map Grid.toRows)
def box21995_3_gram13_right : Option (Grid 12) := box21995_3_gram13_rightRows.map Grid.ofRows
theorem box21995_3_gram13_right_eq : splitChild? row21995Orientation.signs box21995_3_gram11_right 0 0 1 11 (87492275760242) true = box21995_3_gram13_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
