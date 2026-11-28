module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box23830_7_start : Option (Grid 12) := box23830_7_startRows.map Grid.ofRows
theorem box23830_7_start_eq : (some (angleStart row23830Pattern row23830Cuts (206373934487043, 206743370393976))) = box23830_7_start := by decide +kernel

def box23830_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_start.bind (run row23830Orientation.signs 5 0x21303210619421534391))).map Grid.toRows)
def box23830_7_gram0_run0 : Option (Grid 12) := box23830_7_gram0_run0Rows.map Grid.ofRows
theorem box23830_7_gram0_run0_eq : (box23830_7_start.bind (run row23830Orientation.signs 5 0x21303210619421534391)) = box23830_7_gram0_run0 := by decide +kernel

theorem box23830_7_gram0_run : box23830_7_start.bind (run row23830Orientation.signs 5 0x21303210619421534391) = box23830_7_gram0_run0 :=
  box23830_7_gram0_run0_eq

def box23830_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram0_run0 0 0 1 11 (113188284582429) false).map Grid.toRows)
def box23830_7_gram0_left : Option (Grid 12) := box23830_7_gram0_leftRows.map Grid.ofRows
theorem box23830_7_gram0_left_eq : splitChild? row23830Orientation.signs box23830_7_gram0_run0 0 0 1 11 (113188284582429) false = box23830_7_gram0_left := by decide +kernel

def box23830_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram0_run0 0 0 1 11 (113188284582429) true).map Grid.toRows)
def box23830_7_gram0_right : Option (Grid 12) := box23830_7_gram0_rightRows.map Grid.ofRows
theorem box23830_7_gram0_right_eq : splitChild? row23830Orientation.signs box23830_7_gram0_run0 0 0 1 11 (113188284582429) true = box23830_7_gram0_right := by decide +kernel

def box23830_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_7_gram0_left.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23830_7_gram1_run0 : Option (Grid 12) := box23830_7_gram1_run0Rows.map Grid.ofRows
theorem box23830_7_gram1_run0_eq : (box23830_7_gram0_left.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23830_7_gram1_run0 := by decide +kernel

theorem box23830_7_gram1_run : box23830_7_gram0_left.bind (run row23830Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23830_7_gram1_run0 :=
  box23830_7_gram1_run0_eq

def box23830_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram1_run0 0 0 1 11 (67167443027604) false).map Grid.toRows)
def box23830_7_gram1_left : Option (Grid 12) := box23830_7_gram1_leftRows.map Grid.ofRows
theorem box23830_7_gram1_left_eq : splitChild? row23830Orientation.signs box23830_7_gram1_run0 0 0 1 11 (67167443027604) false = box23830_7_gram1_left := by decide +kernel

def box23830_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram1_run0 0 0 1 11 (67167443027604) true).map Grid.toRows)
def box23830_7_gram1_right : Option (Grid 12) := box23830_7_gram1_rightRows.map Grid.ofRows
theorem box23830_7_gram1_right_eq : splitChild? row23830Orientation.signs box23830_7_gram1_run0 0 0 1 11 (67167443027604) true = box23830_7_gram1_right := by decide +kernel

theorem box23830_7_gram3_run : box23830_7_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram1_right

def box23830_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram1_right 0 0 0 5 (163724394007018) false).map Grid.toRows)
def box23830_7_gram3_left : Option (Grid 12) := box23830_7_gram3_leftRows.map Grid.ofRows
theorem box23830_7_gram3_left_eq : splitChild? row23830Orientation.signs box23830_7_gram1_right 0 0 0 5 (163724394007018) false = box23830_7_gram3_left := by decide +kernel

def box23830_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram1_right 0 0 0 5 (163724394007018) true).map Grid.toRows)
def box23830_7_gram3_right : Option (Grid 12) := box23830_7_gram3_rightRows.map Grid.ofRows
theorem box23830_7_gram3_right_eq : splitChild? row23830Orientation.signs box23830_7_gram1_right 0 0 0 5 (163724394007018) true = box23830_7_gram3_right := by decide +kernel

theorem box23830_7_gram5_run : box23830_7_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_7_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_7_gram3_right

def box23830_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram3_right 0 0 1 11 (90177863805016) false).map Grid.toRows)
def box23830_7_gram5_left : Option (Grid 12) := box23830_7_gram5_leftRows.map Grid.ofRows
theorem box23830_7_gram5_left_eq : splitChild? row23830Orientation.signs box23830_7_gram3_right 0 0 1 11 (90177863805016) false = box23830_7_gram5_left := by decide +kernel

def box23830_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_7_gram3_right 0 0 1 11 (90177863805016) true).map Grid.toRows)
def box23830_7_gram5_right : Option (Grid 12) := box23830_7_gram5_rightRows.map Grid.ofRows
theorem box23830_7_gram5_right_eq : splitChild? row23830Orientation.signs box23830_7_gram3_right 0 0 1 11 (90177863805016) true = box23830_7_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
