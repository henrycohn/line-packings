module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (206189216533576, 206373934487043)))).map Grid.toRows)
def box23860_13_start : Option (Grid 12) := box23860_13_startRows.map Grid.ofRows
theorem box23860_13_start_eq : (some (angleStart row23860Pattern row23860Cuts (206189216533576, 206373934487043))) = box23860_13_start := by decide +kernel

def box23860_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_start.bind (run row23860Orientation.signs 2 0x21532130))).map Grid.toRows)
def box23860_13_gram0_run0 : Option (Grid 12) := box23860_13_gram0_run0Rows.map Grid.ofRows
theorem box23860_13_gram0_run0_eq : (box23860_13_start.bind (run row23860Orientation.signs 2 0x21532130)) = box23860_13_gram0_run0 := by decide +kernel

theorem box23860_13_gram0_run : box23860_13_start.bind (run row23860Orientation.signs 2 0x21532130) = box23860_13_gram0_run0 :=
  box23860_13_gram0_run0_eq

def box23860_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram0_run0 0 0 1 11 (113489523412052) false).map Grid.toRows)
def box23860_13_gram0_left : Option (Grid 12) := box23860_13_gram0_leftRows.map Grid.ofRows
theorem box23860_13_gram0_left_eq : splitChild? row23860Orientation.signs box23860_13_gram0_run0 0 0 1 11 (113489523412052) false = box23860_13_gram0_left := by decide +kernel

def box23860_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram0_run0 0 0 1 11 (113489523412052) true).map Grid.toRows)
def box23860_13_gram0_right : Option (Grid 12) := box23860_13_gram0_rightRows.map Grid.ofRows
theorem box23860_13_gram0_right_eq : splitChild? row23860Orientation.signs box23860_13_gram0_run0 0 0 1 11 (113489523412052) true = box23860_13_gram0_right := by decide +kernel

def box23860_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_13_gram1_run0 : Option (Grid 12) := box23860_13_gram1_run0Rows.map Grid.ofRows
theorem box23860_13_gram1_run0_eq : (box23860_13_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_13_gram1_run0 := by decide +kernel

theorem box23860_13_gram1_run : box23860_13_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_13_gram1_run0 :=
  box23860_13_gram1_run0_eq

def box23860_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram1_run0 0 0 1 11 (67047317874557) false).map Grid.toRows)
def box23860_13_gram1_left : Option (Grid 12) := box23860_13_gram1_leftRows.map Grid.ofRows
theorem box23860_13_gram1_left_eq : splitChild? row23860Orientation.signs box23860_13_gram1_run0 0 0 1 11 (67047317874557) false = box23860_13_gram1_left := by decide +kernel

def box23860_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram1_run0 0 0 1 11 (67047317874557) true).map Grid.toRows)
def box23860_13_gram1_right : Option (Grid 12) := box23860_13_gram1_rightRows.map Grid.ofRows
theorem box23860_13_gram1_right_eq : splitChild? row23860Orientation.signs box23860_13_gram1_run0 0 0 1 11 (67047317874557) true = box23860_13_gram1_right := by decide +kernel

def box23860_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_13_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_13_gram5_run0 : Option (Grid 12) := box23860_13_gram5_run0Rows.map Grid.ofRows
theorem box23860_13_gram5_run0_eq : (box23860_13_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_13_gram5_run0 := by decide +kernel

theorem box23860_13_gram5_run : box23860_13_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_13_gram5_run0 :=
  box23860_13_gram5_run0_eq

def box23860_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram5_run0 0 0 0 5 (165249489511284) false).map Grid.toRows)
def box23860_13_gram5_left : Option (Grid 12) := box23860_13_gram5_leftRows.map Grid.ofRows
theorem box23860_13_gram5_left_eq : splitChild? row23860Orientation.signs box23860_13_gram5_run0 0 0 0 5 (165249489511284) false = box23860_13_gram5_left := by decide +kernel

def box23860_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram5_run0 0 0 0 5 (165249489511284) true).map Grid.toRows)
def box23860_13_gram5_right : Option (Grid 12) := box23860_13_gram5_rightRows.map Grid.ofRows
theorem box23860_13_gram5_right_eq : splitChild? row23860Orientation.signs box23860_13_gram5_run0 0 0 0 5 (165249489511284) true = box23860_13_gram5_right := by decide +kernel

theorem box23860_13_gram7_run : box23860_13_gram5_right.bind (run row23860Orientation.signs 0 0x0) = box23860_13_gram5_right :=
  run_from_zero row23860Orientation.signs 0 box23860_13_gram5_right

def box23860_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram5_right 0 0 1 11 (90268420643304) false).map Grid.toRows)
def box23860_13_gram7_left : Option (Grid 12) := box23860_13_gram7_leftRows.map Grid.ofRows
theorem box23860_13_gram7_left_eq : splitChild? row23860Orientation.signs box23860_13_gram5_right 0 0 1 11 (90268420643304) false = box23860_13_gram7_left := by decide +kernel

def box23860_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_13_gram5_right 0 0 1 11 (90268420643304) true).map Grid.toRows)
def box23860_13_gram7_right : Option (Grid 12) := box23860_13_gram7_rightRows.map Grid.ofRows
theorem box23860_13_gram7_right_eq : splitChild? row23860Orientation.signs box23860_13_gram5_right 0 0 1 11 (90268420643304) true = box23860_13_gram7_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
