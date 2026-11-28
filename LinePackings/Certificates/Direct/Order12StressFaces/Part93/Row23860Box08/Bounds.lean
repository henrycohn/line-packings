module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (205265626766245, 205450344719711)))).map Grid.toRows)
def box23860_8_start : Option (Grid 12) := box23860_8_startRows.map Grid.ofRows
theorem box23860_8_start_eq : (some (angleStart row23860Pattern row23860Cuts (205265626766245, 205450344719711))) = box23860_8_start := by decide +kernel

def box23860_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_start.bind (run row23860Orientation.signs 8 0x21532130712032107385215321303210))).map Grid.toRows)
def box23860_8_gram0_run0 : Option (Grid 12) := box23860_8_gram0_run0Rows.map Grid.ofRows
theorem box23860_8_gram0_run0_eq : (box23860_8_start.bind (run row23860Orientation.signs 8 0x21532130712032107385215321303210)) = box23860_8_gram0_run0 := by decide +kernel

theorem box23860_8_gram0_run : box23860_8_start.bind (run row23860Orientation.signs 8 0x21532130712032107385215321303210) = box23860_8_gram0_run0 :=
  box23860_8_gram0_run0_eq

def box23860_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram0_run0 0 0 1 11 (111677642323810) false).map Grid.toRows)
def box23860_8_gram0_left : Option (Grid 12) := box23860_8_gram0_leftRows.map Grid.ofRows
theorem box23860_8_gram0_left_eq : splitChild? row23860Orientation.signs box23860_8_gram0_run0 0 0 1 11 (111677642323810) false = box23860_8_gram0_left := by decide +kernel

def box23860_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram0_run0 0 0 1 11 (111677642323810) true).map Grid.toRows)
def box23860_8_gram0_right : Option (Grid 12) := box23860_8_gram0_rightRows.map Grid.ofRows
theorem box23860_8_gram0_right_eq : splitChild? row23860Orientation.signs box23860_8_gram0_run0 0 0 1 11 (111677642323810) true = box23860_8_gram0_right := by decide +kernel

def box23860_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_8_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_8_gram1_run0 : Option (Grid 12) := box23860_8_gram1_run0Rows.map Grid.ofRows
theorem box23860_8_gram1_run0_eq : (box23860_8_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box23860_8_gram1_run0 := by decide +kernel

theorem box23860_8_gram1_run : box23860_8_gram0_left.bind (run row23860Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box23860_8_gram1_run0 :=
  box23860_8_gram1_run0_eq

def box23860_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram1_run0 0 0 1 11 (64791291125860) false).map Grid.toRows)
def box23860_8_gram1_left : Option (Grid 12) := box23860_8_gram1_leftRows.map Grid.ofRows
theorem box23860_8_gram1_left_eq : splitChild? row23860Orientation.signs box23860_8_gram1_run0 0 0 1 11 (64791291125860) false = box23860_8_gram1_left := by decide +kernel

def box23860_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_8_gram1_run0 0 0 1 11 (64791291125860) true).map Grid.toRows)
def box23860_8_gram1_right : Option (Grid 12) := box23860_8_gram1_rightRows.map Grid.ofRows
theorem box23860_8_gram1_right_eq : splitChild? row23860Orientation.signs box23860_8_gram1_run0 0 0 1 11 (64791291125860) true = box23860_8_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
