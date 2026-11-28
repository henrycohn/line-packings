module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (205450344719711, 205635062673177)))).map Grid.toRows)
def box23860_9_start : Option (Grid 12) := box23860_9_startRows.map Grid.ofRows
theorem box23860_9_start_eq : (some (angleStart row23860Pattern row23860Cuts (205450344719711, 205635062673177))) = box23860_9_start := by decide +kernel

def box23860_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_start.bind (run row23860Orientation.signs 9 0x213032102153213032102153738521303210))).map Grid.toRows)
def box23860_9_gram0_run0 : Option (Grid 12) := box23860_9_gram0_run0Rows.map Grid.ofRows
theorem box23860_9_gram0_run0_eq : (box23860_9_start.bind (run row23860Orientation.signs 9 0x213032102153213032102153738521303210)) = box23860_9_gram0_run0 := by decide +kernel

theorem box23860_9_gram0_run : box23860_9_start.bind (run row23860Orientation.signs 9 0x213032102153213032102153738521303210) = box23860_9_gram0_run0 :=
  box23860_9_gram0_run0_eq

def box23860_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram0_run0 0 0 1 11 (112039533656830) false).map Grid.toRows)
def box23860_9_gram0_left : Option (Grid 12) := box23860_9_gram0_leftRows.map Grid.ofRows
theorem box23860_9_gram0_left_eq : splitChild? row23860Orientation.signs box23860_9_gram0_run0 0 0 1 11 (112039533656830) false = box23860_9_gram0_left := by decide +kernel

def box23860_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram0_run0 0 0 1 11 (112039533656830) true).map Grid.toRows)
def box23860_9_gram0_right : Option (Grid 12) := box23860_9_gram0_rightRows.map Grid.ofRows
theorem box23860_9_gram0_right_eq : splitChild? row23860Orientation.signs box23860_9_gram0_run0 0 0 1 11 (112039533656830) true = box23860_9_gram0_right := by decide +kernel

def box23860_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_9_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_9_gram1_run0 : Option (Grid 12) := box23860_9_gram1_run0Rows.map Grid.ofRows
theorem box23860_9_gram1_run0_eq : (box23860_9_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_9_gram1_run0 := by decide +kernel

theorem box23860_9_gram1_run : box23860_9_gram0_left.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_9_gram1_run0 :=
  box23860_9_gram1_run0_eq

def box23860_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram1_run0 0 0 1 11 (65241769148657) false).map Grid.toRows)
def box23860_9_gram1_left : Option (Grid 12) := box23860_9_gram1_leftRows.map Grid.ofRows
theorem box23860_9_gram1_left_eq : splitChild? row23860Orientation.signs box23860_9_gram1_run0 0 0 1 11 (65241769148657) false = box23860_9_gram1_left := by decide +kernel

def box23860_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_9_gram1_run0 0 0 1 11 (65241769148657) true).map Grid.toRows)
def box23860_9_gram1_right : Option (Grid 12) := box23860_9_gram1_rightRows.map Grid.ofRows
theorem box23860_9_gram1_right_eq : splitChild? row23860Orientation.signs box23860_9_gram1_run0 0 0 1 11 (65241769148657) true = box23860_9_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
