module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22706Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22706 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22706_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22706Pattern row22706Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box22706_6_start : Option (Grid 12) := box22706_6_startRows.map Grid.ofRows
theorem box22706_6_start_eq : (some (angleStart row22706Pattern row22706Cuts (206004498580110, 206373934487043))) = box22706_6_start := by decide +kernel

def box22706_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_start.bind (run row22706Orientation.signs 7 0x2153857153717351853164902130))).map Grid.toRows)
def box22706_6_gram0_run0 : Option (Grid 12) := box22706_6_gram0_run0Rows.map Grid.ofRows
theorem box22706_6_gram0_run0_eq : (box22706_6_start.bind (run row22706Orientation.signs 7 0x2153857153717351853164902130)) = box22706_6_gram0_run0 := by decide +kernel

theorem box22706_6_gram0_run : box22706_6_start.bind (run row22706Orientation.signs 7 0x2153857153717351853164902130) = box22706_6_gram0_run0 :=
  box22706_6_gram0_run0_eq

def box22706_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram0_run0 0 0 4 5 (115447380884958) false).map Grid.toRows)
def box22706_6_gram0_left : Option (Grid 12) := box22706_6_gram0_leftRows.map Grid.ofRows
theorem box22706_6_gram0_left_eq : splitChild? row22706Orientation.signs box22706_6_gram0_run0 0 0 4 5 (115447380884958) false = box22706_6_gram0_left := by decide +kernel

def box22706_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram0_run0 0 0 4 5 (115447380884958) true).map Grid.toRows)
def box22706_6_gram0_right : Option (Grid 12) := box22706_6_gram0_rightRows.map Grid.ofRows
theorem box22706_6_gram0_right_eq : splitChild? row22706Orientation.signs box22706_6_gram0_run0 0 0 4 5 (115447380884958) true = box22706_6_gram0_right := by decide +kernel

def box22706_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram0_left.bind (run row22706Orientation.signs 16 0x50212130321021532130321021532130321021532130321095a4215321303210))).map Grid.toRows)
def box22706_6_gram1_run0 : Option (Grid 12) := box22706_6_gram1_run0Rows.map Grid.ofRows
theorem box22706_6_gram1_run0_eq : (box22706_6_gram0_left.bind (run row22706Orientation.signs 16 0x50212130321021532130321021532130321021532130321095a4215321303210)) = box22706_6_gram1_run0 := by decide +kernel

theorem box22706_6_gram1_run : box22706_6_gram0_left.bind (run row22706Orientation.signs 16 0x50212130321021532130321021532130321021532130321095a4215321303210) = box22706_6_gram1_run0 :=
  box22706_6_gram1_run0_eq

def box22706_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram1_run0 0 0 4 5 (69984104083915) false).map Grid.toRows)
def box22706_6_gram1_left : Option (Grid 12) := box22706_6_gram1_leftRows.map Grid.ofRows
theorem box22706_6_gram1_left_eq : splitChild? row22706Orientation.signs box22706_6_gram1_run0 0 0 4 5 (69984104083915) false = box22706_6_gram1_left := by decide +kernel

def box22706_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram1_run0 0 0 4 5 (69984104083915) true).map Grid.toRows)
def box22706_6_gram1_right : Option (Grid 12) := box22706_6_gram1_rightRows.map Grid.ofRows
theorem box22706_6_gram1_right_eq : splitChild? row22706Orientation.signs box22706_6_gram1_run0 0 0 4 5 (69984104083915) true = box22706_6_gram1_right := by decide +kernel

def box22706_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22706_6_gram1_right.bind (run row22706Orientation.signs 1 0xa154))).map Grid.toRows)
def box22706_6_gram3_run0 : Option (Grid 12) := box22706_6_gram3_run0Rows.map Grid.ofRows
theorem box22706_6_gram3_run0_eq : (box22706_6_gram1_right.bind (run row22706Orientation.signs 1 0xa154)) = box22706_6_gram3_run0 := by decide +kernel

theorem box22706_6_gram3_run : box22706_6_gram1_right.bind (run row22706Orientation.signs 1 0xa154) = box22706_6_gram3_run0 :=
  box22706_6_gram3_run0_eq

def box22706_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram3_run0 0 0 0 5 (163466032778168) false).map Grid.toRows)
def box22706_6_gram3_left : Option (Grid 12) := box22706_6_gram3_leftRows.map Grid.ofRows
theorem box22706_6_gram3_left_eq : splitChild? row22706Orientation.signs box22706_6_gram3_run0 0 0 0 5 (163466032778168) false = box22706_6_gram3_left := by decide +kernel

def box22706_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22706Orientation.signs box22706_6_gram3_run0 0 0 0 5 (163466032778168) true).map Grid.toRows)
def box22706_6_gram3_right : Option (Grid 12) := box22706_6_gram3_rightRows.map Grid.ofRows
theorem box22706_6_gram3_right_eq : splitChild? row22706Orientation.signs box22706_6_gram3_run0 0 0 0 5 (163466032778168) true = box22706_6_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
