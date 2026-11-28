module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22007Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22007 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22007_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22007Pattern row22007Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box22007_4_start : Option (Grid 12) := box22007_4_startRows.map Grid.ofRows
theorem box22007_4_start_eq : (some (angleStart row22007Pattern row22007Cuts (205265626766245, 205635062673177))) = box22007_4_start := by decide +kernel

def box22007_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22007_4_start.bind (run row22007Orientation.signs 13 0x2153213032107064215321303210215385317490946021303210))).map Grid.toRows)
def box22007_4_gram0_run0 : Option (Grid 12) := box22007_4_gram0_run0Rows.map Grid.ofRows
theorem box22007_4_gram0_run0_eq : (box22007_4_start.bind (run row22007Orientation.signs 13 0x2153213032107064215321303210215385317490946021303210)) = box22007_4_gram0_run0 := by decide +kernel

theorem box22007_4_gram0_run : box22007_4_start.bind (run row22007Orientation.signs 13 0x2153213032107064215321303210215385317490946021303210) = box22007_4_gram0_run0 :=
  box22007_4_gram0_run0_eq

def box22007_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram0_run0 0 0 0 7 (152033324526219) false).map Grid.toRows)
def box22007_4_gram0_left : Option (Grid 12) := box22007_4_gram0_leftRows.map Grid.ofRows
theorem box22007_4_gram0_left_eq : splitChild? row22007Orientation.signs box22007_4_gram0_run0 0 0 0 7 (152033324526219) false = box22007_4_gram0_left := by decide +kernel

def box22007_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram0_run0 0 0 0 7 (152033324526219) true).map Grid.toRows)
def box22007_4_gram0_right : Option (Grid 12) := box22007_4_gram0_rightRows.map Grid.ofRows
theorem box22007_4_gram0_right_eq : splitChild? row22007Orientation.signs box22007_4_gram0_run0 0 0 0 7 (152033324526219) true = box22007_4_gram0_right := by decide +kernel

theorem box22007_4_gram4_run : box22007_4_gram0_right.bind (run row22007Orientation.signs 0 0x0) = box22007_4_gram0_right :=
  run_from_zero row22007Orientation.signs 0 box22007_4_gram0_right

def box22007_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram0_right 0 0 1 2 (79665673173824) false).map Grid.toRows)
def box22007_4_gram4_left : Option (Grid 12) := box22007_4_gram4_leftRows.map Grid.ofRows
theorem box22007_4_gram4_left_eq : splitChild? row22007Orientation.signs box22007_4_gram0_right 0 0 1 2 (79665673173824) false = box22007_4_gram4_left := by decide +kernel

def box22007_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22007Orientation.signs box22007_4_gram0_right 0 0 1 2 (79665673173824) true).map Grid.toRows)
def box22007_4_gram4_right : Option (Grid 12) := box22007_4_gram4_rightRows.map Grid.ofRows
theorem box22007_4_gram4_right_eq : splitChild? row22007Orientation.signs box22007_4_gram0_right 0 0 1 2 (79665673173824) true = box22007_4_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
