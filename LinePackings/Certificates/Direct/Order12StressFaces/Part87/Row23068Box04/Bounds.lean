module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box23068_4_start : Option (Grid 12) := box23068_4_startRows.map Grid.ofRows
theorem box23068_4_start_eq : (some (angleStart row23068Pattern row23068Cuts (205265626766245, 205635062673177))) = box23068_4_start := by decide +kernel

def box23068_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_start.bind (run row23068Orientation.signs 15 0x71207094746021303210215370322130321021532130a581b48143903270))).map Grid.toRows)
def box23068_4_gram0_run0 : Option (Grid 12) := box23068_4_gram0_run0Rows.map Grid.ofRows
theorem box23068_4_gram0_run0_eq : (box23068_4_start.bind (run row23068Orientation.signs 15 0x71207094746021303210215370322130321021532130a581b48143903270)) = box23068_4_gram0_run0 := by decide +kernel

theorem box23068_4_gram0_run : box23068_4_start.bind (run row23068Orientation.signs 15 0x71207094746021303210215370322130321021532130a581b48143903270) = box23068_4_gram0_run0 :=
  box23068_4_gram0_run0_eq

def box23068_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram0_run0 0 0 1 11 (80159191404001) false).map Grid.toRows)
def box23068_4_gram0_left : Option (Grid 12) := box23068_4_gram0_leftRows.map Grid.ofRows
theorem box23068_4_gram0_left_eq : splitChild? row23068Orientation.signs box23068_4_gram0_run0 0 0 1 11 (80159191404001) false = box23068_4_gram0_left := by decide +kernel

def box23068_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram0_run0 0 0 1 11 (80159191404001) true).map Grid.toRows)
def box23068_4_gram0_right : Option (Grid 12) := box23068_4_gram0_rightRows.map Grid.ofRows
theorem box23068_4_gram0_right_eq : splitChild? row23068Orientation.signs box23068_4_gram0_run0 0 0 1 11 (80159191404001) true = box23068_4_gram0_right := by decide +kernel

def box23068_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_4_gram0_left.bind (run row23068Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23068_4_gram1_run0 : Option (Grid 12) := box23068_4_gram1_run0Rows.map Grid.ofRows
theorem box23068_4_gram1_run0_eq : (box23068_4_gram0_left.bind (run row23068Orientation.signs 9 0x502121303210215321303210215321303210)) = box23068_4_gram1_run0 := by decide +kernel

theorem box23068_4_gram1_run : box23068_4_gram0_left.bind (run row23068Orientation.signs 9 0x502121303210215321303210215321303210) = box23068_4_gram1_run0 :=
  box23068_4_gram1_run0_eq

def box23068_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram1_run0 0 0 0 5 (162541575969715) false).map Grid.toRows)
def box23068_4_gram1_left : Option (Grid 12) := box23068_4_gram1_leftRows.map Grid.ofRows
theorem box23068_4_gram1_left_eq : splitChild? row23068Orientation.signs box23068_4_gram1_run0 0 0 0 5 (162541575969715) false = box23068_4_gram1_left := by decide +kernel

def box23068_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram1_run0 0 0 0 5 (162541575969715) true).map Grid.toRows)
def box23068_4_gram1_right : Option (Grid 12) := box23068_4_gram1_rightRows.map Grid.ofRows
theorem box23068_4_gram1_right_eq : splitChild? row23068Orientation.signs box23068_4_gram1_run0 0 0 0 5 (162541575969715) true = box23068_4_gram1_right := by decide +kernel

theorem box23068_4_gram3_run : box23068_4_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_4_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_4_gram1_right

def box23068_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram1_right 0 0 1 11 (49032065665955) false).map Grid.toRows)
def box23068_4_gram3_left : Option (Grid 12) := box23068_4_gram3_leftRows.map Grid.ofRows
theorem box23068_4_gram3_left_eq : splitChild? row23068Orientation.signs box23068_4_gram1_right 0 0 1 11 (49032065665955) false = box23068_4_gram3_left := by decide +kernel

def box23068_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_4_gram1_right 0 0 1 11 (49032065665955) true).map Grid.toRows)
def box23068_4_gram3_right : Option (Grid 12) := box23068_4_gram3_rightRows.map Grid.ofRows
theorem box23068_4_gram3_right_eq : splitChild? row23068Orientation.signs box23068_4_gram1_right 0 0 1 11 (49032065665955) true = box23068_4_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
