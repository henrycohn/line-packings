module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box23068_3_start : Option (Grid 12) := box23068_3_startRows.map Grid.ofRows
theorem box23068_3_start_eq : (some (angleStart row23068Pattern row23068Cuts (204896190859312, 205265626766245))) = box23068_3_start := by decide +kernel

def box23068_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_start.bind (run row23068Orientation.signs 17 0x2130712032107094215374602130321021537032213032102153b481439021303210))).map Grid.toRows)
def box23068_3_gram0_run0 : Option (Grid 12) := box23068_3_gram0_run0Rows.map Grid.ofRows
theorem box23068_3_gram0_run0_eq : (box23068_3_start.bind (run row23068Orientation.signs 17 0x2130712032107094215374602130321021537032213032102153b481439021303210)) = box23068_3_gram0_run0 := by decide +kernel

theorem box23068_3_gram0_run : box23068_3_start.bind (run row23068Orientation.signs 17 0x2130712032107094215374602130321021537032213032102153b481439021303210) = box23068_3_gram0_run0 :=
  box23068_3_gram0_run0_eq

def box23068_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram0_run0 0 0 1 11 (79660310679953) false).map Grid.toRows)
def box23068_3_gram0_left : Option (Grid 12) := box23068_3_gram0_leftRows.map Grid.ofRows
theorem box23068_3_gram0_left_eq : splitChild? row23068Orientation.signs box23068_3_gram0_run0 0 0 1 11 (79660310679953) false = box23068_3_gram0_left := by decide +kernel

def box23068_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram0_run0 0 0 1 11 (79660310679953) true).map Grid.toRows)
def box23068_3_gram0_right : Option (Grid 12) := box23068_3_gram0_rightRows.map Grid.ofRows
theorem box23068_3_gram0_right_eq : splitChild? row23068Orientation.signs box23068_3_gram0_run0 0 0 1 11 (79660310679953) true = box23068_3_gram0_right := by decide +kernel

def box23068_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_3_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23068_3_gram1_run0 : Option (Grid 12) := box23068_3_gram1_run0Rows.map Grid.ofRows
theorem box23068_3_gram1_run0_eq : (box23068_3_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23068_3_gram1_run0 := by decide +kernel

theorem box23068_3_gram1_run : box23068_3_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23068_3_gram1_run0 :=
  box23068_3_gram1_run0_eq

def box23068_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram1_run0 0 0 0 5 (162140989418750) false).map Grid.toRows)
def box23068_3_gram1_left : Option (Grid 12) := box23068_3_gram1_leftRows.map Grid.ofRows
theorem box23068_3_gram1_left_eq : splitChild? row23068Orientation.signs box23068_3_gram1_run0 0 0 0 5 (162140989418750) false = box23068_3_gram1_left := by decide +kernel

def box23068_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_3_gram1_run0 0 0 0 5 (162140989418750) true).map Grid.toRows)
def box23068_3_gram1_right : Option (Grid 12) := box23068_3_gram1_rightRows.map Grid.ofRows
theorem box23068_3_gram1_right_eq : splitChild? row23068Orientation.signs box23068_3_gram1_run0 0 0 0 5 (162140989418750) true = box23068_3_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
