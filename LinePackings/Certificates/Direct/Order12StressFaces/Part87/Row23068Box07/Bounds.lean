module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box23068_7_start : Option (Grid 12) := box23068_7_startRows.map Grid.ofRows
theorem box23068_7_start_eq : (some (angleStart row23068Pattern row23068Cuts (206373934487043, 206743370393976))) = box23068_7_start := by decide +kernel

def box23068_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_start.bind (run row23068Orientation.signs 4 0x2153b48143903270))).map Grid.toRows)
def box23068_7_gram0_run0 : Option (Grid 12) := box23068_7_gram0_run0Rows.map Grid.ofRows
theorem box23068_7_gram0_run0_eq : (box23068_7_start.bind (run row23068Orientation.signs 4 0x2153b48143903270)) = box23068_7_gram0_run0 := by decide +kernel

theorem box23068_7_gram0_run : box23068_7_start.bind (run row23068Orientation.signs 4 0x2153b48143903270) = box23068_7_gram0_run0 :=
  box23068_7_gram0_run0_eq

def box23068_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram0_run0 0 0 1 11 (81584246552803) false).map Grid.toRows)
def box23068_7_gram0_left : Option (Grid 12) := box23068_7_gram0_leftRows.map Grid.ofRows
theorem box23068_7_gram0_left_eq : splitChild? row23068Orientation.signs box23068_7_gram0_run0 0 0 1 11 (81584246552803) false = box23068_7_gram0_left := by decide +kernel

def box23068_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram0_run0 0 0 1 11 (81584246552803) true).map Grid.toRows)
def box23068_7_gram0_right : Option (Grid 12) := box23068_7_gram0_rightRows.map Grid.ofRows
theorem box23068_7_gram0_right_eq : splitChild? row23068Orientation.signs box23068_7_gram0_run0 0 0 1 11 (81584246552803) true = box23068_7_gram0_right := by decide +kernel

def box23068_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23068_7_gram1_run0 : Option (Grid 12) := box23068_7_gram1_run0Rows.map Grid.ofRows
theorem box23068_7_gram1_run0_eq : (box23068_7_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23068_7_gram1_run0 := by decide +kernel

theorem box23068_7_gram1_run : box23068_7_gram0_left.bind (run row23068Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23068_7_gram1_run0 :=
  box23068_7_gram1_run0_eq

def box23068_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram1_run0 0 0 0 5 (163724394340710) false).map Grid.toRows)
def box23068_7_gram1_left : Option (Grid 12) := box23068_7_gram1_leftRows.map Grid.ofRows
theorem box23068_7_gram1_left_eq : splitChild? row23068Orientation.signs box23068_7_gram1_run0 0 0 0 5 (163724394340710) false = box23068_7_gram1_left := by decide +kernel

def box23068_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram1_run0 0 0 0 5 (163724394340710) true).map Grid.toRows)
def box23068_7_gram1_right : Option (Grid 12) := box23068_7_gram1_rightRows.map Grid.ofRows
theorem box23068_7_gram1_right_eq : splitChild? row23068Orientation.signs box23068_7_gram1_run0 0 0 0 5 (163724394340710) true = box23068_7_gram1_right := by decide +kernel

def box23068_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_7_gram1_right.bind (run row23068Orientation.signs 1 0x7032))).map Grid.toRows)
def box23068_7_gram3_run0 : Option (Grid 12) := box23068_7_gram3_run0Rows.map Grid.ofRows
theorem box23068_7_gram3_run0_eq : (box23068_7_gram1_right.bind (run row23068Orientation.signs 1 0x7032)) = box23068_7_gram3_run0 := by decide +kernel

theorem box23068_7_gram3_run : box23068_7_gram1_right.bind (run row23068Orientation.signs 1 0x7032) = box23068_7_gram3_run0 :=
  box23068_7_gram3_run0_eq

def box23068_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram3_run0 0 0 1 11 (51365424012791) false).map Grid.toRows)
def box23068_7_gram3_left : Option (Grid 12) := box23068_7_gram3_leftRows.map Grid.ofRows
theorem box23068_7_gram3_left_eq : splitChild? row23068Orientation.signs box23068_7_gram3_run0 0 0 1 11 (51365424012791) false = box23068_7_gram3_left := by decide +kernel

def box23068_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_7_gram3_run0 0 0 1 11 (51365424012791) true).map Grid.toRows)
def box23068_7_gram3_right : Option (Grid 12) := box23068_7_gram3_rightRows.map Grid.ofRows
theorem box23068_7_gram3_right_eq : splitChild? row23068Orientation.signs box23068_7_gram3_run0 0 0 1 11 (51365424012791) true = box23068_7_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
