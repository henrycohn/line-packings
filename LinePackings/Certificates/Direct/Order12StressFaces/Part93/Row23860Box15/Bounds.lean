module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (206558652440509, 206743370393976)))).map Grid.toRows)
def box23860_15_start : Option (Grid 12) := box23860_15_startRows.map Grid.ofRows
theorem box23860_15_start_eq : (some (angleStart row23860Pattern row23860Cuts (206558652440509, 206743370393976))) = box23860_15_start := by decide +kernel

def box23860_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_start.bind (run row23860Orientation.signs 11 0x21532130321021532130321021303210215332102153))).map Grid.toRows)
def box23860_15_gram0_run0 : Option (Grid 12) := box23860_15_gram0_run0Rows.map Grid.ofRows
theorem box23860_15_gram0_run0_eq : (box23860_15_start.bind (run row23860Orientation.signs 11 0x21532130321021532130321021303210215332102153)) = box23860_15_gram0_run0 := by decide +kernel

theorem box23860_15_gram0_run : box23860_15_start.bind (run row23860Orientation.signs 11 0x21532130321021532130321021303210215332102153) = box23860_15_gram0_run0 :=
  box23860_15_gram0_run0_eq

def box23860_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram0_run0 0 0 1 11 (114215972943548) false).map Grid.toRows)
def box23860_15_gram0_left : Option (Grid 12) := box23860_15_gram0_leftRows.map Grid.ofRows
theorem box23860_15_gram0_left_eq : splitChild? row23860Orientation.signs box23860_15_gram0_run0 0 0 1 11 (114215972943548) false = box23860_15_gram0_left := by decide +kernel

def box23860_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram0_run0 0 0 1 11 (114215972943548) true).map Grid.toRows)
def box23860_15_gram0_right : Option (Grid 12) := box23860_15_gram0_rightRows.map Grid.ofRows
theorem box23860_15_gram0_right_eq : splitChild? row23860Orientation.signs box23860_15_gram0_run0 0 0 1 11 (114215972943548) true = box23860_15_gram0_right := by decide +kernel

def box23860_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23860_15_gram1_run0 : Option (Grid 12) := box23860_15_gram1_run0Rows.map Grid.ofRows
theorem box23860_15_gram1_run0_eq : (box23860_15_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210)) = box23860_15_gram1_run0 := by decide +kernel

theorem box23860_15_gram1_run : box23860_15_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210) = box23860_15_gram1_run0 :=
  box23860_15_gram1_run0_eq

def box23860_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram1_run0 0 0 1 11 (67952274218334) false).map Grid.toRows)
def box23860_15_gram1_left : Option (Grid 12) := box23860_15_gram1_leftRows.map Grid.ofRows
theorem box23860_15_gram1_left_eq : splitChild? row23860Orientation.signs box23860_15_gram1_run0 0 0 1 11 (67952274218334) false = box23860_15_gram1_left := by decide +kernel

def box23860_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram1_run0 0 0 1 11 (67952274218334) true).map Grid.toRows)
def box23860_15_gram1_right : Option (Grid 12) := box23860_15_gram1_rightRows.map Grid.ofRows
theorem box23860_15_gram1_right_eq : splitChild? row23860Orientation.signs box23860_15_gram1_run0 0 0 1 11 (67952274218334) true = box23860_15_gram1_right := by decide +kernel

def box23860_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_15_gram3_run0 : Option (Grid 12) := box23860_15_gram3_run0Rows.map Grid.ofRows
theorem box23860_15_gram3_run0_eq : (box23860_15_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_15_gram3_run0 := by decide +kernel

theorem box23860_15_gram3_run : box23860_15_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_15_gram3_run0 :=
  box23860_15_gram3_run0_eq

def box23860_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram3_run0 0 0 0 5 (165662251246528) false).map Grid.toRows)
def box23860_15_gram3_left : Option (Grid 12) := box23860_15_gram3_leftRows.map Grid.ofRows
theorem box23860_15_gram3_left_eq : splitChild? row23860Orientation.signs box23860_15_gram3_run0 0 0 0 5 (165662251246528) false = box23860_15_gram3_left := by decide +kernel

def box23860_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram3_run0 0 0 0 5 (165662251246528) true).map Grid.toRows)
def box23860_15_gram3_right : Option (Grid 12) := box23860_15_gram3_rightRows.map Grid.ofRows
theorem box23860_15_gram3_right_eq : splitChild? row23860Orientation.signs box23860_15_gram3_run0 0 0 0 5 (165662251246528) true = box23860_15_gram3_right := by decide +kernel

def box23860_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram3_right.bind (run row23860Orientation.signs 2 0x21535310))).map Grid.toRows)
def box23860_15_gram5_run0 : Option (Grid 12) := box23860_15_gram5_run0Rows.map Grid.ofRows
theorem box23860_15_gram5_run0_eq : (box23860_15_gram3_right.bind (run row23860Orientation.signs 2 0x21535310)) = box23860_15_gram5_run0 := by decide +kernel

theorem box23860_15_gram5_run : box23860_15_gram3_right.bind (run row23860Orientation.signs 2 0x21535310) = box23860_15_gram5_run0 :=
  box23860_15_gram5_run0_eq

def box23860_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram5_run0 0 0 1 11 (91084123580941) false).map Grid.toRows)
def box23860_15_gram5_left : Option (Grid 12) := box23860_15_gram5_leftRows.map Grid.ofRows
theorem box23860_15_gram5_left_eq : splitChild? row23860Orientation.signs box23860_15_gram5_run0 0 0 1 11 (91084123580941) false = box23860_15_gram5_left := by decide +kernel

def box23860_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram5_run0 0 0 1 11 (91084123580941) true).map Grid.toRows)
def box23860_15_gram5_right : Option (Grid 12) := box23860_15_gram5_rightRows.map Grid.ofRows
theorem box23860_15_gram5_right_eq : splitChild? row23860Orientation.signs box23860_15_gram5_run0 0 0 1 11 (91084123580941) true = box23860_15_gram5_right := by decide +kernel

def box23860_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_15_gram5_left.bind (run row23860Orientation.signs 5 0x4321425354b142513210))).map Grid.toRows)
def box23860_15_gram6_run0 : Option (Grid 12) := box23860_15_gram6_run0Rows.map Grid.ofRows
theorem box23860_15_gram6_run0_eq : (box23860_15_gram5_left.bind (run row23860Orientation.signs 5 0x4321425354b142513210)) = box23860_15_gram6_run0 := by decide +kernel

theorem box23860_15_gram6_run : box23860_15_gram5_left.bind (run row23860Orientation.signs 5 0x4321425354b142513210) = box23860_15_gram6_run0 :=
  box23860_15_gram6_run0_eq

def box23860_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram6_run0 0 0 0 5 (186202810820252) false).map Grid.toRows)
def box23860_15_gram6_left : Option (Grid 12) := box23860_15_gram6_leftRows.map Grid.ofRows
theorem box23860_15_gram6_left_eq : splitChild? row23860Orientation.signs box23860_15_gram6_run0 0 0 0 5 (186202810820252) false = box23860_15_gram6_left := by decide +kernel

def box23860_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_15_gram6_run0 0 0 0 5 (186202810820252) true).map Grid.toRows)
def box23860_15_gram6_right : Option (Grid 12) := box23860_15_gram6_rightRows.map Grid.ofRows
theorem box23860_15_gram6_right_eq : splitChild? row23860Orientation.signs box23860_15_gram6_run0 0 0 0 5 (186202810820252) true = box23860_15_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
