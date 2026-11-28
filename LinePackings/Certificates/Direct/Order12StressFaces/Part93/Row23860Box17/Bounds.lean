module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_17_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (206928088347442, 207112806300908)))).map Grid.toRows)
def box23860_17_start : Option (Grid 12) := box23860_17_startRows.map Grid.ofRows
theorem box23860_17_start_eq : (some (angleStart row23860Pattern row23860Cuts (206928088347442, 207112806300908))) = box23860_17_start := by decide +kernel

def box23860_17_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_start.bind (run row23860Orientation.signs 10 0x215321303210215321303210215321303210b185))).map Grid.toRows)
def box23860_17_gram0_run0 : Option (Grid 12) := box23860_17_gram0_run0Rows.map Grid.ofRows
theorem box23860_17_gram0_run0_eq : (box23860_17_start.bind (run row23860Orientation.signs 10 0x215321303210215321303210215321303210b185)) = box23860_17_gram0_run0 := by decide +kernel

theorem box23860_17_gram0_run : box23860_17_start.bind (run row23860Orientation.signs 10 0x215321303210215321303210215321303210b185) = box23860_17_gram0_run0 :=
  box23860_17_gram0_run0_eq

def box23860_17_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram0_run0 0 0 1 11 (114427766008538) false).map Grid.toRows)
def box23860_17_gram0_left : Option (Grid 12) := box23860_17_gram0_leftRows.map Grid.ofRows
theorem box23860_17_gram0_left_eq : splitChild? row23860Orientation.signs box23860_17_gram0_run0 0 0 1 11 (114427766008538) false = box23860_17_gram0_left := by decide +kernel

def box23860_17_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram0_run0 0 0 1 11 (114427766008538) true).map Grid.toRows)
def box23860_17_gram0_right : Option (Grid 12) := box23860_17_gram0_rightRows.map Grid.ofRows
theorem box23860_17_gram0_right_eq : splitChild? row23860Orientation.signs box23860_17_gram0_run0 0 0 1 11 (114427766008538) true = box23860_17_gram0_right := by decide +kernel

def box23860_17_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23860_17_gram1_run0 : Option (Grid 12) := box23860_17_gram1_run0Rows.map Grid.ofRows
theorem box23860_17_gram1_run0_eq : (box23860_17_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210)) = box23860_17_gram1_run0 := by decide +kernel

theorem box23860_17_gram1_run : box23860_17_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210) = box23860_17_gram1_run0 :=
  box23860_17_gram1_run0_eq

def box23860_17_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram1_run0 0 0 1 11 (68600872098114) false).map Grid.toRows)
def box23860_17_gram1_left : Option (Grid 12) := box23860_17_gram1_leftRows.map Grid.ofRows
theorem box23860_17_gram1_left_eq : splitChild? row23860Orientation.signs box23860_17_gram1_run0 0 0 1 11 (68600872098114) false = box23860_17_gram1_left := by decide +kernel

def box23860_17_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram1_run0 0 0 1 11 (68600872098114) true).map Grid.toRows)
def box23860_17_gram1_right : Option (Grid 12) := box23860_17_gram1_rightRows.map Grid.ofRows
theorem box23860_17_gram1_right_eq : splitChild? row23860Orientation.signs box23860_17_gram1_run0 0 0 1 11 (68600872098114) true = box23860_17_gram1_right := by decide +kernel

def box23860_17_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_17_gram3_run0 : Option (Grid 12) := box23860_17_gram3_run0Rows.map Grid.ofRows
theorem box23860_17_gram3_run0_eq : (box23860_17_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_17_gram3_run0 := by decide +kernel

theorem box23860_17_gram3_run : box23860_17_gram1_right.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_17_gram3_run0 :=
  box23860_17_gram3_run0_eq

def box23860_17_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram3_run0 0 0 0 5 (166072243742638) false).map Grid.toRows)
def box23860_17_gram3_left : Option (Grid 12) := box23860_17_gram3_leftRows.map Grid.ofRows
theorem box23860_17_gram3_left_eq : splitChild? row23860Orientation.signs box23860_17_gram3_run0 0 0 0 5 (166072243742638) false = box23860_17_gram3_left := by decide +kernel

def box23860_17_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram3_run0 0 0 0 5 (166072243742638) true).map Grid.toRows)
def box23860_17_gram3_right : Option (Grid 12) := box23860_17_gram3_rightRows.map Grid.ofRows
theorem box23860_17_gram3_right_eq : splitChild? row23860Orientation.signs box23860_17_gram3_run0 0 0 0 5 (166072243742638) true = box23860_17_gram3_right := by decide +kernel

def box23860_17_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram3_right.bind (run row23860Orientation.signs 7 0x2153213032102130321021535310))).map Grid.toRows)
def box23860_17_gram5_run0 : Option (Grid 12) := box23860_17_gram5_run0Rows.map Grid.ofRows
theorem box23860_17_gram5_run0_eq : (box23860_17_gram3_right.bind (run row23860Orientation.signs 7 0x2153213032102130321021535310)) = box23860_17_gram5_run0 := by decide +kernel

theorem box23860_17_gram5_run : box23860_17_gram3_right.bind (run row23860Orientation.signs 7 0x2153213032102130321021535310) = box23860_17_gram5_run0 :=
  box23860_17_gram5_run0_eq

def box23860_17_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram5_run0 0 0 1 11 (91514319053326) false).map Grid.toRows)
def box23860_17_gram5_left : Option (Grid 12) := box23860_17_gram5_leftRows.map Grid.ofRows
theorem box23860_17_gram5_left_eq : splitChild? row23860Orientation.signs box23860_17_gram5_run0 0 0 1 11 (91514319053326) false = box23860_17_gram5_left := by decide +kernel

def box23860_17_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram5_run0 0 0 1 11 (91514319053326) true).map Grid.toRows)
def box23860_17_gram5_right : Option (Grid 12) := box23860_17_gram5_rightRows.map Grid.ofRows
theorem box23860_17_gram5_right_eq : splitChild? row23860Orientation.signs box23860_17_gram5_run0 0 0 1 11 (91514319053326) true = box23860_17_gram5_right := by decide +kernel

def box23860_17_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram5_left.bind (run row23860Orientation.signs 6 0x4321425354b1425121303210))).map Grid.toRows)
def box23860_17_gram6_run0 : Option (Grid 12) := box23860_17_gram6_run0Rows.map Grid.ofRows
theorem box23860_17_gram6_run0_eq : (box23860_17_gram5_left.bind (run row23860Orientation.signs 6 0x4321425354b1425121303210)) = box23860_17_gram6_run0 := by decide +kernel

theorem box23860_17_gram6_run : box23860_17_gram5_left.bind (run row23860Orientation.signs 6 0x4321425354b1425121303210) = box23860_17_gram6_run0 :=
  box23860_17_gram6_run0_eq

def box23860_17_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram6_run0 0 0 0 5 (186592525021773) false).map Grid.toRows)
def box23860_17_gram6_left : Option (Grid 12) := box23860_17_gram6_leftRows.map Grid.ofRows
theorem box23860_17_gram6_left_eq : splitChild? row23860Orientation.signs box23860_17_gram6_run0 0 0 0 5 (186592525021773) false = box23860_17_gram6_left := by decide +kernel

def box23860_17_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram6_run0 0 0 0 5 (186592525021773) true).map Grid.toRows)
def box23860_17_gram6_right : Option (Grid 12) := box23860_17_gram6_rightRows.map Grid.ofRows
theorem box23860_17_gram6_right_eq : splitChild? row23860Orientation.signs box23860_17_gram6_run0 0 0 0 5 (186592525021773) true = box23860_17_gram6_right := by decide +kernel

def box23860_17_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_17_gram0_right.bind (run row23860Orientation.signs 14 0x50213210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_17_gram58_run0 : Option (Grid 12) := box23860_17_gram58_run0Rows.map Grid.ofRows
theorem box23860_17_gram58_run0_eq : (box23860_17_gram0_right.bind (run row23860Orientation.signs 14 0x50213210215321303210215321303210215321303210215321303210)) = box23860_17_gram58_run0 := by decide +kernel

theorem box23860_17_gram58_run : box23860_17_gram0_right.bind (run row23860Orientation.signs 14 0x50213210215321303210215321303210215321303210215321303210) = box23860_17_gram58_run0 :=
  box23860_17_gram58_run0_eq

def box23860_17_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram58_run0 0 0 1 11 (160254659918962) false).map Grid.toRows)
def box23860_17_gram58_left : Option (Grid 12) := box23860_17_gram58_leftRows.map Grid.ofRows
theorem box23860_17_gram58_left_eq : splitChild? row23860Orientation.signs box23860_17_gram58_run0 0 0 1 11 (160254659918962) false = box23860_17_gram58_left := by decide +kernel

def box23860_17_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_17_gram58_run0 0 0 1 11 (160254659918962) true).map Grid.toRows)
def box23860_17_gram58_right : Option (Grid 12) := box23860_17_gram58_rightRows.map Grid.ofRows
theorem box23860_17_gram58_right_eq : splitChild? row23860Orientation.signs box23860_17_gram58_run0 0 0 1 11 (160254659918962) true = box23860_17_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
