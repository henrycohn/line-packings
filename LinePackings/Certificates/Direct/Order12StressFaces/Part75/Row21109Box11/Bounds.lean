module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21109 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21109_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21109Pattern row21109Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21109_11_start : Option (Grid 12) := box21109_11_startRows.map Grid.ofRows
theorem box21109_11_start_eq : (some (angleStart row21109Pattern row21109Cuts (208959985835573, 209329421742506))) = box21109_11_start := by decide +kernel

def box21109_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_start.bind (run row21109Orientation.signs 24 0x5481804184535481541050212130321054322130321098b7748573857185847542532153904332606340213063103210))).map Grid.toRows)
def box21109_11_gram0_run0 : Option (Grid 12) := box21109_11_gram0_run0Rows.map Grid.ofRows
theorem box21109_11_gram0_run0_eq : (box21109_11_start.bind (run row21109Orientation.signs 24 0x5481804184535481541050212130321054322130321098b7748573857185847542532153904332606340213063103210)) = box21109_11_gram0_run0 := by decide +kernel

theorem box21109_11_gram0_run : box21109_11_start.bind (run row21109Orientation.signs 24 0x5481804184535481541050212130321054322130321098b7748573857185847542532153904332606340213063103210) = box21109_11_gram0_run0 :=
  box21109_11_gram0_run0_eq

def box21109_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram0_run0 0 0 0 7 (142890886006653) false).map Grid.toRows)
def box21109_11_gram0_left : Option (Grid 12) := box21109_11_gram0_leftRows.map Grid.ofRows
theorem box21109_11_gram0_left_eq : splitChild? row21109Orientation.signs box21109_11_gram0_run0 0 0 0 7 (142890886006653) false = box21109_11_gram0_left := by decide +kernel

def box21109_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram0_run0 0 0 0 7 (142890886006653) true).map Grid.toRows)
def box21109_11_gram0_right : Option (Grid 12) := box21109_11_gram0_rightRows.map Grid.ofRows
theorem box21109_11_gram0_right_eq : splitChild? row21109Orientation.signs box21109_11_gram0_run0 0 0 0 7 (142890886006653) true = box21109_11_gram0_right := by decide +kernel

theorem box21109_11_gram4_run : box21109_11_gram0_right.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram0_right :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram0_right

def box21109_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram0_right 0 0 1 2 (87413832808190) false).map Grid.toRows)
def box21109_11_gram4_left : Option (Grid 12) := box21109_11_gram4_leftRows.map Grid.ofRows
theorem box21109_11_gram4_left_eq : splitChild? row21109Orientation.signs box21109_11_gram0_right 0 0 1 2 (87413832808190) false = box21109_11_gram4_left := by decide +kernel

def box21109_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram0_right 0 0 1 2 (87413832808190) true).map Grid.toRows)
def box21109_11_gram4_right : Option (Grid 12) := box21109_11_gram4_rightRows.map Grid.ofRows
theorem box21109_11_gram4_right_eq : splitChild? row21109Orientation.signs box21109_11_gram0_right 0 0 1 2 (87413832808190) true = box21109_11_gram4_right := by decide +kernel

def box21109_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram4_left.bind (run row21109Orientation.signs 10 0x5410738521538043532150213210845321535321))).map Grid.toRows)
def box21109_11_gram5_run0 : Option (Grid 12) := box21109_11_gram5_run0Rows.map Grid.ofRows
theorem box21109_11_gram5_run0_eq : (box21109_11_gram4_left.bind (run row21109Orientation.signs 10 0x5410738521538043532150213210845321535321)) = box21109_11_gram5_run0 := by decide +kernel

theorem box21109_11_gram5_run : box21109_11_gram4_left.bind (run row21109Orientation.signs 10 0x5410738521538043532150213210845321535321) = box21109_11_gram5_run0 :=
  box21109_11_gram5_run0_eq

def box21109_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram5_run0 0 0 0 7 (176110153874579) false).map Grid.toRows)
def box21109_11_gram5_left : Option (Grid 12) := box21109_11_gram5_leftRows.map Grid.ofRows
theorem box21109_11_gram5_left_eq : splitChild? row21109Orientation.signs box21109_11_gram5_run0 0 0 0 7 (176110153874579) false = box21109_11_gram5_left := by decide +kernel

def box21109_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram5_run0 0 0 0 7 (176110153874579) true).map Grid.toRows)
def box21109_11_gram5_right : Option (Grid 12) := box21109_11_gram5_rightRows.map Grid.ofRows
theorem box21109_11_gram5_right_eq : splitChild? row21109Orientation.signs box21109_11_gram5_run0 0 0 0 7 (176110153874579) true = box21109_11_gram5_right := by decide +kernel

def box21109_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_11_gram4_right.bind (run row21109Orientation.signs 12 0x654021303210213054104210321050212130321021303210))).map Grid.toRows)
def box21109_11_gram36_run0 : Option (Grid 12) := box21109_11_gram36_run0Rows.map Grid.ofRows
theorem box21109_11_gram36_run0_eq : (box21109_11_gram4_right.bind (run row21109Orientation.signs 12 0x654021303210213054104210321050212130321021303210)) = box21109_11_gram36_run0 := by decide +kernel

theorem box21109_11_gram36_run : box21109_11_gram4_right.bind (run row21109Orientation.signs 12 0x654021303210213054104210321050212130321021303210) = box21109_11_gram36_run0 :=
  box21109_11_gram36_run0_eq

def box21109_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram36_run0 0 0 0 7 (176110153874579) false).map Grid.toRows)
def box21109_11_gram36_left : Option (Grid 12) := box21109_11_gram36_leftRows.map Grid.ofRows
theorem box21109_11_gram36_left_eq : splitChild? row21109Orientation.signs box21109_11_gram36_run0 0 0 0 7 (176110153874579) false = box21109_11_gram36_left := by decide +kernel

def box21109_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram36_run0 0 0 0 7 (176110153874579) true).map Grid.toRows)
def box21109_11_gram36_right : Option (Grid 12) := box21109_11_gram36_rightRows.map Grid.ofRows
theorem box21109_11_gram36_right_eq : splitChild? row21109Orientation.signs box21109_11_gram36_run0 0 0 0 7 (176110153874579) true = box21109_11_gram36_right := by decide +kernel

theorem box21109_11_gram42_run : box21109_11_gram36_right.bind (run row21109Orientation.signs 0 0x0) = box21109_11_gram36_right :=
  run_from_zero row21109Orientation.signs 0 box21109_11_gram36_right

def box21109_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram36_right 0 0 0 7 (192719787808542) false).map Grid.toRows)
def box21109_11_gram42_left : Option (Grid 12) := box21109_11_gram42_leftRows.map Grid.ofRows
theorem box21109_11_gram42_left_eq : splitChild? row21109Orientation.signs box21109_11_gram36_right 0 0 0 7 (192719787808542) false = box21109_11_gram42_left := by decide +kernel

def box21109_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_11_gram36_right 0 0 0 7 (192719787808542) true).map Grid.toRows)
def box21109_11_gram42_right : Option (Grid 12) := box21109_11_gram42_rightRows.map Grid.ofRows
theorem box21109_11_gram42_right_eq : splitChild? row21109Orientation.signs box21109_11_gram36_right 0 0 0 7 (192719787808542) true = box21109_11_gram42_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
