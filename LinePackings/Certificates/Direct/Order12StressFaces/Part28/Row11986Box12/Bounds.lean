module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11986_12_start : Option (Grid 12) := box11986_12_startRows.map Grid.ofRows
theorem box11986_12_start_eq : (some (angleStart row11986Pattern row11986Cuts (208221114021707, 208590549928640))) = box11986_12_start := by decide +kernel

def box11986_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_start.bind (run row11986Orientation.signs 9 0x21303270b5a85187a385a08551737053b072))).map Grid.toRows)
def box11986_12_gram0_run0 : Option (Grid 12) := box11986_12_gram0_run0Rows.map Grid.ofRows
theorem box11986_12_gram0_run0_eq : (box11986_12_start.bind (run row11986Orientation.signs 9 0x21303270b5a85187a385a08551737053b072)) = box11986_12_gram0_run0 := by decide +kernel

theorem box11986_12_gram0_run : box11986_12_start.bind (run row11986Orientation.signs 9 0x21303270b5a85187a385a08551737053b072) = box11986_12_gram0_run0 :=
  box11986_12_gram0_run0_eq

def box11986_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram0_run0 0 0 0 10 (65005897176983) false).map Grid.toRows)
def box11986_12_gram0_left : Option (Grid 12) := box11986_12_gram0_leftRows.map Grid.ofRows
theorem box11986_12_gram0_left_eq : splitChild? row11986Orientation.signs box11986_12_gram0_run0 0 0 0 10 (65005897176983) false = box11986_12_gram0_left := by decide +kernel

def box11986_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram0_run0 0 0 0 10 (65005897176983) true).map Grid.toRows)
def box11986_12_gram0_right : Option (Grid 12) := box11986_12_gram0_rightRows.map Grid.ofRows
theorem box11986_12_gram0_right_eq : splitChild? row11986Orientation.signs box11986_12_gram0_run0 0 0 0 10 (65005897176983) true = box11986_12_gram0_right := by decide +kernel

theorem box11986_12_gram10_run : box11986_12_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram0_right

def box11986_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram0_right 0 0 0 5 (103043178308471) false).map Grid.toRows)
def box11986_12_gram10_left : Option (Grid 12) := box11986_12_gram10_leftRows.map Grid.ofRows
theorem box11986_12_gram10_left_eq : splitChild? row11986Orientation.signs box11986_12_gram0_right 0 0 0 5 (103043178308471) false = box11986_12_gram10_left := by decide +kernel

def box11986_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram0_right 0 0 0 5 (103043178308471) true).map Grid.toRows)
def box11986_12_gram10_right : Option (Grid 12) := box11986_12_gram10_rightRows.map Grid.ofRows
theorem box11986_12_gram10_right_eq : splitChild? row11986Orientation.signs box11986_12_gram0_right 0 0 0 5 (103043178308471) true = box11986_12_gram10_right := by decide +kernel

def box11986_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_12_gram10_right.bind (run row11986Orientation.signs 2 0x81707053))).map Grid.toRows)
def box11986_12_gram22_run0 : Option (Grid 12) := box11986_12_gram22_run0Rows.map Grid.ofRows
theorem box11986_12_gram22_run0_eq : (box11986_12_gram10_right.bind (run row11986Orientation.signs 2 0x81707053)) = box11986_12_gram22_run0 := by decide +kernel

theorem box11986_12_gram22_run : box11986_12_gram10_right.bind (run row11986Orientation.signs 2 0x81707053) = box11986_12_gram22_run0 :=
  box11986_12_gram22_run0_eq

def box11986_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram22_run0 0 0 0 10 (136798223552811) false).map Grid.toRows)
def box11986_12_gram22_left : Option (Grid 12) := box11986_12_gram22_leftRows.map Grid.ofRows
theorem box11986_12_gram22_left_eq : splitChild? row11986Orientation.signs box11986_12_gram22_run0 0 0 0 10 (136798223552811) false = box11986_12_gram22_left := by decide +kernel

def box11986_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram22_run0 0 0 0 10 (136798223552811) true).map Grid.toRows)
def box11986_12_gram22_right : Option (Grid 12) := box11986_12_gram22_rightRows.map Grid.ofRows
theorem box11986_12_gram22_right_eq : splitChild? row11986Orientation.signs box11986_12_gram22_run0 0 0 0 10 (136798223552811) true = box11986_12_gram22_right := by decide +kernel

theorem box11986_12_gram23_run : box11986_12_gram22_left.bind (run row11986Orientation.signs 0 0x0) = box11986_12_gram22_left :=
  run_from_zero row11986Orientation.signs 0 box11986_12_gram22_left

def box11986_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram22_left 0 0 0 10 (100902060364897) false).map Grid.toRows)
def box11986_12_gram23_left : Option (Grid 12) := box11986_12_gram23_leftRows.map Grid.ofRows
theorem box11986_12_gram23_left_eq : splitChild? row11986Orientation.signs box11986_12_gram22_left 0 0 0 10 (100902060364897) false = box11986_12_gram23_left := by decide +kernel

def box11986_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_12_gram22_left 0 0 0 10 (100902060364897) true).map Grid.toRows)
def box11986_12_gram23_right : Option (Grid 12) := box11986_12_gram23_rightRows.map Grid.ofRows
theorem box11986_12_gram23_right_eq : splitChild? row11986Orientation.signs box11986_12_gram22_left 0 0 0 10 (100902060364897) true = box11986_12_gram23_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
