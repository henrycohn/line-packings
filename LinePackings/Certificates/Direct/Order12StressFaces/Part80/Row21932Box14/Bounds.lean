module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21932 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21932_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21932Pattern row21932Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box21932_14_start : Option (Grid 12) := box21932_14_startRows.map Grid.ofRows
theorem box21932_14_start_eq : (some (angleStart row21932Pattern row21932Cuts (208959985835573, 209329421742506))) = box21932_14_start := by decide +kernel

def box21932_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_start.bind (run row21932Orientation.signs 1 0x8531))).map Grid.toRows)
def box21932_14_gram0_run0 : Option (Grid 12) := box21932_14_gram0_run0Rows.map Grid.ofRows
theorem box21932_14_gram0_run0_eq : (box21932_14_start.bind (run row21932Orientation.signs 1 0x8531)) = box21932_14_gram0_run0 := by decide +kernel

theorem box21932_14_gram0_run : box21932_14_start.bind (run row21932Orientation.signs 1 0x8531) = box21932_14_gram0_run0 :=
  box21932_14_gram0_run0_eq

def box21932_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram0_run0 0 0 2 4 (-106108997200078) false).map Grid.toRows)
def box21932_14_gram0_left : Option (Grid 12) := box21932_14_gram0_leftRows.map Grid.ofRows
theorem box21932_14_gram0_left_eq : splitChild? row21932Orientation.signs box21932_14_gram0_run0 0 0 2 4 (-106108997200078) false = box21932_14_gram0_left := by decide +kernel

def box21932_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram0_run0 0 0 2 4 (-106108997200078) true).map Grid.toRows)
def box21932_14_gram0_right : Option (Grid 12) := box21932_14_gram0_rightRows.map Grid.ofRows
theorem box21932_14_gram0_right_eq : splitChild? row21932Orientation.signs box21932_14_gram0_run0 0 0 2 4 (-106108997200078) true = box21932_14_gram0_right := by decide +kernel

theorem box21932_14_gram14_run : box21932_14_gram0_right.bind (run row21932Orientation.signs 0 0x0) = box21932_14_gram0_right :=
  run_from_zero row21932Orientation.signs 0 box21932_14_gram0_right

def box21932_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram0_right 0 0 2 4 (-67443679729394) false).map Grid.toRows)
def box21932_14_gram14_left : Option (Grid 12) := box21932_14_gram14_leftRows.map Grid.ofRows
theorem box21932_14_gram14_left_eq : splitChild? row21932Orientation.signs box21932_14_gram0_right 0 0 2 4 (-67443679729394) false = box21932_14_gram14_left := by decide +kernel

def box21932_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram0_right 0 0 2 4 (-67443679729394) true).map Grid.toRows)
def box21932_14_gram14_right : Option (Grid 12) := box21932_14_gram14_rightRows.map Grid.ofRows
theorem box21932_14_gram14_right_eq : splitChild? row21932Orientation.signs box21932_14_gram0_right 0 0 2 4 (-67443679729394) true = box21932_14_gram14_right := by decide +kernel

theorem box21932_14_gram15_run : box21932_14_gram14_left.bind (run row21932Orientation.signs 0 0x0) = box21932_14_gram14_left :=
  run_from_zero row21932Orientation.signs 0 box21932_14_gram14_left

def box21932_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram14_left 0 0 1 2 (87770709322683) false).map Grid.toRows)
def box21932_14_gram15_left : Option (Grid 12) := box21932_14_gram15_leftRows.map Grid.ofRows
theorem box21932_14_gram15_left_eq : splitChild? row21932Orientation.signs box21932_14_gram14_left 0 0 1 2 (87770709322683) false = box21932_14_gram15_left := by decide +kernel

def box21932_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram14_left 0 0 1 2 (87770709322683) true).map Grid.toRows)
def box21932_14_gram15_right : Option (Grid 12) := box21932_14_gram15_rightRows.map Grid.ofRows
theorem box21932_14_gram15_right_eq : splitChild? row21932Orientation.signs box21932_14_gram14_left 0 0 1 2 (87770709322683) true = box21932_14_gram15_right := by decide +kernel

def box21932_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_14_gram15_left.bind (run row21932Orientation.signs 7 0x4372703232102153532132102153))).map Grid.toRows)
def box21932_14_gram16_run0 : Option (Grid 12) := box21932_14_gram16_run0Rows.map Grid.ofRows
theorem box21932_14_gram16_run0_eq : (box21932_14_gram15_left.bind (run row21932Orientation.signs 7 0x4372703232102153532132102153)) = box21932_14_gram16_run0 := by decide +kernel

theorem box21932_14_gram16_run : box21932_14_gram15_left.bind (run row21932Orientation.signs 7 0x4372703232102153532132102153) = box21932_14_gram16_run0 :=
  box21932_14_gram16_run0_eq

def box21932_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram16_run0 0 0 2 4 (-86776338464736) false).map Grid.toRows)
def box21932_14_gram16_left : Option (Grid 12) := box21932_14_gram16_leftRows.map Grid.ofRows
theorem box21932_14_gram16_left_eq : splitChild? row21932Orientation.signs box21932_14_gram16_run0 0 0 2 4 (-86776338464736) false = box21932_14_gram16_left := by decide +kernel

def box21932_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_14_gram16_run0 0 0 2 4 (-86776338464736) true).map Grid.toRows)
def box21932_14_gram16_right : Option (Grid 12) := box21932_14_gram16_rightRows.map Grid.ofRows
theorem box21932_14_gram16_right_eq : splitChild? row21932Orientation.signs box21932_14_gram16_run0 0 0 2 4 (-86776338464736) true = box21932_14_gram16_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
