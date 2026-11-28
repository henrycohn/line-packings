module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27029 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27029_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27029Pattern row27029Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27029_14_start : Option (Grid 12) := box27029_14_startRows.map Grid.ofRows
theorem box27029_14_start_eq : (some (angleStart row27029Pattern row27029Cuts (208959985835573, 209329421742506))) = box27029_14_start := by decide +kernel

def box27029_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_start.bind (run row27029Orientation.signs 10 0x54103210502121505021a3b5b352b152b0528271))).map Grid.toRows)
def box27029_14_gram0_run0 : Option (Grid 12) := box27029_14_gram0_run0Rows.map Grid.ofRows
theorem box27029_14_gram0_run0_eq : (box27029_14_start.bind (run row27029Orientation.signs 10 0x54103210502121505021a3b5b352b152b0528271)) = box27029_14_gram0_run0 := by decide +kernel

theorem box27029_14_gram0_run : box27029_14_start.bind (run row27029Orientation.signs 10 0x54103210502121505021a3b5b352b152b0528271) = box27029_14_gram0_run0 :=
  box27029_14_gram0_run0_eq

def box27029_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram0_run0 0 0 1 11 (128080806247741) false).map Grid.toRows)
def box27029_14_gram0_left : Option (Grid 12) := box27029_14_gram0_leftRows.map Grid.ofRows
theorem box27029_14_gram0_left_eq : splitChild? row27029Orientation.signs box27029_14_gram0_run0 0 0 1 11 (128080806247741) false = box27029_14_gram0_left := by decide +kernel

def box27029_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram0_run0 0 0 1 11 (128080806247741) true).map Grid.toRows)
def box27029_14_gram0_right : Option (Grid 12) := box27029_14_gram0_rightRows.map Grid.ofRows
theorem box27029_14_gram0_right_eq : splitChild? row27029Orientation.signs box27029_14_gram0_run0 0 0 1 11 (128080806247741) true = box27029_14_gram0_right := by decide +kernel

def box27029_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_14_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5))).map Grid.toRows)
def box27029_14_gram1_run0 : Option (Grid 12) := box27029_14_gram1_run0Rows.map Grid.ofRows
theorem box27029_14_gram1_run0_eq : (box27029_14_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5)) = box27029_14_gram1_run0 := by decide +kernel

theorem box27029_14_gram1_run : box27029_14_gram0_left.bind (run row27029Orientation.signs 1 0xa1b5) = box27029_14_gram1_run0 :=
  box27029_14_gram1_run0_eq

def box27029_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram1_run0 0 0 3 11 (-95823737067912) false).map Grid.toRows)
def box27029_14_gram1_left : Option (Grid 12) := box27029_14_gram1_leftRows.map Grid.ofRows
theorem box27029_14_gram1_left_eq : splitChild? row27029Orientation.signs box27029_14_gram1_run0 0 0 3 11 (-95823737067912) false = box27029_14_gram1_left := by decide +kernel

def box27029_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram1_run0 0 0 3 11 (-95823737067912) true).map Grid.toRows)
def box27029_14_gram1_right : Option (Grid 12) := box27029_14_gram1_rightRows.map Grid.ofRows
theorem box27029_14_gram1_right_eq : splitChild? row27029Orientation.signs box27029_14_gram1_run0 0 0 3 11 (-95823737067912) true = box27029_14_gram1_right := by decide +kernel

theorem box27029_14_gram15_run : box27029_14_gram1_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram1_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram1_right

def box27029_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram1_right 0 0 1 11 (87456498500358) false).map Grid.toRows)
def box27029_14_gram15_left : Option (Grid 12) := box27029_14_gram15_leftRows.map Grid.ofRows
theorem box27029_14_gram15_left_eq : splitChild? row27029Orientation.signs box27029_14_gram1_right 0 0 1 11 (87456498500358) false = box27029_14_gram15_left := by decide +kernel

def box27029_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram1_right 0 0 1 11 (87456498500358) true).map Grid.toRows)
def box27029_14_gram15_right : Option (Grid 12) := box27029_14_gram15_rightRows.map Grid.ofRows
theorem box27029_14_gram15_right_eq : splitChild? row27029Orientation.signs box27029_14_gram1_right 0 0 1 11 (87456498500358) true = box27029_14_gram15_right := by decide +kernel

theorem box27029_14_gram23_run : box27029_14_gram15_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram15_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram15_right

def box27029_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram15_right 0 0 3 11 (-62301049663311) false).map Grid.toRows)
def box27029_14_gram23_left : Option (Grid 12) := box27029_14_gram23_leftRows.map Grid.ofRows
theorem box27029_14_gram23_left_eq : splitChild? row27029Orientation.signs box27029_14_gram15_right 0 0 3 11 (-62301049663311) false = box27029_14_gram23_left := by decide +kernel

def box27029_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram15_right 0 0 3 11 (-62301049663311) true).map Grid.toRows)
def box27029_14_gram23_right : Option (Grid 12) := box27029_14_gram23_rightRows.map Grid.ofRows
theorem box27029_14_gram23_right_eq : splitChild? row27029Orientation.signs box27029_14_gram15_right 0 0 3 11 (-62301049663311) true = box27029_14_gram23_right := by decide +kernel

theorem box27029_14_gram49_run : box27029_14_gram23_right.bind (run row27029Orientation.signs 0 0x0) = box27029_14_gram23_right :=
  run_from_zero row27029Orientation.signs 0 box27029_14_gram23_right

def box27029_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram23_right 0 0 1 11 (107768652374049) false).map Grid.toRows)
def box27029_14_gram49_left : Option (Grid 12) := box27029_14_gram49_leftRows.map Grid.ofRows
theorem box27029_14_gram49_left_eq : splitChild? row27029Orientation.signs box27029_14_gram23_right 0 0 1 11 (107768652374049) false = box27029_14_gram49_left := by decide +kernel

def box27029_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_14_gram23_right 0 0 1 11 (107768652374049) true).map Grid.toRows)
def box27029_14_gram49_right : Option (Grid 12) := box27029_14_gram49_rightRows.map Grid.ofRows
theorem box27029_14_gram49_right_eq : splitChild? row27029Orientation.signs box27029_14_gram23_right 0 0 1 11 (107768652374049) true = box27029_14_gram49_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
