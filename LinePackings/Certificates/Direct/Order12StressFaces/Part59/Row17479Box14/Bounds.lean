module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17479_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box17479_14_start : Option (Grid 12) := box17479_14_startRows.map Grid.ofRows
theorem box17479_14_start_eq : (some (angleStart row17479Pattern row17479Cuts (208959985835573, 209329421742506))) = box17479_14_start := by decide +kernel

def box17479_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_start.bind (run row17479Orientation.signs 2 0xa8754253))).map Grid.toRows)
def box17479_14_gram0_run0 : Option (Grid 12) := box17479_14_gram0_run0Rows.map Grid.ofRows
theorem box17479_14_gram0_run0_eq : (box17479_14_start.bind (run row17479Orientation.signs 2 0xa8754253)) = box17479_14_gram0_run0 := by decide +kernel

theorem box17479_14_gram0_run : box17479_14_start.bind (run row17479Orientation.signs 2 0xa8754253) = box17479_14_gram0_run0 :=
  box17479_14_gram0_run0_eq

def box17479_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram0_run0 0 0 1 5 (121023470286590) false).map Grid.toRows)
def box17479_14_gram0_left : Option (Grid 12) := box17479_14_gram0_leftRows.map Grid.ofRows
theorem box17479_14_gram0_left_eq : splitChild? row17479Orientation.signs box17479_14_gram0_run0 0 0 1 5 (121023470286590) false = box17479_14_gram0_left := by decide +kernel

def box17479_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram0_run0 0 0 1 5 (121023470286590) true).map Grid.toRows)
def box17479_14_gram0_right : Option (Grid 12) := box17479_14_gram0_rightRows.map Grid.ofRows
theorem box17479_14_gram0_right_eq : splitChild? row17479Orientation.signs box17479_14_gram0_run0 0 0 1 5 (121023470286590) true = box17479_14_gram0_right := by decide +kernel

theorem box17479_14_gram1_run : box17479_14_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_14_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_14_gram0_left

def box17479_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram0_left 0 0 0 5 (115860414218537) false).map Grid.toRows)
def box17479_14_gram1_left : Option (Grid 12) := box17479_14_gram1_leftRows.map Grid.ofRows
theorem box17479_14_gram1_left_eq : splitChild? row17479Orientation.signs box17479_14_gram0_left 0 0 0 5 (115860414218537) false = box17479_14_gram1_left := by decide +kernel

def box17479_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram0_left 0 0 0 5 (115860414218537) true).map Grid.toRows)
def box17479_14_gram1_right : Option (Grid 12) := box17479_14_gram1_rightRows.map Grid.ofRows
theorem box17479_14_gram1_right_eq : splitChild? row17479Orientation.signs box17479_14_gram0_left 0 0 0 5 (115860414218537) true = box17479_14_gram1_right := by decide +kernel

def box17479_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram1_left.bind (run row17479Orientation.signs 1 0xa052))).map Grid.toRows)
def box17479_14_gram2_run0 : Option (Grid 12) := box17479_14_gram2_run0Rows.map Grid.ofRows
theorem box17479_14_gram2_run0_eq : (box17479_14_gram1_left.bind (run row17479Orientation.signs 1 0xa052)) = box17479_14_gram2_run0 := by decide +kernel

theorem box17479_14_gram2_run : box17479_14_gram1_left.bind (run row17479Orientation.signs 1 0xa052) = box17479_14_gram2_run0 :=
  box17479_14_gram2_run0_eq

def box17479_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram2_run0 0 0 1 5 (76870494558632) false).map Grid.toRows)
def box17479_14_gram2_left : Option (Grid 12) := box17479_14_gram2_leftRows.map Grid.ofRows
theorem box17479_14_gram2_left_eq : splitChild? row17479Orientation.signs box17479_14_gram2_run0 0 0 1 5 (76870494558632) false = box17479_14_gram2_left := by decide +kernel

def box17479_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram2_run0 0 0 1 5 (76870494558632) true).map Grid.toRows)
def box17479_14_gram2_right : Option (Grid 12) := box17479_14_gram2_rightRows.map Grid.ofRows
theorem box17479_14_gram2_right_eq : splitChild? row17479Orientation.signs box17479_14_gram2_run0 0 0 1 5 (76870494558632) true = box17479_14_gram2_right := by decide +kernel

def box17479_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_14_gram2_right.bind (run row17479Orientation.signs 4 0x2130321021302150))).map Grid.toRows)
def box17479_14_gram6_run0 : Option (Grid 12) := box17479_14_gram6_run0Rows.map Grid.ofRows
theorem box17479_14_gram6_run0_eq : (box17479_14_gram2_right.bind (run row17479Orientation.signs 4 0x2130321021302150)) = box17479_14_gram6_run0 := by decide +kernel

theorem box17479_14_gram6_run : box17479_14_gram2_right.bind (run row17479Orientation.signs 4 0x2130321021302150) = box17479_14_gram6_run0 :=
  box17479_14_gram6_run0_eq

def box17479_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram6_run0 0 0 0 5 (74288966524605) false).map Grid.toRows)
def box17479_14_gram6_left : Option (Grid 12) := box17479_14_gram6_leftRows.map Grid.ofRows
theorem box17479_14_gram6_left_eq : splitChild? row17479Orientation.signs box17479_14_gram6_run0 0 0 0 5 (74288966524605) false = box17479_14_gram6_left := by decide +kernel

def box17479_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_14_gram6_run0 0 0 0 5 (74288966524605) true).map Grid.toRows)
def box17479_14_gram6_right : Option (Grid 12) := box17479_14_gram6_rightRows.map Grid.ofRows
theorem box17479_14_gram6_right_eq : splitChild? row17479Orientation.signs box17479_14_gram6_run0 0 0 0 5 (74288966524605) true = box17479_14_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
