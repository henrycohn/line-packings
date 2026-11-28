module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17156 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17156_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17156Pattern row17156Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box17156_14_start : Option (Grid 12) := box17156_14_startRows.map Grid.ofRows
theorem box17156_14_start_eq : (some (angleStart row17156Pattern row17156Cuts (208959985835573, 209329421742506))) = box17156_14_start := by decide +kernel

def box17156_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_14_start.bind (run row17156Orientation.signs 3 0x925473525142))).map Grid.toRows)
def box17156_14_gram0_run0 : Option (Grid 12) := box17156_14_gram0_run0Rows.map Grid.ofRows
theorem box17156_14_gram0_run0_eq : (box17156_14_start.bind (run row17156Orientation.signs 3 0x925473525142)) = box17156_14_gram0_run0 := by decide +kernel

theorem box17156_14_gram0_run : box17156_14_start.bind (run row17156Orientation.signs 3 0x925473525142) = box17156_14_gram0_run0 :=
  box17156_14_gram0_run0_eq

def box17156_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_run0 0 0 1 6 (-121023470286590) false).map Grid.toRows)
def box17156_14_gram0_left : Option (Grid 12) := box17156_14_gram0_leftRows.map Grid.ofRows
theorem box17156_14_gram0_left_eq : splitChild? row17156Orientation.signs box17156_14_gram0_run0 0 0 1 6 (-121023470286590) false = box17156_14_gram0_left := by decide +kernel

def box17156_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_run0 0 0 1 6 (-121023470286590) true).map Grid.toRows)
def box17156_14_gram0_right : Option (Grid 12) := box17156_14_gram0_rightRows.map Grid.ofRows
theorem box17156_14_gram0_right_eq : splitChild? row17156Orientation.signs box17156_14_gram0_run0 0 0 1 6 (-121023470286590) true = box17156_14_gram0_right := by decide +kernel

theorem box17156_14_gram1_run : box17156_14_gram0_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram0_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram0_left

def box17156_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_left 0 0 1 2 (77086009420960) false).map Grid.toRows)
def box17156_14_gram1_left : Option (Grid 12) := box17156_14_gram1_leftRows.map Grid.ofRows
theorem box17156_14_gram1_left_eq : splitChild? row17156Orientation.signs box17156_14_gram0_left 0 0 1 2 (77086009420960) false = box17156_14_gram1_left := by decide +kernel

def box17156_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram0_left 0 0 1 2 (77086009420960) true).map Grid.toRows)
def box17156_14_gram1_right : Option (Grid 12) := box17156_14_gram1_rightRows.map Grid.ofRows
theorem box17156_14_gram1_right_eq : splitChild? row17156Orientation.signs box17156_14_gram0_left 0 0 1 2 (77086009420960) true = box17156_14_gram1_right := by decide +kernel

theorem box17156_14_gram2_run : box17156_14_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram1_left

def box17156_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram1_left 0 0 1 6 (-165176446014548) false).map Grid.toRows)
def box17156_14_gram2_left : Option (Grid 12) := box17156_14_gram2_leftRows.map Grid.ofRows
theorem box17156_14_gram2_left_eq : splitChild? row17156Orientation.signs box17156_14_gram1_left 0 0 1 6 (-165176446014548) false = box17156_14_gram2_left := by decide +kernel

def box17156_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram1_left 0 0 1 6 (-165176446014548) true).map Grid.toRows)
def box17156_14_gram2_right : Option (Grid 12) := box17156_14_gram2_rightRows.map Grid.ofRows
theorem box17156_14_gram2_right_eq : splitChild? row17156Orientation.signs box17156_14_gram1_left 0 0 1 6 (-165176446014548) true = box17156_14_gram2_right := by decide +kernel

theorem box17156_14_gram6_run : box17156_14_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_14_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_14_gram2_right

def box17156_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram2_right 0 0 1 2 (52932185839835) false).map Grid.toRows)
def box17156_14_gram6_left : Option (Grid 12) := box17156_14_gram6_leftRows.map Grid.ofRows
theorem box17156_14_gram6_left_eq : splitChild? row17156Orientation.signs box17156_14_gram2_right 0 0 1 2 (52932185839835) false = box17156_14_gram6_left := by decide +kernel

def box17156_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_14_gram2_right 0 0 1 2 (52932185839835) true).map Grid.toRows)
def box17156_14_gram6_right : Option (Grid 12) := box17156_14_gram6_rightRows.map Grid.ofRows
theorem box17156_14_gram6_right_eq : splitChild? row17156Orientation.signs box17156_14_gram2_right 0 0 1 2 (52932185839835) true = box17156_14_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
