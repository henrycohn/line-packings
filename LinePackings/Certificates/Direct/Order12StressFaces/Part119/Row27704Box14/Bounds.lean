module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27704_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27704_14_start : Option (Grid 12) := box27704_14_startRows.map Grid.ofRows
theorem box27704_14_start_eq : (some (angleStart row27704Pattern row27704Cuts (208959985835573, 209329421742506))) = box27704_14_start := by decide +kernel

def box27704_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_start.bind (run row27704Orientation.signs 1 0xb963))).map Grid.toRows)
def box27704_14_gram0_run0 : Option (Grid 12) := box27704_14_gram0_run0Rows.map Grid.ofRows
theorem box27704_14_gram0_run0_eq : (box27704_14_start.bind (run row27704Orientation.signs 1 0xb963)) = box27704_14_gram0_run0 := by decide +kernel

theorem box27704_14_gram0_run : box27704_14_start.bind (run row27704Orientation.signs 1 0xb963) = box27704_14_gram0_run0 :=
  box27704_14_gram0_run0_eq

def box27704_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_run0 0 0 0 8 (121023470286590) false).map Grid.toRows)
def box27704_14_gram0_left : Option (Grid 12) := box27704_14_gram0_leftRows.map Grid.ofRows
theorem box27704_14_gram0_left_eq : splitChild? row27704Orientation.signs box27704_14_gram0_run0 0 0 0 8 (121023470286590) false = box27704_14_gram0_left := by decide +kernel

def box27704_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_run0 0 0 0 8 (121023470286590) true).map Grid.toRows)
def box27704_14_gram0_right : Option (Grid 12) := box27704_14_gram0_rightRows.map Grid.ofRows
theorem box27704_14_gram0_right_eq : splitChild? row27704Orientation.signs box27704_14_gram0_run0 0 0 0 8 (121023470286590) true = box27704_14_gram0_right := by decide +kernel

theorem box27704_14_gram1_run : box27704_14_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram0_left

def box27704_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_left 0 0 2 3 (92434833152021) false).map Grid.toRows)
def box27704_14_gram1_left : Option (Grid 12) := box27704_14_gram1_leftRows.map Grid.ofRows
theorem box27704_14_gram1_left_eq : splitChild? row27704Orientation.signs box27704_14_gram0_left 0 0 2 3 (92434833152021) false = box27704_14_gram1_left := by decide +kernel

def box27704_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram0_left 0 0 2 3 (92434833152021) true).map Grid.toRows)
def box27704_14_gram1_right : Option (Grid 12) := box27704_14_gram1_rightRows.map Grid.ofRows
theorem box27704_14_gram1_right_eq : splitChild? row27704Orientation.signs box27704_14_gram0_left 0 0 2 3 (92434833152021) true = box27704_14_gram1_right := by decide +kernel

theorem box27704_14_gram2_run : box27704_14_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_14_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_14_gram1_left

def box27704_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram1_left 0 0 0 8 (76870494558632) false).map Grid.toRows)
def box27704_14_gram2_left : Option (Grid 12) := box27704_14_gram2_leftRows.map Grid.ofRows
theorem box27704_14_gram2_left_eq : splitChild? row27704Orientation.signs box27704_14_gram1_left 0 0 0 8 (76870494558632) false = box27704_14_gram2_left := by decide +kernel

def box27704_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram1_left 0 0 0 8 (76870494558632) true).map Grid.toRows)
def box27704_14_gram2_right : Option (Grid 12) := box27704_14_gram2_rightRows.map Grid.ofRows
theorem box27704_14_gram2_right_eq : splitChild? row27704Orientation.signs box27704_14_gram1_left 0 0 0 8 (76870494558632) true = box27704_14_gram2_right := by decide +kernel

def box27704_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_14_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
def box27704_14_gram26_run0 : Option (Grid 12) := box27704_14_gram26_run0Rows.map Grid.ofRows
theorem box27704_14_gram26_run0_eq : (box27704_14_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_14_gram26_run0 := by decide +kernel

theorem box27704_14_gram26_run : box27704_14_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_14_gram26_run0 :=
  box27704_14_gram26_run0_eq

def box27704_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram26_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
def box27704_14_gram26_left : Option (Grid 12) := box27704_14_gram26_leftRows.map Grid.ofRows
theorem box27704_14_gram26_left_eq : splitChild? row27704Orientation.signs box27704_14_gram26_run0 0 0 2 3 (60606597705365) false = box27704_14_gram26_left := by decide +kernel

def box27704_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_14_gram26_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
def box27704_14_gram26_right : Option (Grid 12) := box27704_14_gram26_rightRows.map Grid.ofRows
theorem box27704_14_gram26_right_eq : splitChild? row27704Orientation.signs box27704_14_gram26_run0 0 0 2 3 (60606597705365) true = box27704_14_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
