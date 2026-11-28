module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27704_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27704_15_start : Option (Grid 12) := box27704_15_startRows.map Grid.ofRows
theorem box27704_15_start_eq : (some (angleStart row27704Pattern row27704Cuts (209329421742506, 209698857649439))) = box27704_15_start := by decide +kernel

def box27704_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_start.bind (run row27704Orientation.signs 6 0x321021303210918486b3b963))).map Grid.toRows)
def box27704_15_gram0_run0 : Option (Grid 12) := box27704_15_gram0_run0Rows.map Grid.ofRows
theorem box27704_15_gram0_run0_eq : (box27704_15_start.bind (run row27704Orientation.signs 6 0x321021303210918486b3b963)) = box27704_15_gram0_run0 := by decide +kernel

theorem box27704_15_gram0_run : box27704_15_start.bind (run row27704Orientation.signs 6 0x321021303210918486b3b963) = box27704_15_gram0_run0 :=
  box27704_15_gram0_run0_eq

def box27704_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_run0 0 0 0 8 (121726370613165) false).map Grid.toRows)
def box27704_15_gram0_left : Option (Grid 12) := box27704_15_gram0_leftRows.map Grid.ofRows
theorem box27704_15_gram0_left_eq : splitChild? row27704Orientation.signs box27704_15_gram0_run0 0 0 0 8 (121726370613165) false = box27704_15_gram0_left := by decide +kernel

def box27704_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_run0 0 0 0 8 (121726370613165) true).map Grid.toRows)
def box27704_15_gram0_right : Option (Grid 12) := box27704_15_gram0_rightRows.map Grid.ofRows
theorem box27704_15_gram0_right_eq : splitChild? row27704Orientation.signs box27704_15_gram0_run0 0 0 0 8 (121726370613165) true = box27704_15_gram0_right := by decide +kernel

theorem box27704_15_gram1_run : box27704_15_gram0_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram0_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram0_left

def box27704_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_left 0 0 2 3 (93259581761167) false).map Grid.toRows)
def box27704_15_gram1_left : Option (Grid 12) := box27704_15_gram1_leftRows.map Grid.ofRows
theorem box27704_15_gram1_left_eq : splitChild? row27704Orientation.signs box27704_15_gram0_left 0 0 2 3 (93259581761167) false = box27704_15_gram1_left := by decide +kernel

def box27704_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram0_left 0 0 2 3 (93259581761167) true).map Grid.toRows)
def box27704_15_gram1_right : Option (Grid 12) := box27704_15_gram1_rightRows.map Grid.ofRows
theorem box27704_15_gram1_right_eq : splitChild? row27704Orientation.signs box27704_15_gram0_left 0 0 2 3 (93259581761167) true = box27704_15_gram1_right := by decide +kernel

theorem box27704_15_gram2_run : box27704_15_gram1_left.bind (run row27704Orientation.signs 0 0x0) = box27704_15_gram1_left :=
  run_from_zero row27704Orientation.signs 0 box27704_15_gram1_left

def box27704_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram1_left 0 0 0 8 (77740127095028) false).map Grid.toRows)
def box27704_15_gram2_left : Option (Grid 12) := box27704_15_gram2_leftRows.map Grid.ofRows
theorem box27704_15_gram2_left_eq : splitChild? row27704Orientation.signs box27704_15_gram1_left 0 0 0 8 (77740127095028) false = box27704_15_gram2_left := by decide +kernel

def box27704_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram1_left 0 0 0 8 (77740127095028) true).map Grid.toRows)
def box27704_15_gram2_right : Option (Grid 12) := box27704_15_gram2_rightRows.map Grid.ofRows
theorem box27704_15_gram2_right_eq : splitChild? row27704Orientation.signs box27704_15_gram1_left 0 0 0 8 (77740127095028) true = box27704_15_gram2_right := by decide +kernel

def box27704_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_15_gram2_right.bind (run row27704Orientation.signs 1 0xa083))).map Grid.toRows)
def box27704_15_gram32_run0 : Option (Grid 12) := box27704_15_gram32_run0Rows.map Grid.ofRows
theorem box27704_15_gram32_run0_eq : (box27704_15_gram2_right.bind (run row27704Orientation.signs 1 0xa083)) = box27704_15_gram32_run0 := by decide +kernel

theorem box27704_15_gram32_run : box27704_15_gram2_right.bind (run row27704Orientation.signs 1 0xa083) = box27704_15_gram32_run0 :=
  box27704_15_gram32_run0_eq

def box27704_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram32_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
def box27704_15_gram32_left : Option (Grid 12) := box27704_15_gram32_leftRows.map Grid.ofRows
theorem box27704_15_gram32_left_eq : splitChild? row27704Orientation.signs box27704_15_gram32_run0 0 0 2 3 (61567976857384) false = box27704_15_gram32_left := by decide +kernel

def box27704_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_15_gram32_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
def box27704_15_gram32_right : Option (Grid 12) := box27704_15_gram32_rightRows.map Grid.ofRows
theorem box27704_15_gram32_right_eq : splitChild? row27704Orientation.signs box27704_15_gram32_run0 0 0 2 3 (61567976857384) true = box27704_15_gram32_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
