module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27773_15_start : Option (Grid 12) := box27773_15_startRows.map Grid.ofRows
theorem box27773_15_start_eq : (some (angleStart row27773Pattern row27773Cuts (209329421742506, 209698857649439))) = box27773_15_start := by decide +kernel

def box27773_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_start.bind (run row27773Orientation.signs 10 0x2130321021303210a6b4b764b2649264a7812130))).map Grid.toRows)
def box27773_15_gram0_run0 : Option (Grid 12) := box27773_15_gram0_run0Rows.map Grid.ofRows
theorem box27773_15_gram0_run0_eq : (box27773_15_start.bind (run row27773Orientation.signs 10 0x2130321021303210a6b4b764b2649264a7812130)) = box27773_15_gram0_run0 := by decide +kernel

theorem box27773_15_gram0_run : box27773_15_start.bind (run row27773Orientation.signs 10 0x2130321021303210a6b4b764b2649264a7812130) = box27773_15_gram0_run0 :=
  box27773_15_gram0_run0_eq

def box27773_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_run0 0 0 0 5 (121726370613165) false).map Grid.toRows)
def box27773_15_gram0_left : Option (Grid 12) := box27773_15_gram0_leftRows.map Grid.ofRows
theorem box27773_15_gram0_left_eq : splitChild? row27773Orientation.signs box27773_15_gram0_run0 0 0 0 5 (121726370613165) false = box27773_15_gram0_left := by decide +kernel

def box27773_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_run0 0 0 0 5 (121726370613165) true).map Grid.toRows)
def box27773_15_gram0_right : Option (Grid 12) := box27773_15_gram0_rightRows.map Grid.ofRows
theorem box27773_15_gram0_right_eq : splitChild? row27773Orientation.signs box27773_15_gram0_run0 0 0 0 5 (121726370613165) true = box27773_15_gram0_right := by decide +kernel

theorem box27773_15_gram1_run : box27773_15_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram0_left

def box27773_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_left 0 0 1 2 (93259581437970) false).map Grid.toRows)
def box27773_15_gram1_left : Option (Grid 12) := box27773_15_gram1_leftRows.map Grid.ofRows
theorem box27773_15_gram1_left_eq : splitChild? row27773Orientation.signs box27773_15_gram0_left 0 0 1 2 (93259581437970) false = box27773_15_gram1_left := by decide +kernel

def box27773_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_left 0 0 1 2 (93259581437970) true).map Grid.toRows)
def box27773_15_gram1_right : Option (Grid 12) := box27773_15_gram1_rightRows.map Grid.ofRows
theorem box27773_15_gram1_right_eq : splitChild? row27773Orientation.signs box27773_15_gram0_left 0 0 1 2 (93259581437970) true = box27773_15_gram1_right := by decide +kernel

theorem box27773_15_gram2_run : box27773_15_gram1_left.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram1_left :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram1_left

def box27773_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram1_left 0 0 0 5 (77740127095028) false).map Grid.toRows)
def box27773_15_gram2_left : Option (Grid 12) := box27773_15_gram2_leftRows.map Grid.ofRows
theorem box27773_15_gram2_left_eq : splitChild? row27773Orientation.signs box27773_15_gram1_left 0 0 0 5 (77740127095028) false = box27773_15_gram2_left := by decide +kernel

def box27773_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram1_left 0 0 0 5 (77740127095028) true).map Grid.toRows)
def box27773_15_gram2_right : Option (Grid 12) := box27773_15_gram2_rightRows.map Grid.ofRows
theorem box27773_15_gram2_right_eq : splitChild? row27773Orientation.signs box27773_15_gram1_left 0 0 0 5 (77740127095028) true = box27773_15_gram2_right := by decide +kernel

theorem box27773_15_gram10_run : box27773_15_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram2_right

def box27773_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram2_right 0 0 1 2 (61567976695786) false).map Grid.toRows)
def box27773_15_gram10_left : Option (Grid 12) := box27773_15_gram10_leftRows.map Grid.ofRows
theorem box27773_15_gram10_left_eq : splitChild? row27773Orientation.signs box27773_15_gram2_right 0 0 1 2 (61567976695786) false = box27773_15_gram10_left := by decide +kernel

def box27773_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram2_right 0 0 1 2 (61567976695786) true).map Grid.toRows)
def box27773_15_gram10_right : Option (Grid 12) := box27773_15_gram10_rightRows.map Grid.ofRows
theorem box27773_15_gram10_right_eq : splitChild? row27773Orientation.signs box27773_15_gram2_right 0 0 1 2 (61567976695786) true = box27773_15_gram10_right := by decide +kernel

def box27773_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210))).map Grid.toRows)
def box27773_15_gram24_run0 : Option (Grid 12) := box27773_15_gram24_run0Rows.map Grid.ofRows
theorem box27773_15_gram24_run0_eq : (box27773_15_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210)) = box27773_15_gram24_run0 := by decide +kernel

theorem box27773_15_gram24_run : box27773_15_gram10_right.bind (run row27773Orientation.signs 3 0x637276423210) = box27773_15_gram24_run0 :=
  box27773_15_gram24_run0_eq

def box27773_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram24_run0 0 0 0 5 (99733248854096) false).map Grid.toRows)
def box27773_15_gram24_left : Option (Grid 12) := box27773_15_gram24_leftRows.map Grid.ofRows
theorem box27773_15_gram24_left_eq : splitChild? row27773Orientation.signs box27773_15_gram24_run0 0 0 0 5 (99733248854096) false = box27773_15_gram24_left := by decide +kernel

def box27773_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram24_run0 0 0 0 5 (99733248854096) true).map Grid.toRows)
def box27773_15_gram24_right : Option (Grid 12) := box27773_15_gram24_rightRows.map Grid.ofRows
theorem box27773_15_gram24_right_eq : splitChild? row27773Orientation.signs box27773_15_gram24_run0 0 0 0 5 (99733248854096) true = box27773_15_gram24_right := by decide +kernel

theorem box27773_15_gram66_run : box27773_15_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram0_right

def box27773_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_right 0 0 1 2 (93259581437970) false).map Grid.toRows)
def box27773_15_gram66_left : Option (Grid 12) := box27773_15_gram66_leftRows.map Grid.ofRows
theorem box27773_15_gram66_left_eq : splitChild? row27773Orientation.signs box27773_15_gram0_right 0 0 1 2 (93259581437970) false = box27773_15_gram66_left := by decide +kernel

def box27773_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram0_right 0 0 1 2 (93259581437970) true).map Grid.toRows)
def box27773_15_gram66_right : Option (Grid 12) := box27773_15_gram66_rightRows.map Grid.ofRows
theorem box27773_15_gram66_right_eq : splitChild? row27773Orientation.signs box27773_15_gram0_right 0 0 1 2 (93259581437970) true = box27773_15_gram66_right := by decide +kernel

theorem box27773_15_gram67_run : box27773_15_gram66_left.bind (run row27773Orientation.signs 0 0x0) = box27773_15_gram66_left :=
  run_from_zero row27773Orientation.signs 0 box27773_15_gram66_left

def box27773_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram66_left 0 0 0 5 (165712614131302) false).map Grid.toRows)
def box27773_15_gram67_left : Option (Grid 12) := box27773_15_gram67_leftRows.map Grid.ofRows
theorem box27773_15_gram67_left_eq : splitChild? row27773Orientation.signs box27773_15_gram66_left 0 0 0 5 (165712614131302) false = box27773_15_gram67_left := by decide +kernel

def box27773_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram66_left 0 0 0 5 (165712614131302) true).map Grid.toRows)
def box27773_15_gram67_right : Option (Grid 12) := box27773_15_gram67_rightRows.map Grid.ofRows
theorem box27773_15_gram67_right_eq : splitChild? row27773Orientation.signs box27773_15_gram66_left 0 0 0 5 (165712614131302) true = box27773_15_gram67_right := by decide +kernel

def box27773_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_15_gram67_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_15_gram68_run0 : Option (Grid 12) := box27773_15_gram68_run0Rows.map Grid.ofRows
theorem box27773_15_gram68_run0_eq : (box27773_15_gram67_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_15_gram68_run0 := by decide +kernel

theorem box27773_15_gram68_run : box27773_15_gram67_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_15_gram68_run0 :=
  box27773_15_gram68_run0_eq

def box27773_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram68_run0 0 0 1 2 (61567976695786) false).map Grid.toRows)
def box27773_15_gram68_left : Option (Grid 12) := box27773_15_gram68_leftRows.map Grid.ofRows
theorem box27773_15_gram68_left_eq : splitChild? row27773Orientation.signs box27773_15_gram68_run0 0 0 1 2 (61567976695786) false = box27773_15_gram68_left := by decide +kernel

def box27773_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_15_gram68_run0 0 0 1 2 (61567976695786) true).map Grid.toRows)
def box27773_15_gram68_right : Option (Grid 12) := box27773_15_gram68_rightRows.map Grid.ofRows
theorem box27773_15_gram68_right_eq : splitChild? row27773Orientation.signs box27773_15_gram68_run0 0 0 1 2 (61567976695786) true = box27773_15_gram68_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
