module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box21995_7_start : Option (Grid 12) := box21995_7_startRows.map Grid.ofRows
theorem box21995_7_start_eq : (some (angleStart row21995Pattern row21995Cuts (206373934487043, 206743370393976))) = box21995_7_start := by decide +kernel

def box21995_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_start.bind (run row21995Orientation.signs 16 0x7185712021537032213032102153805150212130321073852153946021303210))).map Grid.toRows)
def box21995_7_gram0_run0 : Option (Grid 12) := box21995_7_gram0_run0Rows.map Grid.ofRows
theorem box21995_7_gram0_run0_eq : (box21995_7_start.bind (run row21995Orientation.signs 16 0x7185712021537032213032102153805150212130321073852153946021303210)) = box21995_7_gram0_run0 := by decide +kernel

theorem box21995_7_gram0_run : box21995_7_start.bind (run row21995Orientation.signs 16 0x7185712021537032213032102153805150212130321073852153946021303210) = box21995_7_gram0_run0 :=
  box21995_7_gram0_run0_eq

def box21995_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram0_run0 0 0 1 11 (113944985933378) false).map Grid.toRows)
def box21995_7_gram0_left : Option (Grid 12) := box21995_7_gram0_leftRows.map Grid.ofRows
theorem box21995_7_gram0_left_eq : splitChild? row21995Orientation.signs box21995_7_gram0_run0 0 0 1 11 (113944985933378) false = box21995_7_gram0_left := by decide +kernel

def box21995_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram0_run0 0 0 1 11 (113944985933378) true).map Grid.toRows)
def box21995_7_gram0_right : Option (Grid 12) := box21995_7_gram0_rightRows.map Grid.ofRows
theorem box21995_7_gram0_right_eq : splitChild? row21995Orientation.signs box21995_7_gram0_run0 0 0 1 11 (113944985933378) true = box21995_7_gram0_right := by decide +kernel

def box21995_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram0_left.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box21995_7_gram1_run0 : Option (Grid 12) := box21995_7_gram1_run0Rows.map Grid.ofRows
theorem box21995_7_gram1_run0_eq : (box21995_7_gram0_left.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210)) = box21995_7_gram1_run0 := by decide +kernel

theorem box21995_7_gram1_run : box21995_7_gram0_left.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210) = box21995_7_gram1_run0 :=
  box21995_7_gram1_run0_eq

def box21995_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_run0 0 0 1 11 (67545793703079) false).map Grid.toRows)
def box21995_7_gram1_left : Option (Grid 12) := box21995_7_gram1_leftRows.map Grid.ofRows
theorem box21995_7_gram1_left_eq : splitChild? row21995Orientation.signs box21995_7_gram1_run0 0 0 1 11 (67545793703079) false = box21995_7_gram1_left := by decide +kernel

def box21995_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_run0 0 0 1 11 (67545793703079) true).map Grid.toRows)
def box21995_7_gram1_right : Option (Grid 12) := box21995_7_gram1_rightRows.map Grid.ofRows
theorem box21995_7_gram1_right_eq : splitChild? row21995Orientation.signs box21995_7_gram1_run0 0 0 1 11 (67545793703079) true = box21995_7_gram1_right := by decide +kernel

theorem box21995_7_gram23_run : box21995_7_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram1_right

def box21995_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_right 0 0 0 5 (163724394007018) false).map Grid.toRows)
def box21995_7_gram23_left : Option (Grid 12) := box21995_7_gram23_leftRows.map Grid.ofRows
theorem box21995_7_gram23_left_eq : splitChild? row21995Orientation.signs box21995_7_gram1_right 0 0 0 5 (163724394007018) false = box21995_7_gram23_left := by decide +kernel

def box21995_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_right 0 0 0 5 (163724394007018) true).map Grid.toRows)
def box21995_7_gram23_right : Option (Grid 12) := box21995_7_gram23_rightRows.map Grid.ofRows
theorem box21995_7_gram23_right_eq : splitChild? row21995Orientation.signs box21995_7_gram1_right 0 0 0 5 (163724394007018) true = box21995_7_gram23_right := by decide +kernel

theorem box21995_7_gram25_run : box21995_7_gram23_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram23_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram23_right

def box21995_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram23_right 0 0 1 11 (90745389818228) false).map Grid.toRows)
def box21995_7_gram25_left : Option (Grid 12) := box21995_7_gram25_leftRows.map Grid.ofRows
theorem box21995_7_gram25_left_eq : splitChild? row21995Orientation.signs box21995_7_gram23_right 0 0 1 11 (90745389818228) false = box21995_7_gram25_left := by decide +kernel

def box21995_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram23_right 0 0 1 11 (90745389818228) true).map Grid.toRows)
def box21995_7_gram25_right : Option (Grid 12) := box21995_7_gram25_rightRows.map Grid.ofRows
theorem box21995_7_gram25_right_eq : splitChild? row21995Orientation.signs box21995_7_gram23_right 0 0 1 11 (90745389818228) true = box21995_7_gram25_right := by decide +kernel

theorem box21995_7_gram26_run : box21995_7_gram25_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram25_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram25_left

def box21995_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram25_left 0 0 0 5 (185233882200497) false).map Grid.toRows)
def box21995_7_gram26_left : Option (Grid 12) := box21995_7_gram26_leftRows.map Grid.ofRows
theorem box21995_7_gram26_left_eq : splitChild? row21995Orientation.signs box21995_7_gram25_left 0 0 0 5 (185233882200497) false = box21995_7_gram26_left := by decide +kernel

def box21995_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram25_left 0 0 0 5 (185233882200497) true).map Grid.toRows)
def box21995_7_gram26_right : Option (Grid 12) := box21995_7_gram26_rightRows.map Grid.ofRows
theorem box21995_7_gram26_right_eq : splitChild? row21995Orientation.signs box21995_7_gram25_left 0 0 0 5 (185233882200497) true = box21995_7_gram26_right := by decide +kernel

theorem box21995_7_gram69_run : box21995_7_gram25_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram25_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram25_right

def box21995_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram25_right 0 0 0 5 (185233882200497) false).map Grid.toRows)
def box21995_7_gram69_left : Option (Grid 12) := box21995_7_gram69_leftRows.map Grid.ofRows
theorem box21995_7_gram69_left_eq : splitChild? row21995Orientation.signs box21995_7_gram25_right 0 0 0 5 (185233882200497) false = box21995_7_gram69_left := by decide +kernel

def box21995_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram25_right 0 0 0 5 (185233882200497) true).map Grid.toRows)
def box21995_7_gram69_right : Option (Grid 12) := box21995_7_gram69_rightRows.map Grid.ofRows
theorem box21995_7_gram69_right_eq : splitChild? row21995Orientation.signs box21995_7_gram25_right 0 0 0 5 (185233882200497) true = box21995_7_gram69_right := by decide +kernel

theorem box21995_7_gram91_run : box21995_7_gram69_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram69_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram69_right

def box21995_7_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram69_right 0 0 1 11 (102345187875803) false).map Grid.toRows)
def box21995_7_gram91_left : Option (Grid 12) := box21995_7_gram91_leftRows.map Grid.ofRows
theorem box21995_7_gram91_left_eq : splitChild? row21995Orientation.signs box21995_7_gram69_right 0 0 1 11 (102345187875803) false = box21995_7_gram91_left := by decide +kernel

def box21995_7_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram69_right 0 0 1 11 (102345187875803) true).map Grid.toRows)
def box21995_7_gram91_right : Option (Grid 12) := box21995_7_gram91_rightRows.map Grid.ofRows
theorem box21995_7_gram91_right_eq : splitChild? row21995Orientation.signs box21995_7_gram69_right 0 0 1 11 (102345187875803) true = box21995_7_gram91_right := by decide +kernel

def box21995_7_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram0_right.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box21995_7_gram122_run0 : Option (Grid 12) := box21995_7_gram122_run0Rows.map Grid.ofRows
theorem box21995_7_gram122_run0_eq : (box21995_7_gram0_right.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210)) = box21995_7_gram122_run0 := by decide +kernel

theorem box21995_7_gram122_run : box21995_7_gram0_right.bind (run row21995Orientation.signs 9 0x502121303210215321303210215321303210) = box21995_7_gram122_run0 :=
  box21995_7_gram122_run0_eq

def box21995_7_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram122_run0 0 0 1 11 (160344178163677) false).map Grid.toRows)
def box21995_7_gram122_left : Option (Grid 12) := box21995_7_gram122_leftRows.map Grid.ofRows
theorem box21995_7_gram122_left_eq : splitChild? row21995Orientation.signs box21995_7_gram122_run0 0 0 1 11 (160344178163677) false = box21995_7_gram122_left := by decide +kernel

def box21995_7_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram122_run0 0 0 1 11 (160344178163677) true).map Grid.toRows)
def box21995_7_gram122_right : Option (Grid 12) := box21995_7_gram122_rightRows.map Grid.ofRows
theorem box21995_7_gram122_right_eq : splitChild? row21995Orientation.signs box21995_7_gram122_run0 0 0 1 11 (160344178163677) true = box21995_7_gram122_right := by decide +kernel

theorem box21995_7_gram123_run : box21995_7_gram122_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram122_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram122_left

def box21995_7_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram122_left 0 0 0 5 (163724394007018) false).map Grid.toRows)
def box21995_7_gram123_left : Option (Grid 12) := box21995_7_gram123_leftRows.map Grid.ofRows
theorem box21995_7_gram123_left_eq : splitChild? row21995Orientation.signs box21995_7_gram122_left 0 0 0 5 (163724394007018) false = box21995_7_gram123_left := by decide +kernel

def box21995_7_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram122_left 0 0 0 5 (163724394007018) true).map Grid.toRows)
def box21995_7_gram123_right : Option (Grid 12) := box21995_7_gram123_rightRows.map Grid.ofRows
theorem box21995_7_gram123_right_eq : splitChild? row21995Orientation.signs box21995_7_gram122_left 0 0 0 5 (163724394007018) true = box21995_7_gram123_right := by decide +kernel

theorem box21995_7_gram125_run : box21995_7_gram123_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram123_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram123_right

def box21995_7_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram123_right 0 0 1 11 (137144582048527) false).map Grid.toRows)
def box21995_7_gram125_left : Option (Grid 12) := box21995_7_gram125_leftRows.map Grid.ofRows
theorem box21995_7_gram125_left_eq : splitChild? row21995Orientation.signs box21995_7_gram123_right 0 0 1 11 (137144582048527) false = box21995_7_gram125_left := by decide +kernel

def box21995_7_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram123_right 0 0 1 11 (137144582048527) true).map Grid.toRows)
def box21995_7_gram125_right : Option (Grid 12) := box21995_7_gram125_rightRows.map Grid.ofRows
theorem box21995_7_gram125_right_eq : splitChild? row21995Orientation.signs box21995_7_gram123_right 0 0 1 11 (137144582048527) true = box21995_7_gram125_right := by decide +kernel

theorem box21995_7_gram126_run : box21995_7_gram125_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram125_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram125_left

def box21995_7_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram125_left 0 0 0 5 (185233882200497) false).map Grid.toRows)
def box21995_7_gram126_left : Option (Grid 12) := box21995_7_gram126_leftRows.map Grid.ofRows
theorem box21995_7_gram126_left_eq : splitChild? row21995Orientation.signs box21995_7_gram125_left 0 0 0 5 (185233882200497) false = box21995_7_gram126_left := by decide +kernel

def box21995_7_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram125_left 0 0 0 5 (185233882200497) true).map Grid.toRows)
def box21995_7_gram126_right : Option (Grid 12) := box21995_7_gram126_rightRows.map Grid.ofRows
theorem box21995_7_gram126_right_eq : splitChild? row21995Orientation.signs box21995_7_gram125_left 0 0 0 5 (185233882200497) true = box21995_7_gram126_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
