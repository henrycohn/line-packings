module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box21995_6_start : Option (Grid 12) := box21995_6_startRows.map Grid.ofRows
theorem box21995_6_start_eq : (some (angleStart row21995Pattern row21995Cuts (206004498580110, 206373934487043))) = box21995_6_start := by decide +kernel

def box21995_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_start.bind (run row21995Orientation.signs 15 0x718571207032805150212130321021532130321073852153946021303210))).map Grid.toRows)
def box21995_6_gram0_run0 : Option (Grid 12) := box21995_6_gram0_run0Rows.map Grid.ofRows
theorem box21995_6_gram0_run0_eq : (box21995_6_start.bind (run row21995Orientation.signs 15 0x718571207032805150212130321021532130321073852153946021303210)) = box21995_6_gram0_run0 := by decide +kernel

theorem box21995_6_gram0_run : box21995_6_start.bind (run row21995Orientation.signs 15 0x718571207032805150212130321021532130321073852153946021303210) = box21995_6_gram0_run0 :=
  box21995_6_gram0_run0_eq

def box21995_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram0_run0 0 0 1 11 (113219021286510) false).map Grid.toRows)
def box21995_6_gram0_left : Option (Grid 12) := box21995_6_gram0_leftRows.map Grid.ofRows
theorem box21995_6_gram0_left_eq : splitChild? row21995Orientation.signs box21995_6_gram0_run0 0 0 1 11 (113219021286510) false = box21995_6_gram0_left := by decide +kernel

def box21995_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram0_run0 0 0 1 11 (113219021286510) true).map Grid.toRows)
def box21995_6_gram0_right : Option (Grid 12) := box21995_6_gram0_rightRows.map Grid.ofRows
theorem box21995_6_gram0_right_eq : splitChild? row21995Orientation.signs box21995_6_gram0_run0 0 0 1 11 (113219021286510) true = box21995_6_gram0_right := by decide +kernel

def box21995_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram0_left.bind (run row21995Orientation.signs 8 0x50212130321021532130321021533210))).map Grid.toRows)
def box21995_6_gram1_run0 : Option (Grid 12) := box21995_6_gram1_run0Rows.map Grid.ofRows
theorem box21995_6_gram1_run0_eq : (box21995_6_gram0_left.bind (run row21995Orientation.signs 8 0x50212130321021532130321021533210)) = box21995_6_gram1_run0 := by decide +kernel

theorem box21995_6_gram1_run : box21995_6_gram0_left.bind (run row21995Orientation.signs 8 0x50212130321021532130321021533210) = box21995_6_gram1_run0 :=
  box21995_6_gram1_run0_eq

def box21995_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_run0 0 0 1 11 (66641564686244) false).map Grid.toRows)
def box21995_6_gram1_left : Option (Grid 12) := box21995_6_gram1_leftRows.map Grid.ofRows
theorem box21995_6_gram1_left_eq : splitChild? row21995Orientation.signs box21995_6_gram1_run0 0 0 1 11 (66641564686244) false = box21995_6_gram1_left := by decide +kernel

def box21995_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_run0 0 0 1 11 (66641564686244) true).map Grid.toRows)
def box21995_6_gram1_right : Option (Grid 12) := box21995_6_gram1_rightRows.map Grid.ofRows
theorem box21995_6_gram1_right_eq : splitChild? row21995Orientation.signs box21995_6_gram1_run0 0 0 1 11 (66641564686244) true = box21995_6_gram1_right := by decide +kernel

theorem box21995_6_gram17_run : box21995_6_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram1_right

def box21995_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_right 0 0 0 5 (163333357039776) false).map Grid.toRows)
def box21995_6_gram17_left : Option (Grid 12) := box21995_6_gram17_leftRows.map Grid.ofRows
theorem box21995_6_gram17_left_eq : splitChild? row21995Orientation.signs box21995_6_gram1_right 0 0 0 5 (163333357039776) false = box21995_6_gram17_left := by decide +kernel

def box21995_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram1_right 0 0 0 5 (163333357039776) true).map Grid.toRows)
def box21995_6_gram17_right : Option (Grid 12) := box21995_6_gram17_rightRows.map Grid.ofRows
theorem box21995_6_gram17_right_eq : splitChild? row21995Orientation.signs box21995_6_gram1_right 0 0 0 5 (163333357039776) true = box21995_6_gram17_right := by decide +kernel

theorem box21995_6_gram19_run : box21995_6_gram17_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram17_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram17_right

def box21995_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram17_right 0 0 1 11 (89930292986377) false).map Grid.toRows)
def box21995_6_gram19_left : Option (Grid 12) := box21995_6_gram19_leftRows.map Grid.ofRows
theorem box21995_6_gram19_left_eq : splitChild? row21995Orientation.signs box21995_6_gram17_right 0 0 1 11 (89930292986377) false = box21995_6_gram19_left := by decide +kernel

def box21995_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram17_right 0 0 1 11 (89930292986377) true).map Grid.toRows)
def box21995_6_gram19_right : Option (Grid 12) := box21995_6_gram19_rightRows.map Grid.ofRows
theorem box21995_6_gram19_right_eq : splitChild? row21995Orientation.signs box21995_6_gram17_right 0 0 1 11 (89930292986377) true = box21995_6_gram19_right := by decide +kernel

theorem box21995_6_gram20_run : box21995_6_gram19_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram19_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram19_left

def box21995_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram19_left 0 0 0 5 (184853645763409) false).map Grid.toRows)
def box21995_6_gram20_left : Option (Grid 12) := box21995_6_gram20_leftRows.map Grid.ofRows
theorem box21995_6_gram20_left_eq : splitChild? row21995Orientation.signs box21995_6_gram19_left 0 0 0 5 (184853645763409) false = box21995_6_gram20_left := by decide +kernel

def box21995_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram19_left 0 0 0 5 (184853645763409) true).map Grid.toRows)
def box21995_6_gram20_right : Option (Grid 12) := box21995_6_gram20_rightRows.map Grid.ofRows
theorem box21995_6_gram20_right_eq : splitChild? row21995Orientation.signs box21995_6_gram19_left 0 0 0 5 (184853645763409) true = box21995_6_gram20_right := by decide +kernel

theorem box21995_6_gram55_run : box21995_6_gram19_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram19_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram19_right

def box21995_6_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram19_right 0 0 0 5 (184853645763409) false).map Grid.toRows)
def box21995_6_gram55_left : Option (Grid 12) := box21995_6_gram55_leftRows.map Grid.ofRows
theorem box21995_6_gram55_left_eq : splitChild? row21995Orientation.signs box21995_6_gram19_right 0 0 0 5 (184853645763409) false = box21995_6_gram55_left := by decide +kernel

def box21995_6_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram19_right 0 0 0 5 (184853645763409) true).map Grid.toRows)
def box21995_6_gram55_right : Option (Grid 12) := box21995_6_gram55_rightRows.map Grid.ofRows
theorem box21995_6_gram55_right_eq : splitChild? row21995Orientation.signs box21995_6_gram19_right 0 0 0 5 (184853645763409) true = box21995_6_gram55_right := by decide +kernel

theorem box21995_6_gram69_run : box21995_6_gram55_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram55_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram55_right

def box21995_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram55_right 0 0 1 11 (101574657136443) false).map Grid.toRows)
def box21995_6_gram69_left : Option (Grid 12) := box21995_6_gram69_leftRows.map Grid.ofRows
theorem box21995_6_gram69_left_eq : splitChild? row21995Orientation.signs box21995_6_gram55_right 0 0 1 11 (101574657136443) false = box21995_6_gram69_left := by decide +kernel

def box21995_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram55_right 0 0 1 11 (101574657136443) true).map Grid.toRows)
def box21995_6_gram69_right : Option (Grid 12) := box21995_6_gram69_rightRows.map Grid.ofRows
theorem box21995_6_gram69_right_eq : splitChild? row21995Orientation.signs box21995_6_gram55_right 0 0 1 11 (101574657136443) true = box21995_6_gram69_right := by decide +kernel

def box21995_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_6_gram0_right.bind (run row21995Orientation.signs 8 0x50212130321021303210215332102153))).map Grid.toRows)
def box21995_6_gram100_run0 : Option (Grid 12) := box21995_6_gram100_run0Rows.map Grid.ofRows
theorem box21995_6_gram100_run0_eq : (box21995_6_gram0_right.bind (run row21995Orientation.signs 8 0x50212130321021303210215332102153)) = box21995_6_gram100_run0 := by decide +kernel

theorem box21995_6_gram100_run : box21995_6_gram0_right.bind (run row21995Orientation.signs 8 0x50212130321021303210215332102153) = box21995_6_gram100_run0 :=
  box21995_6_gram100_run0_eq

def box21995_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram100_run0 0 0 1 11 (159796477886776) false).map Grid.toRows)
def box21995_6_gram100_left : Option (Grid 12) := box21995_6_gram100_leftRows.map Grid.ofRows
theorem box21995_6_gram100_left_eq : splitChild? row21995Orientation.signs box21995_6_gram100_run0 0 0 1 11 (159796477886776) false = box21995_6_gram100_left := by decide +kernel

def box21995_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram100_run0 0 0 1 11 (159796477886776) true).map Grid.toRows)
def box21995_6_gram100_right : Option (Grid 12) := box21995_6_gram100_rightRows.map Grid.ofRows
theorem box21995_6_gram100_right_eq : splitChild? row21995Orientation.signs box21995_6_gram100_run0 0 0 1 11 (159796477886776) true = box21995_6_gram100_right := by decide +kernel

theorem box21995_6_gram101_run : box21995_6_gram100_left.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram100_left :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram100_left

def box21995_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram100_left 0 0 0 5 (163333357039776) false).map Grid.toRows)
def box21995_6_gram101_left : Option (Grid 12) := box21995_6_gram101_leftRows.map Grid.ofRows
theorem box21995_6_gram101_left_eq : splitChild? row21995Orientation.signs box21995_6_gram100_left 0 0 0 5 (163333357039776) false = box21995_6_gram101_left := by decide +kernel

def box21995_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram100_left 0 0 0 5 (163333357039776) true).map Grid.toRows)
def box21995_6_gram101_right : Option (Grid 12) := box21995_6_gram101_rightRows.map Grid.ofRows
theorem box21995_6_gram101_right_eq : splitChild? row21995Orientation.signs box21995_6_gram100_left 0 0 0 5 (163333357039776) true = box21995_6_gram101_right := by decide +kernel

theorem box21995_6_gram103_run : box21995_6_gram101_right.bind (run row21995Orientation.signs 0 0x0) = box21995_6_gram101_right :=
  run_from_zero row21995Orientation.signs 0 box21995_6_gram101_right

def box21995_6_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram101_right 0 0 1 11 (136507749586643) false).map Grid.toRows)
def box21995_6_gram103_left : Option (Grid 12) := box21995_6_gram103_leftRows.map Grid.ofRows
theorem box21995_6_gram103_left_eq : splitChild? row21995Orientation.signs box21995_6_gram101_right 0 0 1 11 (136507749586643) false = box21995_6_gram103_left := by decide +kernel

def box21995_6_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_6_gram101_right 0 0 1 11 (136507749586643) true).map Grid.toRows)
def box21995_6_gram103_right : Option (Grid 12) := box21995_6_gram103_rightRows.map Grid.ofRows
theorem box21995_6_gram103_right_eq : splitChild? row21995Orientation.signs box21995_6_gram101_right 0 0 1 11 (136507749586643) true = box21995_6_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
