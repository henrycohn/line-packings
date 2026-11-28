module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27679 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27679_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27679Pattern row27679Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27679_8_start : Option (Grid 12) := box27679_8_startRows.map Grid.ofRows
theorem box27679_8_start_eq : (some (angleStart row27679Pattern row27679Cuts (206743370393976, 207112806300908))) = box27679_8_start := by decide +kernel

def box27679_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_start.bind (run row27679Orientation.signs 8 0x32102130321021307563716397538531))).map Grid.toRows)
def box27679_8_gram0_run0 : Option (Grid 12) := box27679_8_gram0_run0Rows.map Grid.ofRows
theorem box27679_8_gram0_run0_eq : (box27679_8_start.bind (run row27679Orientation.signs 8 0x32102130321021307563716397538531)) = box27679_8_gram0_run0 := by decide +kernel

theorem box27679_8_gram0_run : box27679_8_start.bind (run row27679Orientation.signs 8 0x32102130321021307563716397538531) = box27679_8_gram0_run0 :=
  box27679_8_gram0_run0_eq

def box27679_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram0_run0 0 0 3 4 (126943906612381) false).map Grid.toRows)
def box27679_8_gram0_left : Option (Grid 12) := box27679_8_gram0_leftRows.map Grid.ofRows
theorem box27679_8_gram0_left_eq : splitChild? row27679Orientation.signs box27679_8_gram0_run0 0 0 3 4 (126943906612381) false = box27679_8_gram0_left := by decide +kernel

def box27679_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram0_run0 0 0 3 4 (126943906612381) true).map Grid.toRows)
def box27679_8_gram0_right : Option (Grid 12) := box27679_8_gram0_rightRows.map Grid.ofRows
theorem box27679_8_gram0_right_eq : splitChild? row27679Orientation.signs box27679_8_gram0_run0 0 0 3 4 (126943906612381) true = box27679_8_gram0_right := by decide +kernel

def box27679_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431))).map Grid.toRows)
def box27679_8_gram1_run0 : Option (Grid 12) := box27679_8_gram1_run0Rows.map Grid.ofRows
theorem box27679_8_gram1_run0_eq : (box27679_8_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431)) = box27679_8_gram1_run0 := by decide +kernel

theorem box27679_8_gram1_run : box27679_8_gram0_left.bind (run row27679Orientation.signs 3 0x549364315431) = box27679_8_gram1_run0 :=
  box27679_8_gram1_run0_eq

def box27679_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram1_run0 0 0 1 7 (-99543973380752) false).map Grid.toRows)
def box27679_8_gram1_left : Option (Grid 12) := box27679_8_gram1_leftRows.map Grid.ofRows
theorem box27679_8_gram1_left_eq : splitChild? row27679Orientation.signs box27679_8_gram1_run0 0 0 1 7 (-99543973380752) false = box27679_8_gram1_left := by decide +kernel

def box27679_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram1_run0 0 0 1 7 (-99543973380752) true).map Grid.toRows)
def box27679_8_gram1_right : Option (Grid 12) := box27679_8_gram1_rightRows.map Grid.ofRows
theorem box27679_8_gram1_right_eq : splitChild? row27679Orientation.signs box27679_8_gram1_run0 0 0 1 7 (-99543973380752) true = box27679_8_gram1_right := by decide +kernel

theorem box27679_8_gram15_run : box27679_8_gram1_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram1_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram1_right

def box27679_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram1_right 0 0 1 7 (-60887503889422) false).map Grid.toRows)
def box27679_8_gram15_left : Option (Grid 12) := box27679_8_gram15_leftRows.map Grid.ofRows
theorem box27679_8_gram15_left_eq : splitChild? row27679Orientation.signs box27679_8_gram1_right 0 0 1 7 (-60887503889422) false = box27679_8_gram15_left := by decide +kernel

def box27679_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram1_right 0 0 1 7 (-60887503889422) true).map Grid.toRows)
def box27679_8_gram15_right : Option (Grid 12) := box27679_8_gram15_rightRows.map Grid.ofRows
theorem box27679_8_gram15_right_eq : splitChild? row27679Orientation.signs box27679_8_gram1_right 0 0 1 7 (-60887503889422) true = box27679_8_gram15_right := by decide +kernel

def box27679_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram0_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_8_gram48_run0 : Option (Grid 12) := box27679_8_gram48_run0Rows.map Grid.ofRows
theorem box27679_8_gram48_run0_eq : (box27679_8_gram0_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_8_gram48_run0 := by decide +kernel

theorem box27679_8_gram48_run : box27679_8_gram0_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_8_gram48_run0 :=
  box27679_8_gram48_run0_eq

def box27679_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram48_run0 0 0 1 7 (-99543973380752) false).map Grid.toRows)
def box27679_8_gram48_left : Option (Grid 12) := box27679_8_gram48_leftRows.map Grid.ofRows
theorem box27679_8_gram48_left_eq : splitChild? row27679Orientation.signs box27679_8_gram48_run0 0 0 1 7 (-99543973380752) false = box27679_8_gram48_left := by decide +kernel

def box27679_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram48_run0 0 0 1 7 (-99543973380752) true).map Grid.toRows)
def box27679_8_gram48_right : Option (Grid 12) := box27679_8_gram48_rightRows.map Grid.ofRows
theorem box27679_8_gram48_right_eq : splitChild? row27679Orientation.signs box27679_8_gram48_run0 0 0 1 7 (-99543973380752) true = box27679_8_gram48_right := by decide +kernel

def box27679_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram48_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_8_gram49_run0 : Option (Grid 12) := box27679_8_gram49_run0Rows.map Grid.ofRows
theorem box27679_8_gram49_run0_eq : (box27679_8_gram48_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_8_gram49_run0 := by decide +kernel

theorem box27679_8_gram49_run : box27679_8_gram48_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_8_gram49_run0 :=
  box27679_8_gram49_run0_eq

def box27679_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram49_run0 0 0 3 4 (167028356456644) false).map Grid.toRows)
def box27679_8_gram49_left : Option (Grid 12) := box27679_8_gram49_leftRows.map Grid.ofRows
theorem box27679_8_gram49_left_eq : splitChild? row27679Orientation.signs box27679_8_gram49_run0 0 0 3 4 (167028356456644) false = box27679_8_gram49_left := by decide +kernel

def box27679_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram49_run0 0 0 3 4 (167028356456644) true).map Grid.toRows)
def box27679_8_gram49_right : Option (Grid 12) := box27679_8_gram49_rightRows.map Grid.ofRows
theorem box27679_8_gram49_right_eq : splitChild? row27679Orientation.signs box27679_8_gram49_run0 0 0 3 4 (167028356456644) true = box27679_8_gram49_right := by decide +kernel

def box27679_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram49_left.bind (run row27679Orientation.signs 3 0xb18491434031))).map Grid.toRows)
def box27679_8_gram50_run0 : Option (Grid 12) := box27679_8_gram50_run0Rows.map Grid.ofRows
theorem box27679_8_gram50_run0_eq : (box27679_8_gram49_left.bind (run row27679Orientation.signs 3 0xb18491434031)) = box27679_8_gram50_run0 := by decide +kernel

theorem box27679_8_gram50_run : box27679_8_gram49_left.bind (run row27679Orientation.signs 3 0xb18491434031) = box27679_8_gram50_run0 :=
  box27679_8_gram50_run0_eq

def box27679_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram50_run0 0 0 1 7 (-138200442872082) false).map Grid.toRows)
def box27679_8_gram50_left : Option (Grid 12) := box27679_8_gram50_leftRows.map Grid.ofRows
theorem box27679_8_gram50_left_eq : splitChild? row27679Orientation.signs box27679_8_gram50_run0 0 0 1 7 (-138200442872082) false = box27679_8_gram50_left := by decide +kernel

def box27679_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram50_run0 0 0 1 7 (-138200442872082) true).map Grid.toRows)
def box27679_8_gram50_right : Option (Grid 12) := box27679_8_gram50_rightRows.map Grid.ofRows
theorem box27679_8_gram50_right_eq : splitChild? row27679Orientation.signs box27679_8_gram50_run0 0 0 1 7 (-138200442872082) true = box27679_8_gram50_right := by decide +kernel

theorem box27679_8_gram52_run : box27679_8_gram50_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram50_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram50_right

def box27679_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram50_right 0 0 3 4 (146986131534512) false).map Grid.toRows)
def box27679_8_gram52_left : Option (Grid 12) := box27679_8_gram52_leftRows.map Grid.ofRows
theorem box27679_8_gram52_left_eq : splitChild? row27679Orientation.signs box27679_8_gram50_right 0 0 3 4 (146986131534512) false = box27679_8_gram52_left := by decide +kernel

def box27679_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram50_right 0 0 3 4 (146986131534512) true).map Grid.toRows)
def box27679_8_gram52_right : Option (Grid 12) := box27679_8_gram52_rightRows.map Grid.ofRows
theorem box27679_8_gram52_right_eq : splitChild? row27679Orientation.signs box27679_8_gram50_right 0 0 3 4 (146986131534512) true = box27679_8_gram52_right := by decide +kernel

def box27679_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram52_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
def box27679_8_gram66_run0 : Option (Grid 12) := box27679_8_gram66_run0Rows.map Grid.ofRows
theorem box27679_8_gram66_run0_eq : (box27679_8_gram52_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_8_gram66_run0 := by decide +kernel

theorem box27679_8_gram66_run : box27679_8_gram52_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_8_gram66_run0 :=
  box27679_8_gram66_run0_eq

def box27679_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram66_run0 0 0 1 7 (-118872208126417) false).map Grid.toRows)
def box27679_8_gram66_left : Option (Grid 12) := box27679_8_gram66_leftRows.map Grid.ofRows
theorem box27679_8_gram66_left_eq : splitChild? row27679Orientation.signs box27679_8_gram66_run0 0 0 1 7 (-118872208126417) false = box27679_8_gram66_left := by decide +kernel

def box27679_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram66_run0 0 0 1 7 (-118872208126417) true).map Grid.toRows)
def box27679_8_gram66_right : Option (Grid 12) := box27679_8_gram66_rightRows.map Grid.ofRows
theorem box27679_8_gram66_right_eq : splitChild? row27679Orientation.signs box27679_8_gram66_run0 0 0 1 7 (-118872208126417) true = box27679_8_gram66_right := by decide +kernel

theorem box27679_8_gram72_run : box27679_8_gram66_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram66_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram66_right

def box27679_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram66_right 0 0 3 4 (157007243995578) false).map Grid.toRows)
def box27679_8_gram72_left : Option (Grid 12) := box27679_8_gram72_leftRows.map Grid.ofRows
theorem box27679_8_gram72_left_eq : splitChild? row27679Orientation.signs box27679_8_gram66_right 0 0 3 4 (157007243995578) false = box27679_8_gram72_left := by decide +kernel

def box27679_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram66_right 0 0 3 4 (157007243995578) true).map Grid.toRows)
def box27679_8_gram72_right : Option (Grid 12) := box27679_8_gram72_rightRows.map Grid.ofRows
theorem box27679_8_gram72_right_eq : splitChild? row27679Orientation.signs box27679_8_gram66_right 0 0 3 4 (157007243995578) true = box27679_8_gram72_right := by decide +kernel

theorem box27679_8_gram98_run : box27679_8_gram48_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram48_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram48_right

def box27679_8_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram48_right 0 0 3 4 (167028356456644) false).map Grid.toRows)
def box27679_8_gram98_left : Option (Grid 12) := box27679_8_gram98_leftRows.map Grid.ofRows
theorem box27679_8_gram98_left_eq : splitChild? row27679Orientation.signs box27679_8_gram48_right 0 0 3 4 (167028356456644) false = box27679_8_gram98_left := by decide +kernel

def box27679_8_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram48_right 0 0 3 4 (167028356456644) true).map Grid.toRows)
def box27679_8_gram98_right : Option (Grid 12) := box27679_8_gram98_rightRows.map Grid.ofRows
theorem box27679_8_gram98_right_eq : splitChild? row27679Orientation.signs box27679_8_gram48_right 0 0 3 4 (167028356456644) true = box27679_8_gram98_right := by decide +kernel

def box27679_8_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram98_left.bind (run row27679Orientation.signs 2 0xb184b083))).map Grid.toRows)
def box27679_8_gram99_run0 : Option (Grid 12) := box27679_8_gram99_run0Rows.map Grid.ofRows
theorem box27679_8_gram99_run0_eq : (box27679_8_gram98_left.bind (run row27679Orientation.signs 2 0xb184b083)) = box27679_8_gram99_run0 := by decide +kernel

theorem box27679_8_gram99_run : box27679_8_gram98_left.bind (run row27679Orientation.signs 2 0xb184b083) = box27679_8_gram99_run0 :=
  box27679_8_gram99_run0_eq

def box27679_8_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_run0 0 0 1 7 (-60887503889422) false).map Grid.toRows)
def box27679_8_gram99_left : Option (Grid 12) := box27679_8_gram99_leftRows.map Grid.ofRows
theorem box27679_8_gram99_left_eq : splitChild? row27679Orientation.signs box27679_8_gram99_run0 0 0 1 7 (-60887503889422) false = box27679_8_gram99_left := by decide +kernel

def box27679_8_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_run0 0 0 1 7 (-60887503889422) true).map Grid.toRows)
def box27679_8_gram99_right : Option (Grid 12) := box27679_8_gram99_rightRows.map Grid.ofRows
theorem box27679_8_gram99_right_eq : splitChild? row27679Orientation.signs box27679_8_gram99_run0 0 0 1 7 (-60887503889422) true = box27679_8_gram99_right := by decide +kernel

theorem box27679_8_gram100_run : box27679_8_gram99_left.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram99_left :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram99_left

def box27679_8_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_left 0 0 3 4 (146986131534512) false).map Grid.toRows)
def box27679_8_gram100_left : Option (Grid 12) := box27679_8_gram100_leftRows.map Grid.ofRows
theorem box27679_8_gram100_left_eq : splitChild? row27679Orientation.signs box27679_8_gram99_left 0 0 3 4 (146986131534512) false = box27679_8_gram100_left := by decide +kernel

def box27679_8_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_left 0 0 3 4 (146986131534512) true).map Grid.toRows)
def box27679_8_gram100_right : Option (Grid 12) := box27679_8_gram100_rightRows.map Grid.ofRows
theorem box27679_8_gram100_right_eq : splitChild? row27679Orientation.signs box27679_8_gram99_left 0 0 3 4 (146986131534512) true = box27679_8_gram100_right := by decide +kernel

def box27679_8_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram100_left.bind (run row27679Orientation.signs 2 0x64315431))).map Grid.toRows)
def box27679_8_gram101_run0 : Option (Grid 12) := box27679_8_gram101_run0Rows.map Grid.ofRows
theorem box27679_8_gram101_run0_eq : (box27679_8_gram100_left.bind (run row27679Orientation.signs 2 0x64315431)) = box27679_8_gram101_run0 := by decide +kernel

theorem box27679_8_gram101_run : box27679_8_gram100_left.bind (run row27679Orientation.signs 2 0x64315431) = box27679_8_gram101_run0 :=
  box27679_8_gram101_run0_eq

def box27679_8_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram101_run0 0 0 1 7 (-80215738635087) false).map Grid.toRows)
def box27679_8_gram101_left : Option (Grid 12) := box27679_8_gram101_leftRows.map Grid.ofRows
theorem box27679_8_gram101_left_eq : splitChild? row27679Orientation.signs box27679_8_gram101_run0 0 0 1 7 (-80215738635087) false = box27679_8_gram101_left := by decide +kernel

def box27679_8_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram101_run0 0 0 1 7 (-80215738635087) true).map Grid.toRows)
def box27679_8_gram101_right : Option (Grid 12) := box27679_8_gram101_rightRows.map Grid.ofRows
theorem box27679_8_gram101_right_eq : splitChild? row27679Orientation.signs box27679_8_gram101_run0 0 0 1 7 (-80215738635087) true = box27679_8_gram101_right := by decide +kernel

def box27679_8_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_8_gram101_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
def box27679_8_gram102_run0 : Option (Grid 12) := box27679_8_gram102_run0Rows.map Grid.ofRows
theorem box27679_8_gram102_run0_eq : (box27679_8_gram101_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_8_gram102_run0 := by decide +kernel

theorem box27679_8_gram102_run : box27679_8_gram101_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_8_gram102_run0 :=
  box27679_8_gram102_run0_eq

def box27679_8_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram102_run0 0 0 3 4 (136965019073446) false).map Grid.toRows)
def box27679_8_gram102_left : Option (Grid 12) := box27679_8_gram102_leftRows.map Grid.ofRows
theorem box27679_8_gram102_left_eq : splitChild? row27679Orientation.signs box27679_8_gram102_run0 0 0 3 4 (136965019073446) false = box27679_8_gram102_left := by decide +kernel

def box27679_8_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram102_run0 0 0 3 4 (136965019073446) true).map Grid.toRows)
def box27679_8_gram102_right : Option (Grid 12) := box27679_8_gram102_rightRows.map Grid.ofRows
theorem box27679_8_gram102_right_eq : splitChild? row27679Orientation.signs box27679_8_gram102_run0 0 0 3 4 (136965019073446) true = box27679_8_gram102_right := by decide +kernel

theorem box27679_8_gram115_run : box27679_8_gram101_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram101_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram101_right

def box27679_8_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram101_right 0 0 3 4 (136965019073446) false).map Grid.toRows)
def box27679_8_gram115_left : Option (Grid 12) := box27679_8_gram115_leftRows.map Grid.ofRows
theorem box27679_8_gram115_left_eq : splitChild? row27679Orientation.signs box27679_8_gram101_right 0 0 3 4 (136965019073446) false = box27679_8_gram115_left := by decide +kernel

def box27679_8_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram101_right 0 0 3 4 (136965019073446) true).map Grid.toRows)
def box27679_8_gram115_right : Option (Grid 12) := box27679_8_gram115_rightRows.map Grid.ofRows
theorem box27679_8_gram115_right_eq : splitChild? row27679Orientation.signs box27679_8_gram101_right 0 0 3 4 (136965019073446) true = box27679_8_gram115_right := by decide +kernel

theorem box27679_8_gram130_run : box27679_8_gram100_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram100_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram100_right

def box27679_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram100_right 0 0 1 7 (-80215738635087) false).map Grid.toRows)
def box27679_8_gram130_left : Option (Grid 12) := box27679_8_gram130_leftRows.map Grid.ofRows
theorem box27679_8_gram130_left_eq : splitChild? row27679Orientation.signs box27679_8_gram100_right 0 0 1 7 (-80215738635087) false = box27679_8_gram130_left := by decide +kernel

def box27679_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram100_right 0 0 1 7 (-80215738635087) true).map Grid.toRows)
def box27679_8_gram130_right : Option (Grid 12) := box27679_8_gram130_rightRows.map Grid.ofRows
theorem box27679_8_gram130_right_eq : splitChild? row27679Orientation.signs box27679_8_gram100_right 0 0 1 7 (-80215738635087) true = box27679_8_gram130_right := by decide +kernel

theorem box27679_8_gram161_run : box27679_8_gram99_right.bind (run row27679Orientation.signs 0 0x0) = box27679_8_gram99_right :=
  run_from_zero row27679Orientation.signs 0 box27679_8_gram99_right

def box27679_8_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_right 0 0 3 4 (146986131534512) false).map Grid.toRows)
def box27679_8_gram161_left : Option (Grid 12) := box27679_8_gram161_leftRows.map Grid.ofRows
theorem box27679_8_gram161_left_eq : splitChild? row27679Orientation.signs box27679_8_gram99_right 0 0 3 4 (146986131534512) false = box27679_8_gram161_left := by decide +kernel

def box27679_8_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_8_gram99_right 0 0 3 4 (146986131534512) true).map Grid.toRows)
def box27679_8_gram161_right : Option (Grid 12) := box27679_8_gram161_rightRows.map Grid.ofRows
theorem box27679_8_gram161_right_eq : splitChild? row27679Orientation.signs box27679_8_gram99_right 0 0 3 4 (146986131534512) true = box27679_8_gram161_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
