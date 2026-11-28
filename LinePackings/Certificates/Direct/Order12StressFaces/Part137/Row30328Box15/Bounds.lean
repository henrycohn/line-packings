module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (206558652440509, 206743370393976)))).map Grid.toRows)
def box30328_15_start : Option (Grid 12) := box30328_15_startRows.map Grid.ofRows
theorem box30328_15_start_eq : (some (angleStart row30328Pattern row30328Cuts (206558652440509, 206743370393976))) = box30328_15_start := by decide +kernel

def box30328_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_15_gram0_run0 : Option (Grid 12) := box30328_15_gram0_run0Rows.map Grid.ofRows
theorem box30328_15_gram0_run0_eq : (box30328_15_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_15_gram0_run0 := by decide +kernel

theorem box30328_15_gram0_run : box30328_15_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_15_gram0_run0 :=
  box30328_15_gram0_run0_eq

def box30328_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_run0 0 0 0 5 (114215972943548) false).map Grid.toRows)
def box30328_15_gram0_left : Option (Grid 12) := box30328_15_gram0_leftRows.map Grid.ofRows
theorem box30328_15_gram0_left_eq : splitChild? row30328Orientation.signs box30328_15_gram0_run0 0 0 0 5 (114215972943548) false = box30328_15_gram0_left := by decide +kernel

def box30328_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_run0 0 0 0 5 (114215972943548) true).map Grid.toRows)
def box30328_15_gram0_right : Option (Grid 12) := box30328_15_gram0_rightRows.map Grid.ofRows
theorem box30328_15_gram0_right_eq : splitChild? row30328Orientation.signs box30328_15_gram0_run0 0 0 0 5 (114215972943548) true = box30328_15_gram0_right := by decide +kernel

theorem box30328_15_gram1_run : box30328_15_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram0_left

def box30328_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_left 0 0 0 7 (114215972943548) false).map Grid.toRows)
def box30328_15_gram1_left : Option (Grid 12) := box30328_15_gram1_leftRows.map Grid.ofRows
theorem box30328_15_gram1_left_eq : splitChild? row30328Orientation.signs box30328_15_gram0_left 0 0 0 7 (114215972943548) false = box30328_15_gram1_left := by decide +kernel

def box30328_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_left 0 0 0 7 (114215972943548) true).map Grid.toRows)
def box30328_15_gram1_right : Option (Grid 12) := box30328_15_gram1_rightRows.map Grid.ofRows
theorem box30328_15_gram1_right_eq : splitChild? row30328Orientation.signs box30328_15_gram0_left 0 0 0 7 (114215972943548) true = box30328_15_gram1_right := by decide +kernel

def box30328_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230))).map Grid.toRows)
def box30328_15_gram55_run0 : Option (Grid 12) := box30328_15_gram55_run0Rows.map Grid.ofRows
theorem box30328_15_gram55_run0_eq : (box30328_15_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230)) = box30328_15_gram55_run0 := by decide +kernel

theorem box30328_15_gram55_run : box30328_15_gram1_right.bind (run row30328Orientation.signs 3 0x72a0a0737230) = box30328_15_gram55_run0 :=
  box30328_15_gram55_run0_eq

def box30328_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram55_run0 0 0 5 7 (-119873094900824) false).map Grid.toRows)
def box30328_15_gram55_left : Option (Grid 12) := box30328_15_gram55_leftRows.map Grid.ofRows
theorem box30328_15_gram55_left_eq : splitChild? row30328Orientation.signs box30328_15_gram55_run0 0 0 5 7 (-119873094900824) false = box30328_15_gram55_left := by decide +kernel

def box30328_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram55_run0 0 0 5 7 (-119873094900824) true).map Grid.toRows)
def box30328_15_gram55_right : Option (Grid 12) := box30328_15_gram55_rightRows.map Grid.ofRows
theorem box30328_15_gram55_right_eq : splitChild? row30328Orientation.signs box30328_15_gram55_run0 0 0 5 7 (-119873094900824) true = box30328_15_gram55_right := by decide +kernel

def box30328_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram55_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_15_gram56_run0 : Option (Grid 12) := box30328_15_gram56_run0Rows.map Grid.ofRows
theorem box30328_15_gram56_run0_eq : (box30328_15_gram55_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672)) = box30328_15_gram56_run0 := by decide +kernel

theorem box30328_15_gram56_run : box30328_15_gram55_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672) = box30328_15_gram56_run0 :=
  box30328_15_gram56_run0_eq

def box30328_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram56_run0 0 0 0 5 (67952274218334) false).map Grid.toRows)
def box30328_15_gram56_left : Option (Grid 12) := box30328_15_gram56_leftRows.map Grid.ofRows
theorem box30328_15_gram56_left_eq : splitChild? row30328Orientation.signs box30328_15_gram56_run0 0 0 0 5 (67952274218334) false = box30328_15_gram56_left := by decide +kernel

def box30328_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram56_run0 0 0 0 5 (67952274218334) true).map Grid.toRows)
def box30328_15_gram56_right : Option (Grid 12) := box30328_15_gram56_rightRows.map Grid.ofRows
theorem box30328_15_gram56_right_eq : splitChild? row30328Orientation.signs box30328_15_gram56_run0 0 0 0 5 (67952274218334) true = box30328_15_gram56_right := by decide +kernel

def box30328_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram56_right.bind (run row30328Orientation.signs 2 0x72a6a672))).map Grid.toRows)
def box30328_15_gram58_run0 : Option (Grid 12) := box30328_15_gram58_run0Rows.map Grid.ofRows
theorem box30328_15_gram58_run0_eq : (box30328_15_gram56_right.bind (run row30328Orientation.signs 2 0x72a6a672)) = box30328_15_gram58_run0 := by decide +kernel

theorem box30328_15_gram58_run : box30328_15_gram56_right.bind (run row30328Orientation.signs 2 0x72a6a672) = box30328_15_gram58_run0 :=
  box30328_15_gram58_run0_eq

def box30328_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram58_run0 0 0 0 7 (160479671668762) false).map Grid.toRows)
def box30328_15_gram58_left : Option (Grid 12) := box30328_15_gram58_leftRows.map Grid.ofRows
theorem box30328_15_gram58_left_eq : splitChild? row30328Orientation.signs box30328_15_gram58_run0 0 0 0 7 (160479671668762) false = box30328_15_gram58_left := by decide +kernel

def box30328_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram58_run0 0 0 0 7 (160479671668762) true).map Grid.toRows)
def box30328_15_gram58_right : Option (Grid 12) := box30328_15_gram58_rightRows.map Grid.ofRows
theorem box30328_15_gram58_right_eq : splitChild? row30328Orientation.signs box30328_15_gram58_run0 0 0 0 7 (160479671668762) true = box30328_15_gram58_right := by decide +kernel

def box30328_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram58_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_15_gram59_run0 : Option (Grid 12) := box30328_15_gram59_run0Rows.map Grid.ofRows
theorem box30328_15_gram59_run0_eq : (box30328_15_gram58_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_15_gram59_run0 := by decide +kernel

theorem box30328_15_gram59_run : box30328_15_gram58_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_15_gram59_run0 :=
  box30328_15_gram59_run0_eq

def box30328_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram59_run0 0 0 5 7 (-163308232647400) false).map Grid.toRows)
def box30328_15_gram59_left : Option (Grid 12) := box30328_15_gram59_leftRows.map Grid.ofRows
theorem box30328_15_gram59_left_eq : splitChild? row30328Orientation.signs box30328_15_gram59_run0 0 0 5 7 (-163308232647400) false = box30328_15_gram59_left := by decide +kernel

def box30328_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram59_run0 0 0 5 7 (-163308232647400) true).map Grid.toRows)
def box30328_15_gram59_right : Option (Grid 12) := box30328_15_gram59_rightRows.map Grid.ofRows
theorem box30328_15_gram59_right_eq : splitChild? row30328Orientation.signs box30328_15_gram59_run0 0 0 5 7 (-163308232647400) true = box30328_15_gram59_right := by decide +kernel

theorem box30328_15_gram102_run : box30328_15_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram0_right

def box30328_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_right 0 0 0 7 (114215972943548) false).map Grid.toRows)
def box30328_15_gram102_left : Option (Grid 12) := box30328_15_gram102_leftRows.map Grid.ofRows
theorem box30328_15_gram102_left_eq : splitChild? row30328Orientation.signs box30328_15_gram0_right 0 0 0 7 (114215972943548) false = box30328_15_gram102_left := by decide +kernel

def box30328_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram0_right 0 0 0 7 (114215972943548) true).map Grid.toRows)
def box30328_15_gram102_right : Option (Grid 12) := box30328_15_gram102_rightRows.map Grid.ofRows
theorem box30328_15_gram102_right_eq : splitChild? row30328Orientation.signs box30328_15_gram0_right 0 0 0 7 (114215972943548) true = box30328_15_gram102_right := by decide +kernel

theorem box30328_15_gram103_run : box30328_15_gram102_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram102_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram102_left

def box30328_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram102_left 0 0 5 7 (-119873094900824) false).map Grid.toRows)
def box30328_15_gram103_left : Option (Grid 12) := box30328_15_gram103_leftRows.map Grid.ofRows
theorem box30328_15_gram103_left_eq : splitChild? row30328Orientation.signs box30328_15_gram102_left 0 0 5 7 (-119873094900824) false = box30328_15_gram103_left := by decide +kernel

def box30328_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram102_left 0 0 5 7 (-119873094900824) true).map Grid.toRows)
def box30328_15_gram103_right : Option (Grid 12) := box30328_15_gram103_rightRows.map Grid.ofRows
theorem box30328_15_gram103_right_eq : splitChild? row30328Orientation.signs box30328_15_gram102_left 0 0 5 7 (-119873094900824) true = box30328_15_gram103_right := by decide +kernel

theorem box30328_15_gram104_run : box30328_15_gram103_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram103_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram103_left

def box30328_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram103_left 0 0 0 5 (160479671668762) false).map Grid.toRows)
def box30328_15_gram104_left : Option (Grid 12) := box30328_15_gram104_leftRows.map Grid.ofRows
theorem box30328_15_gram104_left_eq : splitChild? row30328Orientation.signs box30328_15_gram103_left 0 0 0 5 (160479671668762) false = box30328_15_gram104_left := by decide +kernel

def box30328_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram103_left 0 0 0 5 (160479671668762) true).map Grid.toRows)
def box30328_15_gram104_right : Option (Grid 12) := box30328_15_gram104_rightRows.map Grid.ofRows
theorem box30328_15_gram104_right_eq : splitChild? row30328Orientation.signs box30328_15_gram103_left 0 0 0 5 (160479671668762) true = box30328_15_gram104_right := by decide +kernel

theorem box30328_15_gram105_run : box30328_15_gram104_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram104_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram104_left

def box30328_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram104_left 0 0 0 7 (67952274218334) false).map Grid.toRows)
def box30328_15_gram105_left : Option (Grid 12) := box30328_15_gram105_leftRows.map Grid.ofRows
theorem box30328_15_gram105_left_eq : splitChild? row30328Orientation.signs box30328_15_gram104_left 0 0 0 7 (67952274218334) false = box30328_15_gram105_left := by decide +kernel

def box30328_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram104_left 0 0 0 7 (67952274218334) true).map Grid.toRows)
def box30328_15_gram105_right : Option (Grid 12) := box30328_15_gram105_rightRows.map Grid.ofRows
theorem box30328_15_gram105_right_eq : splitChild? row30328Orientation.signs box30328_15_gram104_left 0 0 0 7 (67952274218334) true = box30328_15_gram105_right := by decide +kernel

theorem box30328_15_gram117_run : box30328_15_gram105_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram105_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram105_right

def box30328_15_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram105_right 0 0 5 7 (-163308232647400) false).map Grid.toRows)
def box30328_15_gram117_left : Option (Grid 12) := box30328_15_gram117_leftRows.map Grid.ofRows
theorem box30328_15_gram117_left_eq : splitChild? row30328Orientation.signs box30328_15_gram105_right 0 0 5 7 (-163308232647400) false = box30328_15_gram117_left := by decide +kernel

def box30328_15_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram105_right 0 0 5 7 (-163308232647400) true).map Grid.toRows)
def box30328_15_gram117_right : Option (Grid 12) := box30328_15_gram117_rightRows.map Grid.ofRows
theorem box30328_15_gram117_right_eq : splitChild? row30328Orientation.signs box30328_15_gram105_right 0 0 5 7 (-163308232647400) true = box30328_15_gram117_right := by decide +kernel

def box30328_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram117_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_15_gram118_run0 : Option (Grid 12) := box30328_15_gram118_run0Rows.map Grid.ofRows
theorem box30328_15_gram118_run0_eq : (box30328_15_gram117_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_15_gram118_run0 := by decide +kernel

theorem box30328_15_gram118_run : box30328_15_gram117_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_15_gram118_run0 :=
  box30328_15_gram118_run0_eq

def box30328_15_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram118_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
def box30328_15_gram118_left : Option (Grid 12) := box30328_15_gram118_leftRows.map Grid.ofRows
theorem box30328_15_gram118_left_eq : splitChild? row30328Orientation.signs box30328_15_gram118_run0 0 0 0 5 (137347822306155) false = box30328_15_gram118_left := by decide +kernel

def box30328_15_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram118_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
def box30328_15_gram118_right : Option (Grid 12) := box30328_15_gram118_rightRows.map Grid.ofRows
theorem box30328_15_gram118_right_eq : splitChild? row30328Orientation.signs box30328_15_gram118_run0 0 0 0 5 (137347822306155) true = box30328_15_gram118_right := by decide +kernel

def box30328_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram118_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150))).map Grid.toRows)
def box30328_15_gram119_run0 : Option (Grid 12) := box30328_15_gram119_run0Rows.map Grid.ofRows
theorem box30328_15_gram119_run0_eq : (box30328_15_gram118_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150)) = box30328_15_gram119_run0 := by decide +kernel

theorem box30328_15_gram119_run : box30328_15_gram118_left.bind (run row30328Orientation.signs 4 0x3120b052a0512150) = box30328_15_gram119_run0 :=
  box30328_15_gram119_run0_eq

def box30328_15_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram119_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
def box30328_15_gram119_left : Option (Grid 12) := box30328_15_gram119_leftRows.map Grid.ofRows
theorem box30328_15_gram119_left_eq : splitChild? row30328Orientation.signs box30328_15_gram119_run0 0 0 0 7 (91084123580941) false = box30328_15_gram119_left := by decide +kernel

def box30328_15_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram119_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
def box30328_15_gram119_right : Option (Grid 12) := box30328_15_gram119_rightRows.map Grid.ofRows
theorem box30328_15_gram119_right_eq : splitChild? row30328Orientation.signs box30328_15_gram119_run0 0 0 0 7 (91084123580941) true = box30328_15_gram119_right := by decide +kernel

theorem box30328_15_gram196_run : box30328_15_gram104_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram104_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram104_right

def box30328_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram104_right 0 0 0 7 (67952274218334) false).map Grid.toRows)
def box30328_15_gram196_left : Option (Grid 12) := box30328_15_gram196_leftRows.map Grid.ofRows
theorem box30328_15_gram196_left_eq : splitChild? row30328Orientation.signs box30328_15_gram104_right 0 0 0 7 (67952274218334) false = box30328_15_gram196_left := by decide +kernel

def box30328_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram104_right 0 0 0 7 (67952274218334) true).map Grid.toRows)
def box30328_15_gram196_right : Option (Grid 12) := box30328_15_gram196_rightRows.map Grid.ofRows
theorem box30328_15_gram196_right_eq : splitChild? row30328Orientation.signs box30328_15_gram104_right 0 0 0 7 (67952274218334) true = box30328_15_gram196_right := by decide +kernel

theorem box30328_15_gram197_run : box30328_15_gram196_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram196_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram196_left

def box30328_15_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram196_left 0 0 5 7 (-163308232647400) false).map Grid.toRows)
def box30328_15_gram197_left : Option (Grid 12) := box30328_15_gram197_leftRows.map Grid.ofRows
theorem box30328_15_gram197_left_eq : splitChild? row30328Orientation.signs box30328_15_gram196_left 0 0 5 7 (-163308232647400) false = box30328_15_gram197_left := by decide +kernel

def box30328_15_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram196_left 0 0 5 7 (-163308232647400) true).map Grid.toRows)
def box30328_15_gram197_right : Option (Grid 12) := box30328_15_gram197_rightRows.map Grid.ofRows
theorem box30328_15_gram197_right_eq : splitChild? row30328Orientation.signs box30328_15_gram196_left 0 0 5 7 (-163308232647400) true = box30328_15_gram197_right := by decide +kernel

def box30328_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram196_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_15_gram232_run0 : Option (Grid 12) := box30328_15_gram232_run0Rows.map Grid.ofRows
theorem box30328_15_gram232_run0_eq : (box30328_15_gram196_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_15_gram232_run0 := by decide +kernel

theorem box30328_15_gram232_run : box30328_15_gram196_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_15_gram232_run0 :=
  box30328_15_gram232_run0_eq

def box30328_15_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_run0 0 0 5 7 (-163308232647400) false).map Grid.toRows)
def box30328_15_gram232_left : Option (Grid 12) := box30328_15_gram232_leftRows.map Grid.ofRows
theorem box30328_15_gram232_left_eq : splitChild? row30328Orientation.signs box30328_15_gram232_run0 0 0 5 7 (-163308232647400) false = box30328_15_gram232_left := by decide +kernel

def box30328_15_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_run0 0 0 5 7 (-163308232647400) true).map Grid.toRows)
def box30328_15_gram232_right : Option (Grid 12) := box30328_15_gram232_rightRows.map Grid.ofRows
theorem box30328_15_gram232_right_eq : splitChild? row30328Orientation.signs box30328_15_gram232_run0 0 0 5 7 (-163308232647400) true = box30328_15_gram232_right := by decide +kernel

theorem box30328_15_gram252_run : box30328_15_gram232_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram232_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram232_right

def box30328_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_right 0 0 0 5 (183611521031369) false).map Grid.toRows)
def box30328_15_gram252_left : Option (Grid 12) := box30328_15_gram252_leftRows.map Grid.ofRows
theorem box30328_15_gram252_left_eq : splitChild? row30328Orientation.signs box30328_15_gram232_right 0 0 0 5 (183611521031369) false = box30328_15_gram252_left := by decide +kernel

def box30328_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram232_right 0 0 0 5 (183611521031369) true).map Grid.toRows)
def box30328_15_gram252_right : Option (Grid 12) := box30328_15_gram252_rightRows.map Grid.ofRows
theorem box30328_15_gram252_right_eq : splitChild? row30328Orientation.signs box30328_15_gram232_right 0 0 0 5 (183611521031369) true = box30328_15_gram252_right := by decide +kernel

def box30328_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram252_right.bind (run row30328Orientation.signs 3 0x71a5a1522150))).map Grid.toRows)
def box30328_15_gram274_run0 : Option (Grid 12) := box30328_15_gram274_run0Rows.map Grid.ofRows
theorem box30328_15_gram274_run0_eq : (box30328_15_gram252_right.bind (run row30328Orientation.signs 3 0x71a5a1522150)) = box30328_15_gram274_run0 := by decide +kernel

theorem box30328_15_gram274_run : box30328_15_gram252_right.bind (run row30328Orientation.signs 3 0x71a5a1522150) = box30328_15_gram274_run0 :=
  box30328_15_gram274_run0_eq

def box30328_15_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram274_run0 0 0 0 7 (91084123580941) false).map Grid.toRows)
def box30328_15_gram274_left : Option (Grid 12) := box30328_15_gram274_leftRows.map Grid.ofRows
theorem box30328_15_gram274_left_eq : splitChild? row30328Orientation.signs box30328_15_gram274_run0 0 0 0 7 (91084123580941) false = box30328_15_gram274_left := by decide +kernel

def box30328_15_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram274_run0 0 0 0 7 (91084123580941) true).map Grid.toRows)
def box30328_15_gram274_right : Option (Grid 12) := box30328_15_gram274_rightRows.map Grid.ofRows
theorem box30328_15_gram274_right_eq : splitChild? row30328Orientation.signs box30328_15_gram274_run0 0 0 0 7 (91084123580941) true = box30328_15_gram274_right := by decide +kernel

def box30328_15_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230))).map Grid.toRows)
def box30328_15_gram326_run0 : Option (Grid 12) := box30328_15_gram326_run0Rows.map Grid.ofRows
theorem box30328_15_gram326_run0_eq : (box30328_15_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230)) = box30328_15_gram326_run0 := by decide +kernel

theorem box30328_15_gram326_run : box30328_15_gram102_right.bind (run row30328Orientation.signs 3 0x72a0a0737230) = box30328_15_gram326_run0 :=
  box30328_15_gram326_run0_eq

def box30328_15_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram326_run0 0 0 5 7 (-119873094900824) false).map Grid.toRows)
def box30328_15_gram326_left : Option (Grid 12) := box30328_15_gram326_leftRows.map Grid.ofRows
theorem box30328_15_gram326_left_eq : splitChild? row30328Orientation.signs box30328_15_gram326_run0 0 0 5 7 (-119873094900824) false = box30328_15_gram326_left := by decide +kernel

def box30328_15_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram326_run0 0 0 5 7 (-119873094900824) true).map Grid.toRows)
def box30328_15_gram326_right : Option (Grid 12) := box30328_15_gram326_rightRows.map Grid.ofRows
theorem box30328_15_gram326_right_eq : splitChild? row30328Orientation.signs box30328_15_gram326_run0 0 0 5 7 (-119873094900824) true = box30328_15_gram326_right := by decide +kernel

def box30328_15_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram326_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672))).map Grid.toRows)
def box30328_15_gram327_run0 : Option (Grid 12) := box30328_15_gram327_run0Rows.map Grid.ofRows
theorem box30328_15_gram327_run0_eq : (box30328_15_gram326_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672)) = box30328_15_gram327_run0 := by decide +kernel

theorem box30328_15_gram327_run : box30328_15_gram326_left.bind (run row30328Orientation.signs 12 0x72a6a67272a6a67272a6a67272a6a67272a6a67272a6a672) = box30328_15_gram327_run0 :=
  box30328_15_gram327_run0_eq

def box30328_15_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_run0 0 0 0 5 (160479671668762) false).map Grid.toRows)
def box30328_15_gram327_left : Option (Grid 12) := box30328_15_gram327_leftRows.map Grid.ofRows
theorem box30328_15_gram327_left_eq : splitChild? row30328Orientation.signs box30328_15_gram327_run0 0 0 0 5 (160479671668762) false = box30328_15_gram327_left := by decide +kernel

def box30328_15_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_run0 0 0 0 5 (160479671668762) true).map Grid.toRows)
def box30328_15_gram327_right : Option (Grid 12) := box30328_15_gram327_rightRows.map Grid.ofRows
theorem box30328_15_gram327_right_eq : splitChild? row30328Orientation.signs box30328_15_gram327_run0 0 0 0 5 (160479671668762) true = box30328_15_gram327_right := by decide +kernel

theorem box30328_15_gram328_run : box30328_15_gram327_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram327_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram327_left

def box30328_15_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_left 0 0 0 7 (160479671668762) false).map Grid.toRows)
def box30328_15_gram328_left : Option (Grid 12) := box30328_15_gram328_leftRows.map Grid.ofRows
theorem box30328_15_gram328_left_eq : splitChild? row30328Orientation.signs box30328_15_gram327_left 0 0 0 7 (160479671668762) false = box30328_15_gram328_left := by decide +kernel

def box30328_15_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram327_left 0 0 0 7 (160479671668762) true).map Grid.toRows)
def box30328_15_gram328_right : Option (Grid 12) := box30328_15_gram328_rightRows.map Grid.ofRows
theorem box30328_15_gram328_right_eq : splitChild? row30328Orientation.signs box30328_15_gram327_left 0 0 0 7 (160479671668762) true = box30328_15_gram328_right := by decide +kernel

def box30328_15_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram328_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_15_gram329_run0 : Option (Grid 12) := box30328_15_gram329_run0Rows.map Grid.ofRows
theorem box30328_15_gram329_run0_eq : (box30328_15_gram328_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_15_gram329_run0 := by decide +kernel

theorem box30328_15_gram329_run : box30328_15_gram328_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_15_gram329_run0 :=
  box30328_15_gram329_run0_eq

def box30328_15_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram329_run0 0 0 5 7 (-163308232647400) false).map Grid.toRows)
def box30328_15_gram329_left : Option (Grid 12) := box30328_15_gram329_leftRows.map Grid.ofRows
theorem box30328_15_gram329_left_eq : splitChild? row30328Orientation.signs box30328_15_gram329_run0 0 0 5 7 (-163308232647400) false = box30328_15_gram329_left := by decide +kernel

def box30328_15_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram329_run0 0 0 5 7 (-163308232647400) true).map Grid.toRows)
def box30328_15_gram329_right : Option (Grid 12) := box30328_15_gram329_rightRows.map Grid.ofRows
theorem box30328_15_gram329_right_eq : splitChild? row30328Orientation.signs box30328_15_gram329_run0 0 0 5 7 (-163308232647400) true = box30328_15_gram329_right := by decide +kernel

def box30328_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram329_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_15_gram347_run0 : Option (Grid 12) := box30328_15_gram347_run0Rows.map Grid.ofRows
theorem box30328_15_gram347_run0_eq : (box30328_15_gram329_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_15_gram347_run0 := by decide +kernel

theorem box30328_15_gram347_run : box30328_15_gram329_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_15_gram347_run0 :=
  box30328_15_gram347_run0_eq

def box30328_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_run0 0 0 0 5 (137347822306155) false).map Grid.toRows)
def box30328_15_gram347_left : Option (Grid 12) := box30328_15_gram347_leftRows.map Grid.ofRows
theorem box30328_15_gram347_left_eq : splitChild? row30328Orientation.signs box30328_15_gram347_run0 0 0 0 5 (137347822306155) false = box30328_15_gram347_left := by decide +kernel

def box30328_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram347_run0 0 0 0 5 (137347822306155) true).map Grid.toRows)
def box30328_15_gram347_right : Option (Grid 12) := box30328_15_gram347_rightRows.map Grid.ofRows
theorem box30328_15_gram347_right_eq : splitChild? row30328Orientation.signs box30328_15_gram347_run0 0 0 0 5 (137347822306155) true = box30328_15_gram347_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
