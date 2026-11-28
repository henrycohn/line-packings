module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (205265626766245, 205450344719711)))).map Grid.toRows)
def box30328_8_start : Option (Grid 12) := box30328_8_startRows.map Grid.ofRows
theorem box30328_8_start_eq : (some (angleStart row30328Pattern row30328Cuts (205265626766245, 205450344719711))) = box30328_8_start := by decide +kernel

def box30328_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_start.bind (run row30328Orientation.signs 1 0x6320))).map Grid.toRows)
def box30328_8_gram0_run0 : Option (Grid 12) := box30328_8_gram0_run0Rows.map Grid.ofRows
theorem box30328_8_gram0_run0_eq : (box30328_8_start.bind (run row30328Orientation.signs 1 0x6320)) = box30328_8_gram0_run0 := by decide +kernel

theorem box30328_8_gram0_run : box30328_8_start.bind (run row30328Orientation.signs 1 0x6320) = box30328_8_gram0_run0 :=
  box30328_8_gram0_run0_eq

def box30328_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram0_run0 0 0 0 5 (111677642323810) false).map Grid.toRows)
def box30328_8_gram0_left : Option (Grid 12) := box30328_8_gram0_leftRows.map Grid.ofRows
theorem box30328_8_gram0_left_eq : splitChild? row30328Orientation.signs box30328_8_gram0_run0 0 0 0 5 (111677642323810) false = box30328_8_gram0_left := by decide +kernel

def box30328_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram0_run0 0 0 0 5 (111677642323810) true).map Grid.toRows)
def box30328_8_gram0_right : Option (Grid 12) := box30328_8_gram0_rightRows.map Grid.ofRows
theorem box30328_8_gram0_right_eq : splitChild? row30328Orientation.signs box30328_8_gram0_run0 0 0 0 5 (111677642323810) true = box30328_8_gram0_right := by decide +kernel

def box30328_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
def box30328_8_gram1_run0 : Option (Grid 12) := box30328_8_gram1_run0Rows.map Grid.ofRows
theorem box30328_8_gram1_run0_eq : (box30328_8_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_8_gram1_run0 := by decide +kernel

theorem box30328_8_gram1_run : box30328_8_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_8_gram1_run0 :=
  box30328_8_gram1_run0_eq

def box30328_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram1_run0 0 0 0 7 (111677642323810) false).map Grid.toRows)
def box30328_8_gram1_left : Option (Grid 12) := box30328_8_gram1_leftRows.map Grid.ofRows
theorem box30328_8_gram1_left_eq : splitChild? row30328Orientation.signs box30328_8_gram1_run0 0 0 0 7 (111677642323810) false = box30328_8_gram1_left := by decide +kernel

def box30328_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram1_run0 0 0 0 7 (111677642323810) true).map Grid.toRows)
def box30328_8_gram1_right : Option (Grid 12) := box30328_8_gram1_rightRows.map Grid.ofRows
theorem box30328_8_gram1_right_eq : splitChild? row30328Orientation.signs box30328_8_gram1_run0 0 0 0 7 (111677642323810) true = box30328_8_gram1_right := by decide +kernel

def box30328_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_8_gram80_run0 : Option (Grid 12) := box30328_8_gram80_run0Rows.map Grid.ofRows
theorem box30328_8_gram80_run0_eq : (box30328_8_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_8_gram80_run0 := by decide +kernel

theorem box30328_8_gram80_run : box30328_8_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_8_gram80_run0 :=
  box30328_8_gram80_run0_eq

def box30328_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram80_run0 0 0 0 7 (111677642323810) false).map Grid.toRows)
def box30328_8_gram80_left : Option (Grid 12) := box30328_8_gram80_leftRows.map Grid.ofRows
theorem box30328_8_gram80_left_eq : splitChild? row30328Orientation.signs box30328_8_gram80_run0 0 0 0 7 (111677642323810) false = box30328_8_gram80_left := by decide +kernel

def box30328_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram80_run0 0 0 0 7 (111677642323810) true).map Grid.toRows)
def box30328_8_gram80_right : Option (Grid 12) := box30328_8_gram80_rightRows.map Grid.ofRows
theorem box30328_8_gram80_right_eq : splitChild? row30328Orientation.signs box30328_8_gram80_run0 0 0 0 7 (111677642323810) true = box30328_8_gram80_right := by decide +kernel

theorem box30328_8_gram81_run : box30328_8_gram80_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram80_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram80_left

def box30328_8_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram80_left 0 0 5 7 (-115623976489496) false).map Grid.toRows)
def box30328_8_gram81_left : Option (Grid 12) := box30328_8_gram81_leftRows.map Grid.ofRows
theorem box30328_8_gram81_left_eq : splitChild? row30328Orientation.signs box30328_8_gram80_left 0 0 5 7 (-115623976489496) false = box30328_8_gram81_left := by decide +kernel

def box30328_8_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram80_left 0 0 5 7 (-115623976489496) true).map Grid.toRows)
def box30328_8_gram81_right : Option (Grid 12) := box30328_8_gram81_rightRows.map Grid.ofRows
theorem box30328_8_gram81_right_eq : splitChild? row30328Orientation.signs box30328_8_gram80_left 0 0 5 7 (-115623976489496) true = box30328_8_gram81_right := by decide +kernel

theorem box30328_8_gram82_run : box30328_8_gram81_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram81_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram81_left

def box30328_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram81_left 0 0 0 5 (158563993521760) false).map Grid.toRows)
def box30328_8_gram82_left : Option (Grid 12) := box30328_8_gram82_leftRows.map Grid.ofRows
theorem box30328_8_gram82_left_eq : splitChild? row30328Orientation.signs box30328_8_gram81_left 0 0 0 5 (158563993521760) false = box30328_8_gram82_left := by decide +kernel

def box30328_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram81_left 0 0 0 5 (158563993521760) true).map Grid.toRows)
def box30328_8_gram82_right : Option (Grid 12) := box30328_8_gram82_rightRows.map Grid.ofRows
theorem box30328_8_gram82_right_eq : splitChild? row30328Orientation.signs box30328_8_gram81_left 0 0 0 5 (158563993521760) true = box30328_8_gram82_right := by decide +kernel

def box30328_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram82_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_8_gram83_run0 : Option (Grid 12) := box30328_8_gram83_run0Rows.map Grid.ofRows
theorem box30328_8_gram83_run0_eq : (box30328_8_gram82_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_8_gram83_run0 := by decide +kernel

theorem box30328_8_gram83_run : box30328_8_gram82_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_8_gram83_run0 :=
  box30328_8_gram83_run0_eq

def box30328_8_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_run0 0 0 0 7 (64791291125860) false).map Grid.toRows)
def box30328_8_gram83_left : Option (Grid 12) := box30328_8_gram83_leftRows.map Grid.ofRows
theorem box30328_8_gram83_left_eq : splitChild? row30328Orientation.signs box30328_8_gram83_run0 0 0 0 7 (64791291125860) false = box30328_8_gram83_left := by decide +kernel

def box30328_8_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_run0 0 0 0 7 (64791291125860) true).map Grid.toRows)
def box30328_8_gram83_right : Option (Grid 12) := box30328_8_gram83_rightRows.map Grid.ofRows
theorem box30328_8_gram83_right_eq : splitChild? row30328Orientation.signs box30328_8_gram83_run0 0 0 0 7 (64791291125860) true = box30328_8_gram83_right := by decide +kernel

theorem box30328_8_gram93_run : box30328_8_gram83_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram83_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram83_right

def box30328_8_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_right 0 0 5 7 (-160537160604604) false).map Grid.toRows)
def box30328_8_gram93_left : Option (Grid 12) := box30328_8_gram93_leftRows.map Grid.ofRows
theorem box30328_8_gram93_left_eq : splitChild? row30328Orientation.signs box30328_8_gram83_right 0 0 5 7 (-160537160604604) false = box30328_8_gram93_left := by decide +kernel

def box30328_8_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram83_right 0 0 5 7 (-160537160604604) true).map Grid.toRows)
def box30328_8_gram93_right : Option (Grid 12) := box30328_8_gram93_rightRows.map Grid.ofRows
theorem box30328_8_gram93_right_eq : splitChild? row30328Orientation.signs box30328_8_gram83_right 0 0 5 7 (-160537160604604) true = box30328_8_gram93_right := by decide +kernel

def box30328_8_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram93_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_8_gram94_run0 : Option (Grid 12) := box30328_8_gram94_run0Rows.map Grid.ofRows
theorem box30328_8_gram94_run0_eq : (box30328_8_gram93_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_8_gram94_run0 := by decide +kernel

theorem box30328_8_gram94_run : box30328_8_gram93_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_8_gram94_run0 :=
  box30328_8_gram94_run0_eq

def box30328_8_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram94_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
def box30328_8_gram94_left : Option (Grid 12) := box30328_8_gram94_leftRows.map Grid.ofRows
theorem box30328_8_gram94_left_eq : splitChild? row30328Orientation.signs box30328_8_gram94_run0 0 0 0 5 (135120817922785) false = box30328_8_gram94_left := by decide +kernel

def box30328_8_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram94_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
def box30328_8_gram94_right : Option (Grid 12) := box30328_8_gram94_rightRows.map Grid.ofRows
theorem box30328_8_gram94_right_eq : splitChild? row30328Orientation.signs box30328_8_gram94_run0 0 0 0 5 (135120817922785) true = box30328_8_gram94_right := by decide +kernel

theorem box30328_8_gram142_run : box30328_8_gram82_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram82_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram82_right

def box30328_8_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram82_right 0 0 0 7 (64791291125860) false).map Grid.toRows)
def box30328_8_gram142_left : Option (Grid 12) := box30328_8_gram142_leftRows.map Grid.ofRows
theorem box30328_8_gram142_left_eq : splitChild? row30328Orientation.signs box30328_8_gram82_right 0 0 0 7 (64791291125860) false = box30328_8_gram142_left := by decide +kernel

def box30328_8_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram82_right 0 0 0 7 (64791291125860) true).map Grid.toRows)
def box30328_8_gram142_right : Option (Grid 12) := box30328_8_gram142_rightRows.map Grid.ofRows
theorem box30328_8_gram142_right_eq : splitChild? row30328Orientation.signs box30328_8_gram82_right 0 0 0 7 (64791291125860) true = box30328_8_gram142_right := by decide +kernel

def box30328_8_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram142_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_8_gram172_run0 : Option (Grid 12) := box30328_8_gram172_run0Rows.map Grid.ofRows
theorem box30328_8_gram172_run0_eq : (box30328_8_gram142_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_8_gram172_run0 := by decide +kernel

theorem box30328_8_gram172_run : box30328_8_gram142_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_8_gram172_run0 :=
  box30328_8_gram172_run0_eq

def box30328_8_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram172_run0 0 0 5 7 (-160537160604604) false).map Grid.toRows)
def box30328_8_gram172_left : Option (Grid 12) := box30328_8_gram172_leftRows.map Grid.ofRows
theorem box30328_8_gram172_left_eq : splitChild? row30328Orientation.signs box30328_8_gram172_run0 0 0 5 7 (-160537160604604) false = box30328_8_gram172_left := by decide +kernel

def box30328_8_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram172_run0 0 0 5 7 (-160537160604604) true).map Grid.toRows)
def box30328_8_gram172_right : Option (Grid 12) := box30328_8_gram172_rightRows.map Grid.ofRows
theorem box30328_8_gram172_right_eq : splitChild? row30328Orientation.signs box30328_8_gram172_run0 0 0 5 7 (-160537160604604) true = box30328_8_gram172_right := by decide +kernel

theorem box30328_8_gram192_run : box30328_8_gram172_right.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram172_right :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram172_right

def box30328_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram172_right 0 0 0 5 (182007169120735) false).map Grid.toRows)
def box30328_8_gram192_left : Option (Grid 12) := box30328_8_gram192_leftRows.map Grid.ofRows
theorem box30328_8_gram192_left_eq : splitChild? row30328Orientation.signs box30328_8_gram172_right 0 0 0 5 (182007169120735) false = box30328_8_gram192_left := by decide +kernel

def box30328_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram172_right 0 0 0 5 (182007169120735) true).map Grid.toRows)
def box30328_8_gram192_right : Option (Grid 12) := box30328_8_gram192_rightRows.map Grid.ofRows
theorem box30328_8_gram192_right_eq : splitChild? row30328Orientation.signs box30328_8_gram172_right 0 0 0 5 (182007169120735) true = box30328_8_gram192_right := by decide +kernel

def box30328_8_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_8_gram244_run0 : Option (Grid 12) := box30328_8_gram244_run0Rows.map Grid.ofRows
theorem box30328_8_gram244_run0_eq : (box30328_8_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_8_gram244_run0 := by decide +kernel

theorem box30328_8_gram244_run : box30328_8_gram80_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_8_gram244_run0 :=
  box30328_8_gram244_run0_eq

def box30328_8_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram244_run0 0 0 5 7 (-115623976489496) false).map Grid.toRows)
def box30328_8_gram244_left : Option (Grid 12) := box30328_8_gram244_leftRows.map Grid.ofRows
theorem box30328_8_gram244_left_eq : splitChild? row30328Orientation.signs box30328_8_gram244_run0 0 0 5 7 (-115623976489496) false = box30328_8_gram244_left := by decide +kernel

def box30328_8_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram244_run0 0 0 5 7 (-115623976489496) true).map Grid.toRows)
def box30328_8_gram244_right : Option (Grid 12) := box30328_8_gram244_rightRows.map Grid.ofRows
theorem box30328_8_gram244_right_eq : splitChild? row30328Orientation.signs box30328_8_gram244_run0 0 0 5 7 (-115623976489496) true = box30328_8_gram244_right := by decide +kernel

def box30328_8_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram244_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_8_gram245_run0 : Option (Grid 12) := box30328_8_gram245_run0Rows.map Grid.ofRows
theorem box30328_8_gram245_run0_eq : (box30328_8_gram244_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_8_gram245_run0 := by decide +kernel

theorem box30328_8_gram245_run : box30328_8_gram244_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_8_gram245_run0 :=
  box30328_8_gram245_run0_eq

def box30328_8_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram245_run0 0 0 0 5 (158563993521760) false).map Grid.toRows)
def box30328_8_gram245_left : Option (Grid 12) := box30328_8_gram245_leftRows.map Grid.ofRows
theorem box30328_8_gram245_left_eq : splitChild? row30328Orientation.signs box30328_8_gram245_run0 0 0 0 5 (158563993521760) false = box30328_8_gram245_left := by decide +kernel

def box30328_8_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram245_run0 0 0 0 5 (158563993521760) true).map Grid.toRows)
def box30328_8_gram245_right : Option (Grid 12) := box30328_8_gram245_rightRows.map Grid.ofRows
theorem box30328_8_gram245_right_eq : splitChild? row30328Orientation.signs box30328_8_gram245_run0 0 0 0 5 (158563993521760) true = box30328_8_gram245_right := by decide +kernel

theorem box30328_8_gram246_run : box30328_8_gram245_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram245_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram245_left

def box30328_8_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram245_left 0 0 0 7 (158563993521760) false).map Grid.toRows)
def box30328_8_gram246_left : Option (Grid 12) := box30328_8_gram246_leftRows.map Grid.ofRows
theorem box30328_8_gram246_left_eq : splitChild? row30328Orientation.signs box30328_8_gram245_left 0 0 0 7 (158563993521760) false = box30328_8_gram246_left := by decide +kernel

def box30328_8_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram245_left 0 0 0 7 (158563993521760) true).map Grid.toRows)
def box30328_8_gram246_right : Option (Grid 12) := box30328_8_gram246_rightRows.map Grid.ofRows
theorem box30328_8_gram246_right_eq : splitChild? row30328Orientation.signs box30328_8_gram245_left 0 0 0 7 (158563993521760) true = box30328_8_gram246_right := by decide +kernel

def box30328_8_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram246_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_8_gram247_run0 : Option (Grid 12) := box30328_8_gram247_run0Rows.map Grid.ofRows
theorem box30328_8_gram247_run0_eq : (box30328_8_gram246_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_8_gram247_run0 := by decide +kernel

theorem box30328_8_gram247_run : box30328_8_gram246_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_8_gram247_run0 :=
  box30328_8_gram247_run0_eq

def box30328_8_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram247_run0 0 0 5 7 (-160537160604604) false).map Grid.toRows)
def box30328_8_gram247_left : Option (Grid 12) := box30328_8_gram247_leftRows.map Grid.ofRows
theorem box30328_8_gram247_left_eq : splitChild? row30328Orientation.signs box30328_8_gram247_run0 0 0 5 7 (-160537160604604) false = box30328_8_gram247_left := by decide +kernel

def box30328_8_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram247_run0 0 0 5 7 (-160537160604604) true).map Grid.toRows)
def box30328_8_gram247_right : Option (Grid 12) := box30328_8_gram247_rightRows.map Grid.ofRows
theorem box30328_8_gram247_right_eq : splitChild? row30328Orientation.signs box30328_8_gram247_run0 0 0 5 7 (-160537160604604) true = box30328_8_gram247_right := by decide +kernel

def box30328_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram247_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_8_gram263_run0 : Option (Grid 12) := box30328_8_gram263_run0Rows.map Grid.ofRows
theorem box30328_8_gram263_run0_eq : (box30328_8_gram247_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_8_gram263_run0 := by decide +kernel

theorem box30328_8_gram263_run : box30328_8_gram247_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_8_gram263_run0 :=
  box30328_8_gram263_run0_eq

def box30328_8_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram263_run0 0 0 0 5 (135120817922785) false).map Grid.toRows)
def box30328_8_gram263_left : Option (Grid 12) := box30328_8_gram263_leftRows.map Grid.ofRows
theorem box30328_8_gram263_left_eq : splitChild? row30328Orientation.signs box30328_8_gram263_run0 0 0 0 5 (135120817922785) false = box30328_8_gram263_left := by decide +kernel

def box30328_8_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram263_run0 0 0 0 5 (135120817922785) true).map Grid.toRows)
def box30328_8_gram263_right : Option (Grid 12) := box30328_8_gram263_rightRows.map Grid.ofRows
theorem box30328_8_gram263_right_eq : splitChild? row30328Orientation.signs box30328_8_gram263_run0 0 0 0 5 (135120817922785) true = box30328_8_gram263_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
