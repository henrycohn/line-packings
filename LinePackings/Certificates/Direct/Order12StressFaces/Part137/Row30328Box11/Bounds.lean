module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (205819780626643, 206004498580110)))).map Grid.toRows)
def box30328_11_start : Option (Grid 12) := box30328_11_startRows.map Grid.ofRows
theorem box30328_11_start_eq : (some (angleStart row30328Pattern row30328Cuts (205819780626643, 206004498580110))) = box30328_11_start := by decide +kernel

theorem box30328_11_gram0_run : box30328_11_start.bind (run row30328Orientation.signs 0 0x0) = box30328_11_start :=
  run_from_zero row30328Orientation.signs 0 box30328_11_start

def box30328_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_start 0 0 0 5 (112764043649813) false).map Grid.toRows)
def box30328_11_gram0_left : Option (Grid 12) := box30328_11_gram0_leftRows.map Grid.ofRows
theorem box30328_11_gram0_left_eq : splitChild? row30328Orientation.signs box30328_11_start 0 0 0 5 (112764043649813) false = box30328_11_gram0_left := by decide +kernel

def box30328_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_start 0 0 0 5 (112764043649813) true).map Grid.toRows)
def box30328_11_gram0_right : Option (Grid 12) := box30328_11_gram0_rightRows.map Grid.ofRows
theorem box30328_11_gram0_right_eq : splitChild? row30328Orientation.signs box30328_11_start 0 0 0 5 (112764043649813) true = box30328_11_gram0_right := by decide +kernel

def box30328_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
def box30328_11_gram1_run0 : Option (Grid 12) := box30328_11_gram1_run0Rows.map Grid.ofRows
theorem box30328_11_gram1_run0_eq : (box30328_11_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_11_gram1_run0 := by decide +kernel

theorem box30328_11_gram1_run : box30328_11_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_11_gram1_run0 :=
  box30328_11_gram1_run0_eq

def box30328_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram1_run0 0 0 0 7 (112764043649813) false).map Grid.toRows)
def box30328_11_gram1_left : Option (Grid 12) := box30328_11_gram1_leftRows.map Grid.ofRows
theorem box30328_11_gram1_left_eq : splitChild? row30328Orientation.signs box30328_11_gram1_run0 0 0 0 7 (112764043649813) false = box30328_11_gram1_left := by decide +kernel

def box30328_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram1_run0 0 0 0 7 (112764043649813) true).map Grid.toRows)
def box30328_11_gram1_right : Option (Grid 12) := box30328_11_gram1_rightRows.map Grid.ofRows
theorem box30328_11_gram1_right_eq : splitChild? row30328Orientation.signs box30328_11_gram1_run0 0 0 0 7 (112764043649813) true = box30328_11_gram1_right := by decide +kernel

def box30328_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_11_gram45_run0 : Option (Grid 12) := box30328_11_gram45_run0Rows.map Grid.ofRows
theorem box30328_11_gram45_run0_eq : (box30328_11_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_11_gram45_run0 := by decide +kernel

theorem box30328_11_gram45_run : box30328_11_gram1_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_11_gram45_run0 :=
  box30328_11_gram45_run0_eq

def box30328_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram45_run0 0 0 5 7 (-117402820266668) false).map Grid.toRows)
def box30328_11_gram45_left : Option (Grid 12) := box30328_11_gram45_leftRows.map Grid.ofRows
theorem box30328_11_gram45_left_eq : splitChild? row30328Orientation.signs box30328_11_gram45_run0 0 0 5 7 (-117402820266668) false = box30328_11_gram45_left := by decide +kernel

def box30328_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram45_run0 0 0 5 7 (-117402820266668) true).map Grid.toRows)
def box30328_11_gram45_right : Option (Grid 12) := box30328_11_gram45_rightRows.map Grid.ofRows
theorem box30328_11_gram45_right_eq : splitChild? row30328Orientation.signs box30328_11_gram45_run0 0 0 5 7 (-117402820266668) true = box30328_11_gram45_right := by decide +kernel

def box30328_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram0_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_11_gram92_run0 : Option (Grid 12) := box30328_11_gram92_run0Rows.map Grid.ofRows
theorem box30328_11_gram92_run0_eq : (box30328_11_gram0_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_11_gram92_run0 := by decide +kernel

theorem box30328_11_gram92_run : box30328_11_gram0_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_11_gram92_run0 :=
  box30328_11_gram92_run0_eq

def box30328_11_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram92_run0 0 0 0 7 (112764043649813) false).map Grid.toRows)
def box30328_11_gram92_left : Option (Grid 12) := box30328_11_gram92_leftRows.map Grid.ofRows
theorem box30328_11_gram92_left_eq : splitChild? row30328Orientation.signs box30328_11_gram92_run0 0 0 0 7 (112764043649813) false = box30328_11_gram92_left := by decide +kernel

def box30328_11_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram92_run0 0 0 0 7 (112764043649813) true).map Grid.toRows)
def box30328_11_gram92_right : Option (Grid 12) := box30328_11_gram92_rightRows.map Grid.ofRows
theorem box30328_11_gram92_right_eq : splitChild? row30328Orientation.signs box30328_11_gram92_run0 0 0 0 7 (112764043649813) true = box30328_11_gram92_right := by decide +kernel

theorem box30328_11_gram93_run : box30328_11_gram92_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram92_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram92_left

def box30328_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram92_left 0 0 5 7 (-117402820266668) false).map Grid.toRows)
def box30328_11_gram93_left : Option (Grid 12) := box30328_11_gram93_leftRows.map Grid.ofRows
theorem box30328_11_gram93_left_eq : splitChild? row30328Orientation.signs box30328_11_gram92_left 0 0 5 7 (-117402820266668) false = box30328_11_gram93_left := by decide +kernel

def box30328_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram92_left 0 0 5 7 (-117402820266668) true).map Grid.toRows)
def box30328_11_gram93_right : Option (Grid 12) := box30328_11_gram93_rightRows.map Grid.ofRows
theorem box30328_11_gram93_right_eq : splitChild? row30328Orientation.signs box30328_11_gram92_left 0 0 5 7 (-117402820266668) true = box30328_11_gram93_right := by decide +kernel

theorem box30328_11_gram94_run : box30328_11_gram93_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram93_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram93_left

def box30328_11_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram93_left 0 0 0 5 (159384271114961) false).map Grid.toRows)
def box30328_11_gram94_left : Option (Grid 12) := box30328_11_gram94_leftRows.map Grid.ofRows
theorem box30328_11_gram94_left_eq : splitChild? row30328Orientation.signs box30328_11_gram93_left 0 0 0 5 (159384271114961) false = box30328_11_gram94_left := by decide +kernel

def box30328_11_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram93_left 0 0 0 5 (159384271114961) true).map Grid.toRows)
def box30328_11_gram94_right : Option (Grid 12) := box30328_11_gram94_rightRows.map Grid.ofRows
theorem box30328_11_gram94_right_eq : splitChild? row30328Orientation.signs box30328_11_gram93_left 0 0 0 5 (159384271114961) true = box30328_11_gram94_right := by decide +kernel

def box30328_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram94_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_11_gram95_run0 : Option (Grid 12) := box30328_11_gram95_run0Rows.map Grid.ofRows
theorem box30328_11_gram95_run0_eq : (box30328_11_gram94_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_11_gram95_run0 := by decide +kernel

theorem box30328_11_gram95_run : box30328_11_gram94_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_11_gram95_run0 :=
  box30328_11_gram95_run0_eq

def box30328_11_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_run0 0 0 0 7 (66143816184664) false).map Grid.toRows)
def box30328_11_gram95_left : Option (Grid 12) := box30328_11_gram95_leftRows.map Grid.ofRows
theorem box30328_11_gram95_left_eq : splitChild? row30328Orientation.signs box30328_11_gram95_run0 0 0 0 7 (66143816184664) false = box30328_11_gram95_left := by decide +kernel

def box30328_11_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_run0 0 0 0 7 (66143816184664) true).map Grid.toRows)
def box30328_11_gram95_right : Option (Grid 12) := box30328_11_gram95_rightRows.map Grid.ofRows
theorem box30328_11_gram95_right_eq : splitChild? row30328Orientation.signs box30328_11_gram95_run0 0 0 0 7 (66143816184664) true = box30328_11_gram95_right := by decide +kernel

theorem box30328_11_gram107_run : box30328_11_gram95_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram95_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram95_right

def box30328_11_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_right 0 0 5 7 (-161703659423389) false).map Grid.toRows)
def box30328_11_gram107_left : Option (Grid 12) := box30328_11_gram107_leftRows.map Grid.ofRows
theorem box30328_11_gram107_left_eq : splitChild? row30328Orientation.signs box30328_11_gram95_right 0 0 5 7 (-161703659423389) false = box30328_11_gram107_left := by decide +kernel

def box30328_11_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram95_right 0 0 5 7 (-161703659423389) true).map Grid.toRows)
def box30328_11_gram107_right : Option (Grid 12) := box30328_11_gram107_rightRows.map Grid.ofRows
theorem box30328_11_gram107_right_eq : splitChild? row30328Orientation.signs box30328_11_gram95_right 0 0 5 7 (-161703659423389) true = box30328_11_gram107_right := by decide +kernel

def box30328_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_11_gram108_run0 : Option (Grid 12) := box30328_11_gram108_run0Rows.map Grid.ofRows
theorem box30328_11_gram108_run0_eq : (box30328_11_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_11_gram108_run0 := by decide +kernel

theorem box30328_11_gram108_run : box30328_11_gram107_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_11_gram108_run0 :=
  box30328_11_gram108_run0_eq

def box30328_11_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram108_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
def box30328_11_gram108_left : Option (Grid 12) := box30328_11_gram108_leftRows.map Grid.ofRows
theorem box30328_11_gram108_left_eq : splitChild? row30328Orientation.signs box30328_11_gram108_run0 0 0 0 7 (89453929917238) false = box30328_11_gram108_left := by decide +kernel

def box30328_11_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram108_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
def box30328_11_gram108_right : Option (Grid 12) := box30328_11_gram108_rightRows.map Grid.ofRows
theorem box30328_11_gram108_right_eq : splitChild? row30328Orientation.signs box30328_11_gram108_run0 0 0 0 7 (89453929917238) true = box30328_11_gram108_right := by decide +kernel

theorem box30328_11_gram164_run : box30328_11_gram94_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram94_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram94_right

def box30328_11_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram94_right 0 0 0 7 (66143816184664) false).map Grid.toRows)
def box30328_11_gram164_left : Option (Grid 12) := box30328_11_gram164_leftRows.map Grid.ofRows
theorem box30328_11_gram164_left_eq : splitChild? row30328Orientation.signs box30328_11_gram94_right 0 0 0 7 (66143816184664) false = box30328_11_gram164_left := by decide +kernel

def box30328_11_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram94_right 0 0 0 7 (66143816184664) true).map Grid.toRows)
def box30328_11_gram164_right : Option (Grid 12) := box30328_11_gram164_rightRows.map Grid.ofRows
theorem box30328_11_gram164_right_eq : splitChild? row30328Orientation.signs box30328_11_gram94_right 0 0 0 7 (66143816184664) true = box30328_11_gram164_right := by decide +kernel

theorem box30328_11_gram165_run : box30328_11_gram164_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram164_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram164_left

def box30328_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram164_left 0 0 5 7 (-161703659423389) false).map Grid.toRows)
def box30328_11_gram165_left : Option (Grid 12) := box30328_11_gram165_leftRows.map Grid.ofRows
theorem box30328_11_gram165_left_eq : splitChild? row30328Orientation.signs box30328_11_gram164_left 0 0 5 7 (-161703659423389) false = box30328_11_gram165_left := by decide +kernel

def box30328_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram164_left 0 0 5 7 (-161703659423389) true).map Grid.toRows)
def box30328_11_gram165_right : Option (Grid 12) := box30328_11_gram165_rightRows.map Grid.ofRows
theorem box30328_11_gram165_right_eq : splitChild? row30328Orientation.signs box30328_11_gram164_left 0 0 5 7 (-161703659423389) true = box30328_11_gram165_right := by decide +kernel

def box30328_11_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram164_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_11_gram198_run0 : Option (Grid 12) := box30328_11_gram198_run0Rows.map Grid.ofRows
theorem box30328_11_gram198_run0_eq : (box30328_11_gram164_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_11_gram198_run0 := by decide +kernel

theorem box30328_11_gram198_run : box30328_11_gram164_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_11_gram198_run0 :=
  box30328_11_gram198_run0_eq

def box30328_11_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram198_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
def box30328_11_gram198_left : Option (Grid 12) := box30328_11_gram198_leftRows.map Grid.ofRows
theorem box30328_11_gram198_left_eq : splitChild? row30328Orientation.signs box30328_11_gram198_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram198_left := by decide +kernel

def box30328_11_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram198_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
def box30328_11_gram198_right : Option (Grid 12) := box30328_11_gram198_rightRows.map Grid.ofRows
theorem box30328_11_gram198_right_eq : splitChild? row30328Orientation.signs box30328_11_gram198_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram198_right := by decide +kernel

theorem box30328_11_gram222_run : box30328_11_gram198_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram198_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram198_right

def box30328_11_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram198_right 0 0 0 5 (182694384847535) false).map Grid.toRows)
def box30328_11_gram222_left : Option (Grid 12) := box30328_11_gram222_leftRows.map Grid.ofRows
theorem box30328_11_gram222_left_eq : splitChild? row30328Orientation.signs box30328_11_gram198_right 0 0 0 5 (182694384847535) false = box30328_11_gram222_left := by decide +kernel

def box30328_11_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram198_right 0 0 0 5 (182694384847535) true).map Grid.toRows)
def box30328_11_gram222_right : Option (Grid 12) := box30328_11_gram222_rightRows.map Grid.ofRows
theorem box30328_11_gram222_right_eq : splitChild? row30328Orientation.signs box30328_11_gram198_right 0 0 0 5 (182694384847535) true = box30328_11_gram222_right := by decide +kernel

def box30328_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram222_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_11_gram238_run0 : Option (Grid 12) := box30328_11_gram238_run0Rows.map Grid.ofRows
theorem box30328_11_gram238_run0_eq : (box30328_11_gram222_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_11_gram238_run0 := by decide +kernel

theorem box30328_11_gram238_run : box30328_11_gram222_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_11_gram238_run0 :=
  box30328_11_gram238_run0_eq

def box30328_11_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram238_run0 0 0 0 7 (89453929917238) false).map Grid.toRows)
def box30328_11_gram238_left : Option (Grid 12) := box30328_11_gram238_leftRows.map Grid.ofRows
theorem box30328_11_gram238_left_eq : splitChild? row30328Orientation.signs box30328_11_gram238_run0 0 0 0 7 (89453929917238) false = box30328_11_gram238_left := by decide +kernel

def box30328_11_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram238_run0 0 0 0 7 (89453929917238) true).map Grid.toRows)
def box30328_11_gram238_right : Option (Grid 12) := box30328_11_gram238_rightRows.map Grid.ofRows
theorem box30328_11_gram238_right_eq : splitChild? row30328Orientation.signs box30328_11_gram238_run0 0 0 0 7 (89453929917238) true = box30328_11_gram238_right := by decide +kernel

def box30328_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram92_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_11_gram280_run0 : Option (Grid 12) := box30328_11_gram280_run0Rows.map Grid.ofRows
theorem box30328_11_gram280_run0_eq : (box30328_11_gram92_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_11_gram280_run0 := by decide +kernel

theorem box30328_11_gram280_run : box30328_11_gram92_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_11_gram280_run0 :=
  box30328_11_gram280_run0_eq

def box30328_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram280_run0 0 0 5 7 (-117402820266668) false).map Grid.toRows)
def box30328_11_gram280_left : Option (Grid 12) := box30328_11_gram280_leftRows.map Grid.ofRows
theorem box30328_11_gram280_left_eq : splitChild? row30328Orientation.signs box30328_11_gram280_run0 0 0 5 7 (-117402820266668) false = box30328_11_gram280_left := by decide +kernel

def box30328_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram280_run0 0 0 5 7 (-117402820266668) true).map Grid.toRows)
def box30328_11_gram280_right : Option (Grid 12) := box30328_11_gram280_rightRows.map Grid.ofRows
theorem box30328_11_gram280_right_eq : splitChild? row30328Orientation.signs box30328_11_gram280_run0 0 0 5 7 (-117402820266668) true = box30328_11_gram280_right := by decide +kernel

def box30328_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram280_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_11_gram281_run0 : Option (Grid 12) := box30328_11_gram281_run0Rows.map Grid.ofRows
theorem box30328_11_gram281_run0_eq : (box30328_11_gram280_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_11_gram281_run0 := by decide +kernel

theorem box30328_11_gram281_run : box30328_11_gram280_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_11_gram281_run0 :=
  box30328_11_gram281_run0_eq

def box30328_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_run0 0 0 0 5 (159384271114961) false).map Grid.toRows)
def box30328_11_gram281_left : Option (Grid 12) := box30328_11_gram281_leftRows.map Grid.ofRows
theorem box30328_11_gram281_left_eq : splitChild? row30328Orientation.signs box30328_11_gram281_run0 0 0 0 5 (159384271114961) false = box30328_11_gram281_left := by decide +kernel

def box30328_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_run0 0 0 0 5 (159384271114961) true).map Grid.toRows)
def box30328_11_gram281_right : Option (Grid 12) := box30328_11_gram281_rightRows.map Grid.ofRows
theorem box30328_11_gram281_right_eq : splitChild? row30328Orientation.signs box30328_11_gram281_run0 0 0 0 5 (159384271114961) true = box30328_11_gram281_right := by decide +kernel

theorem box30328_11_gram282_run : box30328_11_gram281_left.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram281_left :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram281_left

def box30328_11_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_left 0 0 0 7 (159384271114961) false).map Grid.toRows)
def box30328_11_gram282_left : Option (Grid 12) := box30328_11_gram282_leftRows.map Grid.ofRows
theorem box30328_11_gram282_left_eq : splitChild? row30328Orientation.signs box30328_11_gram281_left 0 0 0 7 (159384271114961) false = box30328_11_gram282_left := by decide +kernel

def box30328_11_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram281_left 0 0 0 7 (159384271114961) true).map Grid.toRows)
def box30328_11_gram282_right : Option (Grid 12) := box30328_11_gram282_rightRows.map Grid.ofRows
theorem box30328_11_gram282_right_eq : splitChild? row30328Orientation.signs box30328_11_gram281_left 0 0 0 7 (159384271114961) true = box30328_11_gram282_right := by decide +kernel

def box30328_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_11_gram282_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_11_gram283_run0 : Option (Grid 12) := box30328_11_gram283_run0Rows.map Grid.ofRows
theorem box30328_11_gram283_run0_eq : (box30328_11_gram282_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_11_gram283_run0 := by decide +kernel

theorem box30328_11_gram283_run : box30328_11_gram282_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_11_gram283_run0 :=
  box30328_11_gram283_run0_eq

def box30328_11_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram283_run0 0 0 5 7 (-161703659423389) false).map Grid.toRows)
def box30328_11_gram283_left : Option (Grid 12) := box30328_11_gram283_leftRows.map Grid.ofRows
theorem box30328_11_gram283_left_eq : splitChild? row30328Orientation.signs box30328_11_gram283_run0 0 0 5 7 (-161703659423389) false = box30328_11_gram283_left := by decide +kernel

def box30328_11_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram283_run0 0 0 5 7 (-161703659423389) true).map Grid.toRows)
def box30328_11_gram283_right : Option (Grid 12) := box30328_11_gram283_rightRows.map Grid.ofRows
theorem box30328_11_gram283_right_eq : splitChild? row30328Orientation.signs box30328_11_gram283_run0 0 0 5 7 (-161703659423389) true = box30328_11_gram283_right := by decide +kernel

theorem box30328_11_gram299_run : box30328_11_gram283_right.bind (run row30328Orientation.signs 0 0x0) = box30328_11_gram283_right :=
  run_from_zero row30328Orientation.signs 0 box30328_11_gram283_right

def box30328_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram283_right 0 0 0 5 (136074157382387) false).map Grid.toRows)
def box30328_11_gram299_left : Option (Grid 12) := box30328_11_gram299_leftRows.map Grid.ofRows
theorem box30328_11_gram299_left_eq : splitChild? row30328Orientation.signs box30328_11_gram283_right 0 0 0 5 (136074157382387) false = box30328_11_gram299_left := by decide +kernel

def box30328_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_11_gram283_right 0 0 0 5 (136074157382387) true).map Grid.toRows)
def box30328_11_gram299_right : Option (Grid 12) := box30328_11_gram299_rightRows.map Grid.ofRows
theorem box30328_11_gram299_right_eq : splitChild? row30328Orientation.signs box30328_11_gram283_right 0 0 0 5 (136074157382387) true = box30328_11_gram299_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
