module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box30493_6_start : Option (Grid 12) := box30493_6_startRows.map Grid.ofRows
theorem box30493_6_start_eq : (some (angleStart row30493Pattern row30493Cuts (206004498580110, 206373934487043))) = box30493_6_start := by decide +kernel

def box30493_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_6_gram0_run0 : Option (Grid 12) := box30493_6_gram0_run0Rows.map Grid.ofRows
theorem box30493_6_gram0_run0_eq : (box30493_6_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_6_gram0_run0 := by decide +kernel

theorem box30493_6_gram0_run : box30493_6_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_6_gram0_run0 :=
  box30493_6_gram0_run0_eq

def box30493_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram0_run0 0 0 2 3 (113219021286510) false).map Grid.toRows)
def box30493_6_gram0_left : Option (Grid 12) := box30493_6_gram0_leftRows.map Grid.ofRows
theorem box30493_6_gram0_left_eq : splitChild? row30493Orientation.signs box30493_6_gram0_run0 0 0 2 3 (113219021286510) false = box30493_6_gram0_left := by decide +kernel

def box30493_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram0_run0 0 0 2 3 (113219021286510) true).map Grid.toRows)
def box30493_6_gram0_right : Option (Grid 12) := box30493_6_gram0_rightRows.map Grid.ofRows
theorem box30493_6_gram0_right_eq : splitChild? row30493Orientation.signs box30493_6_gram0_run0 0 0 2 3 (113219021286510) true = box30493_6_gram0_right := by decide +kernel

theorem box30493_6_gram1_run : box30493_6_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram0_left

def box30493_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram0_left 0 0 3 5 (-113219021286511) false).map Grid.toRows)
def box30493_6_gram1_left : Option (Grid 12) := box30493_6_gram1_leftRows.map Grid.ofRows
theorem box30493_6_gram1_left_eq : splitChild? row30493Orientation.signs box30493_6_gram0_left 0 0 3 5 (-113219021286511) false = box30493_6_gram1_left := by decide +kernel

def box30493_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram0_left 0 0 3 5 (-113219021286511) true).map Grid.toRows)
def box30493_6_gram1_right : Option (Grid 12) := box30493_6_gram1_rightRows.map Grid.ofRows
theorem box30493_6_gram1_right_eq : splitChild? row30493Orientation.signs box30493_6_gram0_left 0 0 3 5 (-113219021286511) true = box30493_6_gram1_right := by decide +kernel

theorem box30493_6_gram21_run : box30493_6_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram1_right

def box30493_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram1_right 0 0 3 5 (-66641564686245) false).map Grid.toRows)
def box30493_6_gram21_left : Option (Grid 12) := box30493_6_gram21_leftRows.map Grid.ofRows
theorem box30493_6_gram21_left_eq : splitChild? row30493Orientation.signs box30493_6_gram1_right 0 0 3 5 (-66641564686245) false = box30493_6_gram21_left := by decide +kernel

def box30493_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram1_right 0 0 3 5 (-66641564686245) true).map Grid.toRows)
def box30493_6_gram21_right : Option (Grid 12) := box30493_6_gram21_rightRows.map Grid.ofRows
theorem box30493_6_gram21_right_eq : splitChild? row30493Orientation.signs box30493_6_gram1_right 0 0 3 5 (-66641564686245) true = box30493_6_gram21_right := by decide +kernel

theorem box30493_6_gram22_run : box30493_6_gram21_left.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram21_left :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram21_left

def box30493_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram21_left 0 0 2 3 (66641564686244) false).map Grid.toRows)
def box30493_6_gram22_left : Option (Grid 12) := box30493_6_gram22_leftRows.map Grid.ofRows
theorem box30493_6_gram22_left_eq : splitChild? row30493Orientation.signs box30493_6_gram21_left 0 0 2 3 (66641564686244) false = box30493_6_gram22_left := by decide +kernel

def box30493_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram21_left 0 0 2 3 (66641564686244) true).map Grid.toRows)
def box30493_6_gram22_right : Option (Grid 12) := box30493_6_gram22_rightRows.map Grid.ofRows
theorem box30493_6_gram22_right_eq : splitChild? row30493Orientation.signs box30493_6_gram21_left 0 0 2 3 (66641564686244) true = box30493_6_gram22_right := by decide +kernel

theorem box30493_6_gram30_run : box30493_6_gram22_right.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram22_right :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram22_right

def box30493_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram22_right 0 0 2 3 (89930292986377) false).map Grid.toRows)
def box30493_6_gram30_left : Option (Grid 12) := box30493_6_gram30_leftRows.map Grid.ofRows
theorem box30493_6_gram30_left_eq : splitChild? row30493Orientation.signs box30493_6_gram22_right 0 0 2 3 (89930292986377) false = box30493_6_gram30_left := by decide +kernel

def box30493_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram22_right 0 0 2 3 (89930292986377) true).map Grid.toRows)
def box30493_6_gram30_right : Option (Grid 12) := box30493_6_gram30_rightRows.map Grid.ofRows
theorem box30493_6_gram30_right_eq : splitChild? row30493Orientation.signs box30493_6_gram22_right 0 0 2 3 (89930292986377) true = box30493_6_gram30_right := by decide +kernel

def box30493_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram30_left.bind (run row30493Orientation.signs 2 0x90727032))).map Grid.toRows)
def box30493_6_gram31_run0 : Option (Grid 12) := box30493_6_gram31_run0Rows.map Grid.ofRows
theorem box30493_6_gram31_run0_eq : (box30493_6_gram30_left.bind (run row30493Orientation.signs 2 0x90727032)) = box30493_6_gram31_run0 := by decide +kernel

theorem box30493_6_gram31_run : box30493_6_gram30_left.bind (run row30493Orientation.signs 2 0x90727032) = box30493_6_gram31_run0 :=
  box30493_6_gram31_run0_eq

def box30493_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram31_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
def box30493_6_gram31_left : Option (Grid 12) := box30493_6_gram31_leftRows.map Grid.ofRows
theorem box30493_6_gram31_left_eq : splitChild? row30493Orientation.signs box30493_6_gram31_run0 0 0 3 5 (-89930292986378) false = box30493_6_gram31_left := by decide +kernel

def box30493_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram31_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
def box30493_6_gram31_right : Option (Grid 12) := box30493_6_gram31_rightRows.map Grid.ofRows
theorem box30493_6_gram31_right_eq : splitChild? row30493Orientation.signs box30493_6_gram31_run0 0 0 3 5 (-89930292986378) true = box30493_6_gram31_right := by decide +kernel

def box30493_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram30_right.bind (run row30493Orientation.signs 3 0x312021539532))).map Grid.toRows)
def box30493_6_gram66_run0 : Option (Grid 12) := box30493_6_gram66_run0Rows.map Grid.ofRows
theorem box30493_6_gram66_run0_eq : (box30493_6_gram30_right.bind (run row30493Orientation.signs 3 0x312021539532)) = box30493_6_gram66_run0 := by decide +kernel

theorem box30493_6_gram66_run : box30493_6_gram30_right.bind (run row30493Orientation.signs 3 0x312021539532) = box30493_6_gram66_run0 :=
  box30493_6_gram66_run0_eq

def box30493_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram66_run0 0 0 3 5 (-89930292986378) false).map Grid.toRows)
def box30493_6_gram66_left : Option (Grid 12) := box30493_6_gram66_leftRows.map Grid.ofRows
theorem box30493_6_gram66_left_eq : splitChild? row30493Orientation.signs box30493_6_gram66_run0 0 0 3 5 (-89930292986378) false = box30493_6_gram66_left := by decide +kernel

def box30493_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram66_run0 0 0 3 5 (-89930292986378) true).map Grid.toRows)
def box30493_6_gram66_right : Option (Grid 12) := box30493_6_gram66_rightRows.map Grid.ofRows
theorem box30493_6_gram66_right_eq : splitChild? row30493Orientation.signs box30493_6_gram66_run0 0 0 3 5 (-89930292986378) true = box30493_6_gram66_right := by decide +kernel

def box30493_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram21_right.bind (run row30493Orientation.signs 1 0xb375))).map Grid.toRows)
def box30493_6_gram95_run0 : Option (Grid 12) := box30493_6_gram95_run0Rows.map Grid.ofRows
theorem box30493_6_gram95_run0_eq : (box30493_6_gram21_right.bind (run row30493Orientation.signs 1 0xb375)) = box30493_6_gram95_run0 := by decide +kernel

theorem box30493_6_gram95_run : box30493_6_gram21_right.bind (run row30493Orientation.signs 1 0xb375) = box30493_6_gram95_run0 :=
  box30493_6_gram95_run0_eq

def box30493_6_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram95_run0 0 0 2 3 (66641564686244) false).map Grid.toRows)
def box30493_6_gram95_left : Option (Grid 12) := box30493_6_gram95_leftRows.map Grid.ofRows
theorem box30493_6_gram95_left_eq : splitChild? row30493Orientation.signs box30493_6_gram95_run0 0 0 2 3 (66641564686244) false = box30493_6_gram95_left := by decide +kernel

def box30493_6_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram95_run0 0 0 2 3 (66641564686244) true).map Grid.toRows)
def box30493_6_gram95_right : Option (Grid 12) := box30493_6_gram95_rightRows.map Grid.ofRows
theorem box30493_6_gram95_right_eq : splitChild? row30493Orientation.signs box30493_6_gram95_run0 0 0 2 3 (66641564686244) true = box30493_6_gram95_right := by decide +kernel

def box30493_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_6_gram95_right.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_6_gram97_run0 : Option (Grid 12) := box30493_6_gram97_run0Rows.map Grid.ofRows
theorem box30493_6_gram97_run0_eq : (box30493_6_gram95_right.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_6_gram97_run0 := by decide +kernel

theorem box30493_6_gram97_run : box30493_6_gram95_right.bind (run row30493Orientation.signs 2 0x50737032) = box30493_6_gram97_run0 :=
  box30493_6_gram97_run0_eq

def box30493_6_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram97_run0 0 0 3 5 (-43352836386112) false).map Grid.toRows)
def box30493_6_gram97_left : Option (Grid 12) := box30493_6_gram97_leftRows.map Grid.ofRows
theorem box30493_6_gram97_left_eq : splitChild? row30493Orientation.signs box30493_6_gram97_run0 0 0 3 5 (-43352836386112) false = box30493_6_gram97_left := by decide +kernel

def box30493_6_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram97_run0 0 0 3 5 (-43352836386112) true).map Grid.toRows)
def box30493_6_gram97_right : Option (Grid 12) := box30493_6_gram97_rightRows.map Grid.ofRows
theorem box30493_6_gram97_right_eq : splitChild? row30493Orientation.signs box30493_6_gram97_run0 0 0 3 5 (-43352836386112) true = box30493_6_gram97_right := by decide +kernel

theorem box30493_6_gram98_run : box30493_6_gram97_left.bind (run row30493Orientation.signs 0 0x0) = box30493_6_gram97_left :=
  run_from_zero row30493Orientation.signs 0 box30493_6_gram97_left

def box30493_6_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram97_left 0 0 2 3 (89930292986377) false).map Grid.toRows)
def box30493_6_gram98_left : Option (Grid 12) := box30493_6_gram98_leftRows.map Grid.ofRows
theorem box30493_6_gram98_left_eq : splitChild? row30493Orientation.signs box30493_6_gram97_left 0 0 2 3 (89930292986377) false = box30493_6_gram98_left := by decide +kernel

def box30493_6_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_6_gram97_left 0 0 2 3 (89930292986377) true).map Grid.toRows)
def box30493_6_gram98_right : Option (Grid 12) := box30493_6_gram98_rightRows.map Grid.ofRows
theorem box30493_6_gram98_right_eq : splitChild? row30493Orientation.signs box30493_6_gram97_left 0 0 2 3 (89930292986377) true = box30493_6_gram98_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
