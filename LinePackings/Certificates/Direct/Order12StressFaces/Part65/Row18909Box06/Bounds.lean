module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box18909_6_start : Option (Grid 12) := box18909_6_startRows.map Grid.ofRows
theorem box18909_6_start_eq : (some (angleStart row18909Pattern row18909Cuts (206004498580110, 206373934487043))) = box18909_6_start := by decide +kernel

def box18909_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_start.bind (run row18909Orientation.signs 20 0x21532130321021532130321021532130321021532130321021532130321021539531438081402130))).map Grid.toRows)
def box18909_6_gram0_run0 : Option (Grid 12) := box18909_6_gram0_run0Rows.map Grid.ofRows
theorem box18909_6_gram0_run0_eq : (box18909_6_start.bind (run row18909Orientation.signs 20 0x21532130321021532130321021532130321021532130321021532130321021539531438081402130)) = box18909_6_gram0_run0 := by decide +kernel

theorem box18909_6_gram0_run : box18909_6_start.bind (run row18909Orientation.signs 20 0x21532130321021532130321021532130321021532130321021532130321021539531438081402130) = box18909_6_gram0_run0 :=
  box18909_6_gram0_run0_eq

def box18909_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram0_run0 0 0 5 9 (57379812656762) false).map Grid.toRows)
def box18909_6_gram0_left : Option (Grid 12) := box18909_6_gram0_leftRows.map Grid.ofRows
theorem box18909_6_gram0_left_eq : splitChild? row18909Orientation.signs box18909_6_gram0_run0 0 0 5 9 (57379812656762) false = box18909_6_gram0_left := by decide +kernel

def box18909_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram0_run0 0 0 5 9 (57379812656762) true).map Grid.toRows)
def box18909_6_gram0_right : Option (Grid 12) := box18909_6_gram0_rightRows.map Grid.ofRows
theorem box18909_6_gram0_right_eq : splitChild? row18909Orientation.signs box18909_6_gram0_run0 0 0 5 9 (57379812656762) true = box18909_6_gram0_right := by decide +kernel

def box18909_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram0_left.bind (run row18909Orientation.signs 19 0x2130321021536052502182302130321021532130321072532153213032102153935121303210))).map Grid.toRows)
def box18909_6_gram1_run0 : Option (Grid 12) := box18909_6_gram1_run0Rows.map Grid.ofRows
theorem box18909_6_gram1_run0_eq : (box18909_6_gram0_left.bind (run row18909Orientation.signs 19 0x2130321021536052502182302130321021532130321072532153213032102153935121303210)) = box18909_6_gram1_run0 := by decide +kernel

theorem box18909_6_gram1_run : box18909_6_gram0_left.bind (run row18909Orientation.signs 19 0x2130321021536052502182302130321021532130321072532153213032102153935121303210) = box18909_6_gram1_run0 :=
  box18909_6_gram1_run0_eq

def box18909_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram1_run0 0 0 3 9 (-98397669133917) false).map Grid.toRows)
def box18909_6_gram1_left : Option (Grid 12) := box18909_6_gram1_leftRows.map Grid.ofRows
theorem box18909_6_gram1_left_eq : splitChild? row18909Orientation.signs box18909_6_gram1_run0 0 0 3 9 (-98397669133917) false = box18909_6_gram1_left := by decide +kernel

def box18909_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram1_run0 0 0 3 9 (-98397669133917) true).map Grid.toRows)
def box18909_6_gram1_right : Option (Grid 12) := box18909_6_gram1_rightRows.map Grid.ofRows
theorem box18909_6_gram1_right_eq : splitChild? row18909Orientation.signs box18909_6_gram1_run0 0 0 3 9 (-98397669133917) true = box18909_6_gram1_right := by decide +kernel

theorem box18909_6_gram17_run : box18909_6_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram1_right

def box18909_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram1_right 0 0 5 9 (-4475157583004) false).map Grid.toRows)
def box18909_6_gram17_left : Option (Grid 12) := box18909_6_gram17_leftRows.map Grid.ofRows
theorem box18909_6_gram17_left_eq : splitChild? row18909Orientation.signs box18909_6_gram1_right 0 0 5 9 (-4475157583004) false = box18909_6_gram17_left := by decide +kernel

def box18909_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram1_right 0 0 5 9 (-4475157583004) true).map Grid.toRows)
def box18909_6_gram17_right : Option (Grid 12) := box18909_6_gram17_rightRows.map Grid.ofRows
theorem box18909_6_gram17_right_eq : splitChild? row18909Orientation.signs box18909_6_gram1_right 0 0 5 9 (-4475157583004) true = box18909_6_gram17_right := by decide +kernel

theorem box18909_6_gram35_run : box18909_6_gram17_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram17_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram17_right

def box18909_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram17_right 0 0 1 9 (81764391993798) false).map Grid.toRows)
def box18909_6_gram35_left : Option (Grid 12) := box18909_6_gram35_leftRows.map Grid.ofRows
theorem box18909_6_gram35_left_eq : splitChild? row18909Orientation.signs box18909_6_gram17_right 0 0 1 9 (81764391993798) false = box18909_6_gram35_left := by decide +kernel

def box18909_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram17_right 0 0 1 9 (81764391993798) true).map Grid.toRows)
def box18909_6_gram35_right : Option (Grid 12) := box18909_6_gram35_rightRows.map Grid.ofRows
theorem box18909_6_gram35_right_eq : splitChild? row18909Orientation.signs box18909_6_gram17_right 0 0 1 9 (81764391993798) true = box18909_6_gram35_right := by decide +kernel

def box18909_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram35_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_6_gram36_run0 : Option (Grid 12) := box18909_6_gram36_run0Rows.map Grid.ofRows
theorem box18909_6_gram36_run0_eq : (box18909_6_gram35_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_6_gram36_run0 := by decide +kernel

theorem box18909_6_gram36_run : box18909_6_gram35_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_6_gram36_run0 :=
  box18909_6_gram36_run0_eq

def box18909_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram36_run0 0 0 3 9 (-59230888609948) false).map Grid.toRows)
def box18909_6_gram36_left : Option (Grid 12) := box18909_6_gram36_leftRows.map Grid.ofRows
theorem box18909_6_gram36_left_eq : splitChild? row18909Orientation.signs box18909_6_gram36_run0 0 0 3 9 (-59230888609948) false = box18909_6_gram36_left := by decide +kernel

def box18909_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram36_run0 0 0 3 9 (-59230888609948) true).map Grid.toRows)
def box18909_6_gram36_right : Option (Grid 12) := box18909_6_gram36_rightRows.map Grid.ofRows
theorem box18909_6_gram36_right_eq : splitChild? row18909Orientation.signs box18909_6_gram36_run0 0 0 3 9 (-59230888609948) true = box18909_6_gram36_right := by decide +kernel

def box18909_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_6_gram96_run0 : Option (Grid 12) := box18909_6_gram96_run0Rows.map Grid.ofRows
theorem box18909_6_gram96_run0_eq : (box18909_6_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210)) = box18909_6_gram96_run0 := by decide +kernel

theorem box18909_6_gram96_run : box18909_6_gram0_right.bind (run row18909Orientation.signs 17 0x42103210215360525021823021303210215321303210215321303210215321303210) = box18909_6_gram96_run0 :=
  box18909_6_gram96_run0_eq

def box18909_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram96_run0 0 0 3 9 (-113219021286511) false).map Grid.toRows)
def box18909_6_gram96_left : Option (Grid 12) := box18909_6_gram96_leftRows.map Grid.ofRows
theorem box18909_6_gram96_left_eq : splitChild? row18909Orientation.signs box18909_6_gram96_run0 0 0 3 9 (-113219021286511) false = box18909_6_gram96_left := by decide +kernel

def box18909_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram96_run0 0 0 3 9 (-113219021286511) true).map Grid.toRows)
def box18909_6_gram96_right : Option (Grid 12) := box18909_6_gram96_rightRows.map Grid.ofRows
theorem box18909_6_gram96_right_eq : splitChild? row18909Orientation.signs box18909_6_gram96_run0 0 0 3 9 (-113219021286511) true = box18909_6_gram96_right := by decide +kernel

theorem box18909_6_gram128_run : box18909_6_gram96_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram96_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram96_right

def box18909_6_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram96_right 0 0 5 9 (129318677414613) false).map Grid.toRows)
def box18909_6_gram128_left : Option (Grid 12) := box18909_6_gram128_leftRows.map Grid.ofRows
theorem box18909_6_gram128_left_eq : splitChild? row18909Orientation.signs box18909_6_gram96_right 0 0 5 9 (129318677414613) false = box18909_6_gram128_left := by decide +kernel

def box18909_6_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram96_right 0 0 5 9 (129318677414613) true).map Grid.toRows)
def box18909_6_gram128_right : Option (Grid 12) := box18909_6_gram128_rightRows.map Grid.ofRows
theorem box18909_6_gram128_right_eq : splitChild? row18909Orientation.signs box18909_6_gram96_right 0 0 5 9 (129318677414613) true = box18909_6_gram128_right := by decide +kernel

theorem box18909_6_gram129_run : box18909_6_gram128_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram128_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram128_left

def box18909_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram128_left 0 0 1 9 (81764391993798) false).map Grid.toRows)
def box18909_6_gram129_left : Option (Grid 12) := box18909_6_gram129_leftRows.map Grid.ofRows
theorem box18909_6_gram129_left_eq : splitChild? row18909Orientation.signs box18909_6_gram128_left 0 0 1 9 (81764391993798) false = box18909_6_gram129_left := by decide +kernel

def box18909_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram128_left 0 0 1 9 (81764391993798) true).map Grid.toRows)
def box18909_6_gram129_right : Option (Grid 12) := box18909_6_gram129_rightRows.map Grid.ofRows
theorem box18909_6_gram129_right_eq : splitChild? row18909Orientation.signs box18909_6_gram128_left 0 0 1 9 (81764391993798) true = box18909_6_gram129_right := by decide +kernel

theorem box18909_6_gram130_run : box18909_6_gram129_left.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram129_left :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram129_left

def box18909_6_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram129_left 0 0 3 9 (-66641564686245) false).map Grid.toRows)
def box18909_6_gram130_left : Option (Grid 12) := box18909_6_gram130_leftRows.map Grid.ofRows
theorem box18909_6_gram130_left_eq : splitChild? row18909Orientation.signs box18909_6_gram129_left 0 0 3 9 (-66641564686245) false = box18909_6_gram130_left := by decide +kernel

def box18909_6_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram129_left 0 0 3 9 (-66641564686245) true).map Grid.toRows)
def box18909_6_gram130_right : Option (Grid 12) := box18909_6_gram130_rightRows.map Grid.ofRows
theorem box18909_6_gram130_right_eq : splitChild? row18909Orientation.signs box18909_6_gram129_left 0 0 3 9 (-66641564686245) true = box18909_6_gram130_right := by decide +kernel

def box18909_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram130_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
def box18909_6_gram131_run0 : Option (Grid 12) := box18909_6_gram131_run0Rows.map Grid.ofRows
theorem box18909_6_gram131_run0_eq : (box18909_6_gram130_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_6_gram131_run0 := by decide +kernel

theorem box18909_6_gram131_run : box18909_6_gram130_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_6_gram131_run0 :=
  box18909_6_gram131_run0_eq

def box18909_6_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram131_run0 0 0 5 9 (93349245035687) false).map Grid.toRows)
def box18909_6_gram131_left : Option (Grid 12) := box18909_6_gram131_leftRows.map Grid.ofRows
theorem box18909_6_gram131_left_eq : splitChild? row18909Orientation.signs box18909_6_gram131_run0 0 0 5 9 (93349245035687) false = box18909_6_gram131_left := by decide +kernel

def box18909_6_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram131_run0 0 0 5 9 (93349245035687) true).map Grid.toRows)
def box18909_6_gram131_right : Option (Grid 12) := box18909_6_gram131_rightRows.map Grid.ofRows
theorem box18909_6_gram131_right_eq : splitChild? row18909Orientation.signs box18909_6_gram131_run0 0 0 5 9 (93349245035687) true = box18909_6_gram131_right := by decide +kernel

def box18909_6_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram129_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971))).map Grid.toRows)
def box18909_6_gram169_run0 : Option (Grid 12) := box18909_6_gram169_run0Rows.map Grid.ofRows
theorem box18909_6_gram169_run0_eq : (box18909_6_gram129_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971)) = box18909_6_gram169_run0 := by decide +kernel

theorem box18909_6_gram169_run : box18909_6_gram129_right.bind (run row18909Orientation.signs 6 0x91747491917474919174a971) = box18909_6_gram169_run0 :=
  box18909_6_gram169_run0_eq

def box18909_6_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram169_run0 0 0 3 9 (-66641564686245) false).map Grid.toRows)
def box18909_6_gram169_left : Option (Grid 12) := box18909_6_gram169_leftRows.map Grid.ofRows
theorem box18909_6_gram169_left_eq : splitChild? row18909Orientation.signs box18909_6_gram169_run0 0 0 3 9 (-66641564686245) false = box18909_6_gram169_left := by decide +kernel

def box18909_6_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram169_run0 0 0 3 9 (-66641564686245) true).map Grid.toRows)
def box18909_6_gram169_right : Option (Grid 12) := box18909_6_gram169_rightRows.map Grid.ofRows
theorem box18909_6_gram169_right_eq : splitChild? row18909Orientation.signs box18909_6_gram169_run0 0 0 3 9 (-66641564686245) true = box18909_6_gram169_right := by decide +kernel

theorem box18909_6_gram224_run : box18909_6_gram128_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram128_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram128_right

def box18909_6_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram128_right 0 0 1 9 (81764391993798) false).map Grid.toRows)
def box18909_6_gram224_left : Option (Grid 12) := box18909_6_gram224_leftRows.map Grid.ofRows
theorem box18909_6_gram224_left_eq : splitChild? row18909Orientation.signs box18909_6_gram128_right 0 0 1 9 (81764391993798) false = box18909_6_gram224_left := by decide +kernel

def box18909_6_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram128_right 0 0 1 9 (81764391993798) true).map Grid.toRows)
def box18909_6_gram224_right : Option (Grid 12) := box18909_6_gram224_rightRows.map Grid.ofRows
theorem box18909_6_gram224_right_eq : splitChild? row18909Orientation.signs box18909_6_gram128_right 0 0 1 9 (81764391993798) true = box18909_6_gram224_right := by decide +kernel

def box18909_6_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram224_right.bind (run row18909Orientation.signs 3 0x917474919174))).map Grid.toRows)
def box18909_6_gram232_run0 : Option (Grid 12) := box18909_6_gram232_run0Rows.map Grid.ofRows
theorem box18909_6_gram232_run0_eq : (box18909_6_gram224_right.bind (run row18909Orientation.signs 3 0x917474919174)) = box18909_6_gram232_run0 := by decide +kernel

theorem box18909_6_gram232_run : box18909_6_gram224_right.bind (run row18909Orientation.signs 3 0x917474919174) = box18909_6_gram232_run0 :=
  box18909_6_gram232_run0_eq

def box18909_6_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram232_run0 0 0 3 9 (-66641564686245) false).map Grid.toRows)
def box18909_6_gram232_left : Option (Grid 12) := box18909_6_gram232_leftRows.map Grid.ofRows
theorem box18909_6_gram232_left_eq : splitChild? row18909Orientation.signs box18909_6_gram232_run0 0 0 3 9 (-66641564686245) false = box18909_6_gram232_left := by decide +kernel

def box18909_6_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram232_run0 0 0 3 9 (-66641564686245) true).map Grid.toRows)
def box18909_6_gram232_right : Option (Grid 12) := box18909_6_gram232_rightRows.map Grid.ofRows
theorem box18909_6_gram232_right_eq : splitChild? row18909Orientation.signs box18909_6_gram232_run0 0 0 3 9 (-66641564686245) true = box18909_6_gram232_right := by decide +kernel

theorem box18909_6_gram246_run : box18909_6_gram232_right.bind (run row18909Orientation.signs 0 0x0) = box18909_6_gram232_right :=
  run_from_zero row18909Orientation.signs 0 box18909_6_gram232_right

def box18909_6_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram232_right 0 0 5 9 (162541408874020) false).map Grid.toRows)
def box18909_6_gram246_left : Option (Grid 12) := box18909_6_gram246_leftRows.map Grid.ofRows
theorem box18909_6_gram246_left_eq : splitChild? row18909Orientation.signs box18909_6_gram232_right 0 0 5 9 (162541408874020) false = box18909_6_gram246_left := by decide +kernel

def box18909_6_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram232_right 0 0 5 9 (162541408874020) true).map Grid.toRows)
def box18909_6_gram246_right : Option (Grid 12) := box18909_6_gram246_rightRows.map Grid.ofRows
theorem box18909_6_gram246_right_eq : splitChild? row18909Orientation.signs box18909_6_gram232_right 0 0 5 9 (162541408874020) true = box18909_6_gram246_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
