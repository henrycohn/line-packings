module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (205265626766245, 205450344719711)))).map Grid.toRows)
def box27686_8_start : Option (Grid 12) := box27686_8_startRows.map Grid.ofRows
theorem box27686_8_start_eq : (some (angleStart row27686Pattern row27686Cuts (205265626766245, 205450344719711))) = box27686_8_start := by decide +kernel

def box27686_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210))).map Grid.toRows)
def box27686_8_gram0_run0 : Option (Grid 12) := box27686_8_gram0_run0Rows.map Grid.ofRows
theorem box27686_8_gram0_run0_eq : (box27686_8_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210)) = box27686_8_gram0_run0 := by decide +kernel

theorem box27686_8_gram0_run : box27686_8_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210) = box27686_8_gram0_run0 :=
  box27686_8_gram0_run0_eq

def box27686_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_run0 0 0 3 7 (12662880274289) false).map Grid.toRows)
def box27686_8_gram0_left : Option (Grid 12) := box27686_8_gram0_leftRows.map Grid.ofRows
theorem box27686_8_gram0_left_eq : splitChild? row27686Orientation.signs box27686_8_gram0_run0 0 0 3 7 (12662880274289) false = box27686_8_gram0_left := by decide +kernel

def box27686_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_run0 0 0 3 7 (12662880274289) true).map Grid.toRows)
def box27686_8_gram0_right : Option (Grid 12) := box27686_8_gram0_rightRows.map Grid.ofRows
theorem box27686_8_gram0_right_eq : splitChild? row27686Orientation.signs box27686_8_gram0_run0 0 0 3 7 (12662880274289) true = box27686_8_gram0_right := by decide +kernel

theorem box27686_8_gram1_run : box27686_8_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram0_left

def box27686_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_left 0 0 3 7 (-83730851948422) false).map Grid.toRows)
def box27686_8_gram1_left : Option (Grid 12) := box27686_8_gram1_leftRows.map Grid.ofRows
theorem box27686_8_gram1_left_eq : splitChild? row27686Orientation.signs box27686_8_gram0_left 0 0 3 7 (-83730851948422) false = box27686_8_gram1_left := by decide +kernel

def box27686_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_left 0 0 3 7 (-83730851948422) true).map Grid.toRows)
def box27686_8_gram1_right : Option (Grid 12) := box27686_8_gram1_rightRows.map Grid.ofRows
theorem box27686_8_gram1_right_eq : splitChild? row27686Orientation.signs box27686_8_gram0_left 0 0 3 7 (-83730851948422) true = box27686_8_gram1_right := by decide +kernel

theorem box27686_8_gram21_run : box27686_8_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1_right

def box27686_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1_right 0 0 1 7 (-111677642323811) false).map Grid.toRows)
def box27686_8_gram21_left : Option (Grid 12) := box27686_8_gram21_leftRows.map Grid.ofRows
theorem box27686_8_gram21_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1_right 0 0 1 7 (-111677642323811) false = box27686_8_gram21_left := by decide +kernel

def box27686_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1_right 0 0 1 7 (-111677642323811) true).map Grid.toRows)
def box27686_8_gram21_right : Option (Grid 12) := box27686_8_gram21_rightRows.map Grid.ofRows
theorem box27686_8_gram21_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1_right 0 0 1 7 (-111677642323811) true = box27686_8_gram21_right := by decide +kernel

def box27686_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram21_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_8_gram22_run0 : Option (Grid 12) := box27686_8_gram22_run0Rows.map Grid.ofRows
theorem box27686_8_gram22_run0_eq : (box27686_8_gram21_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_8_gram22_run0 := by decide +kernel

theorem box27686_8_gram22_run : box27686_8_gram21_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_8_gram22_run0 :=
  box27686_8_gram22_run0_eq

def box27686_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram22_run0 0 0 1 10 (111677642323810) false).map Grid.toRows)
def box27686_8_gram22_left : Option (Grid 12) := box27686_8_gram22_leftRows.map Grid.ofRows
theorem box27686_8_gram22_left_eq : splitChild? row27686Orientation.signs box27686_8_gram22_run0 0 0 1 10 (111677642323810) false = box27686_8_gram22_left := by decide +kernel

def box27686_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram22_run0 0 0 1 10 (111677642323810) true).map Grid.toRows)
def box27686_8_gram22_right : Option (Grid 12) := box27686_8_gram22_rightRows.map Grid.ofRows
theorem box27686_8_gram22_right_eq : splitChild? row27686Orientation.signs box27686_8_gram22_run0 0 0 1 10 (111677642323810) true = box27686_8_gram22_right := by decide +kernel

theorem box27686_8_gram84_run : box27686_8_gram22_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram22_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram22_right

def box27686_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram22_right 0 0 3 7 (-35533985837067) false).map Grid.toRows)
def box27686_8_gram84_left : Option (Grid 12) := box27686_8_gram84_leftRows.map Grid.ofRows
theorem box27686_8_gram84_left_eq : splitChild? row27686Orientation.signs box27686_8_gram22_right 0 0 3 7 (-35533985837067) false = box27686_8_gram84_left := by decide +kernel

def box27686_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram22_right 0 0 3 7 (-35533985837067) true).map Grid.toRows)
def box27686_8_gram84_right : Option (Grid 12) := box27686_8_gram84_rightRows.map Grid.ofRows
theorem box27686_8_gram84_right_eq : splitChild? row27686Orientation.signs box27686_8_gram22_right 0 0 3 7 (-35533985837067) true = box27686_8_gram84_right := by decide +kernel

theorem box27686_8_gram110_run : box27686_8_gram84_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram84_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram84_right

def box27686_8_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram84_right 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram110_left : Option (Grid 12) := box27686_8_gram110_leftRows.map Grid.ofRows
theorem box27686_8_gram110_left_eq : splitChild? row27686Orientation.signs box27686_8_gram84_right 0 0 1 10 (158563993521760) false = box27686_8_gram110_left := by decide +kernel

def box27686_8_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram84_right 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram110_right : Option (Grid 12) := box27686_8_gram110_rightRows.map Grid.ofRows
theorem box27686_8_gram110_right_eq : splitChild? row27686Orientation.signs box27686_8_gram84_right 0 0 1 10 (158563993521760) true = box27686_8_gram110_right := by decide +kernel

theorem box27686_8_gram111_run : box27686_8_gram110_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram110_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram110_left

def box27686_8_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram110_left 0 0 1 7 (-158563993521761) false).map Grid.toRows)
def box27686_8_gram111_left : Option (Grid 12) := box27686_8_gram111_leftRows.map Grid.ofRows
theorem box27686_8_gram111_left_eq : splitChild? row27686Orientation.signs box27686_8_gram110_left 0 0 1 7 (-158563993521761) false = box27686_8_gram111_left := by decide +kernel

def box27686_8_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram110_left 0 0 1 7 (-158563993521761) true).map Grid.toRows)
def box27686_8_gram111_right : Option (Grid 12) := box27686_8_gram111_rightRows.map Grid.ofRows
theorem box27686_8_gram111_right_eq : splitChild? row27686Orientation.signs box27686_8_gram110_left 0 0 1 7 (-158563993521761) true = box27686_8_gram111_right := by decide +kernel

def box27686_8_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
def box27686_8_gram123_run0 : Option (Grid 12) := box27686_8_gram123_run0Rows.map Grid.ofRows
theorem box27686_8_gram123_run0_eq : (box27686_8_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_8_gram123_run0 := by decide +kernel

theorem box27686_8_gram123_run : box27686_8_gram111_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_8_gram123_run0 :=
  box27686_8_gram123_run0_eq

def box27686_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram123_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
def box27686_8_gram123_left : Option (Grid 12) := box27686_8_gram123_leftRows.map Grid.ofRows
theorem box27686_8_gram123_left_eq : splitChild? row27686Orientation.signs box27686_8_gram123_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram123_left := by decide +kernel

def box27686_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram123_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
def box27686_8_gram123_right : Option (Grid 12) := box27686_8_gram123_rightRows.map Grid.ofRows
theorem box27686_8_gram123_right_eq : splitChild? row27686Orientation.signs box27686_8_gram123_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram123_right := by decide +kernel

theorem box27686_8_gram183_run : box27686_8_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram21_right

def box27686_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram21_right 0 0 1 10 (111677642323810) false).map Grid.toRows)
def box27686_8_gram183_left : Option (Grid 12) := box27686_8_gram183_leftRows.map Grid.ofRows
theorem box27686_8_gram183_left_eq : splitChild? row27686Orientation.signs box27686_8_gram21_right 0 0 1 10 (111677642323810) false = box27686_8_gram183_left := by decide +kernel

def box27686_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram21_right 0 0 1 10 (111677642323810) true).map Grid.toRows)
def box27686_8_gram183_right : Option (Grid 12) := box27686_8_gram183_rightRows.map Grid.ofRows
theorem box27686_8_gram183_right_eq : splitChild? row27686Orientation.signs box27686_8_gram21_right 0 0 1 10 (111677642323810) true = box27686_8_gram183_right := by decide +kernel

theorem box27686_8_gram184_run : box27686_8_gram183_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram183_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram183_left

def box27686_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram183_left 0 0 3 7 (-35533985837067) false).map Grid.toRows)
def box27686_8_gram184_left : Option (Grid 12) := box27686_8_gram184_leftRows.map Grid.ofRows
theorem box27686_8_gram184_left_eq : splitChild? row27686Orientation.signs box27686_8_gram183_left 0 0 3 7 (-35533985837067) false = box27686_8_gram184_left := by decide +kernel

def box27686_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram183_left 0 0 3 7 (-35533985837067) true).map Grid.toRows)
def box27686_8_gram184_right : Option (Grid 12) := box27686_8_gram184_rightRows.map Grid.ofRows
theorem box27686_8_gram184_right_eq : splitChild? row27686Orientation.signs box27686_8_gram183_left 0 0 3 7 (-35533985837067) true = box27686_8_gram184_right := by decide +kernel

theorem box27686_8_gram235_run : box27686_8_gram183_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram183_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram183_right

def box27686_8_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram183_right 0 0 3 7 (-35533985837067) false).map Grid.toRows)
def box27686_8_gram235_left : Option (Grid 12) := box27686_8_gram235_leftRows.map Grid.ofRows
theorem box27686_8_gram235_left_eq : splitChild? row27686Orientation.signs box27686_8_gram183_right 0 0 3 7 (-35533985837067) false = box27686_8_gram235_left := by decide +kernel

def box27686_8_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram183_right 0 0 3 7 (-35533985837067) true).map Grid.toRows)
def box27686_8_gram235_right : Option (Grid 12) := box27686_8_gram235_rightRows.map Grid.ofRows
theorem box27686_8_gram235_right_eq : splitChild? row27686Orientation.signs box27686_8_gram183_right 0 0 3 7 (-35533985837067) true = box27686_8_gram235_right := by decide +kernel

def box27686_8_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram235_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_8_gram241_run0 : Option (Grid 12) := box27686_8_gram241_run0Rows.map Grid.ofRows
theorem box27686_8_gram241_run0_eq : (box27686_8_gram235_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_8_gram241_run0 := by decide +kernel

theorem box27686_8_gram241_run : box27686_8_gram235_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_8_gram241_run0 :=
  box27686_8_gram241_run0_eq

def box27686_8_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram241_run0 0 0 1 7 (-64791291125861) false).map Grid.toRows)
def box27686_8_gram241_left : Option (Grid 12) := box27686_8_gram241_leftRows.map Grid.ofRows
theorem box27686_8_gram241_left_eq : splitChild? row27686Orientation.signs box27686_8_gram241_run0 0 0 1 7 (-64791291125861) false = box27686_8_gram241_left := by decide +kernel

def box27686_8_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram241_run0 0 0 1 7 (-64791291125861) true).map Grid.toRows)
def box27686_8_gram241_right : Option (Grid 12) := box27686_8_gram241_rightRows.map Grid.ofRows
theorem box27686_8_gram241_right_eq : splitChild? row27686Orientation.signs box27686_8_gram241_run0 0 0 1 7 (-64791291125861) true = box27686_8_gram241_right := by decide +kernel

theorem box27686_8_gram242_run : box27686_8_gram241_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram241_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram241_left

def box27686_8_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram241_left 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram242_left : Option (Grid 12) := box27686_8_gram242_leftRows.map Grid.ofRows
theorem box27686_8_gram242_left_eq : splitChild? row27686Orientation.signs box27686_8_gram241_left 0 0 1 10 (158563993521760) false = box27686_8_gram242_left := by decide +kernel

def box27686_8_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram241_left 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram242_right : Option (Grid 12) := box27686_8_gram242_rightRows.map Grid.ofRows
theorem box27686_8_gram242_right_eq : splitChild? row27686Orientation.signs box27686_8_gram241_left 0 0 1 10 (158563993521760) true = box27686_8_gram242_right := by decide +kernel

def box27686_8_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram242_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_8_gram243_run0 : Option (Grid 12) := box27686_8_gram243_run0Rows.map Grid.ofRows
theorem box27686_8_gram243_run0_eq : (box27686_8_gram242_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_8_gram243_run0 := by decide +kernel

theorem box27686_8_gram243_run : box27686_8_gram242_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_8_gram243_run0 :=
  box27686_8_gram243_run0_eq

def box27686_8_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram243_run0 0 0 3 7 (-11435552781389) false).map Grid.toRows)
def box27686_8_gram243_left : Option (Grid 12) := box27686_8_gram243_leftRows.map Grid.ofRows
theorem box27686_8_gram243_left_eq : splitChild? row27686Orientation.signs box27686_8_gram243_run0 0 0 3 7 (-11435552781389) false = box27686_8_gram243_left := by decide +kernel

def box27686_8_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram243_run0 0 0 3 7 (-11435552781389) true).map Grid.toRows)
def box27686_8_gram243_right : Option (Grid 12) := box27686_8_gram243_rightRows.map Grid.ofRows
theorem box27686_8_gram243_right_eq : splitChild? row27686Orientation.signs box27686_8_gram243_run0 0 0 3 7 (-11435552781389) true = box27686_8_gram243_right := by decide +kernel

theorem box27686_8_gram271_run : box27686_8_gram243_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram243_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram243_right

def box27686_8_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram243_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
def box27686_8_gram271_left : Option (Grid 12) := box27686_8_gram271_leftRows.map Grid.ofRows
theorem box27686_8_gram271_left_eq : splitChild? row27686Orientation.signs box27686_8_gram243_right 0 0 1 7 (-88234466724836) false = box27686_8_gram271_left := by decide +kernel

def box27686_8_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram243_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
def box27686_8_gram271_right : Option (Grid 12) := box27686_8_gram271_rightRows.map Grid.ofRows
theorem box27686_8_gram271_right_eq : splitChild? row27686Orientation.signs box27686_8_gram243_right 0 0 1 7 (-88234466724836) true = box27686_8_gram271_right := by decide +kernel

def box27686_8_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram271_right.bind (run row27686Orientation.signs 10 0x9140403191434371954132709230437554717031))).map Grid.toRows)
def box27686_8_gram295_run0 : Option (Grid 12) := box27686_8_gram295_run0Rows.map Grid.ofRows
theorem box27686_8_gram295_run0_eq : (box27686_8_gram271_right.bind (run row27686Orientation.signs 10 0x9140403191434371954132709230437554717031)) = box27686_8_gram295_run0 := by decide +kernel

theorem box27686_8_gram295_run : box27686_8_gram271_right.bind (run row27686Orientation.signs 10 0x9140403191434371954132709230437554717031) = box27686_8_gram295_run0 :=
  box27686_8_gram295_run0_eq

def box27686_8_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram295_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
def box27686_8_gram295_left : Option (Grid 12) := box27686_8_gram295_leftRows.map Grid.ofRows
theorem box27686_8_gram295_left_eq : splitChild? row27686Orientation.signs box27686_8_gram295_run0 0 0 1 10 (135120817922785) false = box27686_8_gram295_left := by decide +kernel

def box27686_8_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram295_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
def box27686_8_gram295_right : Option (Grid 12) := box27686_8_gram295_rightRows.map Grid.ofRows
theorem box27686_8_gram295_right_eq : splitChild? row27686Orientation.signs box27686_8_gram295_run0 0 0 1 10 (135120817922785) true = box27686_8_gram295_right := by decide +kernel

theorem box27686_8_gram344_run : box27686_8_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram0_right

def box27686_8_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_right 0 0 3 7 (109056612497000) false).map Grid.toRows)
def box27686_8_gram344_left : Option (Grid 12) := box27686_8_gram344_leftRows.map Grid.ofRows
theorem box27686_8_gram344_left_eq : splitChild? row27686Orientation.signs box27686_8_gram0_right 0 0 3 7 (109056612497000) false = box27686_8_gram344_left := by decide +kernel

def box27686_8_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram0_right 0 0 3 7 (109056612497000) true).map Grid.toRows)
def box27686_8_gram344_right : Option (Grid 12) := box27686_8_gram344_rightRows.map Grid.ofRows
theorem box27686_8_gram344_right_eq : splitChild? row27686Orientation.signs box27686_8_gram0_right 0 0 3 7 (109056612497000) true = box27686_8_gram344_right := by decide +kernel

theorem box27686_8_gram345_run : box27686_8_gram344_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram344_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram344_left

def box27686_8_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram344_left 0 0 1 7 (-111677642323811) false).map Grid.toRows)
def box27686_8_gram345_left : Option (Grid 12) := box27686_8_gram345_leftRows.map Grid.ofRows
theorem box27686_8_gram345_left_eq : splitChild? row27686Orientation.signs box27686_8_gram344_left 0 0 1 7 (-111677642323811) false = box27686_8_gram345_left := by decide +kernel

def box27686_8_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram344_left 0 0 1 7 (-111677642323811) true).map Grid.toRows)
def box27686_8_gram345_right : Option (Grid 12) := box27686_8_gram345_rightRows.map Grid.ofRows
theorem box27686_8_gram345_right_eq : splitChild? row27686Orientation.signs box27686_8_gram344_left 0 0 1 7 (-111677642323811) true = box27686_8_gram345_right := by decide +kernel

def box27686_8_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram345_left.bind (run row27686Orientation.signs 2 0x91747531))).map Grid.toRows)
def box27686_8_gram346_run0 : Option (Grid 12) := box27686_8_gram346_run0Rows.map Grid.ofRows
theorem box27686_8_gram346_run0_eq : (box27686_8_gram345_left.bind (run row27686Orientation.signs 2 0x91747531)) = box27686_8_gram346_run0 := by decide +kernel

theorem box27686_8_gram346_run : box27686_8_gram345_left.bind (run row27686Orientation.signs 2 0x91747531) = box27686_8_gram346_run0 :=
  box27686_8_gram346_run0_eq

def box27686_8_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_run0 0 0 1 10 (111677642323810) false).map Grid.toRows)
def box27686_8_gram346_left : Option (Grid 12) := box27686_8_gram346_leftRows.map Grid.ofRows
theorem box27686_8_gram346_left_eq : splitChild? row27686Orientation.signs box27686_8_gram346_run0 0 0 1 10 (111677642323810) false = box27686_8_gram346_left := by decide +kernel

def box27686_8_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram346_run0 0 0 1 10 (111677642323810) true).map Grid.toRows)
def box27686_8_gram346_right : Option (Grid 12) := box27686_8_gram346_rightRows.map Grid.ofRows
theorem box27686_8_gram346_right_eq : splitChild? row27686Orientation.signs box27686_8_gram346_run0 0 0 1 10 (111677642323810) true = box27686_8_gram346_right := by decide +kernel

theorem box27686_8_gram433_run : box27686_8_gram345_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram345_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram345_right

def box27686_8_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram345_right 0 0 1 10 (111677642323810) false).map Grid.toRows)
def box27686_8_gram433_left : Option (Grid 12) := box27686_8_gram433_leftRows.map Grid.ofRows
theorem box27686_8_gram433_left_eq : splitChild? row27686Orientation.signs box27686_8_gram345_right 0 0 1 10 (111677642323810) false = box27686_8_gram433_left := by decide +kernel

def box27686_8_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram345_right 0 0 1 10 (111677642323810) true).map Grid.toRows)
def box27686_8_gram433_right : Option (Grid 12) := box27686_8_gram433_rightRows.map Grid.ofRows
theorem box27686_8_gram433_right_eq : splitChild? row27686Orientation.signs box27686_8_gram345_right 0 0 1 10 (111677642323810) true = box27686_8_gram433_right := by decide +kernel

theorem box27686_8_gram434_run : box27686_8_gram433_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram433_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram433_left

def box27686_8_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram433_left 0 0 3 7 (60859746385644) false).map Grid.toRows)
def box27686_8_gram434_left : Option (Grid 12) := box27686_8_gram434_leftRows.map Grid.ofRows
theorem box27686_8_gram434_left_eq : splitChild? row27686Orientation.signs box27686_8_gram433_left 0 0 3 7 (60859746385644) false = box27686_8_gram434_left := by decide +kernel

def box27686_8_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram433_left 0 0 3 7 (60859746385644) true).map Grid.toRows)
def box27686_8_gram434_right : Option (Grid 12) := box27686_8_gram434_rightRows.map Grid.ofRows
theorem box27686_8_gram434_right_eq : splitChild? row27686Orientation.signs box27686_8_gram433_left 0 0 3 7 (60859746385644) true = box27686_8_gram434_right := by decide +kernel

theorem box27686_8_gram435_run : box27686_8_gram434_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram434_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram434_left

def box27686_8_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram434_left 0 0 1 7 (-64791291125861) false).map Grid.toRows)
def box27686_8_gram435_left : Option (Grid 12) := box27686_8_gram435_leftRows.map Grid.ofRows
theorem box27686_8_gram435_left_eq : splitChild? row27686Orientation.signs box27686_8_gram434_left 0 0 1 7 (-64791291125861) false = box27686_8_gram435_left := by decide +kernel

def box27686_8_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram434_left 0 0 1 7 (-64791291125861) true).map Grid.toRows)
def box27686_8_gram435_right : Option (Grid 12) := box27686_8_gram435_rightRows.map Grid.ofRows
theorem box27686_8_gram435_right_eq : splitChild? row27686Orientation.signs box27686_8_gram434_left 0 0 1 7 (-64791291125861) true = box27686_8_gram435_right := by decide +kernel

theorem box27686_8_gram465_run : box27686_8_gram435_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram435_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram435_right

def box27686_8_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram435_right 0 0 1 10 (64791291125860) false).map Grid.toRows)
def box27686_8_gram465_left : Option (Grid 12) := box27686_8_gram465_leftRows.map Grid.ofRows
theorem box27686_8_gram465_left_eq : splitChild? row27686Orientation.signs box27686_8_gram435_right 0 0 1 10 (64791291125860) false = box27686_8_gram465_left := by decide +kernel

def box27686_8_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram435_right 0 0 1 10 (64791291125860) true).map Grid.toRows)
def box27686_8_gram465_right : Option (Grid 12) := box27686_8_gram465_rightRows.map Grid.ofRows
theorem box27686_8_gram465_right_eq : splitChild? row27686Orientation.signs box27686_8_gram435_right 0 0 1 10 (64791291125860) true = box27686_8_gram465_right := by decide +kernel

theorem box27686_8_gram479_run : box27686_8_gram465_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram465_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram465_right

def box27686_8_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram465_right 0 0 3 7 (36761313329966) false).map Grid.toRows)
def box27686_8_gram479_left : Option (Grid 12) := box27686_8_gram479_leftRows.map Grid.ofRows
theorem box27686_8_gram479_left_eq : splitChild? row27686Orientation.signs box27686_8_gram465_right 0 0 3 7 (36761313329966) false = box27686_8_gram479_left := by decide +kernel

def box27686_8_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram465_right 0 0 3 7 (36761313329966) true).map Grid.toRows)
def box27686_8_gram479_right : Option (Grid 12) := box27686_8_gram479_rightRows.map Grid.ofRows
theorem box27686_8_gram479_right_eq : splitChild? row27686Orientation.signs box27686_8_gram465_right 0 0 3 7 (36761313329966) true = box27686_8_gram479_right := by decide +kernel

theorem box27686_8_gram504_run : box27686_8_gram434_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram434_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram434_right

def box27686_8_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram434_right 0 0 1 7 (-64791291125861) false).map Grid.toRows)
def box27686_8_gram504_left : Option (Grid 12) := box27686_8_gram504_leftRows.map Grid.ofRows
theorem box27686_8_gram504_left_eq : splitChild? row27686Orientation.signs box27686_8_gram434_right 0 0 1 7 (-64791291125861) false = box27686_8_gram504_left := by decide +kernel

def box27686_8_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram434_right 0 0 1 7 (-64791291125861) true).map Grid.toRows)
def box27686_8_gram504_right : Option (Grid 12) := box27686_8_gram504_rightRows.map Grid.ofRows
theorem box27686_8_gram504_right_eq : splitChild? row27686Orientation.signs box27686_8_gram434_right 0 0 1 7 (-64791291125861) true = box27686_8_gram504_right := by decide +kernel

theorem box27686_8_gram542_run : box27686_8_gram504_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram504_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram504_right

def box27686_8_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram504_right 0 0 1 10 (64791291125860) false).map Grid.toRows)
def box27686_8_gram542_left : Option (Grid 12) := box27686_8_gram542_leftRows.map Grid.ofRows
theorem box27686_8_gram542_left_eq : splitChild? row27686Orientation.signs box27686_8_gram504_right 0 0 1 10 (64791291125860) false = box27686_8_gram542_left := by decide +kernel

def box27686_8_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram504_right 0 0 1 10 (64791291125860) true).map Grid.toRows)
def box27686_8_gram542_right : Option (Grid 12) := box27686_8_gram542_rightRows.map Grid.ofRows
theorem box27686_8_gram542_right_eq : splitChild? row27686Orientation.signs box27686_8_gram504_right 0 0 1 10 (64791291125860) true = box27686_8_gram542_right := by decide +kernel

def box27686_8_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram542_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_8_gram543_run0 : Option (Grid 12) := box27686_8_gram543_run0Rows.map Grid.ofRows
theorem box27686_8_gram543_run0_eq : (box27686_8_gram542_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_8_gram543_run0 := by decide +kernel

theorem box27686_8_gram543_run : box27686_8_gram542_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_8_gram543_run0 :=
  box27686_8_gram543_run0_eq

def box27686_8_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram543_run0 0 0 3 7 (84958179441322) false).map Grid.toRows)
def box27686_8_gram543_left : Option (Grid 12) := box27686_8_gram543_leftRows.map Grid.ofRows
theorem box27686_8_gram543_left_eq : splitChild? row27686Orientation.signs box27686_8_gram543_run0 0 0 3 7 (84958179441322) false = box27686_8_gram543_left := by decide +kernel

def box27686_8_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram543_run0 0 0 3 7 (84958179441322) true).map Grid.toRows)
def box27686_8_gram543_right : Option (Grid 12) := box27686_8_gram543_rightRows.map Grid.ofRows
theorem box27686_8_gram543_right_eq : splitChild? row27686Orientation.signs box27686_8_gram543_run0 0 0 3 7 (84958179441322) true = box27686_8_gram543_right := by decide +kernel

theorem box27686_8_gram582_run : box27686_8_gram542_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram542_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram542_right

def box27686_8_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram542_right 0 0 3 7 (84958179441322) false).map Grid.toRows)
def box27686_8_gram582_left : Option (Grid 12) := box27686_8_gram582_leftRows.map Grid.ofRows
theorem box27686_8_gram582_left_eq : splitChild? row27686Orientation.signs box27686_8_gram542_right 0 0 3 7 (84958179441322) false = box27686_8_gram582_left := by decide +kernel

def box27686_8_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram542_right 0 0 3 7 (84958179441322) true).map Grid.toRows)
def box27686_8_gram582_right : Option (Grid 12) := box27686_8_gram582_rightRows.map Grid.ofRows
theorem box27686_8_gram582_right_eq : splitChild? row27686Orientation.signs box27686_8_gram542_right 0 0 3 7 (84958179441322) true = box27686_8_gram582_right := by decide +kernel

theorem box27686_8_gram583_run : box27686_8_gram582_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram582_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram582_left

def box27686_8_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram582_left 0 0 1 7 (-41348115526886) false).map Grid.toRows)
def box27686_8_gram583_left : Option (Grid 12) := box27686_8_gram583_leftRows.map Grid.ofRows
theorem box27686_8_gram583_left_eq : splitChild? row27686Orientation.signs box27686_8_gram582_left 0 0 1 7 (-41348115526886) false = box27686_8_gram583_left := by decide +kernel

def box27686_8_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram582_left 0 0 1 7 (-41348115526886) true).map Grid.toRows)
def box27686_8_gram583_right : Option (Grid 12) := box27686_8_gram583_rightRows.map Grid.ofRows
theorem box27686_8_gram583_right_eq : splitChild? row27686Orientation.signs box27686_8_gram582_left 0 0 1 7 (-41348115526886) true = box27686_8_gram583_right := by decide +kernel

theorem box27686_8_gram608_run : box27686_8_gram582_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram582_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram582_right

def box27686_8_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram582_right 0 0 1 7 (-41348115526886) false).map Grid.toRows)
def box27686_8_gram608_left : Option (Grid 12) := box27686_8_gram608_leftRows.map Grid.ofRows
theorem box27686_8_gram608_left_eq : splitChild? row27686Orientation.signs box27686_8_gram582_right 0 0 1 7 (-41348115526886) false = box27686_8_gram608_left := by decide +kernel

def box27686_8_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram582_right 0 0 1 7 (-41348115526886) true).map Grid.toRows)
def box27686_8_gram608_right : Option (Grid 12) := box27686_8_gram608_rightRows.map Grid.ofRows
theorem box27686_8_gram608_right_eq : splitChild? row27686Orientation.signs box27686_8_gram582_right 0 0 1 7 (-41348115526886) true = box27686_8_gram608_right := by decide +kernel

theorem box27686_8_gram614_run : box27686_8_gram608_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram608_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram608_right

def box27686_8_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram608_right 0 0 1 10 (88234466724835) false).map Grid.toRows)
def box27686_8_gram614_left : Option (Grid 12) := box27686_8_gram614_leftRows.map Grid.ofRows
theorem box27686_8_gram614_left_eq : splitChild? row27686Orientation.signs box27686_8_gram608_right 0 0 1 10 (88234466724835) false = box27686_8_gram614_left := by decide +kernel

def box27686_8_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram608_right 0 0 1 10 (88234466724835) true).map Grid.toRows)
def box27686_8_gram614_right : Option (Grid 12) := box27686_8_gram614_rightRows.map Grid.ofRows
theorem box27686_8_gram614_right_eq : splitChild? row27686Orientation.signs box27686_8_gram608_right 0 0 1 10 (88234466724835) true = box27686_8_gram614_right := by decide +kernel

theorem box27686_8_gram634_run : box27686_8_gram614_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram614_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram614_right

def box27686_8_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram614_right 0 0 3 7 (97007395969161) false).map Grid.toRows)
def box27686_8_gram634_left : Option (Grid 12) := box27686_8_gram634_leftRows.map Grid.ofRows
theorem box27686_8_gram634_left_eq : splitChild? row27686Orientation.signs box27686_8_gram614_right 0 0 3 7 (97007395969161) false = box27686_8_gram634_left := by decide +kernel

def box27686_8_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram614_right 0 0 3 7 (97007395969161) true).map Grid.toRows)
def box27686_8_gram634_right : Option (Grid 12) := box27686_8_gram634_rightRows.map Grid.ofRows
theorem box27686_8_gram634_right_eq : splitChild? row27686Orientation.signs box27686_8_gram614_right 0 0 3 7 (97007395969161) true = box27686_8_gram634_right := by decide +kernel

theorem box27686_8_gram657_run : box27686_8_gram433_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram433_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram433_right

def box27686_8_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram433_right 0 0 3 7 (60859746385644) false).map Grid.toRows)
def box27686_8_gram657_left : Option (Grid 12) := box27686_8_gram657_leftRows.map Grid.ofRows
theorem box27686_8_gram657_left_eq : splitChild? row27686Orientation.signs box27686_8_gram433_right 0 0 3 7 (60859746385644) false = box27686_8_gram657_left := by decide +kernel

def box27686_8_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram433_right 0 0 3 7 (60859746385644) true).map Grid.toRows)
def box27686_8_gram657_right : Option (Grid 12) := box27686_8_gram657_rightRows.map Grid.ofRows
theorem box27686_8_gram657_right_eq : splitChild? row27686Orientation.signs box27686_8_gram433_right 0 0 3 7 (60859746385644) true = box27686_8_gram657_right := by decide +kernel

theorem box27686_8_gram658_run : box27686_8_gram657_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram657_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram657_left

def box27686_8_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram657_left 0 0 1 7 (-64791291125861) false).map Grid.toRows)
def box27686_8_gram658_left : Option (Grid 12) := box27686_8_gram658_leftRows.map Grid.ofRows
theorem box27686_8_gram658_left_eq : splitChild? row27686Orientation.signs box27686_8_gram657_left 0 0 1 7 (-64791291125861) false = box27686_8_gram658_left := by decide +kernel

def box27686_8_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram657_left 0 0 1 7 (-64791291125861) true).map Grid.toRows)
def box27686_8_gram658_right : Option (Grid 12) := box27686_8_gram658_rightRows.map Grid.ofRows
theorem box27686_8_gram658_right_eq : splitChild? row27686Orientation.signs box27686_8_gram657_left 0 0 1 7 (-64791291125861) true = box27686_8_gram658_right := by decide +kernel

theorem box27686_8_gram659_run : box27686_8_gram658_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram658_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram658_left

def box27686_8_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram658_left 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram659_left : Option (Grid 12) := box27686_8_gram659_leftRows.map Grid.ofRows
theorem box27686_8_gram659_left_eq : splitChild? row27686Orientation.signs box27686_8_gram658_left 0 0 1 10 (158563993521760) false = box27686_8_gram659_left := by decide +kernel

def box27686_8_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram658_left 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram659_right : Option (Grid 12) := box27686_8_gram659_rightRows.map Grid.ofRows
theorem box27686_8_gram659_right_eq : splitChild? row27686Orientation.signs box27686_8_gram658_left 0 0 1 10 (158563993521760) true = box27686_8_gram659_right := by decide +kernel

def box27686_8_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram659_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_8_gram660_run0 : Option (Grid 12) := box27686_8_gram660_run0Rows.map Grid.ofRows
theorem box27686_8_gram660_run0_eq : (box27686_8_gram659_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram660_run0 := by decide +kernel

theorem box27686_8_gram660_run : box27686_8_gram659_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram660_run0 :=
  box27686_8_gram660_run0_eq

def box27686_8_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
def box27686_8_gram660_left : Option (Grid 12) := box27686_8_gram660_leftRows.map Grid.ofRows
theorem box27686_8_gram660_left_eq : splitChild? row27686Orientation.signs box27686_8_gram660_run0 0 0 3 7 (36761313329966) false = box27686_8_gram660_left := by decide +kernel

def box27686_8_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
def box27686_8_gram660_right : Option (Grid 12) := box27686_8_gram660_rightRows.map Grid.ofRows
theorem box27686_8_gram660_right_eq : splitChild? row27686Orientation.signs box27686_8_gram660_run0 0 0 3 7 (36761313329966) true = box27686_8_gram660_right := by decide +kernel

theorem box27686_8_gram661_run : box27686_8_gram660_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram660_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram660_left

def box27686_8_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_left 0 0 1 7 (-88234466724836) false).map Grid.toRows)
def box27686_8_gram661_left : Option (Grid 12) := box27686_8_gram661_leftRows.map Grid.ofRows
theorem box27686_8_gram661_left_eq : splitChild? row27686Orientation.signs box27686_8_gram660_left 0 0 1 7 (-88234466724836) false = box27686_8_gram661_left := by decide +kernel

def box27686_8_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_left 0 0 1 7 (-88234466724836) true).map Grid.toRows)
def box27686_8_gram661_right : Option (Grid 12) := box27686_8_gram661_rightRows.map Grid.ofRows
theorem box27686_8_gram661_right_eq : splitChild? row27686Orientation.signs box27686_8_gram660_left 0 0 1 7 (-88234466724836) true = box27686_8_gram661_right := by decide +kernel

theorem box27686_8_gram704_run : box27686_8_gram660_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram660_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram660_right

def box27686_8_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_right 0 0 1 7 (-88234466724836) false).map Grid.toRows)
def box27686_8_gram704_left : Option (Grid 12) := box27686_8_gram704_leftRows.map Grid.ofRows
theorem box27686_8_gram704_left_eq : splitChild? row27686Orientation.signs box27686_8_gram660_right 0 0 1 7 (-88234466724836) false = box27686_8_gram704_left := by decide +kernel

def box27686_8_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram660_right 0 0 1 7 (-88234466724836) true).map Grid.toRows)
def box27686_8_gram704_right : Option (Grid 12) := box27686_8_gram704_rightRows.map Grid.ofRows
theorem box27686_8_gram704_right_eq : splitChild? row27686Orientation.signs box27686_8_gram660_right 0 0 1 7 (-88234466724836) true = box27686_8_gram704_right := by decide +kernel

def box27686_8_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram659_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_8_gram739_run0 : Option (Grid 12) := box27686_8_gram739_run0Rows.map Grid.ofRows
theorem box27686_8_gram739_run0_eq : (box27686_8_gram659_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_8_gram739_run0 := by decide +kernel

theorem box27686_8_gram739_run : box27686_8_gram659_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_8_gram739_run0 :=
  box27686_8_gram739_run0_eq

def box27686_8_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram739_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
def box27686_8_gram739_left : Option (Grid 12) := box27686_8_gram739_leftRows.map Grid.ofRows
theorem box27686_8_gram739_left_eq : splitChild? row27686Orientation.signs box27686_8_gram739_run0 0 0 3 7 (36761313329966) false = box27686_8_gram739_left := by decide +kernel

def box27686_8_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram739_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
def box27686_8_gram739_right : Option (Grid 12) := box27686_8_gram739_rightRows.map Grid.ofRows
theorem box27686_8_gram739_right_eq : splitChild? row27686Orientation.signs box27686_8_gram739_run0 0 0 3 7 (36761313329966) true = box27686_8_gram739_right := by decide +kernel

theorem box27686_8_gram770_run : box27686_8_gram658_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram658_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram658_right

def box27686_8_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram658_right 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram770_left : Option (Grid 12) := box27686_8_gram770_leftRows.map Grid.ofRows
theorem box27686_8_gram770_left_eq : splitChild? row27686Orientation.signs box27686_8_gram658_right 0 0 1 10 (158563993521760) false = box27686_8_gram770_left := by decide +kernel

def box27686_8_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram658_right 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram770_right : Option (Grid 12) := box27686_8_gram770_rightRows.map Grid.ofRows
theorem box27686_8_gram770_right_eq : splitChild? row27686Orientation.signs box27686_8_gram658_right 0 0 1 10 (158563993521760) true = box27686_8_gram770_right := by decide +kernel

def box27686_8_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram770_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
def box27686_8_gram771_run0 : Option (Grid 12) := box27686_8_gram771_run0Rows.map Grid.ofRows
theorem box27686_8_gram771_run0_eq : (box27686_8_gram770_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_8_gram771_run0 := by decide +kernel

theorem box27686_8_gram771_run : box27686_8_gram770_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_8_gram771_run0 :=
  box27686_8_gram771_run0_eq

def box27686_8_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram771_run0 0 0 3 7 (36761313329966) false).map Grid.toRows)
def box27686_8_gram771_left : Option (Grid 12) := box27686_8_gram771_leftRows.map Grid.ofRows
theorem box27686_8_gram771_left_eq : splitChild? row27686Orientation.signs box27686_8_gram771_run0 0 0 3 7 (36761313329966) false = box27686_8_gram771_left := by decide +kernel

def box27686_8_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram771_run0 0 0 3 7 (36761313329966) true).map Grid.toRows)
def box27686_8_gram771_right : Option (Grid 12) := box27686_8_gram771_rightRows.map Grid.ofRows
theorem box27686_8_gram771_right_eq : splitChild? row27686Orientation.signs box27686_8_gram771_run0 0 0 3 7 (36761313329966) true = box27686_8_gram771_right := by decide +kernel

def box27686_8_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram771_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
def box27686_8_gram789_run0 : Option (Grid 12) := box27686_8_gram789_run0Rows.map Grid.ofRows
theorem box27686_8_gram789_run0_eq : (box27686_8_gram771_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_8_gram789_run0 := by decide +kernel

theorem box27686_8_gram789_run : box27686_8_gram771_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_8_gram789_run0 :=
  box27686_8_gram789_run0_eq

def box27686_8_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram789_run0 0 0 1 7 (-41348115526886) false).map Grid.toRows)
def box27686_8_gram789_left : Option (Grid 12) := box27686_8_gram789_leftRows.map Grid.ofRows
theorem box27686_8_gram789_left_eq : splitChild? row27686Orientation.signs box27686_8_gram789_run0 0 0 1 7 (-41348115526886) false = box27686_8_gram789_left := by decide +kernel

def box27686_8_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram789_run0 0 0 1 7 (-41348115526886) true).map Grid.toRows)
def box27686_8_gram789_right : Option (Grid 12) := box27686_8_gram789_rightRows.map Grid.ofRows
theorem box27686_8_gram789_right_eq : splitChild? row27686Orientation.signs box27686_8_gram789_run0 0 0 1 7 (-41348115526886) true = box27686_8_gram789_right := by decide +kernel

def box27686_8_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram789_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130))).map Grid.toRows)
def box27686_8_gram790_run0 : Option (Grid 12) := box27686_8_gram790_run0Rows.map Grid.ofRows
theorem box27686_8_gram790_run0_eq : (box27686_8_gram789_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130)) = box27686_8_gram790_run0 := by decide +kernel

theorem box27686_8_gram790_run : box27686_8_gram789_left.bind (run row27686Orientation.signs 8 0x21732130321021732130321021732130) = box27686_8_gram790_run0 :=
  box27686_8_gram790_run0_eq

def box27686_8_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram790_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
def box27686_8_gram790_left : Option (Grid 12) := box27686_8_gram790_leftRows.map Grid.ofRows
theorem box27686_8_gram790_left_eq : splitChild? row27686Orientation.signs box27686_8_gram790_run0 0 0 1 10 (135120817922785) false = box27686_8_gram790_left := by decide +kernel

def box27686_8_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram790_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
def box27686_8_gram790_right : Option (Grid 12) := box27686_8_gram790_rightRows.map Grid.ofRows
theorem box27686_8_gram790_right_eq : splitChild? row27686Orientation.signs box27686_8_gram790_run0 0 0 1 10 (135120817922785) true = box27686_8_gram790_right := by decide +kernel

theorem box27686_8_gram835_run : box27686_8_gram657_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram657_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram657_right

def box27686_8_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram657_right 0 0 1 7 (-64791291125861) false).map Grid.toRows)
def box27686_8_gram835_left : Option (Grid 12) := box27686_8_gram835_leftRows.map Grid.ofRows
theorem box27686_8_gram835_left_eq : splitChild? row27686Orientation.signs box27686_8_gram657_right 0 0 1 7 (-64791291125861) false = box27686_8_gram835_left := by decide +kernel

def box27686_8_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram657_right 0 0 1 7 (-64791291125861) true).map Grid.toRows)
def box27686_8_gram835_right : Option (Grid 12) := box27686_8_gram835_rightRows.map Grid.ofRows
theorem box27686_8_gram835_right_eq : splitChild? row27686Orientation.signs box27686_8_gram657_right 0 0 1 7 (-64791291125861) true = box27686_8_gram835_right := by decide +kernel

theorem box27686_8_gram836_run : box27686_8_gram835_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram835_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram835_left

def box27686_8_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram835_left 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram836_left : Option (Grid 12) := box27686_8_gram836_leftRows.map Grid.ofRows
theorem box27686_8_gram836_left_eq : splitChild? row27686Orientation.signs box27686_8_gram835_left 0 0 1 10 (158563993521760) false = box27686_8_gram836_left := by decide +kernel

def box27686_8_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram835_left 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram836_right : Option (Grid 12) := box27686_8_gram836_rightRows.map Grid.ofRows
theorem box27686_8_gram836_right_eq : splitChild? row27686Orientation.signs box27686_8_gram835_left 0 0 1 10 (158563993521760) true = box27686_8_gram836_right := by decide +kernel

def box27686_8_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram836_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_8_gram837_run0 : Option (Grid 12) := box27686_8_gram837_run0Rows.map Grid.ofRows
theorem box27686_8_gram837_run0_eq : (box27686_8_gram836_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram837_run0 := by decide +kernel

theorem box27686_8_gram837_run : box27686_8_gram836_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram837_run0 :=
  box27686_8_gram837_run0_eq

def box27686_8_gram837_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram837_run0 0 0 3 7 (84958179441322) false).map Grid.toRows)
def box27686_8_gram837_left : Option (Grid 12) := box27686_8_gram837_leftRows.map Grid.ofRows
theorem box27686_8_gram837_left_eq : splitChild? row27686Orientation.signs box27686_8_gram837_run0 0 0 3 7 (84958179441322) false = box27686_8_gram837_left := by decide +kernel

def box27686_8_gram837_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram837_run0 0 0 3 7 (84958179441322) true).map Grid.toRows)
def box27686_8_gram837_right : Option (Grid 12) := box27686_8_gram837_rightRows.map Grid.ofRows
theorem box27686_8_gram837_right_eq : splitChild? row27686Orientation.signs box27686_8_gram837_run0 0 0 3 7 (84958179441322) true = box27686_8_gram837_right := by decide +kernel

theorem box27686_8_gram893_run : box27686_8_gram835_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram835_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram835_right

def box27686_8_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram835_right 0 0 1 10 (158563993521760) false).map Grid.toRows)
def box27686_8_gram893_left : Option (Grid 12) := box27686_8_gram893_leftRows.map Grid.ofRows
theorem box27686_8_gram893_left_eq : splitChild? row27686Orientation.signs box27686_8_gram835_right 0 0 1 10 (158563993521760) false = box27686_8_gram893_left := by decide +kernel

def box27686_8_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram835_right 0 0 1 10 (158563993521760) true).map Grid.toRows)
def box27686_8_gram893_right : Option (Grid 12) := box27686_8_gram893_rightRows.map Grid.ofRows
theorem box27686_8_gram893_right_eq : splitChild? row27686Orientation.signs box27686_8_gram835_right 0 0 1 10 (158563993521760) true = box27686_8_gram893_right := by decide +kernel

theorem box27686_8_gram894_run : box27686_8_gram893_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram893_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram893_left

def box27686_8_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram893_left 0 0 3 7 (84958179441322) false).map Grid.toRows)
def box27686_8_gram894_left : Option (Grid 12) := box27686_8_gram894_leftRows.map Grid.ofRows
theorem box27686_8_gram894_left_eq : splitChild? row27686Orientation.signs box27686_8_gram893_left 0 0 3 7 (84958179441322) false = box27686_8_gram894_left := by decide +kernel

def box27686_8_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram893_left 0 0 3 7 (84958179441322) true).map Grid.toRows)
def box27686_8_gram894_right : Option (Grid 12) := box27686_8_gram894_rightRows.map Grid.ofRows
theorem box27686_8_gram894_right_eq : splitChild? row27686Orientation.signs box27686_8_gram893_left 0 0 3 7 (84958179441322) true = box27686_8_gram894_right := by decide +kernel

theorem box27686_8_gram895_run : box27686_8_gram894_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram894_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram894_left

def box27686_8_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram894_left 0 0 1 7 (-41348115526886) false).map Grid.toRows)
def box27686_8_gram895_left : Option (Grid 12) := box27686_8_gram895_leftRows.map Grid.ofRows
theorem box27686_8_gram895_left_eq : splitChild? row27686Orientation.signs box27686_8_gram894_left 0 0 1 7 (-41348115526886) false = box27686_8_gram895_left := by decide +kernel

def box27686_8_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram894_left 0 0 1 7 (-41348115526886) true).map Grid.toRows)
def box27686_8_gram895_right : Option (Grid 12) := box27686_8_gram895_rightRows.map Grid.ofRows
theorem box27686_8_gram895_right_eq : splitChild? row27686Orientation.signs box27686_8_gram894_left 0 0 1 7 (-41348115526886) true = box27686_8_gram895_right := by decide +kernel

def box27686_8_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram895_left.bind (run row27686Orientation.signs 2 0x95415471))).map Grid.toRows)
def box27686_8_gram896_run0 : Option (Grid 12) := box27686_8_gram896_run0Rows.map Grid.ofRows
theorem box27686_8_gram896_run0_eq : (box27686_8_gram895_left.bind (run row27686Orientation.signs 2 0x95415471)) = box27686_8_gram896_run0 := by decide +kernel

theorem box27686_8_gram896_run : box27686_8_gram895_left.bind (run row27686Orientation.signs 2 0x95415471) = box27686_8_gram896_run0 :=
  box27686_8_gram896_run0_eq

def box27686_8_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram896_run0 0 0 1 10 (135120817922785) false).map Grid.toRows)
def box27686_8_gram896_left : Option (Grid 12) := box27686_8_gram896_leftRows.map Grid.ofRows
theorem box27686_8_gram896_left_eq : splitChild? row27686Orientation.signs box27686_8_gram896_run0 0 0 1 10 (135120817922785) false = box27686_8_gram896_left := by decide +kernel

def box27686_8_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram896_run0 0 0 1 10 (135120817922785) true).map Grid.toRows)
def box27686_8_gram896_right : Option (Grid 12) := box27686_8_gram896_rightRows.map Grid.ofRows
theorem box27686_8_gram896_right_eq : splitChild? row27686Orientation.signs box27686_8_gram896_run0 0 0 1 10 (135120817922785) true = box27686_8_gram896_right := by decide +kernel

theorem box27686_8_gram934_run : box27686_8_gram894_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram894_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram894_right

def box27686_8_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram894_right 0 0 1 7 (-41348115526886) false).map Grid.toRows)
def box27686_8_gram934_left : Option (Grid 12) := box27686_8_gram934_leftRows.map Grid.ofRows
theorem box27686_8_gram934_left_eq : splitChild? row27686Orientation.signs box27686_8_gram894_right 0 0 1 7 (-41348115526886) false = box27686_8_gram934_left := by decide +kernel

def box27686_8_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram894_right 0 0 1 7 (-41348115526886) true).map Grid.toRows)
def box27686_8_gram934_right : Option (Grid 12) := box27686_8_gram934_rightRows.map Grid.ofRows
theorem box27686_8_gram934_right_eq : splitChild? row27686Orientation.signs box27686_8_gram894_right 0 0 1 7 (-41348115526886) true = box27686_8_gram934_right := by decide +kernel

theorem box27686_8_gram978_run : box27686_8_gram344_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram344_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram344_right

def box27686_8_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram344_right 0 0 1 10 (111677642323810) false).map Grid.toRows)
def box27686_8_gram978_left : Option (Grid 12) := box27686_8_gram978_leftRows.map Grid.ofRows
theorem box27686_8_gram978_left_eq : splitChild? row27686Orientation.signs box27686_8_gram344_right 0 0 1 10 (111677642323810) false = box27686_8_gram978_left := by decide +kernel

def box27686_8_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram344_right 0 0 1 10 (111677642323810) true).map Grid.toRows)
def box27686_8_gram978_right : Option (Grid 12) := box27686_8_gram978_rightRows.map Grid.ofRows
theorem box27686_8_gram978_right_eq : splitChild? row27686Orientation.signs box27686_8_gram344_right 0 0 1 10 (111677642323810) true = box27686_8_gram978_right := by decide +kernel

theorem box27686_8_gram979_run : box27686_8_gram978_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram978_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram978_left

def box27686_8_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram978_left 0 0 1 7 (-88212139083269) false).map Grid.toRows)
def box27686_8_gram979_left : Option (Grid 12) := box27686_8_gram979_leftRows.map Grid.ofRows
theorem box27686_8_gram979_left_eq : splitChild? row27686Orientation.signs box27686_8_gram978_left 0 0 1 7 (-88212139083269) false = box27686_8_gram979_left := by decide +kernel

def box27686_8_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram978_left 0 0 1 7 (-88212139083269) true).map Grid.toRows)
def box27686_8_gram979_right : Option (Grid 12) := box27686_8_gram979_rightRows.map Grid.ofRows
theorem box27686_8_gram979_right_eq : splitChild? row27686Orientation.signs box27686_8_gram978_left 0 0 1 7 (-88212139083269) true = box27686_8_gram979_right := by decide +kernel

theorem box27686_8_gram981_run : box27686_8_gram979_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram979_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram979_right

def box27686_8_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram979_right 0 0 3 7 (157253478608355) false).map Grid.toRows)
def box27686_8_gram981_left : Option (Grid 12) := box27686_8_gram981_leftRows.map Grid.ofRows
theorem box27686_8_gram981_left_eq : splitChild? row27686Orientation.signs box27686_8_gram979_right 0 0 3 7 (157253478608355) false = box27686_8_gram981_left := by decide +kernel

def box27686_8_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram979_right 0 0 3 7 (157253478608355) true).map Grid.toRows)
def box27686_8_gram981_right : Option (Grid 12) := box27686_8_gram981_rightRows.map Grid.ofRows
theorem box27686_8_gram981_right_eq : splitChild? row27686Orientation.signs box27686_8_gram979_right 0 0 3 7 (157253478608355) true = box27686_8_gram981_right := by decide +kernel

theorem box27686_8_gram982_run : box27686_8_gram981_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram981_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram981_left

def box27686_8_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram981_left 0 0 1 10 (64791291125860) false).map Grid.toRows)
def box27686_8_gram982_left : Option (Grid 12) := box27686_8_gram982_leftRows.map Grid.ofRows
theorem box27686_8_gram982_left_eq : splitChild? row27686Orientation.signs box27686_8_gram981_left 0 0 1 10 (64791291125860) false = box27686_8_gram982_left := by decide +kernel

def box27686_8_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram981_left 0 0 1 10 (64791291125860) true).map Grid.toRows)
def box27686_8_gram982_right : Option (Grid 12) := box27686_8_gram982_rightRows.map Grid.ofRows
theorem box27686_8_gram982_right_eq : splitChild? row27686Orientation.signs box27686_8_gram981_left 0 0 1 10 (64791291125860) true = box27686_8_gram982_right := by decide +kernel

def box27686_8_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram982_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_8_gram994_run0 : Option (Grid 12) := box27686_8_gram994_run0Rows.map Grid.ofRows
theorem box27686_8_gram994_run0_eq : (box27686_8_gram982_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_8_gram994_run0 := by decide +kernel

theorem box27686_8_gram994_run : box27686_8_gram982_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_8_gram994_run0 :=
  box27686_8_gram994_run0_eq

def box27686_8_gram994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram994_run0 0 0 1 7 (-53058539505590) false).map Grid.toRows)
def box27686_8_gram994_left : Option (Grid 12) := box27686_8_gram994_leftRows.map Grid.ofRows
theorem box27686_8_gram994_left_eq : splitChild? row27686Orientation.signs box27686_8_gram994_run0 0 0 1 7 (-53058539505590) false = box27686_8_gram994_left := by decide +kernel

def box27686_8_gram994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram994_run0 0 0 1 7 (-53058539505590) true).map Grid.toRows)
def box27686_8_gram994_right : Option (Grid 12) := box27686_8_gram994_rightRows.map Grid.ofRows
theorem box27686_8_gram994_right_eq : splitChild? row27686Orientation.signs box27686_8_gram994_run0 0 0 1 7 (-53058539505590) true = box27686_8_gram994_right := by decide +kernel

def box27686_8_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram994_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_8_gram1000_run0 : Option (Grid 12) := box27686_8_gram1000_run0Rows.map Grid.ofRows
theorem box27686_8_gram1000_run0_eq : (box27686_8_gram994_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_8_gram1000_run0 := by decide +kernel

theorem box27686_8_gram1000_run : box27686_8_gram994_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_8_gram1000_run0 :=
  box27686_8_gram1000_run0_eq

def box27686_8_gram1000_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1000_run0 0 0 3 7 (133155045552677) false).map Grid.toRows)
def box27686_8_gram1000_left : Option (Grid 12) := box27686_8_gram1000_leftRows.map Grid.ofRows
theorem box27686_8_gram1000_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1000_run0 0 0 3 7 (133155045552677) false = box27686_8_gram1000_left := by decide +kernel

def box27686_8_gram1000_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1000_run0 0 0 3 7 (133155045552677) true).map Grid.toRows)
def box27686_8_gram1000_right : Option (Grid 12) := box27686_8_gram1000_rightRows.map Grid.ofRows
theorem box27686_8_gram1000_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1000_run0 0 0 3 7 (133155045552677) true = box27686_8_gram1000_right := by decide +kernel

theorem box27686_8_gram1001_run : box27686_8_gram1000_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1000_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1000_left

def box27686_8_gram1001_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1000_left 0 0 1 10 (88234466724835) false).map Grid.toRows)
def box27686_8_gram1001_left : Option (Grid 12) := box27686_8_gram1001_leftRows.map Grid.ofRows
theorem box27686_8_gram1001_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1000_left 0 0 1 10 (88234466724835) false = box27686_8_gram1001_left := by decide +kernel

def box27686_8_gram1001_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1000_left 0 0 1 10 (88234466724835) true).map Grid.toRows)
def box27686_8_gram1001_right : Option (Grid 12) := box27686_8_gram1001_rightRows.map Grid.ofRows
theorem box27686_8_gram1001_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1000_left 0 0 1 10 (88234466724835) true = box27686_8_gram1001_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
