module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27686_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27686Pattern row27686Cuts (204896190859312, 205080908812778)))).map Grid.toRows)
def box27686_6_start : Option (Grid 12) := box27686_6_startRows.map Grid.ofRows
theorem box27686_6_start_eq : (some (angleStart row27686Pattern row27686Cuts (204896190859312, 205080908812778))) = box27686_6_start := by decide +kernel

def box27686_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210))).map Grid.toRows)
def box27686_6_gram0_run0 : Option (Grid 12) := box27686_6_gram0_run0Rows.map Grid.ofRows
theorem box27686_6_gram0_run0_eq : (box27686_6_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210)) = box27686_6_gram0_run0 := by decide +kernel

theorem box27686_6_gram0_run : box27686_6_start.bind (run row27686Orientation.signs 8 0x32102130321064724390914021303210) = box27686_6_gram0_run0 :=
  box27686_6_gram0_run0_eq

def box27686_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_run0 0 0 3 7 (11857051386660) false).map Grid.toRows)
def box27686_6_gram0_left : Option (Grid 12) := box27686_6_gram0_leftRows.map Grid.ofRows
theorem box27686_6_gram0_left_eq : splitChild? row27686Orientation.signs box27686_6_gram0_run0 0 0 3 7 (11857051386660) false = box27686_6_gram0_left := by decide +kernel

def box27686_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_run0 0 0 3 7 (11857051386660) true).map Grid.toRows)
def box27686_6_gram0_right : Option (Grid 12) := box27686_6_gram0_rightRows.map Grid.ofRows
theorem box27686_6_gram0_right_eq : splitChild? row27686Orientation.signs box27686_6_gram0_run0 0 0 3 7 (11857051386660) true = box27686_6_gram0_right := by decide +kernel

theorem box27686_6_gram1_run : box27686_6_gram0_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram0_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram0_left

def box27686_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_left 0 0 3 7 (-84754877326399) false).map Grid.toRows)
def box27686_6_gram1_left : Option (Grid 12) := box27686_6_gram1_leftRows.map Grid.ofRows
theorem box27686_6_gram1_left_eq : splitChild? row27686Orientation.signs box27686_6_gram0_left 0 0 3 7 (-84754877326399) false = box27686_6_gram1_left := by decide +kernel

def box27686_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_left 0 0 3 7 (-84754877326399) true).map Grid.toRows)
def box27686_6_gram1_right : Option (Grid 12) := box27686_6_gram1_rightRows.map Grid.ofRows
theorem box27686_6_gram1_right_eq : splitChild? row27686Orientation.signs box27686_6_gram0_left 0 0 3 7 (-84754877326399) true = box27686_6_gram1_right := by decide +kernel

theorem box27686_6_gram19_run : box27686_6_gram1_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram1_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram1_right

def box27686_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram1_right 0 0 1 7 (-110954586984710) false).map Grid.toRows)
def box27686_6_gram19_left : Option (Grid 12) := box27686_6_gram19_leftRows.map Grid.ofRows
theorem box27686_6_gram19_left_eq : splitChild? row27686Orientation.signs box27686_6_gram1_right 0 0 1 7 (-110954586984710) false = box27686_6_gram19_left := by decide +kernel

def box27686_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram1_right 0 0 1 7 (-110954586984710) true).map Grid.toRows)
def box27686_6_gram19_right : Option (Grid 12) := box27686_6_gram19_rightRows.map Grid.ofRows
theorem box27686_6_gram19_right_eq : splitChild? row27686Orientation.signs box27686_6_gram1_right 0 0 1 7 (-110954586984710) true = box27686_6_gram19_right := by decide +kernel

def box27686_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram19_left.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
def box27686_6_gram20_run0 : Option (Grid 12) := box27686_6_gram20_run0Rows.map Grid.ofRows
theorem box27686_6_gram20_run0_eq : (box27686_6_gram19_left.bind (run row27686Orientation.signs 1 0x9174)) = box27686_6_gram20_run0 := by decide +kernel

theorem box27686_6_gram20_run : box27686_6_gram19_left.bind (run row27686Orientation.signs 1 0x9174) = box27686_6_gram20_run0 :=
  box27686_6_gram20_run0_eq

def box27686_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_run0 0 0 1 10 (110954586984710) false).map Grid.toRows)
def box27686_6_gram20_left : Option (Grid 12) := box27686_6_gram20_leftRows.map Grid.ofRows
theorem box27686_6_gram20_left_eq : splitChild? row27686Orientation.signs box27686_6_gram20_run0 0 0 1 10 (110954586984710) false = box27686_6_gram20_left := by decide +kernel

def box27686_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_run0 0 0 1 10 (110954586984710) true).map Grid.toRows)
def box27686_6_gram20_right : Option (Grid 12) := box27686_6_gram20_rightRows.map Grid.ofRows
theorem box27686_6_gram20_right_eq : splitChild? row27686Orientation.signs box27686_6_gram20_run0 0 0 1 10 (110954586984710) true = box27686_6_gram20_right := by decide +kernel

theorem box27686_6_gram78_run : box27686_6_gram20_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram20_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram20_right

def box27686_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_right 0 0 3 7 (-36448912969870) false).map Grid.toRows)
def box27686_6_gram78_left : Option (Grid 12) := box27686_6_gram78_leftRows.map Grid.ofRows
theorem box27686_6_gram78_left_eq : splitChild? row27686Orientation.signs box27686_6_gram20_right 0 0 3 7 (-36448912969870) false = box27686_6_gram78_left := by decide +kernel

def box27686_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram20_right 0 0 3 7 (-36448912969870) true).map Grid.toRows)
def box27686_6_gram78_right : Option (Grid 12) := box27686_6_gram78_rightRows.map Grid.ofRows
theorem box27686_6_gram78_right_eq : splitChild? row27686Orientation.signs box27686_6_gram20_right 0 0 3 7 (-36448912969870) true = box27686_6_gram78_right := by decide +kernel

theorem box27686_6_gram96_run : box27686_6_gram78_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram78_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram78_right

def box27686_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram78_right 0 0 1 7 (-158017747898744) false).map Grid.toRows)
def box27686_6_gram96_left : Option (Grid 12) := box27686_6_gram96_leftRows.map Grid.ofRows
theorem box27686_6_gram96_left_eq : splitChild? row27686Orientation.signs box27686_6_gram78_right 0 0 1 7 (-158017747898744) false = box27686_6_gram96_left := by decide +kernel

def box27686_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram78_right 0 0 1 7 (-158017747898744) true).map Grid.toRows)
def box27686_6_gram96_right : Option (Grid 12) := box27686_6_gram96_rightRows.map Grid.ofRows
theorem box27686_6_gram96_right_eq : splitChild? row27686Orientation.signs box27686_6_gram78_right 0 0 1 7 (-158017747898744) true = box27686_6_gram96_right := by decide +kernel

theorem box27686_6_gram112_run : box27686_6_gram96_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram96_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram96_right

def box27686_6_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram96_right 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram112_left : Option (Grid 12) := box27686_6_gram112_leftRows.map Grid.ofRows
theorem box27686_6_gram112_left_eq : splitChild? row27686Orientation.signs box27686_6_gram96_right 0 0 1 10 (158017747898744) false = box27686_6_gram112_left := by decide +kernel

def box27686_6_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram96_right 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram112_right : Option (Grid 12) := box27686_6_gram112_rightRows.map Grid.ofRows
theorem box27686_6_gram112_right_eq : splitChild? row27686Orientation.signs box27686_6_gram96_right 0 0 1 10 (158017747898744) true = box27686_6_gram112_right := by decide +kernel

theorem box27686_6_gram163_run : box27686_6_gram19_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram19_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram19_right

def box27686_6_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram19_right 0 0 1 10 (110954586984710) false).map Grid.toRows)
def box27686_6_gram163_left : Option (Grid 12) := box27686_6_gram163_leftRows.map Grid.ofRows
theorem box27686_6_gram163_left_eq : splitChild? row27686Orientation.signs box27686_6_gram19_right 0 0 1 10 (110954586984710) false = box27686_6_gram163_left := by decide +kernel

def box27686_6_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram19_right 0 0 1 10 (110954586984710) true).map Grid.toRows)
def box27686_6_gram163_right : Option (Grid 12) := box27686_6_gram163_rightRows.map Grid.ofRows
theorem box27686_6_gram163_right_eq : splitChild? row27686Orientation.signs box27686_6_gram19_right 0 0 1 10 (110954586984710) true = box27686_6_gram163_right := by decide +kernel

theorem box27686_6_gram211_run : box27686_6_gram163_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram163_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram163_right

def box27686_6_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram163_right 0 0 3 7 (-36448912969870) false).map Grid.toRows)
def box27686_6_gram211_left : Option (Grid 12) := box27686_6_gram211_leftRows.map Grid.ofRows
theorem box27686_6_gram211_left_eq : splitChild? row27686Orientation.signs box27686_6_gram163_right 0 0 3 7 (-36448912969870) false = box27686_6_gram211_left := by decide +kernel

def box27686_6_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram163_right 0 0 3 7 (-36448912969870) true).map Grid.toRows)
def box27686_6_gram211_right : Option (Grid 12) := box27686_6_gram211_rightRows.map Grid.ofRows
theorem box27686_6_gram211_right_eq : splitChild? row27686Orientation.signs box27686_6_gram163_right 0 0 3 7 (-36448912969870) true = box27686_6_gram211_right := by decide +kernel

def box27686_6_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram211_right.bind (run row27686Orientation.signs 1 0x7032))).map Grid.toRows)
def box27686_6_gram217_run0 : Option (Grid 12) := box27686_6_gram217_run0Rows.map Grid.ofRows
theorem box27686_6_gram217_run0_eq : (box27686_6_gram211_right.bind (run row27686Orientation.signs 1 0x7032)) = box27686_6_gram217_run0 := by decide +kernel

theorem box27686_6_gram217_run : box27686_6_gram211_right.bind (run row27686Orientation.signs 1 0x7032) = box27686_6_gram217_run0 :=
  box27686_6_gram217_run0_eq

def box27686_6_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram217_run0 0 0 1 7 (-63891426070676) false).map Grid.toRows)
def box27686_6_gram217_left : Option (Grid 12) := box27686_6_gram217_leftRows.map Grid.ofRows
theorem box27686_6_gram217_left_eq : splitChild? row27686Orientation.signs box27686_6_gram217_run0 0 0 1 7 (-63891426070676) false = box27686_6_gram217_left := by decide +kernel

def box27686_6_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram217_run0 0 0 1 7 (-63891426070676) true).map Grid.toRows)
def box27686_6_gram217_right : Option (Grid 12) := box27686_6_gram217_rightRows.map Grid.ofRows
theorem box27686_6_gram217_right_eq : splitChild? row27686Orientation.signs box27686_6_gram217_run0 0 0 1 7 (-63891426070676) true = box27686_6_gram217_right := by decide +kernel

theorem box27686_6_gram218_run : box27686_6_gram217_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram217_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram217_left

def box27686_6_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram217_left 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram218_left : Option (Grid 12) := box27686_6_gram218_leftRows.map Grid.ofRows
theorem box27686_6_gram218_left_eq : splitChild? row27686Orientation.signs box27686_6_gram217_left 0 0 1 10 (158017747898744) false = box27686_6_gram218_left := by decide +kernel

def box27686_6_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram217_left 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram218_right : Option (Grid 12) := box27686_6_gram218_rightRows.map Grid.ofRows
theorem box27686_6_gram218_right_eq : splitChild? row27686Orientation.signs box27686_6_gram217_left 0 0 1 10 (158017747898744) true = box27686_6_gram218_right := by decide +kernel

def box27686_6_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram218_left.bind (run row27686Orientation.signs 3 0x4375547175a1))).map Grid.toRows)
def box27686_6_gram219_run0 : Option (Grid 12) := box27686_6_gram219_run0Rows.map Grid.ofRows
theorem box27686_6_gram219_run0_eq : (box27686_6_gram218_left.bind (run row27686Orientation.signs 3 0x4375547175a1)) = box27686_6_gram219_run0 := by decide +kernel

theorem box27686_6_gram219_run : box27686_6_gram218_left.bind (run row27686Orientation.signs 3 0x4375547175a1) = box27686_6_gram219_run0 :=
  box27686_6_gram219_run0_eq

def box27686_6_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram219_run0 0 0 3 7 (-12295930791605) false).map Grid.toRows)
def box27686_6_gram219_left : Option (Grid 12) := box27686_6_gram219_leftRows.map Grid.ofRows
theorem box27686_6_gram219_left_eq : splitChild? row27686Orientation.signs box27686_6_gram219_run0 0 0 3 7 (-12295930791605) false = box27686_6_gram219_left := by decide +kernel

def box27686_6_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram219_run0 0 0 3 7 (-12295930791605) true).map Grid.toRows)
def box27686_6_gram219_right : Option (Grid 12) := box27686_6_gram219_rightRows.map Grid.ofRows
theorem box27686_6_gram219_right_eq : splitChild? row27686Orientation.signs box27686_6_gram219_run0 0 0 3 7 (-12295930791605) true = box27686_6_gram219_right := by decide +kernel

theorem box27686_6_gram237_run : box27686_6_gram219_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram219_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram219_right

def box27686_6_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram219_right 0 0 1 7 (-87423006527693) false).map Grid.toRows)
def box27686_6_gram237_left : Option (Grid 12) := box27686_6_gram237_leftRows.map Grid.ofRows
theorem box27686_6_gram237_left_eq : splitChild? row27686Orientation.signs box27686_6_gram219_right 0 0 1 7 (-87423006527693) false = box27686_6_gram237_left := by decide +kernel

def box27686_6_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram219_right 0 0 1 7 (-87423006527693) true).map Grid.toRows)
def box27686_6_gram237_right : Option (Grid 12) := box27686_6_gram237_rightRows.map Grid.ofRows
theorem box27686_6_gram237_right_eq : splitChild? row27686Orientation.signs box27686_6_gram219_right 0 0 1 7 (-87423006527693) true = box27686_6_gram237_right := by decide +kernel

theorem box27686_6_gram304_run : box27686_6_gram0_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram0_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram0_right

def box27686_6_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_right 0 0 3 7 (108468980099719) false).map Grid.toRows)
def box27686_6_gram304_left : Option (Grid 12) := box27686_6_gram304_leftRows.map Grid.ofRows
theorem box27686_6_gram304_left_eq : splitChild? row27686Orientation.signs box27686_6_gram0_right 0 0 3 7 (108468980099719) false = box27686_6_gram304_left := by decide +kernel

def box27686_6_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram0_right 0 0 3 7 (108468980099719) true).map Grid.toRows)
def box27686_6_gram304_right : Option (Grid 12) := box27686_6_gram304_rightRows.map Grid.ofRows
theorem box27686_6_gram304_right_eq : splitChild? row27686Orientation.signs box27686_6_gram0_right 0 0 3 7 (108468980099719) true = box27686_6_gram304_right := by decide +kernel

theorem box27686_6_gram305_run : box27686_6_gram304_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram304_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram304_left

def box27686_6_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram304_left 0 0 1 7 (-110954586984710) false).map Grid.toRows)
def box27686_6_gram305_left : Option (Grid 12) := box27686_6_gram305_leftRows.map Grid.ofRows
theorem box27686_6_gram305_left_eq : splitChild? row27686Orientation.signs box27686_6_gram304_left 0 0 1 7 (-110954586984710) false = box27686_6_gram305_left := by decide +kernel

def box27686_6_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram304_left 0 0 1 7 (-110954586984710) true).map Grid.toRows)
def box27686_6_gram305_right : Option (Grid 12) := box27686_6_gram305_rightRows.map Grid.ofRows
theorem box27686_6_gram305_right_eq : splitChild? row27686Orientation.signs box27686_6_gram304_left 0 0 1 7 (-110954586984710) true = box27686_6_gram305_right := by decide +kernel

def box27686_6_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram305_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
def box27686_6_gram306_run0 : Option (Grid 12) := box27686_6_gram306_run0Rows.map Grid.ofRows
theorem box27686_6_gram306_run0_eq : (box27686_6_gram305_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_6_gram306_run0 := by decide +kernel

theorem box27686_6_gram306_run : box27686_6_gram305_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_6_gram306_run0 :=
  box27686_6_gram306_run0_eq

def box27686_6_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_run0 0 0 1 10 (110954586984710) false).map Grid.toRows)
def box27686_6_gram306_left : Option (Grid 12) := box27686_6_gram306_leftRows.map Grid.ofRows
theorem box27686_6_gram306_left_eq : splitChild? row27686Orientation.signs box27686_6_gram306_run0 0 0 1 10 (110954586984710) false = box27686_6_gram306_left := by decide +kernel

def box27686_6_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram306_run0 0 0 1 10 (110954586984710) true).map Grid.toRows)
def box27686_6_gram306_right : Option (Grid 12) := box27686_6_gram306_rightRows.map Grid.ofRows
theorem box27686_6_gram306_right_eq : splitChild? row27686Orientation.signs box27686_6_gram306_run0 0 0 1 10 (110954586984710) true = box27686_6_gram306_right := by decide +kernel

theorem box27686_6_gram399_run : box27686_6_gram305_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram305_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram305_right

def box27686_6_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram305_right 0 0 1 10 (110954586984710) false).map Grid.toRows)
def box27686_6_gram399_left : Option (Grid 12) := box27686_6_gram399_leftRows.map Grid.ofRows
theorem box27686_6_gram399_left_eq : splitChild? row27686Orientation.signs box27686_6_gram305_right 0 0 1 10 (110954586984710) false = box27686_6_gram399_left := by decide +kernel

def box27686_6_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram305_right 0 0 1 10 (110954586984710) true).map Grid.toRows)
def box27686_6_gram399_right : Option (Grid 12) := box27686_6_gram399_rightRows.map Grid.ofRows
theorem box27686_6_gram399_right_eq : splitChild? row27686Orientation.signs box27686_6_gram305_right 0 0 1 10 (110954586984710) true = box27686_6_gram399_right := by decide +kernel

theorem box27686_6_gram400_run : box27686_6_gram399_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram399_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram399_left

def box27686_6_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram399_left 0 0 3 7 (60163015743189) false).map Grid.toRows)
def box27686_6_gram400_left : Option (Grid 12) := box27686_6_gram400_leftRows.map Grid.ofRows
theorem box27686_6_gram400_left_eq : splitChild? row27686Orientation.signs box27686_6_gram399_left 0 0 3 7 (60163015743189) false = box27686_6_gram400_left := by decide +kernel

def box27686_6_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram399_left 0 0 3 7 (60163015743189) true).map Grid.toRows)
def box27686_6_gram400_right : Option (Grid 12) := box27686_6_gram400_rightRows.map Grid.ofRows
theorem box27686_6_gram400_right_eq : splitChild? row27686Orientation.signs box27686_6_gram399_left 0 0 3 7 (60163015743189) true = box27686_6_gram400_right := by decide +kernel

theorem box27686_6_gram401_run : box27686_6_gram400_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram400_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram400_left

def box27686_6_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram400_left 0 0 1 7 (-63891426070676) false).map Grid.toRows)
def box27686_6_gram401_left : Option (Grid 12) := box27686_6_gram401_leftRows.map Grid.ofRows
theorem box27686_6_gram401_left_eq : splitChild? row27686Orientation.signs box27686_6_gram400_left 0 0 1 7 (-63891426070676) false = box27686_6_gram401_left := by decide +kernel

def box27686_6_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram400_left 0 0 1 7 (-63891426070676) true).map Grid.toRows)
def box27686_6_gram401_right : Option (Grid 12) := box27686_6_gram401_rightRows.map Grid.ofRows
theorem box27686_6_gram401_right_eq : splitChild? row27686Orientation.signs box27686_6_gram400_left 0 0 1 7 (-63891426070676) true = box27686_6_gram401_right := by decide +kernel

def box27686_6_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram401_right.bind (run row27686Orientation.signs 2 0x70327031))).map Grid.toRows)
def box27686_6_gram431_run0 : Option (Grid 12) := box27686_6_gram431_run0Rows.map Grid.ofRows
theorem box27686_6_gram431_run0_eq : (box27686_6_gram401_right.bind (run row27686Orientation.signs 2 0x70327031)) = box27686_6_gram431_run0 := by decide +kernel

theorem box27686_6_gram431_run : box27686_6_gram401_right.bind (run row27686Orientation.signs 2 0x70327031) = box27686_6_gram431_run0 :=
  box27686_6_gram431_run0_eq

def box27686_6_gram431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram431_run0 0 0 1 10 (63891426070676) false).map Grid.toRows)
def box27686_6_gram431_left : Option (Grid 12) := box27686_6_gram431_leftRows.map Grid.ofRows
theorem box27686_6_gram431_left_eq : splitChild? row27686Orientation.signs box27686_6_gram431_run0 0 0 1 10 (63891426070676) false = box27686_6_gram431_left := by decide +kernel

def box27686_6_gram431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram431_run0 0 0 1 10 (63891426070676) true).map Grid.toRows)
def box27686_6_gram431_right : Option (Grid 12) := box27686_6_gram431_rightRows.map Grid.ofRows
theorem box27686_6_gram431_right_eq : splitChild? row27686Orientation.signs box27686_6_gram431_run0 0 0 1 10 (63891426070676) true = box27686_6_gram431_right := by decide +kernel

theorem box27686_6_gram462_run : box27686_6_gram400_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram400_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram400_right

def box27686_6_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram400_right 0 0 1 7 (-63891426070676) false).map Grid.toRows)
def box27686_6_gram462_left : Option (Grid 12) := box27686_6_gram462_leftRows.map Grid.ofRows
theorem box27686_6_gram462_left_eq : splitChild? row27686Orientation.signs box27686_6_gram400_right 0 0 1 7 (-63891426070676) false = box27686_6_gram462_left := by decide +kernel

def box27686_6_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram400_right 0 0 1 7 (-63891426070676) true).map Grid.toRows)
def box27686_6_gram462_right : Option (Grid 12) := box27686_6_gram462_rightRows.map Grid.ofRows
theorem box27686_6_gram462_right_eq : splitChild? row27686Orientation.signs box27686_6_gram400_right 0 0 1 7 (-63891426070676) true = box27686_6_gram462_right := by decide +kernel

theorem box27686_6_gram498_run : box27686_6_gram462_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram462_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram462_right

def box27686_6_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram462_right 0 0 1 10 (63891426070676) false).map Grid.toRows)
def box27686_6_gram498_left : Option (Grid 12) := box27686_6_gram498_leftRows.map Grid.ofRows
theorem box27686_6_gram498_left_eq : splitChild? row27686Orientation.signs box27686_6_gram462_right 0 0 1 10 (63891426070676) false = box27686_6_gram498_left := by decide +kernel

def box27686_6_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram462_right 0 0 1 10 (63891426070676) true).map Grid.toRows)
def box27686_6_gram498_right : Option (Grid 12) := box27686_6_gram498_rightRows.map Grid.ofRows
theorem box27686_6_gram498_right_eq : splitChild? row27686Orientation.signs box27686_6_gram462_right 0 0 1 10 (63891426070676) true = box27686_6_gram498_right := by decide +kernel

def box27686_6_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram498_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
def box27686_6_gram499_run0 : Option (Grid 12) := box27686_6_gram499_run0Rows.map Grid.ofRows
theorem box27686_6_gram499_run0_eq : (box27686_6_gram498_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_6_gram499_run0 := by decide +kernel

theorem box27686_6_gram499_run : box27686_6_gram498_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_6_gram499_run0 :=
  box27686_6_gram499_run0_eq

def box27686_6_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram499_run0 0 0 3 7 (84315997921454) false).map Grid.toRows)
def box27686_6_gram499_left : Option (Grid 12) := box27686_6_gram499_leftRows.map Grid.ofRows
theorem box27686_6_gram499_left_eq : splitChild? row27686Orientation.signs box27686_6_gram499_run0 0 0 3 7 (84315997921454) false = box27686_6_gram499_left := by decide +kernel

def box27686_6_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram499_run0 0 0 3 7 (84315997921454) true).map Grid.toRows)
def box27686_6_gram499_right : Option (Grid 12) := box27686_6_gram499_rightRows.map Grid.ofRows
theorem box27686_6_gram499_right_eq : splitChild? row27686Orientation.signs box27686_6_gram499_run0 0 0 3 7 (84315997921454) true = box27686_6_gram499_right := by decide +kernel

theorem box27686_6_gram536_run : box27686_6_gram498_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram498_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram498_right

def box27686_6_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram498_right 0 0 3 7 (84315997921454) false).map Grid.toRows)
def box27686_6_gram536_left : Option (Grid 12) := box27686_6_gram536_leftRows.map Grid.ofRows
theorem box27686_6_gram536_left_eq : splitChild? row27686Orientation.signs box27686_6_gram498_right 0 0 3 7 (84315997921454) false = box27686_6_gram536_left := by decide +kernel

def box27686_6_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram498_right 0 0 3 7 (84315997921454) true).map Grid.toRows)
def box27686_6_gram536_right : Option (Grid 12) := box27686_6_gram536_rightRows.map Grid.ofRows
theorem box27686_6_gram536_right_eq : splitChild? row27686Orientation.signs box27686_6_gram498_right 0 0 3 7 (84315997921454) true = box27686_6_gram536_right := by decide +kernel

theorem box27686_6_gram560_run : box27686_6_gram536_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram536_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram536_right

def box27686_6_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram536_right 0 0 1 7 (-40359845613659) false).map Grid.toRows)
def box27686_6_gram560_left : Option (Grid 12) := box27686_6_gram560_leftRows.map Grid.ofRows
theorem box27686_6_gram560_left_eq : splitChild? row27686Orientation.signs box27686_6_gram536_right 0 0 1 7 (-40359845613659) false = box27686_6_gram560_left := by decide +kernel

def box27686_6_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram536_right 0 0 1 7 (-40359845613659) true).map Grid.toRows)
def box27686_6_gram560_right : Option (Grid 12) := box27686_6_gram560_rightRows.map Grid.ofRows
theorem box27686_6_gram560_right_eq : splitChild? row27686Orientation.signs box27686_6_gram536_right 0 0 1 7 (-40359845613659) true = box27686_6_gram560_right := by decide +kernel

theorem box27686_6_gram566_run : box27686_6_gram560_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram560_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram560_right

def box27686_6_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram560_right 0 0 1 10 (87423006527693) false).map Grid.toRows)
def box27686_6_gram566_left : Option (Grid 12) := box27686_6_gram566_leftRows.map Grid.ofRows
theorem box27686_6_gram566_left_eq : splitChild? row27686Orientation.signs box27686_6_gram560_right 0 0 1 10 (87423006527693) false = box27686_6_gram566_left := by decide +kernel

def box27686_6_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram560_right 0 0 1 10 (87423006527693) true).map Grid.toRows)
def box27686_6_gram566_right : Option (Grid 12) := box27686_6_gram566_rightRows.map Grid.ofRows
theorem box27686_6_gram566_right_eq : splitChild? row27686Orientation.signs box27686_6_gram560_right 0 0 1 10 (87423006527693) true = box27686_6_gram566_right := by decide +kernel

theorem box27686_6_gram586_run : box27686_6_gram566_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram566_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram566_right

def box27686_6_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram566_right 0 0 3 7 (96392489010586) false).map Grid.toRows)
def box27686_6_gram586_left : Option (Grid 12) := box27686_6_gram586_leftRows.map Grid.ofRows
theorem box27686_6_gram586_left_eq : splitChild? row27686Orientation.signs box27686_6_gram566_right 0 0 3 7 (96392489010586) false = box27686_6_gram586_left := by decide +kernel

def box27686_6_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram566_right 0 0 3 7 (96392489010586) true).map Grid.toRows)
def box27686_6_gram586_right : Option (Grid 12) := box27686_6_gram586_rightRows.map Grid.ofRows
theorem box27686_6_gram586_right_eq : splitChild? row27686Orientation.signs box27686_6_gram566_right 0 0 3 7 (96392489010586) true = box27686_6_gram586_right := by decide +kernel

theorem box27686_6_gram605_run : box27686_6_gram399_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram399_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram399_right

def box27686_6_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram399_right 0 0 3 7 (60163015743189) false).map Grid.toRows)
def box27686_6_gram605_left : Option (Grid 12) := box27686_6_gram605_leftRows.map Grid.ofRows
theorem box27686_6_gram605_left_eq : splitChild? row27686Orientation.signs box27686_6_gram399_right 0 0 3 7 (60163015743189) false = box27686_6_gram605_left := by decide +kernel

def box27686_6_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram399_right 0 0 3 7 (60163015743189) true).map Grid.toRows)
def box27686_6_gram605_right : Option (Grid 12) := box27686_6_gram605_rightRows.map Grid.ofRows
theorem box27686_6_gram605_right_eq : splitChild? row27686Orientation.signs box27686_6_gram399_right 0 0 3 7 (60163015743189) true = box27686_6_gram605_right := by decide +kernel

theorem box27686_6_gram606_run : box27686_6_gram605_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram605_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram605_left

def box27686_6_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram605_left 0 0 1 7 (-63891426070676) false).map Grid.toRows)
def box27686_6_gram606_left : Option (Grid 12) := box27686_6_gram606_leftRows.map Grid.ofRows
theorem box27686_6_gram606_left_eq : splitChild? row27686Orientation.signs box27686_6_gram605_left 0 0 1 7 (-63891426070676) false = box27686_6_gram606_left := by decide +kernel

def box27686_6_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram605_left 0 0 1 7 (-63891426070676) true).map Grid.toRows)
def box27686_6_gram606_right : Option (Grid 12) := box27686_6_gram606_rightRows.map Grid.ofRows
theorem box27686_6_gram606_right_eq : splitChild? row27686Orientation.signs box27686_6_gram605_left 0 0 1 7 (-63891426070676) true = box27686_6_gram606_right := by decide +kernel

theorem box27686_6_gram607_run : box27686_6_gram606_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram606_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram606_left

def box27686_6_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram606_left 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram607_left : Option (Grid 12) := box27686_6_gram607_leftRows.map Grid.ofRows
theorem box27686_6_gram607_left_eq : splitChild? row27686Orientation.signs box27686_6_gram606_left 0 0 1 10 (158017747898744) false = box27686_6_gram607_left := by decide +kernel

def box27686_6_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram606_left 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram607_right : Option (Grid 12) := box27686_6_gram607_rightRows.map Grid.ofRows
theorem box27686_6_gram607_right_eq : splitChild? row27686Orientation.signs box27686_6_gram606_left 0 0 1 10 (158017747898744) true = box27686_6_gram607_right := by decide +kernel

def box27686_6_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram607_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_6_gram608_run0 : Option (Grid 12) := box27686_6_gram608_run0Rows.map Grid.ofRows
theorem box27686_6_gram608_run0_eq : (box27686_6_gram607_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram608_run0 := by decide +kernel

theorem box27686_6_gram608_run : box27686_6_gram607_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram608_run0 :=
  box27686_6_gram608_run0_eq

def box27686_6_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_run0 0 0 3 7 (36010033564924) false).map Grid.toRows)
def box27686_6_gram608_left : Option (Grid 12) := box27686_6_gram608_leftRows.map Grid.ofRows
theorem box27686_6_gram608_left_eq : splitChild? row27686Orientation.signs box27686_6_gram608_run0 0 0 3 7 (36010033564924) false = box27686_6_gram608_left := by decide +kernel

def box27686_6_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_run0 0 0 3 7 (36010033564924) true).map Grid.toRows)
def box27686_6_gram608_right : Option (Grid 12) := box27686_6_gram608_rightRows.map Grid.ofRows
theorem box27686_6_gram608_right_eq : splitChild? row27686Orientation.signs box27686_6_gram608_run0 0 0 3 7 (36010033564924) true = box27686_6_gram608_right := by decide +kernel

theorem box27686_6_gram609_run : box27686_6_gram608_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram608_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram608_left

def box27686_6_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_left 0 0 1 7 (-87423006527693) false).map Grid.toRows)
def box27686_6_gram609_left : Option (Grid 12) := box27686_6_gram609_leftRows.map Grid.ofRows
theorem box27686_6_gram609_left_eq : splitChild? row27686Orientation.signs box27686_6_gram608_left 0 0 1 7 (-87423006527693) false = box27686_6_gram609_left := by decide +kernel

def box27686_6_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram608_left 0 0 1 7 (-87423006527693) true).map Grid.toRows)
def box27686_6_gram609_right : Option (Grid 12) := box27686_6_gram609_rightRows.map Grid.ofRows
theorem box27686_6_gram609_right_eq : splitChild? row27686Orientation.signs box27686_6_gram608_left 0 0 1 7 (-87423006527693) true = box27686_6_gram609_right := by decide +kernel

def box27686_6_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram607_right.bind (run row27686Orientation.signs 3 0x54a1a471a351))).map Grid.toRows)
def box27686_6_gram679_run0 : Option (Grid 12) := box27686_6_gram679_run0Rows.map Grid.ofRows
theorem box27686_6_gram679_run0_eq : (box27686_6_gram607_right.bind (run row27686Orientation.signs 3 0x54a1a471a351)) = box27686_6_gram679_run0 := by decide +kernel

theorem box27686_6_gram679_run : box27686_6_gram607_right.bind (run row27686Orientation.signs 3 0x54a1a471a351) = box27686_6_gram679_run0 :=
  box27686_6_gram679_run0_eq

def box27686_6_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram679_run0 0 0 3 7 (36010033564924) false).map Grid.toRows)
def box27686_6_gram679_left : Option (Grid 12) := box27686_6_gram679_leftRows.map Grid.ofRows
theorem box27686_6_gram679_left_eq : splitChild? row27686Orientation.signs box27686_6_gram679_run0 0 0 3 7 (36010033564924) false = box27686_6_gram679_left := by decide +kernel

def box27686_6_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram679_run0 0 0 3 7 (36010033564924) true).map Grid.toRows)
def box27686_6_gram679_right : Option (Grid 12) := box27686_6_gram679_rightRows.map Grid.ofRows
theorem box27686_6_gram679_right_eq : splitChild? row27686Orientation.signs box27686_6_gram679_run0 0 0 3 7 (36010033564924) true = box27686_6_gram679_right := by decide +kernel

def box27686_6_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram606_right.bind (run row27686Orientation.signs 2 0x70327031))).map Grid.toRows)
def box27686_6_gram714_run0 : Option (Grid 12) := box27686_6_gram714_run0Rows.map Grid.ofRows
theorem box27686_6_gram714_run0_eq : (box27686_6_gram606_right.bind (run row27686Orientation.signs 2 0x70327031)) = box27686_6_gram714_run0 := by decide +kernel

theorem box27686_6_gram714_run : box27686_6_gram606_right.bind (run row27686Orientation.signs 2 0x70327031) = box27686_6_gram714_run0 :=
  box27686_6_gram714_run0_eq

def box27686_6_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram714_run0 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram714_left : Option (Grid 12) := box27686_6_gram714_leftRows.map Grid.ofRows
theorem box27686_6_gram714_left_eq : splitChild? row27686Orientation.signs box27686_6_gram714_run0 0 0 1 10 (158017747898744) false = box27686_6_gram714_left := by decide +kernel

def box27686_6_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram714_run0 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram714_right : Option (Grid 12) := box27686_6_gram714_rightRows.map Grid.ofRows
theorem box27686_6_gram714_right_eq : splitChild? row27686Orientation.signs box27686_6_gram714_run0 0 0 1 10 (158017747898744) true = box27686_6_gram714_right := by decide +kernel

theorem box27686_6_gram715_run : box27686_6_gram714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram714_left

def box27686_6_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram714_left 0 0 3 7 (36010033564924) false).map Grid.toRows)
def box27686_6_gram715_left : Option (Grid 12) := box27686_6_gram715_leftRows.map Grid.ofRows
theorem box27686_6_gram715_left_eq : splitChild? row27686Orientation.signs box27686_6_gram714_left 0 0 3 7 (36010033564924) false = box27686_6_gram715_left := by decide +kernel

def box27686_6_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram714_left 0 0 3 7 (36010033564924) true).map Grid.toRows)
def box27686_6_gram715_right : Option (Grid 12) := box27686_6_gram715_rightRows.map Grid.ofRows
theorem box27686_6_gram715_right_eq : splitChild? row27686Orientation.signs box27686_6_gram714_left 0 0 3 7 (36010033564924) true = box27686_6_gram715_right := by decide +kernel

def box27686_6_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram715_left.bind (run row27686Orientation.signs 9 0x213032102173213032102173213032102173))).map Grid.toRows)
def box27686_6_gram716_run0 : Option (Grid 12) := box27686_6_gram716_run0Rows.map Grid.ofRows
theorem box27686_6_gram716_run0_eq : (box27686_6_gram715_left.bind (run row27686Orientation.signs 9 0x213032102173213032102173213032102173)) = box27686_6_gram716_run0 := by decide +kernel

theorem box27686_6_gram716_run : box27686_6_gram715_left.bind (run row27686Orientation.signs 9 0x213032102173213032102173213032102173) = box27686_6_gram716_run0 :=
  box27686_6_gram716_run0_eq

def box27686_6_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram716_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
def box27686_6_gram716_left : Option (Grid 12) := box27686_6_gram716_leftRows.map Grid.ofRows
theorem box27686_6_gram716_left_eq : splitChild? row27686Orientation.signs box27686_6_gram716_run0 0 0 1 10 (134486167441727) false = box27686_6_gram716_left := by decide +kernel

def box27686_6_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram716_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
def box27686_6_gram716_right : Option (Grid 12) := box27686_6_gram716_rightRows.map Grid.ofRows
theorem box27686_6_gram716_right_eq : splitChild? row27686Orientation.signs box27686_6_gram716_run0 0 0 1 10 (134486167441727) true = box27686_6_gram716_right := by decide +kernel

def box27686_6_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram715_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303270))).map Grid.toRows)
def box27686_6_gram733_run0 : Option (Grid 12) := box27686_6_gram733_run0Rows.map Grid.ofRows
theorem box27686_6_gram733_run0_eq : (box27686_6_gram715_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303270)) = box27686_6_gram733_run0 := by decide +kernel

theorem box27686_6_gram733_run : box27686_6_gram715_right.bind (run row27686Orientation.signs 9 0x217321303210217321303210217321303270) = box27686_6_gram733_run0 :=
  box27686_6_gram733_run0_eq

def box27686_6_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram733_run0 0 0 1 7 (-40359845613659) false).map Grid.toRows)
def box27686_6_gram733_left : Option (Grid 12) := box27686_6_gram733_leftRows.map Grid.ofRows
theorem box27686_6_gram733_left_eq : splitChild? row27686Orientation.signs box27686_6_gram733_run0 0 0 1 7 (-40359845613659) false = box27686_6_gram733_left := by decide +kernel

def box27686_6_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram733_run0 0 0 1 7 (-40359845613659) true).map Grid.toRows)
def box27686_6_gram733_right : Option (Grid 12) := box27686_6_gram733_rightRows.map Grid.ofRows
theorem box27686_6_gram733_right_eq : splitChild? row27686Orientation.signs box27686_6_gram733_run0 0 0 1 7 (-40359845613659) true = box27686_6_gram733_right := by decide +kernel

theorem box27686_6_gram771_run : box27686_6_gram605_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram605_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram605_right

def box27686_6_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram605_right 0 0 1 7 (-63891426070676) false).map Grid.toRows)
def box27686_6_gram771_left : Option (Grid 12) := box27686_6_gram771_leftRows.map Grid.ofRows
theorem box27686_6_gram771_left_eq : splitChild? row27686Orientation.signs box27686_6_gram605_right 0 0 1 7 (-63891426070676) false = box27686_6_gram771_left := by decide +kernel

def box27686_6_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram605_right 0 0 1 7 (-63891426070676) true).map Grid.toRows)
def box27686_6_gram771_right : Option (Grid 12) := box27686_6_gram771_rightRows.map Grid.ofRows
theorem box27686_6_gram771_right_eq : splitChild? row27686Orientation.signs box27686_6_gram605_right 0 0 1 7 (-63891426070676) true = box27686_6_gram771_right := by decide +kernel

theorem box27686_6_gram772_run : box27686_6_gram771_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram771_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram771_left

def box27686_6_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram771_left 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram772_left : Option (Grid 12) := box27686_6_gram772_leftRows.map Grid.ofRows
theorem box27686_6_gram772_left_eq : splitChild? row27686Orientation.signs box27686_6_gram771_left 0 0 1 10 (158017747898744) false = box27686_6_gram772_left := by decide +kernel

def box27686_6_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram771_left 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram772_right : Option (Grid 12) := box27686_6_gram772_rightRows.map Grid.ofRows
theorem box27686_6_gram772_right_eq : splitChild? row27686Orientation.signs box27686_6_gram771_left 0 0 1 10 (158017747898744) true = box27686_6_gram772_right := by decide +kernel

def box27686_6_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram772_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
def box27686_6_gram773_run0 : Option (Grid 12) := box27686_6_gram773_run0Rows.map Grid.ofRows
theorem box27686_6_gram773_run0_eq : (box27686_6_gram772_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_6_gram773_run0 := by decide +kernel

theorem box27686_6_gram773_run : box27686_6_gram772_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_6_gram773_run0 :=
  box27686_6_gram773_run0_eq

def box27686_6_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram773_run0 0 0 3 7 (84315997921454) false).map Grid.toRows)
def box27686_6_gram773_left : Option (Grid 12) := box27686_6_gram773_leftRows.map Grid.ofRows
theorem box27686_6_gram773_left_eq : splitChild? row27686Orientation.signs box27686_6_gram773_run0 0 0 3 7 (84315997921454) false = box27686_6_gram773_left := by decide +kernel

def box27686_6_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram773_run0 0 0 3 7 (84315997921454) true).map Grid.toRows)
def box27686_6_gram773_right : Option (Grid 12) := box27686_6_gram773_rightRows.map Grid.ofRows
theorem box27686_6_gram773_right_eq : splitChild? row27686Orientation.signs box27686_6_gram773_run0 0 0 3 7 (84315997921454) true = box27686_6_gram773_right := by decide +kernel

theorem box27686_6_gram829_run : box27686_6_gram771_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram771_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram771_right

def box27686_6_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram771_right 0 0 1 10 (158017747898744) false).map Grid.toRows)
def box27686_6_gram829_left : Option (Grid 12) := box27686_6_gram829_leftRows.map Grid.ofRows
theorem box27686_6_gram829_left_eq : splitChild? row27686Orientation.signs box27686_6_gram771_right 0 0 1 10 (158017747898744) false = box27686_6_gram829_left := by decide +kernel

def box27686_6_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram771_right 0 0 1 10 (158017747898744) true).map Grid.toRows)
def box27686_6_gram829_right : Option (Grid 12) := box27686_6_gram829_rightRows.map Grid.ofRows
theorem box27686_6_gram829_right_eq : splitChild? row27686Orientation.signs box27686_6_gram771_right 0 0 1 10 (158017747898744) true = box27686_6_gram829_right := by decide +kernel

theorem box27686_6_gram830_run : box27686_6_gram829_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram829_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram829_left

def box27686_6_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram829_left 0 0 3 7 (84315997921454) false).map Grid.toRows)
def box27686_6_gram830_left : Option (Grid 12) := box27686_6_gram830_leftRows.map Grid.ofRows
theorem box27686_6_gram830_left_eq : splitChild? row27686Orientation.signs box27686_6_gram829_left 0 0 3 7 (84315997921454) false = box27686_6_gram830_left := by decide +kernel

def box27686_6_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram829_left 0 0 3 7 (84315997921454) true).map Grid.toRows)
def box27686_6_gram830_right : Option (Grid 12) := box27686_6_gram830_rightRows.map Grid.ofRows
theorem box27686_6_gram830_right_eq : splitChild? row27686Orientation.signs box27686_6_gram829_left 0 0 3 7 (84315997921454) true = box27686_6_gram830_right := by decide +kernel

theorem box27686_6_gram831_run : box27686_6_gram830_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram830_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram830_left

def box27686_6_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram830_left 0 0 1 7 (-40359845613659) false).map Grid.toRows)
def box27686_6_gram831_left : Option (Grid 12) := box27686_6_gram831_leftRows.map Grid.ofRows
theorem box27686_6_gram831_left_eq : splitChild? row27686Orientation.signs box27686_6_gram830_left 0 0 1 7 (-40359845613659) false = box27686_6_gram831_left := by decide +kernel

def box27686_6_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram830_left 0 0 1 7 (-40359845613659) true).map Grid.toRows)
def box27686_6_gram831_right : Option (Grid 12) := box27686_6_gram831_rightRows.map Grid.ofRows
theorem box27686_6_gram831_right_eq : splitChild? row27686Orientation.signs box27686_6_gram830_left 0 0 1 7 (-40359845613659) true = box27686_6_gram831_right := by decide +kernel

theorem box27686_6_gram868_run : box27686_6_gram830_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram830_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram830_right

def box27686_6_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram830_right 0 0 1 7 (-40359845613659) false).map Grid.toRows)
def box27686_6_gram868_left : Option (Grid 12) := box27686_6_gram868_leftRows.map Grid.ofRows
theorem box27686_6_gram868_left_eq : splitChild? row27686Orientation.signs box27686_6_gram830_right 0 0 1 7 (-40359845613659) false = box27686_6_gram868_left := by decide +kernel

def box27686_6_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram830_right 0 0 1 7 (-40359845613659) true).map Grid.toRows)
def box27686_6_gram868_right : Option (Grid 12) := box27686_6_gram868_rightRows.map Grid.ofRows
theorem box27686_6_gram868_right_eq : splitChild? row27686Orientation.signs box27686_6_gram830_right 0 0 1 7 (-40359845613659) true = box27686_6_gram868_right := by decide +kernel

theorem box27686_6_gram908_run : box27686_6_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram304_right

def box27686_6_gram908_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram304_right 0 0 1 10 (110954586984710) false).map Grid.toRows)
def box27686_6_gram908_left : Option (Grid 12) := box27686_6_gram908_leftRows.map Grid.ofRows
theorem box27686_6_gram908_left_eq : splitChild? row27686Orientation.signs box27686_6_gram304_right 0 0 1 10 (110954586984710) false = box27686_6_gram908_left := by decide +kernel

def box27686_6_gram908_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram304_right 0 0 1 10 (110954586984710) true).map Grid.toRows)
def box27686_6_gram908_right : Option (Grid 12) := box27686_6_gram908_rightRows.map Grid.ofRows
theorem box27686_6_gram908_right_eq : splitChild? row27686Orientation.signs box27686_6_gram304_right 0 0 1 10 (110954586984710) true = box27686_6_gram908_right := by decide +kernel

theorem box27686_6_gram909_run : box27686_6_gram908_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram908_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram908_left

def box27686_6_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram908_left 0 0 1 7 (-88958429556213) false).map Grid.toRows)
def box27686_6_gram909_left : Option (Grid 12) := box27686_6_gram909_leftRows.map Grid.ofRows
theorem box27686_6_gram909_left_eq : splitChild? row27686Orientation.signs box27686_6_gram908_left 0 0 1 7 (-88958429556213) false = box27686_6_gram909_left := by decide +kernel

def box27686_6_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram908_left 0 0 1 7 (-88958429556213) true).map Grid.toRows)
def box27686_6_gram909_right : Option (Grid 12) := box27686_6_gram909_rightRows.map Grid.ofRows
theorem box27686_6_gram909_right_eq : splitChild? row27686Orientation.signs box27686_6_gram908_left 0 0 1 7 (-88958429556213) true = box27686_6_gram909_right := by decide +kernel

theorem box27686_6_gram911_run : box27686_6_gram909_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram909_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram909_right

def box27686_6_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram909_right 0 0 3 7 (156774944456248) false).map Grid.toRows)
def box27686_6_gram911_left : Option (Grid 12) := box27686_6_gram911_leftRows.map Grid.ofRows
theorem box27686_6_gram911_left_eq : splitChild? row27686Orientation.signs box27686_6_gram909_right 0 0 3 7 (156774944456248) false = box27686_6_gram911_left := by decide +kernel

def box27686_6_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram909_right 0 0 3 7 (156774944456248) true).map Grid.toRows)
def box27686_6_gram911_right : Option (Grid 12) := box27686_6_gram911_rightRows.map Grid.ofRows
theorem box27686_6_gram911_right_eq : splitChild? row27686Orientation.signs box27686_6_gram909_right 0 0 3 7 (156774944456248) true = box27686_6_gram911_right := by decide +kernel

theorem box27686_6_gram912_run : box27686_6_gram911_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram911_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram911_left

def box27686_6_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram911_left 0 0 1 10 (63891426070676) false).map Grid.toRows)
def box27686_6_gram912_left : Option (Grid 12) := box27686_6_gram912_leftRows.map Grid.ofRows
theorem box27686_6_gram912_left_eq : splitChild? row27686Orientation.signs box27686_6_gram911_left 0 0 1 10 (63891426070676) false = box27686_6_gram912_left := by decide +kernel

def box27686_6_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram911_left 0 0 1 10 (63891426070676) true).map Grid.toRows)
def box27686_6_gram912_right : Option (Grid 12) := box27686_6_gram912_rightRows.map Grid.ofRows
theorem box27686_6_gram912_right_eq : splitChild? row27686Orientation.signs box27686_6_gram911_left 0 0 1 10 (63891426070676) true = box27686_6_gram912_right := by decide +kernel

def box27686_6_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram912_right.bind (run row27686Orientation.signs 1 0xa381))).map Grid.toRows)
def box27686_6_gram924_run0 : Option (Grid 12) := box27686_6_gram924_run0Rows.map Grid.ofRows
theorem box27686_6_gram924_run0_eq : (box27686_6_gram912_right.bind (run row27686Orientation.signs 1 0xa381)) = box27686_6_gram924_run0 := by decide +kernel

theorem box27686_6_gram924_run : box27686_6_gram912_right.bind (run row27686Orientation.signs 1 0xa381) = box27686_6_gram924_run0 :=
  box27686_6_gram924_run0_eq

def box27686_6_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram924_run0 0 0 1 7 (-52893347356428) false).map Grid.toRows)
def box27686_6_gram924_left : Option (Grid 12) := box27686_6_gram924_leftRows.map Grid.ofRows
theorem box27686_6_gram924_left_eq : splitChild? row27686Orientation.signs box27686_6_gram924_run0 0 0 1 7 (-52893347356428) false = box27686_6_gram924_left := by decide +kernel

def box27686_6_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram924_run0 0 0 1 7 (-52893347356428) true).map Grid.toRows)
def box27686_6_gram924_right : Option (Grid 12) := box27686_6_gram924_rightRows.map Grid.ofRows
theorem box27686_6_gram924_right_eq : splitChild? row27686Orientation.signs box27686_6_gram924_run0 0 0 1 7 (-52893347356428) true = box27686_6_gram924_right := by decide +kernel

def box27686_6_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram924_right.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
def box27686_6_gram930_run0 : Option (Grid 12) := box27686_6_gram930_run0Rows.map Grid.ofRows
theorem box27686_6_gram930_run0_eq : (box27686_6_gram924_right.bind (run row27686Orientation.signs 1 0x8471)) = box27686_6_gram930_run0 := by decide +kernel

theorem box27686_6_gram930_run : box27686_6_gram924_right.bind (run row27686Orientation.signs 1 0x8471) = box27686_6_gram930_run0 :=
  box27686_6_gram930_run0_eq

def box27686_6_gram930_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram930_run0 0 0 3 7 (132621962277983) false).map Grid.toRows)
def box27686_6_gram930_left : Option (Grid 12) := box27686_6_gram930_leftRows.map Grid.ofRows
theorem box27686_6_gram930_left_eq : splitChild? row27686Orientation.signs box27686_6_gram930_run0 0 0 3 7 (132621962277983) false = box27686_6_gram930_left := by decide +kernel

def box27686_6_gram930_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram930_run0 0 0 3 7 (132621962277983) true).map Grid.toRows)
def box27686_6_gram930_right : Option (Grid 12) := box27686_6_gram930_rightRows.map Grid.ofRows
theorem box27686_6_gram930_right_eq : splitChild? row27686Orientation.signs box27686_6_gram930_run0 0 0 3 7 (132621962277983) true = box27686_6_gram930_right := by decide +kernel

theorem box27686_6_gram931_run : box27686_6_gram930_left.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram930_left :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram930_left

def box27686_6_gram931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram930_left 0 0 1 10 (87423006527693) false).map Grid.toRows)
def box27686_6_gram931_left : Option (Grid 12) := box27686_6_gram931_leftRows.map Grid.ofRows
theorem box27686_6_gram931_left_eq : splitChild? row27686Orientation.signs box27686_6_gram930_left 0 0 1 10 (87423006527693) false = box27686_6_gram931_left := by decide +kernel

def box27686_6_gram931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram930_left 0 0 1 10 (87423006527693) true).map Grid.toRows)
def box27686_6_gram931_right : Option (Grid 12) := box27686_6_gram931_rightRows.map Grid.ofRows
theorem box27686_6_gram931_right_eq : splitChild? row27686Orientation.signs box27686_6_gram930_left 0 0 1 10 (87423006527693) true = box27686_6_gram931_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
