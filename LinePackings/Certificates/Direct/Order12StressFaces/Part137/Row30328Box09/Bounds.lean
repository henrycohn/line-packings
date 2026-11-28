module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (205450344719711, 205635062673177)))).map Grid.toRows)
def box30328_9_start : Option (Grid 12) := box30328_9_startRows.map Grid.ofRows
theorem box30328_9_start_eq : (some (angleStart row30328Pattern row30328Cuts (205450344719711, 205635062673177))) = box30328_9_start := by decide +kernel

theorem box30328_9_gram0_run : box30328_9_start.bind (run row30328Orientation.signs 0 0x0) = box30328_9_start :=
  run_from_zero row30328Orientation.signs 0 box30328_9_start

def box30328_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_start 0 0 0 5 (112039533656830) false).map Grid.toRows)
def box30328_9_gram0_left : Option (Grid 12) := box30328_9_gram0_leftRows.map Grid.ofRows
theorem box30328_9_gram0_left_eq : splitChild? row30328Orientation.signs box30328_9_start 0 0 0 5 (112039533656830) false = box30328_9_gram0_left := by decide +kernel

def box30328_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_start 0 0 0 5 (112039533656830) true).map Grid.toRows)
def box30328_9_gram0_right : Option (Grid 12) := box30328_9_gram0_rightRows.map Grid.ofRows
theorem box30328_9_gram0_right_eq : splitChild? row30328Orientation.signs box30328_9_start 0 0 0 5 (112039533656830) true = box30328_9_gram0_right := by decide +kernel

def box30328_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150))).map Grid.toRows)
def box30328_9_gram1_run0 : Option (Grid 12) := box30328_9_gram1_run0Rows.map Grid.ofRows
theorem box30328_9_gram1_run0_eq : (box30328_9_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150)) = box30328_9_gram1_run0 := by decide +kernel

theorem box30328_9_gram1_run : box30328_9_gram0_left.bind (run row30328Orientation.signs 3 0xa052b0512150) = box30328_9_gram1_run0 :=
  box30328_9_gram1_run0_eq

def box30328_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram1_run0 0 0 0 7 (112039533656830) false).map Grid.toRows)
def box30328_9_gram1_left : Option (Grid 12) := box30328_9_gram1_leftRows.map Grid.ofRows
theorem box30328_9_gram1_left_eq : splitChild? row30328Orientation.signs box30328_9_gram1_run0 0 0 0 7 (112039533656830) false = box30328_9_gram1_left := by decide +kernel

def box30328_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram1_run0 0 0 0 7 (112039533656830) true).map Grid.toRows)
def box30328_9_gram1_right : Option (Grid 12) := box30328_9_gram1_rightRows.map Grid.ofRows
theorem box30328_9_gram1_right_eq : splitChild? row30328Orientation.signs box30328_9_gram1_run0 0 0 0 7 (112039533656830) true = box30328_9_gram1_right := by decide +kernel

def box30328_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_9_gram82_run0 : Option (Grid 12) := box30328_9_gram82_run0Rows.map Grid.ofRows
theorem box30328_9_gram82_run0_eq : (box30328_9_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_9_gram82_run0 := by decide +kernel

theorem box30328_9_gram82_run : box30328_9_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_9_gram82_run0 :=
  box30328_9_gram82_run0_eq

def box30328_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram82_run0 0 0 0 7 (112039533656830) false).map Grid.toRows)
def box30328_9_gram82_left : Option (Grid 12) := box30328_9_gram82_leftRows.map Grid.ofRows
theorem box30328_9_gram82_left_eq : splitChild? row30328Orientation.signs box30328_9_gram82_run0 0 0 0 7 (112039533656830) false = box30328_9_gram82_left := by decide +kernel

def box30328_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram82_run0 0 0 0 7 (112039533656830) true).map Grid.toRows)
def box30328_9_gram82_right : Option (Grid 12) := box30328_9_gram82_rightRows.map Grid.ofRows
theorem box30328_9_gram82_right_eq : splitChild? row30328Orientation.signs box30328_9_gram82_run0 0 0 0 7 (112039533656830) true = box30328_9_gram82_right := by decide +kernel

theorem box30328_9_gram83_run : box30328_9_gram82_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram82_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram82_left

def box30328_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram82_left 0 0 5 7 (-116209977433450) false).map Grid.toRows)
def box30328_9_gram83_left : Option (Grid 12) := box30328_9_gram83_leftRows.map Grid.ofRows
theorem box30328_9_gram83_left_eq : splitChild? row30328Orientation.signs box30328_9_gram82_left 0 0 5 7 (-116209977433450) false = box30328_9_gram83_left := by decide +kernel

def box30328_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram82_left 0 0 5 7 (-116209977433450) true).map Grid.toRows)
def box30328_9_gram83_right : Option (Grid 12) := box30328_9_gram83_rightRows.map Grid.ofRows
theorem box30328_9_gram83_right_eq : splitChild? row30328Orientation.signs box30328_9_gram82_left 0 0 5 7 (-116209977433450) true = box30328_9_gram83_right := by decide +kernel

theorem box30328_9_gram84_run : box30328_9_gram83_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram83_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram83_left

def box30328_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram83_left 0 0 0 5 (158837298165003) false).map Grid.toRows)
def box30328_9_gram84_left : Option (Grid 12) := box30328_9_gram84_leftRows.map Grid.ofRows
theorem box30328_9_gram84_left_eq : splitChild? row30328Orientation.signs box30328_9_gram83_left 0 0 0 5 (158837298165003) false = box30328_9_gram84_left := by decide +kernel

def box30328_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram83_left 0 0 0 5 (158837298165003) true).map Grid.toRows)
def box30328_9_gram84_right : Option (Grid 12) := box30328_9_gram84_rightRows.map Grid.ofRows
theorem box30328_9_gram84_right_eq : splitChild? row30328Orientation.signs box30328_9_gram83_left 0 0 0 5 (158837298165003) true = box30328_9_gram84_right := by decide +kernel

def box30328_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram84_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_9_gram85_run0 : Option (Grid 12) := box30328_9_gram85_run0Rows.map Grid.ofRows
theorem box30328_9_gram85_run0_eq : (box30328_9_gram84_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_9_gram85_run0 := by decide +kernel

theorem box30328_9_gram85_run : box30328_9_gram84_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_9_gram85_run0 :=
  box30328_9_gram85_run0_eq

def box30328_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_run0 0 0 0 7 (65241769148657) false).map Grid.toRows)
def box30328_9_gram85_left : Option (Grid 12) := box30328_9_gram85_leftRows.map Grid.ofRows
theorem box30328_9_gram85_left_eq : splitChild? row30328Orientation.signs box30328_9_gram85_run0 0 0 0 7 (65241769148657) false = box30328_9_gram85_left := by decide +kernel

def box30328_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_run0 0 0 0 7 (65241769148657) true).map Grid.toRows)
def box30328_9_gram85_right : Option (Grid 12) := box30328_9_gram85_rightRows.map Grid.ofRows
theorem box30328_9_gram85_right_eq : splitChild? row30328Orientation.signs box30328_9_gram85_run0 0 0 0 7 (65241769148657) true = box30328_9_gram85_right := by decide +kernel

theorem box30328_9_gram95_run : box30328_9_gram85_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram85_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram85_right

def box30328_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_right 0 0 5 7 (-160922520053314) false).map Grid.toRows)
def box30328_9_gram95_left : Option (Grid 12) := box30328_9_gram95_leftRows.map Grid.ofRows
theorem box30328_9_gram95_left_eq : splitChild? row30328Orientation.signs box30328_9_gram85_right 0 0 5 7 (-160922520053314) false = box30328_9_gram95_left := by decide +kernel

def box30328_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram85_right 0 0 5 7 (-160922520053314) true).map Grid.toRows)
def box30328_9_gram95_right : Option (Grid 12) := box30328_9_gram95_rightRows.map Grid.ofRows
theorem box30328_9_gram95_right_eq : splitChild? row30328Orientation.signs box30328_9_gram85_right 0 0 5 7 (-160922520053314) true = box30328_9_gram95_right := by decide +kernel

def box30328_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_9_gram96_run0 : Option (Grid 12) := box30328_9_gram96_run0Rows.map Grid.ofRows
theorem box30328_9_gram96_run0_eq : (box30328_9_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_9_gram96_run0 := by decide +kernel

theorem box30328_9_gram96_run : box30328_9_gram95_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_9_gram96_run0 :=
  box30328_9_gram96_run0_eq

def box30328_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram96_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
def box30328_9_gram96_left : Option (Grid 12) := box30328_9_gram96_leftRows.map Grid.ofRows
theorem box30328_9_gram96_left_eq : splitChild? row30328Orientation.signs box30328_9_gram96_run0 0 0 0 5 (135438415910916) false = box30328_9_gram96_left := by decide +kernel

def box30328_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram96_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
def box30328_9_gram96_right : Option (Grid 12) := box30328_9_gram96_rightRows.map Grid.ofRows
theorem box30328_9_gram96_right_eq : splitChild? row30328Orientation.signs box30328_9_gram96_run0 0 0 0 5 (135438415910916) true = box30328_9_gram96_right := by decide +kernel

theorem box30328_9_gram148_run : box30328_9_gram84_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram84_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram84_right

def box30328_9_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram84_right 0 0 0 7 (65241769148657) false).map Grid.toRows)
def box30328_9_gram148_left : Option (Grid 12) := box30328_9_gram148_leftRows.map Grid.ofRows
theorem box30328_9_gram148_left_eq : splitChild? row30328Orientation.signs box30328_9_gram84_right 0 0 0 7 (65241769148657) false = box30328_9_gram148_left := by decide +kernel

def box30328_9_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram84_right 0 0 0 7 (65241769148657) true).map Grid.toRows)
def box30328_9_gram148_right : Option (Grid 12) := box30328_9_gram148_rightRows.map Grid.ofRows
theorem box30328_9_gram148_right_eq : splitChild? row30328Orientation.signs box30328_9_gram84_right 0 0 0 7 (65241769148657) true = box30328_9_gram148_right := by decide +kernel

def box30328_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram148_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_9_gram178_run0 : Option (Grid 12) := box30328_9_gram178_run0Rows.map Grid.ofRows
theorem box30328_9_gram178_run0_eq : (box30328_9_gram148_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_9_gram178_run0 := by decide +kernel

theorem box30328_9_gram178_run : box30328_9_gram148_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_9_gram178_run0 :=
  box30328_9_gram178_run0_eq

def box30328_9_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram178_run0 0 0 5 7 (-160922520053314) false).map Grid.toRows)
def box30328_9_gram178_left : Option (Grid 12) := box30328_9_gram178_leftRows.map Grid.ofRows
theorem box30328_9_gram178_left_eq : splitChild? row30328Orientation.signs box30328_9_gram178_run0 0 0 5 7 (-160922520053314) false = box30328_9_gram178_left := by decide +kernel

def box30328_9_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram178_run0 0 0 5 7 (-160922520053314) true).map Grid.toRows)
def box30328_9_gram178_right : Option (Grid 12) := box30328_9_gram178_rightRows.map Grid.ofRows
theorem box30328_9_gram178_right_eq : splitChild? row30328Orientation.signs box30328_9_gram178_run0 0 0 5 7 (-160922520053314) true = box30328_9_gram178_right := by decide +kernel

theorem box30328_9_gram198_run : box30328_9_gram178_right.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram178_right :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram178_right

def box30328_9_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram178_right 0 0 0 5 (182236180419090) false).map Grid.toRows)
def box30328_9_gram198_left : Option (Grid 12) := box30328_9_gram198_leftRows.map Grid.ofRows
theorem box30328_9_gram198_left_eq : splitChild? row30328Orientation.signs box30328_9_gram178_right 0 0 0 5 (182236180419090) false = box30328_9_gram198_left := by decide +kernel

def box30328_9_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram178_right 0 0 0 5 (182236180419090) true).map Grid.toRows)
def box30328_9_gram198_right : Option (Grid 12) := box30328_9_gram198_rightRows.map Grid.ofRows
theorem box30328_9_gram198_right_eq : splitChild? row30328Orientation.signs box30328_9_gram178_right 0 0 0 5 (182236180419090) true = box30328_9_gram198_right := by decide +kernel

def box30328_9_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram198_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
def box30328_9_gram218_run0 : Option (Grid 12) := box30328_9_gram218_run0Rows.map Grid.ofRows
theorem box30328_9_gram218_run0_eq : (box30328_9_gram198_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_9_gram218_run0 := by decide +kernel

theorem box30328_9_gram218_run : box30328_9_gram198_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_9_gram218_run0 :=
  box30328_9_gram218_run0_eq

def box30328_9_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram218_run0 0 0 0 7 (88640651402743) false).map Grid.toRows)
def box30328_9_gram218_left : Option (Grid 12) := box30328_9_gram218_leftRows.map Grid.ofRows
theorem box30328_9_gram218_left_eq : splitChild? row30328Orientation.signs box30328_9_gram218_run0 0 0 0 7 (88640651402743) false = box30328_9_gram218_left := by decide +kernel

def box30328_9_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram218_run0 0 0 0 7 (88640651402743) true).map Grid.toRows)
def box30328_9_gram218_right : Option (Grid 12) := box30328_9_gram218_rightRows.map Grid.ofRows
theorem box30328_9_gram218_right_eq : splitChild? row30328Orientation.signs box30328_9_gram218_run0 0 0 0 7 (88640651402743) true = box30328_9_gram218_right := by decide +kernel

def box30328_9_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_9_gram252_run0 : Option (Grid 12) := box30328_9_gram252_run0Rows.map Grid.ofRows
theorem box30328_9_gram252_run0_eq : (box30328_9_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_9_gram252_run0 := by decide +kernel

theorem box30328_9_gram252_run : box30328_9_gram82_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_9_gram252_run0 :=
  box30328_9_gram252_run0_eq

def box30328_9_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram252_run0 0 0 5 7 (-116209977433450) false).map Grid.toRows)
def box30328_9_gram252_left : Option (Grid 12) := box30328_9_gram252_leftRows.map Grid.ofRows
theorem box30328_9_gram252_left_eq : splitChild? row30328Orientation.signs box30328_9_gram252_run0 0 0 5 7 (-116209977433450) false = box30328_9_gram252_left := by decide +kernel

def box30328_9_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram252_run0 0 0 5 7 (-116209977433450) true).map Grid.toRows)
def box30328_9_gram252_right : Option (Grid 12) := box30328_9_gram252_rightRows.map Grid.ofRows
theorem box30328_9_gram252_right_eq : splitChild? row30328Orientation.signs box30328_9_gram252_run0 0 0 5 7 (-116209977433450) true = box30328_9_gram252_right := by decide +kernel

def box30328_9_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram252_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_9_gram253_run0 : Option (Grid 12) := box30328_9_gram253_run0Rows.map Grid.ofRows
theorem box30328_9_gram253_run0_eq : (box30328_9_gram252_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_9_gram253_run0 := by decide +kernel

theorem box30328_9_gram253_run : box30328_9_gram252_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_9_gram253_run0 :=
  box30328_9_gram253_run0_eq

def box30328_9_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram253_run0 0 0 0 5 (158837298165003) false).map Grid.toRows)
def box30328_9_gram253_left : Option (Grid 12) := box30328_9_gram253_leftRows.map Grid.ofRows
theorem box30328_9_gram253_left_eq : splitChild? row30328Orientation.signs box30328_9_gram253_run0 0 0 0 5 (158837298165003) false = box30328_9_gram253_left := by decide +kernel

def box30328_9_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram253_run0 0 0 0 5 (158837298165003) true).map Grid.toRows)
def box30328_9_gram253_right : Option (Grid 12) := box30328_9_gram253_rightRows.map Grid.ofRows
theorem box30328_9_gram253_right_eq : splitChild? row30328Orientation.signs box30328_9_gram253_run0 0 0 0 5 (158837298165003) true = box30328_9_gram253_right := by decide +kernel

theorem box30328_9_gram254_run : box30328_9_gram253_left.bind (run row30328Orientation.signs 0 0x0) = box30328_9_gram253_left :=
  run_from_zero row30328Orientation.signs 0 box30328_9_gram253_left

def box30328_9_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram253_left 0 0 0 7 (158837298165003) false).map Grid.toRows)
def box30328_9_gram254_left : Option (Grid 12) := box30328_9_gram254_leftRows.map Grid.ofRows
theorem box30328_9_gram254_left_eq : splitChild? row30328Orientation.signs box30328_9_gram253_left 0 0 0 7 (158837298165003) false = box30328_9_gram254_left := by decide +kernel

def box30328_9_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram253_left 0 0 0 7 (158837298165003) true).map Grid.toRows)
def box30328_9_gram254_right : Option (Grid 12) := box30328_9_gram254_rightRows.map Grid.ofRows
theorem box30328_9_gram254_right_eq : splitChild? row30328Orientation.signs box30328_9_gram253_left 0 0 0 7 (158837298165003) true = box30328_9_gram254_right := by decide +kernel

def box30328_9_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram254_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_9_gram255_run0 : Option (Grid 12) := box30328_9_gram255_run0Rows.map Grid.ofRows
theorem box30328_9_gram255_run0_eq : (box30328_9_gram254_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_9_gram255_run0 := by decide +kernel

theorem box30328_9_gram255_run : box30328_9_gram254_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_9_gram255_run0 :=
  box30328_9_gram255_run0_eq

def box30328_9_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram255_run0 0 0 5 7 (-160922520053314) false).map Grid.toRows)
def box30328_9_gram255_left : Option (Grid 12) := box30328_9_gram255_leftRows.map Grid.ofRows
theorem box30328_9_gram255_left_eq : splitChild? row30328Orientation.signs box30328_9_gram255_run0 0 0 5 7 (-160922520053314) false = box30328_9_gram255_left := by decide +kernel

def box30328_9_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram255_run0 0 0 5 7 (-160922520053314) true).map Grid.toRows)
def box30328_9_gram255_right : Option (Grid 12) := box30328_9_gram255_rightRows.map Grid.ofRows
theorem box30328_9_gram255_right_eq : splitChild? row30328Orientation.signs box30328_9_gram255_run0 0 0 5 7 (-160922520053314) true = box30328_9_gram255_right := by decide +kernel

def box30328_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_9_gram255_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
def box30328_9_gram271_run0 : Option (Grid 12) := box30328_9_gram271_run0Rows.map Grid.ofRows
theorem box30328_9_gram271_run0_eq : (box30328_9_gram255_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_9_gram271_run0 := by decide +kernel

theorem box30328_9_gram271_run : box30328_9_gram255_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_9_gram271_run0 :=
  box30328_9_gram271_run0_eq

def box30328_9_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram271_run0 0 0 0 5 (135438415910916) false).map Grid.toRows)
def box30328_9_gram271_left : Option (Grid 12) := box30328_9_gram271_leftRows.map Grid.ofRows
theorem box30328_9_gram271_left_eq : splitChild? row30328Orientation.signs box30328_9_gram271_run0 0 0 0 5 (135438415910916) false = box30328_9_gram271_left := by decide +kernel

def box30328_9_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_9_gram271_run0 0 0 0 5 (135438415910916) true).map Grid.toRows)
def box30328_9_gram271_right : Option (Grid 12) := box30328_9_gram271_rightRows.map Grid.ofRows
theorem box30328_9_gram271_right_eq : splitChild? row30328Orientation.signs box30328_9_gram271_run0 0 0 0 5 (135438415910916) true = box30328_9_gram271_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
