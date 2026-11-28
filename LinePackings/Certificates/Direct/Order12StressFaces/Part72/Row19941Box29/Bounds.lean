module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_29_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (209144703789039, 209329421742506)))).map Grid.toRows)
def box19941_29_start : Option (Grid 12) := box19941_29_startRows.map Grid.ofRows
theorem box19941_29_start_eq : (some (angleStart row19941Pattern row19941Cuts (209144703789039, 209329421742506))) = box19941_29_start := by decide +kernel

def box19941_29_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153b65243717531))).map Grid.toRows)
def box19941_29_gram0_run0 : Option (Grid 12) := box19941_29_gram0_run0Rows.map Grid.ofRows
theorem box19941_29_gram0_run0_eq : (box19941_29_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153b65243717531)) = box19941_29_gram0_run0 := by decide +kernel

theorem box19941_29_gram0_run : box19941_29_start.bind (run row19941Orientation.signs 14 0x21303210215332102153213032102153213032102153b65243717531) = box19941_29_gram0_run0 :=
  box19941_29_gram0_run0_eq

def box19941_29_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram0_run0 0 0 1 11 (119328273203173) false).map Grid.toRows)
def box19941_29_gram0_left : Option (Grid 12) := box19941_29_gram0_leftRows.map Grid.ofRows
theorem box19941_29_gram0_left_eq : splitChild? row19941Orientation.signs box19941_29_gram0_run0 0 0 1 11 (119328273203173) false = box19941_29_gram0_left := by decide +kernel

def box19941_29_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram0_run0 0 0 1 11 (119328273203173) true).map Grid.toRows)
def box19941_29_gram0_right : Option (Grid 12) := box19941_29_gram0_rightRows.map Grid.ofRows
theorem box19941_29_gram0_right_eq : splitChild? row19941Orientation.signs box19941_29_gram0_run0 0 0 1 11 (119328273203173) true = box19941_29_gram0_right := by decide +kernel

def box19941_29_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram0_left.bind (run row19941Orientation.signs 23 0x63206120605260325021823021303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box19941_29_gram1_run0 : Option (Grid 12) := box19941_29_gram1_run0Rows.map Grid.ofRows
theorem box19941_29_gram1_run0_eq : (box19941_29_gram0_left.bind (run row19941Orientation.signs 23 0x63206120605260325021823021303210215321303210215321303210215321303210215321303210215321303210)) = box19941_29_gram1_run0 := by decide +kernel

theorem box19941_29_gram1_run : box19941_29_gram0_left.bind (run row19941Orientation.signs 23 0x63206120605260325021823021303210215321303210215321303210215321303210215321303210215321303210) = box19941_29_gram1_run0 :=
  box19941_29_gram1_run0_eq

def box19941_29_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_run0 0 0 3 11 (-119328273203173) false).map Grid.toRows)
def box19941_29_gram1_left : Option (Grid 12) := box19941_29_gram1_leftRows.map Grid.ofRows
theorem box19941_29_gram1_left_eq : splitChild? row19941Orientation.signs box19941_29_gram1_run0 0 0 3 11 (-119328273203173) false = box19941_29_gram1_left := by decide +kernel

def box19941_29_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_run0 0 0 3 11 (-119328273203173) true).map Grid.toRows)
def box19941_29_gram1_right : Option (Grid 12) := box19941_29_gram1_rightRows.map Grid.ofRows
theorem box19941_29_gram1_right_eq : splitChild? row19941Orientation.signs box19941_29_gram1_run0 0 0 3 11 (-119328273203173) true = box19941_29_gram1_right := by decide +kernel

theorem box19941_29_gram2_run : box19941_29_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram1_left

def box19941_29_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_left 0 0 4 11 (119328273203173) false).map Grid.toRows)
def box19941_29_gram2_left : Option (Grid 12) := box19941_29_gram2_leftRows.map Grid.ofRows
theorem box19941_29_gram2_left_eq : splitChild? row19941Orientation.signs box19941_29_gram1_left 0 0 4 11 (119328273203173) false = box19941_29_gram2_left := by decide +kernel

def box19941_29_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_left 0 0 4 11 (119328273203173) true).map Grid.toRows)
def box19941_29_gram2_right : Option (Grid 12) := box19941_29_gram2_rightRows.map Grid.ofRows
theorem box19941_29_gram2_right_eq : splitChild? row19941Orientation.signs box19941_29_gram1_left 0 0 4 11 (119328273203173) true = box19941_29_gram2_right := by decide +kernel

theorem box19941_29_gram3_run : box19941_29_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram2_left

def box19941_29_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram2_left 0 0 1 11 (74327698933506) false).map Grid.toRows)
def box19941_29_gram3_left : Option (Grid 12) := box19941_29_gram3_leftRows.map Grid.ofRows
theorem box19941_29_gram3_left_eq : splitChild? row19941Orientation.signs box19941_29_gram2_left 0 0 1 11 (74327698933506) false = box19941_29_gram3_left := by decide +kernel

def box19941_29_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram2_left 0 0 1 11 (74327698933506) true).map Grid.toRows)
def box19941_29_gram3_right : Option (Grid 12) := box19941_29_gram3_rightRows.map Grid.ofRows
theorem box19941_29_gram3_right_eq : splitChild? row19941Orientation.signs box19941_29_gram2_left 0 0 1 11 (74327698933506) true = box19941_29_gram3_right := by decide +kernel

theorem box19941_29_gram4_run : box19941_29_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram3_left

def box19941_29_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram3_left 0 0 3 11 (-164328847472840) false).map Grid.toRows)
def box19941_29_gram4_left : Option (Grid 12) := box19941_29_gram4_leftRows.map Grid.ofRows
theorem box19941_29_gram4_left_eq : splitChild? row19941Orientation.signs box19941_29_gram3_left 0 0 3 11 (-164328847472840) false = box19941_29_gram4_left := by decide +kernel

def box19941_29_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram3_left 0 0 3 11 (-164328847472840) true).map Grid.toRows)
def box19941_29_gram4_right : Option (Grid 12) := box19941_29_gram4_rightRows.map Grid.ofRows
theorem box19941_29_gram4_right_eq : splitChild? row19941Orientation.signs box19941_29_gram3_left 0 0 3 11 (-164328847472840) true = box19941_29_gram4_right := by decide +kernel

theorem box19941_29_gram6_run : box19941_29_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram4_right

def box19941_29_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram4_right 0 0 4 11 (74327698933506) false).map Grid.toRows)
def box19941_29_gram6_left : Option (Grid 12) := box19941_29_gram6_leftRows.map Grid.ofRows
theorem box19941_29_gram6_left_eq : splitChild? row19941Orientation.signs box19941_29_gram4_right 0 0 4 11 (74327698933506) false = box19941_29_gram6_left := by decide +kernel

def box19941_29_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram4_right 0 0 4 11 (74327698933506) true).map Grid.toRows)
def box19941_29_gram6_right : Option (Grid 12) := box19941_29_gram6_rightRows.map Grid.ofRows
theorem box19941_29_gram6_right_eq : splitChild? row19941Orientation.signs box19941_29_gram4_right 0 0 4 11 (74327698933506) true = box19941_29_gram6_right := by decide +kernel

def box19941_29_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram6_left.bind (run row19941Orientation.signs 1 0x4251))).map Grid.toRows)
def box19941_29_gram7_run0 : Option (Grid 12) := box19941_29_gram7_run0Rows.map Grid.ofRows
theorem box19941_29_gram7_run0_eq : (box19941_29_gram6_left.bind (run row19941Orientation.signs 1 0x4251)) = box19941_29_gram7_run0 := by decide +kernel

theorem box19941_29_gram7_run : box19941_29_gram6_left.bind (run row19941Orientation.signs 1 0x4251) = box19941_29_gram7_run0 :=
  box19941_29_gram7_run0_eq

def box19941_29_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_run0 0 0 3 11 (-141828560338007) false).map Grid.toRows)
def box19941_29_gram7_left : Option (Grid 12) := box19941_29_gram7_leftRows.map Grid.ofRows
theorem box19941_29_gram7_left_eq : splitChild? row19941Orientation.signs box19941_29_gram7_run0 0 0 3 11 (-141828560338007) false = box19941_29_gram7_left := by decide +kernel

def box19941_29_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_run0 0 0 3 11 (-141828560338007) true).map Grid.toRows)
def box19941_29_gram7_right : Option (Grid 12) := box19941_29_gram7_rightRows.map Grid.ofRows
theorem box19941_29_gram7_right_eq : splitChild? row19941Orientation.signs box19941_29_gram7_run0 0 0 3 11 (-141828560338007) true = box19941_29_gram7_right := by decide +kernel

theorem box19941_29_gram17_run : box19941_29_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram7_right

def box19941_29_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_right 0 0 1 11 (51827411798673) false).map Grid.toRows)
def box19941_29_gram17_left : Option (Grid 12) := box19941_29_gram17_leftRows.map Grid.ofRows
theorem box19941_29_gram17_left_eq : splitChild? row19941Orientation.signs box19941_29_gram7_right 0 0 1 11 (51827411798673) false = box19941_29_gram17_left := by decide +kernel

def box19941_29_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_right 0 0 1 11 (51827411798673) true).map Grid.toRows)
def box19941_29_gram17_right : Option (Grid 12) := box19941_29_gram17_rightRows.map Grid.ofRows
theorem box19941_29_gram17_right_eq : splitChild? row19941Orientation.signs box19941_29_gram7_right 0 0 1 11 (51827411798673) true = box19941_29_gram17_right := by decide +kernel

def box19941_29_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251))).map Grid.toRows)
def box19941_29_gram18_run0 : Option (Grid 12) := box19941_29_gram18_run0Rows.map Grid.ofRows
theorem box19941_29_gram18_run0_eq : (box19941_29_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251)) = box19941_29_gram18_run0 := by decide +kernel

theorem box19941_29_gram18_run : box19941_29_gram17_left.bind (run row19941Orientation.signs 2 0xb052b251) = box19941_29_gram18_run0 :=
  box19941_29_gram18_run0_eq

def box19941_29_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_run0 0 0 4 11 (51827411798673) false).map Grid.toRows)
def box19941_29_gram18_left : Option (Grid 12) := box19941_29_gram18_leftRows.map Grid.ofRows
theorem box19941_29_gram18_left_eq : splitChild? row19941Orientation.signs box19941_29_gram18_run0 0 0 4 11 (51827411798673) false = box19941_29_gram18_left := by decide +kernel

def box19941_29_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_run0 0 0 4 11 (51827411798673) true).map Grid.toRows)
def box19941_29_gram18_right : Option (Grid 12) := box19941_29_gram18_rightRows.map Grid.ofRows
theorem box19941_29_gram18_right_eq : splitChild? row19941Orientation.signs box19941_29_gram18_run0 0 0 4 11 (51827411798673) true = box19941_29_gram18_right := by decide +kernel

theorem box19941_29_gram38_run : box19941_29_gram18_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram18_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram18_right

def box19941_29_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_right 0 0 3 11 (-130578416770590) false).map Grid.toRows)
def box19941_29_gram38_left : Option (Grid 12) := box19941_29_gram38_leftRows.map Grid.ofRows
theorem box19941_29_gram38_left_eq : splitChild? row19941Orientation.signs box19941_29_gram18_right 0 0 3 11 (-130578416770590) false = box19941_29_gram38_left := by decide +kernel

def box19941_29_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram18_right 0 0 3 11 (-130578416770590) true).map Grid.toRows)
def box19941_29_gram38_right : Option (Grid 12) := box19941_29_gram38_rightRows.map Grid.ofRows
theorem box19941_29_gram38_right_eq : splitChild? row19941Orientation.signs box19941_29_gram18_right 0 0 3 11 (-130578416770590) true = box19941_29_gram38_right := by decide +kernel

theorem box19941_29_gram63_run : box19941_29_gram17_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram17_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram17_right

def box19941_29_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram17_right 0 0 4 11 (51827411798673) false).map Grid.toRows)
def box19941_29_gram63_left : Option (Grid 12) := box19941_29_gram63_leftRows.map Grid.ofRows
theorem box19941_29_gram63_left_eq : splitChild? row19941Orientation.signs box19941_29_gram17_right 0 0 4 11 (51827411798673) false = box19941_29_gram63_left := by decide +kernel

def box19941_29_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram17_right 0 0 4 11 (51827411798673) true).map Grid.toRows)
def box19941_29_gram63_right : Option (Grid 12) := box19941_29_gram63_rightRows.map Grid.ofRows
theorem box19941_29_gram63_right_eq : splitChild? row19941Orientation.signs box19941_29_gram17_right 0 0 4 11 (51827411798673) true = box19941_29_gram63_right := by decide +kernel

theorem box19941_29_gram64_run : box19941_29_gram63_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram63_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram63_left

def box19941_29_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram63_left 0 0 3 11 (-130578416770590) false).map Grid.toRows)
def box19941_29_gram64_left : Option (Grid 12) := box19941_29_gram64_leftRows.map Grid.ofRows
theorem box19941_29_gram64_left_eq : splitChild? row19941Orientation.signs box19941_29_gram63_left 0 0 3 11 (-130578416770590) false = box19941_29_gram64_left := by decide +kernel

def box19941_29_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram63_left 0 0 3 11 (-130578416770590) true).map Grid.toRows)
def box19941_29_gram64_right : Option (Grid 12) := box19941_29_gram64_rightRows.map Grid.ofRows
theorem box19941_29_gram64_right_eq : splitChild? row19941Orientation.signs box19941_29_gram63_left 0 0 3 11 (-130578416770590) true = box19941_29_gram64_right := by decide +kernel

theorem box19941_29_gram101_run : box19941_29_gram63_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram63_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram63_right

def box19941_29_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram63_right 0 0 3 11 (-130578416770590) false).map Grid.toRows)
def box19941_29_gram101_left : Option (Grid 12) := box19941_29_gram101_leftRows.map Grid.ofRows
theorem box19941_29_gram101_left_eq : splitChild? row19941Orientation.signs box19941_29_gram63_right 0 0 3 11 (-130578416770590) false = box19941_29_gram101_left := by decide +kernel

def box19941_29_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram63_right 0 0 3 11 (-130578416770590) true).map Grid.toRows)
def box19941_29_gram101_right : Option (Grid 12) := box19941_29_gram101_rightRows.map Grid.ofRows
theorem box19941_29_gram101_right_eq : splitChild? row19941Orientation.signs box19941_29_gram63_right 0 0 3 11 (-130578416770590) true = box19941_29_gram101_right := by decide +kernel

theorem box19941_29_gram207_run : box19941_29_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram1_right

def box19941_29_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_right 0 0 4 11 (119328273203173) false).map Grid.toRows)
def box19941_29_gram207_left : Option (Grid 12) := box19941_29_gram207_leftRows.map Grid.ofRows
theorem box19941_29_gram207_left_eq : splitChild? row19941Orientation.signs box19941_29_gram1_right 0 0 4 11 (119328273203173) false = box19941_29_gram207_left := by decide +kernel

def box19941_29_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram1_right 0 0 4 11 (119328273203173) true).map Grid.toRows)
def box19941_29_gram207_right : Option (Grid 12) := box19941_29_gram207_rightRows.map Grid.ofRows
theorem box19941_29_gram207_right_eq : splitChild? row19941Orientation.signs box19941_29_gram1_right 0 0 4 11 (119328273203173) true = box19941_29_gram207_right := by decide +kernel

theorem box19941_29_gram208_run : box19941_29_gram207_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram207_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram207_left

def box19941_29_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram207_left 0 0 1 11 (74327698933506) false).map Grid.toRows)
def box19941_29_gram208_left : Option (Grid 12) := box19941_29_gram208_leftRows.map Grid.ofRows
theorem box19941_29_gram208_left_eq : splitChild? row19941Orientation.signs box19941_29_gram207_left 0 0 1 11 (74327698933506) false = box19941_29_gram208_left := by decide +kernel

def box19941_29_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram207_left 0 0 1 11 (74327698933506) true).map Grid.toRows)
def box19941_29_gram208_right : Option (Grid 12) := box19941_29_gram208_rightRows.map Grid.ofRows
theorem box19941_29_gram208_right_eq : splitChild? row19941Orientation.signs box19941_29_gram207_left 0 0 1 11 (74327698933506) true = box19941_29_gram208_right := by decide +kernel

theorem box19941_29_gram209_run : box19941_29_gram208_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram208_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram208_left

def box19941_29_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram208_left 0 0 3 11 (-74327698933507) false).map Grid.toRows)
def box19941_29_gram209_left : Option (Grid 12) := box19941_29_gram209_leftRows.map Grid.ofRows
theorem box19941_29_gram209_left_eq : splitChild? row19941Orientation.signs box19941_29_gram208_left 0 0 3 11 (-74327698933507) false = box19941_29_gram209_left := by decide +kernel

def box19941_29_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram208_left 0 0 3 11 (-74327698933507) true).map Grid.toRows)
def box19941_29_gram209_right : Option (Grid 12) := box19941_29_gram209_rightRows.map Grid.ofRows
theorem box19941_29_gram209_right_eq : splitChild? row19941Orientation.signs box19941_29_gram208_left 0 0 3 11 (-74327698933507) true = box19941_29_gram209_right := by decide +kernel

theorem box19941_29_gram210_run : box19941_29_gram209_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram209_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram209_left

def box19941_29_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram209_left 0 0 4 11 (74327698933506) false).map Grid.toRows)
def box19941_29_gram210_left : Option (Grid 12) := box19941_29_gram210_leftRows.map Grid.ofRows
theorem box19941_29_gram210_left_eq : splitChild? row19941Orientation.signs box19941_29_gram209_left 0 0 4 11 (74327698933506) false = box19941_29_gram210_left := by decide +kernel

def box19941_29_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram209_left 0 0 4 11 (74327698933506) true).map Grid.toRows)
def box19941_29_gram210_right : Option (Grid 12) := box19941_29_gram210_rightRows.map Grid.ofRows
theorem box19941_29_gram210_right_eq : splitChild? row19941Orientation.signs box19941_29_gram209_left 0 0 4 11 (74327698933506) true = box19941_29_gram210_right := by decide +kernel

def box19941_29_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram208_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_29_gram292_run0 : Option (Grid 12) := box19941_29_gram292_run0Rows.map Grid.ofRows
theorem box19941_29_gram292_run0_eq : (box19941_29_gram208_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram292_run0 := by decide +kernel

theorem box19941_29_gram292_run : box19941_29_gram208_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram292_run0 :=
  box19941_29_gram292_run0_eq

def box19941_29_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram292_run0 0 0 3 11 (-74327698933507) false).map Grid.toRows)
def box19941_29_gram292_left : Option (Grid 12) := box19941_29_gram292_leftRows.map Grid.ofRows
theorem box19941_29_gram292_left_eq : splitChild? row19941Orientation.signs box19941_29_gram292_run0 0 0 3 11 (-74327698933507) false = box19941_29_gram292_left := by decide +kernel

def box19941_29_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram292_run0 0 0 3 11 (-74327698933507) true).map Grid.toRows)
def box19941_29_gram292_right : Option (Grid 12) := box19941_29_gram292_rightRows.map Grid.ofRows
theorem box19941_29_gram292_right_eq : splitChild? row19941Orientation.signs box19941_29_gram292_run0 0 0 3 11 (-74327698933507) true = box19941_29_gram292_right := by decide +kernel

theorem box19941_29_gram293_run : box19941_29_gram292_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram292_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram292_left

def box19941_29_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram292_left 0 0 4 11 (74327698933506) false).map Grid.toRows)
def box19941_29_gram293_left : Option (Grid 12) := box19941_29_gram293_leftRows.map Grid.ofRows
theorem box19941_29_gram293_left_eq : splitChild? row19941Orientation.signs box19941_29_gram292_left 0 0 4 11 (74327698933506) false = box19941_29_gram293_left := by decide +kernel

def box19941_29_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram292_left 0 0 4 11 (74327698933506) true).map Grid.toRows)
def box19941_29_gram293_right : Option (Grid 12) := box19941_29_gram293_rightRows.map Grid.ofRows
theorem box19941_29_gram293_right_eq : splitChild? row19941Orientation.signs box19941_29_gram292_left 0 0 4 11 (74327698933506) true = box19941_29_gram293_right := by decide +kernel

theorem box19941_29_gram294_run : box19941_29_gram293_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram293_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram293_left

def box19941_29_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram293_left 0 0 1 11 (96827986068339) false).map Grid.toRows)
def box19941_29_gram294_left : Option (Grid 12) := box19941_29_gram294_leftRows.map Grid.ofRows
theorem box19941_29_gram294_left_eq : splitChild? row19941Orientation.signs box19941_29_gram293_left 0 0 1 11 (96827986068339) false = box19941_29_gram294_left := by decide +kernel

def box19941_29_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram293_left 0 0 1 11 (96827986068339) true).map Grid.toRows)
def box19941_29_gram294_right : Option (Grid 12) := box19941_29_gram294_rightRows.map Grid.ofRows
theorem box19941_29_gram294_right_eq : splitChild? row19941Orientation.signs box19941_29_gram293_left 0 0 1 11 (96827986068339) true = box19941_29_gram294_right := by decide +kernel

def box19941_29_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram294_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_29_gram295_run0 : Option (Grid 12) := box19941_29_gram295_run0Rows.map Grid.ofRows
theorem box19941_29_gram295_run0_eq : (box19941_29_gram294_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_29_gram295_run0 := by decide +kernel

theorem box19941_29_gram295_run : box19941_29_gram294_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_29_gram295_run0 :=
  box19941_29_gram295_run0_eq

def box19941_29_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_run0 0 0 3 11 (-96827986068340) false).map Grid.toRows)
def box19941_29_gram295_left : Option (Grid 12) := box19941_29_gram295_leftRows.map Grid.ofRows
theorem box19941_29_gram295_left_eq : splitChild? row19941Orientation.signs box19941_29_gram295_run0 0 0 3 11 (-96827986068340) false = box19941_29_gram295_left := by decide +kernel

def box19941_29_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_run0 0 0 3 11 (-96827986068340) true).map Grid.toRows)
def box19941_29_gram295_right : Option (Grid 12) := box19941_29_gram295_rightRows.map Grid.ofRows
theorem box19941_29_gram295_right_eq : splitChild? row19941Orientation.signs box19941_29_gram295_run0 0 0 3 11 (-96827986068340) true = box19941_29_gram295_right := by decide +kernel

theorem box19941_29_gram296_run : box19941_29_gram295_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram295_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram295_left

def box19941_29_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_left 0 0 4 11 (51827411798673) false).map Grid.toRows)
def box19941_29_gram296_left : Option (Grid 12) := box19941_29_gram296_leftRows.map Grid.ofRows
theorem box19941_29_gram296_left_eq : splitChild? row19941Orientation.signs box19941_29_gram295_left 0 0 4 11 (51827411798673) false = box19941_29_gram296_left := by decide +kernel

def box19941_29_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram295_left 0 0 4 11 (51827411798673) true).map Grid.toRows)
def box19941_29_gram296_right : Option (Grid 12) := box19941_29_gram296_rightRows.map Grid.ofRows
theorem box19941_29_gram296_right_eq : splitChild? row19941Orientation.signs box19941_29_gram295_left 0 0 4 11 (51827411798673) true = box19941_29_gram296_right := by decide +kernel

theorem box19941_29_gram310_run : box19941_29_gram296_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram296_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram296_right

def box19941_29_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram296_right 0 0 1 11 (85577842500922) false).map Grid.toRows)
def box19941_29_gram310_left : Option (Grid 12) := box19941_29_gram310_leftRows.map Grid.ofRows
theorem box19941_29_gram310_left_eq : splitChild? row19941Orientation.signs box19941_29_gram296_right 0 0 1 11 (85577842500922) false = box19941_29_gram310_left := by decide +kernel

def box19941_29_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram296_right 0 0 1 11 (85577842500922) true).map Grid.toRows)
def box19941_29_gram310_right : Option (Grid 12) := box19941_29_gram310_rightRows.map Grid.ofRows
theorem box19941_29_gram310_right_eq : splitChild? row19941Orientation.signs box19941_29_gram296_right 0 0 1 11 (85577842500922) true = box19941_29_gram310_right := by decide +kernel

theorem box19941_29_gram311_run : box19941_29_gram310_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram310_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram310_left

def box19941_29_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram310_left 0 0 3 11 (-108078129635757) false).map Grid.toRows)
def box19941_29_gram311_left : Option (Grid 12) := box19941_29_gram311_leftRows.map Grid.ofRows
theorem box19941_29_gram311_left_eq : splitChild? row19941Orientation.signs box19941_29_gram310_left 0 0 3 11 (-108078129635757) false = box19941_29_gram311_left := by decide +kernel

def box19941_29_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram310_left 0 0 3 11 (-108078129635757) true).map Grid.toRows)
def box19941_29_gram311_right : Option (Grid 12) := box19941_29_gram311_rightRows.map Grid.ofRows
theorem box19941_29_gram311_right_eq : splitChild? row19941Orientation.signs box19941_29_gram310_left 0 0 3 11 (-108078129635757) true = box19941_29_gram311_right := by decide +kernel

def box19941_29_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram311_left.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708187b381b3b731))).map Grid.toRows)
def box19941_29_gram312_run0 : Option (Grid 12) := box19941_29_gram312_run0Rows.map Grid.ofRows
theorem box19941_29_gram312_run0_eq : (box19941_29_gram311_left.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708187b381b3b731)) = box19941_29_gram312_run0 := by decide +kernel

theorem box19941_29_gram312_run : box19941_29_gram311_left.bind (run row19941Orientation.signs 11 0x657161206153605250b16571b073708187b381b3b731) = box19941_29_gram312_run0 :=
  box19941_29_gram312_run0_eq

def box19941_29_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram312_run0 0 0 4 11 (63077555366089) false).map Grid.toRows)
def box19941_29_gram312_left : Option (Grid 12) := box19941_29_gram312_leftRows.map Grid.ofRows
theorem box19941_29_gram312_left_eq : splitChild? row19941Orientation.signs box19941_29_gram312_run0 0 0 4 11 (63077555366089) false = box19941_29_gram312_left := by decide +kernel

def box19941_29_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram312_run0 0 0 4 11 (63077555366089) true).map Grid.toRows)
def box19941_29_gram312_right : Option (Grid 12) := box19941_29_gram312_rightRows.map Grid.ofRows
theorem box19941_29_gram312_right_eq : splitChild? row19941Orientation.signs box19941_29_gram312_run0 0 0 4 11 (63077555366089) true = box19941_29_gram312_right := by decide +kernel

def box19941_29_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram310_right.bind (run row19941Orientation.signs 7 0xa2b5a5b495a454b1b251b051b731))).map Grid.toRows)
def box19941_29_gram336_run0 : Option (Grid 12) := box19941_29_gram336_run0Rows.map Grid.ofRows
theorem box19941_29_gram336_run0_eq : (box19941_29_gram310_right.bind (run row19941Orientation.signs 7 0xa2b5a5b495a454b1b251b051b731)) = box19941_29_gram336_run0 := by decide +kernel

theorem box19941_29_gram336_run : box19941_29_gram310_right.bind (run row19941Orientation.signs 7 0xa2b5a5b495a454b1b251b051b731) = box19941_29_gram336_run0 :=
  box19941_29_gram336_run0_eq

def box19941_29_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram336_run0 0 0 3 11 (-108078129635757) false).map Grid.toRows)
def box19941_29_gram336_left : Option (Grid 12) := box19941_29_gram336_leftRows.map Grid.ofRows
theorem box19941_29_gram336_left_eq : splitChild? row19941Orientation.signs box19941_29_gram336_run0 0 0 3 11 (-108078129635757) false = box19941_29_gram336_left := by decide +kernel

def box19941_29_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram336_run0 0 0 3 11 (-108078129635757) true).map Grid.toRows)
def box19941_29_gram336_right : Option (Grid 12) := box19941_29_gram336_rightRows.map Grid.ofRows
theorem box19941_29_gram336_right_eq : splitChild? row19941Orientation.signs box19941_29_gram336_run0 0 0 3 11 (-108078129635757) true = box19941_29_gram336_right := by decide +kernel

theorem box19941_29_gram379_run : box19941_29_gram293_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram293_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram293_right

def box19941_29_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram293_right 0 0 1 11 (96827986068339) false).map Grid.toRows)
def box19941_29_gram379_left : Option (Grid 12) := box19941_29_gram379_leftRows.map Grid.ofRows
theorem box19941_29_gram379_left_eq : splitChild? row19941Orientation.signs box19941_29_gram293_right 0 0 1 11 (96827986068339) false = box19941_29_gram379_left := by decide +kernel

def box19941_29_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram293_right 0 0 1 11 (96827986068339) true).map Grid.toRows)
def box19941_29_gram379_right : Option (Grid 12) := box19941_29_gram379_rightRows.map Grid.ofRows
theorem box19941_29_gram379_right_eq : splitChild? row19941Orientation.signs box19941_29_gram293_right 0 0 1 11 (96827986068339) true = box19941_29_gram379_right := by decide +kernel

def box19941_29_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram379_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_29_gram409_run0 : Option (Grid 12) := box19941_29_gram409_run0Rows.map Grid.ofRows
theorem box19941_29_gram409_run0_eq : (box19941_29_gram379_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_29_gram409_run0 := by decide +kernel

theorem box19941_29_gram409_run : box19941_29_gram379_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_29_gram409_run0 :=
  box19941_29_gram409_run0_eq

def box19941_29_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram409_run0 0 0 4 11 (96827986068339) false).map Grid.toRows)
def box19941_29_gram409_left : Option (Grid 12) := box19941_29_gram409_leftRows.map Grid.ofRows
theorem box19941_29_gram409_left_eq : splitChild? row19941Orientation.signs box19941_29_gram409_run0 0 0 4 11 (96827986068339) false = box19941_29_gram409_left := by decide +kernel

def box19941_29_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram409_run0 0 0 4 11 (96827986068339) true).map Grid.toRows)
def box19941_29_gram409_right : Option (Grid 12) := box19941_29_gram409_rightRows.map Grid.ofRows
theorem box19941_29_gram409_right_eq : splitChild? row19941Orientation.signs box19941_29_gram409_run0 0 0 4 11 (96827986068339) true = box19941_29_gram409_right := by decide +kernel

def box19941_29_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram0_right.bind (run row19941Orientation.signs 30 0x6571612042103210725361532153605260325021823021306320321021536052213032102153213032102153213032102153b351b251502121303210))).map Grid.toRows)
def box19941_29_gram482_run0 : Option (Grid 12) := box19941_29_gram482_run0Rows.map Grid.ofRows
theorem box19941_29_gram482_run0_eq : (box19941_29_gram0_right.bind (run row19941Orientation.signs 30 0x6571612042103210725361532153605260325021823021306320321021536052213032102153213032102153213032102153b351b251502121303210)) = box19941_29_gram482_run0 := by decide +kernel

theorem box19941_29_gram482_run : box19941_29_gram0_right.bind (run row19941Orientation.signs 30 0x6571612042103210725361532153605260325021823021306320321021536052213032102153213032102153213032102153b351b251502121303210) = box19941_29_gram482_run0 :=
  box19941_29_gram482_run0_eq

def box19941_29_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_run0 0 0 4 11 (119328273203173) false).map Grid.toRows)
def box19941_29_gram482_left : Option (Grid 12) := box19941_29_gram482_leftRows.map Grid.ofRows
theorem box19941_29_gram482_left_eq : splitChild? row19941Orientation.signs box19941_29_gram482_run0 0 0 4 11 (119328273203173) false = box19941_29_gram482_left := by decide +kernel

def box19941_29_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram482_run0 0 0 4 11 (119328273203173) true).map Grid.toRows)
def box19941_29_gram482_right : Option (Grid 12) := box19941_29_gram482_rightRows.map Grid.ofRows
theorem box19941_29_gram482_right_eq : splitChild? row19941Orientation.signs box19941_29_gram482_run0 0 0 4 11 (119328273203173) true = box19941_29_gram482_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
