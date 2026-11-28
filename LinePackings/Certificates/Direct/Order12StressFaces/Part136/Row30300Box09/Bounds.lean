module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30300_9_start : Option (Grid 12) := box30300_9_startRows.map Grid.ofRows
theorem box30300_9_start_eq : (some (angleStart row30300Pattern row30300Cuts (207112806300908, 207482242207841))) = box30300_9_start := by decide +kernel

def box30300_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_start.bind (run row30300Orientation.signs 4 0x6032326096b87263))).map Grid.toRows)
def box30300_9_gram0_run0 : Option (Grid 12) := box30300_9_gram0_run0Rows.map Grid.ofRows
theorem box30300_9_gram0_run0_eq : (box30300_9_start.bind (run row30300Orientation.signs 4 0x6032326096b87263)) = box30300_9_gram0_run0 := by decide +kernel

theorem box30300_9_gram0_run : box30300_9_start.bind (run row30300Orientation.signs 4 0x6032326096b87263) = box30300_9_gram0_run0 :=
  box30300_9_gram0_run0_eq

def box30300_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram0_run0 0 0 4 5 (114554523230125) false).map Grid.toRows)
def box30300_9_gram0_left : Option (Grid 12) := box30300_9_gram0_leftRows.map Grid.ofRows
theorem box30300_9_gram0_left_eq : splitChild? row30300Orientation.signs box30300_9_gram0_run0 0 0 4 5 (114554523230125) false = box30300_9_gram0_left := by decide +kernel

def box30300_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram0_run0 0 0 4 5 (114554523230125) true).map Grid.toRows)
def box30300_9_gram0_right : Option (Grid 12) := box30300_9_gram0_rightRows.map Grid.ofRows
theorem box30300_9_gram0_right_eq : splitChild? row30300Orientation.signs box30300_9_gram0_run0 0 0 4 5 (114554523230125) true = box30300_9_gram0_right := by decide +kernel

theorem box30300_9_gram1_run : box30300_9_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram0_left

def box30300_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram0_left 0 0 5 6 (106298422839242) false).map Grid.toRows)
def box30300_9_gram1_left : Option (Grid 12) := box30300_9_gram1_leftRows.map Grid.ofRows
theorem box30300_9_gram1_left_eq : splitChild? row30300Orientation.signs box30300_9_gram0_left 0 0 5 6 (106298422839242) false = box30300_9_gram1_left := by decide +kernel

def box30300_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram0_left 0 0 5 6 (106298422839242) true).map Grid.toRows)
def box30300_9_gram1_right : Option (Grid 12) := box30300_9_gram1_rightRows.map Grid.ofRows
theorem box30300_9_gram1_right_eq : splitChild? row30300Orientation.signs box30300_9_gram0_left 0 0 5 6 (106298422839242) true = box30300_9_gram1_right := by decide +kernel

theorem box30300_9_gram2_run : box30300_9_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram1_left

def box30300_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram1_left 0 0 4 5 (68935965046019) false).map Grid.toRows)
def box30300_9_gram2_left : Option (Grid 12) := box30300_9_gram2_leftRows.map Grid.ofRows
theorem box30300_9_gram2_left_eq : splitChild? row30300Orientation.signs box30300_9_gram1_left 0 0 4 5 (68935965046019) false = box30300_9_gram2_left := by decide +kernel

def box30300_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram1_left 0 0 4 5 (68935965046019) true).map Grid.toRows)
def box30300_9_gram2_right : Option (Grid 12) := box30300_9_gram2_rightRows.map Grid.ofRows
theorem box30300_9_gram2_right_eq : splitChild? row30300Orientation.signs box30300_9_gram1_left 0 0 4 5 (68935965046019) true = box30300_9_gram2_right := by decide +kernel

def box30300_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_9_gram4_run0 : Option (Grid 12) := box30300_9_gram4_run0Rows.map Grid.ofRows
theorem box30300_9_gram4_run0_eq : (box30300_9_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_9_gram4_run0 := by decide +kernel

theorem box30300_9_gram4_run : box30300_9_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_9_gram4_run0 :=
  box30300_9_gram4_run0_eq

def box30300_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_run0 0 0 5 6 (64807914850578) false).map Grid.toRows)
def box30300_9_gram4_left : Option (Grid 12) := box30300_9_gram4_leftRows.map Grid.ofRows
theorem box30300_9_gram4_left_eq : splitChild? row30300Orientation.signs box30300_9_gram4_run0 0 0 5 6 (64807914850578) false = box30300_9_gram4_left := by decide +kernel

def box30300_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_run0 0 0 5 6 (64807914850578) true).map Grid.toRows)
def box30300_9_gram4_right : Option (Grid 12) := box30300_9_gram4_rightRows.map Grid.ofRows
theorem box30300_9_gram4_right_eq : splitChild? row30300Orientation.signs box30300_9_gram4_run0 0 0 5 6 (64807914850578) true = box30300_9_gram4_right := by decide +kernel

theorem box30300_9_gram24_run : box30300_9_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram4_right

def box30300_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_right 0 0 4 5 (91745244138072) false).map Grid.toRows)
def box30300_9_gram24_left : Option (Grid 12) := box30300_9_gram24_leftRows.map Grid.ofRows
theorem box30300_9_gram24_left_eq : splitChild? row30300Orientation.signs box30300_9_gram4_right 0 0 4 5 (91745244138072) false = box30300_9_gram24_left := by decide +kernel

def box30300_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram4_right 0 0 4 5 (91745244138072) true).map Grid.toRows)
def box30300_9_gram24_right : Option (Grid 12) := box30300_9_gram24_rightRows.map Grid.ofRows
theorem box30300_9_gram24_right_eq : splitChild? row30300Orientation.signs box30300_9_gram4_right 0 0 4 5 (91745244138072) true = box30300_9_gram24_right := by decide +kernel

def box30300_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram24_right.bind (run row30300Orientation.signs 2 0xb465a654))).map Grid.toRows)
def box30300_9_gram46_run0 : Option (Grid 12) := box30300_9_gram46_run0Rows.map Grid.ofRows
theorem box30300_9_gram46_run0_eq : (box30300_9_gram24_right.bind (run row30300Orientation.signs 2 0xb465a654)) = box30300_9_gram46_run0 := by decide +kernel

theorem box30300_9_gram46_run : box30300_9_gram24_right.bind (run row30300Orientation.signs 2 0xb465a654) = box30300_9_gram46_run0 :=
  box30300_9_gram46_run0_eq

def box30300_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_run0 0 0 5 6 (85553168844910) false).map Grid.toRows)
def box30300_9_gram46_left : Option (Grid 12) := box30300_9_gram46_leftRows.map Grid.ofRows
theorem box30300_9_gram46_left_eq : splitChild? row30300Orientation.signs box30300_9_gram46_run0 0 0 5 6 (85553168844910) false = box30300_9_gram46_left := by decide +kernel

def box30300_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram46_run0 0 0 5 6 (85553168844910) true).map Grid.toRows)
def box30300_9_gram46_right : Option (Grid 12) := box30300_9_gram46_rightRows.map Grid.ofRows
theorem box30300_9_gram46_right_eq : splitChild? row30300Orientation.signs box30300_9_gram46_run0 0 0 5 6 (85553168844910) true = box30300_9_gram46_right := by decide +kernel

def box30300_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram0_right.bind (run row30300Orientation.signs 8 0x3140405153205486a254504265415041))).map Grid.toRows)
def box30300_9_gram94_run0 : Option (Grid 12) := box30300_9_gram94_run0Rows.map Grid.ofRows
theorem box30300_9_gram94_run0_eq : (box30300_9_gram0_right.bind (run row30300Orientation.signs 8 0x3140405153205486a254504265415041)) = box30300_9_gram94_run0 := by decide +kernel

theorem box30300_9_gram94_run : box30300_9_gram0_right.bind (run row30300Orientation.signs 8 0x3140405153205486a254504265415041) = box30300_9_gram94_run0 :=
  box30300_9_gram94_run0_eq

def box30300_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram94_run0 0 0 5 6 (78495600936381) false).map Grid.toRows)
def box30300_9_gram94_left : Option (Grid 12) := box30300_9_gram94_leftRows.map Grid.ofRows
theorem box30300_9_gram94_left_eq : splitChild? row30300Orientation.signs box30300_9_gram94_run0 0 0 5 6 (78495600936381) false = box30300_9_gram94_left := by decide +kernel

def box30300_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram94_run0 0 0 5 6 (78495600936381) true).map Grid.toRows)
def box30300_9_gram94_right : Option (Grid 12) := box30300_9_gram94_rightRows.map Grid.ofRows
theorem box30300_9_gram94_right_eq : splitChild? row30300Orientation.signs box30300_9_gram94_run0 0 0 5 6 (78495600936381) true = box30300_9_gram94_right := by decide +kernel

def box30300_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_9_gram94_left.bind (run row30300Orientation.signs 1 0x5486))).map Grid.toRows)
def box30300_9_gram95_run0 : Option (Grid 12) := box30300_9_gram95_run0Rows.map Grid.ofRows
theorem box30300_9_gram95_run0_eq : (box30300_9_gram94_left.bind (run row30300Orientation.signs 1 0x5486)) = box30300_9_gram95_run0 := by decide +kernel

theorem box30300_9_gram95_run : box30300_9_gram94_left.bind (run row30300Orientation.signs 1 0x5486) = box30300_9_gram95_run0 :=
  box30300_9_gram95_run0_eq

def box30300_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram95_run0 0 0 4 5 (142674250341682) false).map Grid.toRows)
def box30300_9_gram95_left : Option (Grid 12) := box30300_9_gram95_leftRows.map Grid.ofRows
theorem box30300_9_gram95_left_eq : splitChild? row30300Orientation.signs box30300_9_gram95_run0 0 0 4 5 (142674250341682) false = box30300_9_gram95_left := by decide +kernel

def box30300_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram95_run0 0 0 4 5 (142674250341682) true).map Grid.toRows)
def box30300_9_gram95_right : Option (Grid 12) := box30300_9_gram95_rightRows.map Grid.ofRows
theorem box30300_9_gram95_right_eq : splitChild? row30300Orientation.signs box30300_9_gram95_run0 0 0 4 5 (142674250341682) true = box30300_9_gram95_right := by decide +kernel

theorem box30300_9_gram96_run : box30300_9_gram95_left.bind (run row30300Orientation.signs 0 0x0) = box30300_9_gram95_left :=
  run_from_zero row30300Orientation.signs 0 box30300_9_gram95_left

def box30300_9_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram95_left 0 0 5 6 (50906503899147) false).map Grid.toRows)
def box30300_9_gram96_left : Option (Grid 12) := box30300_9_gram96_leftRows.map Grid.ofRows
theorem box30300_9_gram96_left_eq : splitChild? row30300Orientation.signs box30300_9_gram95_left 0 0 5 6 (50906503899147) false = box30300_9_gram96_left := by decide +kernel

def box30300_9_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_9_gram95_left 0 0 5 6 (50906503899147) true).map Grid.toRows)
def box30300_9_gram96_right : Option (Grid 12) := box30300_9_gram96_rightRows.map Grid.ofRows
theorem box30300_9_gram96_right_eq : splitChild? row30300Orientation.signs box30300_9_gram95_left 0 0 5 6 (50906503899147) true = box30300_9_gram96_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
