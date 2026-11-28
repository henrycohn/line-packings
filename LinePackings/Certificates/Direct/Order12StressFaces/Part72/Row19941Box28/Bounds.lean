module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_28_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (208959985835573, 209144703789039)))).map Grid.toRows)
def box19941_28_start : Option (Grid 12) := box19941_28_startRows.map Grid.ofRows
theorem box19941_28_start_eq : (some (angleStart row19941Pattern row19941Cuts (208959985835573, 209144703789039))) = box19941_28_start := by decide +kernel

def box19941_28_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210))).map Grid.toRows)
def box19941_28_gram0_run0 : Option (Grid 12) := box19941_28_gram0_run0Rows.map Grid.ofRows
theorem box19941_28_gram0_run0_eq : (box19941_28_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210)) = box19941_28_gram0_run0 := by decide +kernel

theorem box19941_28_gram0_run : box19941_28_start.bind (run row19941Orientation.signs 17 0x21303210215321303210215321303210215321303210215343713251753121303210) = box19941_28_gram0_run0 :=
  box19941_28_gram0_run0_eq

def box19941_28_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram0_run0 0 0 1 11 (118961533023874) false).map Grid.toRows)
def box19941_28_gram0_left : Option (Grid 12) := box19941_28_gram0_leftRows.map Grid.ofRows
theorem box19941_28_gram0_left_eq : splitChild? row19941Orientation.signs box19941_28_gram0_run0 0 0 1 11 (118961533023874) false = box19941_28_gram0_left := by decide +kernel

def box19941_28_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram0_run0 0 0 1 11 (118961533023874) true).map Grid.toRows)
def box19941_28_gram0_right : Option (Grid 12) := box19941_28_gram0_rightRows.map Grid.ofRows
theorem box19941_28_gram0_right_eq : splitChild? row19941Orientation.signs box19941_28_gram0_run0 0 0 1 11 (118961533023874) true = box19941_28_gram0_right := by decide +kernel

def box19941_28_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram0_left.bind (run row19941Orientation.signs 22 0x6320612060526032502121303210725361532153213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box19941_28_gram1_run0 : Option (Grid 12) := box19941_28_gram1_run0Rows.map Grid.ofRows
theorem box19941_28_gram1_run0_eq : (box19941_28_gram0_left.bind (run row19941Orientation.signs 22 0x6320612060526032502121303210725361532153213032102153213032102153213032102153213032102153)) = box19941_28_gram1_run0 := by decide +kernel

theorem box19941_28_gram1_run : box19941_28_gram0_left.bind (run row19941Orientation.signs 22 0x6320612060526032502121303210725361532153213032102153213032102153213032102153213032102153) = box19941_28_gram1_run0 :=
  box19941_28_gram1_run0_eq

def box19941_28_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_run0 0 0 3 11 (-118961533023875) false).map Grid.toRows)
def box19941_28_gram1_left : Option (Grid 12) := box19941_28_gram1_leftRows.map Grid.ofRows
theorem box19941_28_gram1_left_eq : splitChild? row19941Orientation.signs box19941_28_gram1_run0 0 0 3 11 (-118961533023875) false = box19941_28_gram1_left := by decide +kernel

def box19941_28_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_run0 0 0 3 11 (-118961533023875) true).map Grid.toRows)
def box19941_28_gram1_right : Option (Grid 12) := box19941_28_gram1_rightRows.map Grid.ofRows
theorem box19941_28_gram1_right_eq : splitChild? row19941Orientation.signs box19941_28_gram1_run0 0 0 3 11 (-118961533023875) true = box19941_28_gram1_right := by decide +kernel

theorem box19941_28_gram2_run : box19941_28_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram1_left

def box19941_28_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_left 0 0 4 11 (118961533023874) false).map Grid.toRows)
def box19941_28_gram2_left : Option (Grid 12) := box19941_28_gram2_leftRows.map Grid.ofRows
theorem box19941_28_gram2_left_eq : splitChild? row19941Orientation.signs box19941_28_gram1_left 0 0 4 11 (118961533023874) false = box19941_28_gram2_left := by decide +kernel

def box19941_28_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_left 0 0 4 11 (118961533023874) true).map Grid.toRows)
def box19941_28_gram2_right : Option (Grid 12) := box19941_28_gram2_rightRows.map Grid.ofRows
theorem box19941_28_gram2_right_eq : splitChild? row19941Orientation.signs box19941_28_gram1_left 0 0 4 11 (118961533023874) true = box19941_28_gram2_right := by decide +kernel

theorem box19941_28_gram3_run : box19941_28_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram2_left

def box19941_28_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram2_left 0 0 1 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram3_left : Option (Grid 12) := box19941_28_gram3_leftRows.map Grid.ofRows
theorem box19941_28_gram3_left_eq : splitChild? row19941Orientation.signs box19941_28_gram2_left 0 0 1 11 (73869947641292) false = box19941_28_gram3_left := by decide +kernel

def box19941_28_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram2_left 0 0 1 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram3_right : Option (Grid 12) := box19941_28_gram3_rightRows.map Grid.ofRows
theorem box19941_28_gram3_right_eq : splitChild? row19941Orientation.signs box19941_28_gram2_left 0 0 1 11 (73869947641292) true = box19941_28_gram3_right := by decide +kernel

theorem box19941_28_gram4_run : box19941_28_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram3_left

def box19941_28_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram3_left 0 0 3 11 (-164053118406457) false).map Grid.toRows)
def box19941_28_gram4_left : Option (Grid 12) := box19941_28_gram4_leftRows.map Grid.ofRows
theorem box19941_28_gram4_left_eq : splitChild? row19941Orientation.signs box19941_28_gram3_left 0 0 3 11 (-164053118406457) false = box19941_28_gram4_left := by decide +kernel

def box19941_28_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram3_left 0 0 3 11 (-164053118406457) true).map Grid.toRows)
def box19941_28_gram4_right : Option (Grid 12) := box19941_28_gram4_rightRows.map Grid.ofRows
theorem box19941_28_gram4_right_eq : splitChild? row19941Orientation.signs box19941_28_gram3_left 0 0 3 11 (-164053118406457) true = box19941_28_gram4_right := by decide +kernel

theorem box19941_28_gram6_run : box19941_28_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram4_right

def box19941_28_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram4_right 0 0 4 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram6_left : Option (Grid 12) := box19941_28_gram6_leftRows.map Grid.ofRows
theorem box19941_28_gram6_left_eq : splitChild? row19941Orientation.signs box19941_28_gram4_right 0 0 4 11 (73869947641292) false = box19941_28_gram6_left := by decide +kernel

def box19941_28_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram4_right 0 0 4 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram6_right : Option (Grid 12) := box19941_28_gram6_rightRows.map Grid.ofRows
theorem box19941_28_gram6_right_eq : splitChild? row19941Orientation.signs box19941_28_gram4_right 0 0 4 11 (73869947641292) true = box19941_28_gram6_right := by decide +kernel

theorem box19941_28_gram7_run : box19941_28_gram6_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram6_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram6_left

def box19941_28_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram6_left 0 0 1 11 (51324154950001) false).map Grid.toRows)
def box19941_28_gram7_left : Option (Grid 12) := box19941_28_gram7_leftRows.map Grid.ofRows
theorem box19941_28_gram7_left_eq : splitChild? row19941Orientation.signs box19941_28_gram6_left 0 0 1 11 (51324154950001) false = box19941_28_gram7_left := by decide +kernel

def box19941_28_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram6_left 0 0 1 11 (51324154950001) true).map Grid.toRows)
def box19941_28_gram7_right : Option (Grid 12) := box19941_28_gram7_rightRows.map Grid.ofRows
theorem box19941_28_gram7_right_eq : splitChild? row19941Orientation.signs box19941_28_gram6_left 0 0 1 11 (51324154950001) true = box19941_28_gram7_right := by decide +kernel

def box19941_28_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_28_gram8_run0 : Option (Grid 12) := box19941_28_gram8_run0Rows.map Grid.ofRows
theorem box19941_28_gram8_run0_eq : (box19941_28_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_28_gram8_run0 := by decide +kernel

theorem box19941_28_gram8_run : box19941_28_gram7_left.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_28_gram8_run0 :=
  box19941_28_gram8_run0_eq

def box19941_28_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram8_run0 0 0 3 11 (-141507325715166) false).map Grid.toRows)
def box19941_28_gram8_left : Option (Grid 12) := box19941_28_gram8_leftRows.map Grid.ofRows
theorem box19941_28_gram8_left_eq : splitChild? row19941Orientation.signs box19941_28_gram8_run0 0 0 3 11 (-141507325715166) false = box19941_28_gram8_left := by decide +kernel

def box19941_28_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram8_run0 0 0 3 11 (-141507325715166) true).map Grid.toRows)
def box19941_28_gram8_right : Option (Grid 12) := box19941_28_gram8_rightRows.map Grid.ofRows
theorem box19941_28_gram8_right_eq : splitChild? row19941Orientation.signs box19941_28_gram8_run0 0 0 3 11 (-141507325715166) true = box19941_28_gram8_right := by decide +kernel

theorem box19941_28_gram16_run : box19941_28_gram8_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram8_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram8_right

def box19941_28_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram8_right 0 0 4 11 (51324154950001) false).map Grid.toRows)
def box19941_28_gram16_left : Option (Grid 12) := box19941_28_gram16_leftRows.map Grid.ofRows
theorem box19941_28_gram16_left_eq : splitChild? row19941Orientation.signs box19941_28_gram8_right 0 0 4 11 (51324154950001) false = box19941_28_gram16_left := by decide +kernel

def box19941_28_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram8_right 0 0 4 11 (51324154950001) true).map Grid.toRows)
def box19941_28_gram16_right : Option (Grid 12) := box19941_28_gram16_rightRows.map Grid.ofRows
theorem box19941_28_gram16_right_eq : splitChild? row19941Orientation.signs box19941_28_gram8_right 0 0 4 11 (51324154950001) true = box19941_28_gram16_right := by decide +kernel

def box19941_28_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram16_right.bind (run row19941Orientation.signs 1 0x42b5))).map Grid.toRows)
def box19941_28_gram36_run0 : Option (Grid 12) := box19941_28_gram36_run0Rows.map Grid.ofRows
theorem box19941_28_gram36_run0_eq : (box19941_28_gram16_right.bind (run row19941Orientation.signs 1 0x42b5)) = box19941_28_gram36_run0 := by decide +kernel

theorem box19941_28_gram36_run : box19941_28_gram16_right.bind (run row19941Orientation.signs 1 0x42b5) = box19941_28_gram36_run0 :=
  box19941_28_gram36_run0_eq

def box19941_28_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram36_run0 0 0 1 11 (40051258604355) false).map Grid.toRows)
def box19941_28_gram36_left : Option (Grid 12) := box19941_28_gram36_leftRows.map Grid.ofRows
theorem box19941_28_gram36_left_eq : splitChild? row19941Orientation.signs box19941_28_gram36_run0 0 0 1 11 (40051258604355) false = box19941_28_gram36_left := by decide +kernel

def box19941_28_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram36_run0 0 0 1 11 (40051258604355) true).map Grid.toRows)
def box19941_28_gram36_right : Option (Grid 12) := box19941_28_gram36_rightRows.map Grid.ofRows
theorem box19941_28_gram36_right_eq : splitChild? row19941Orientation.signs box19941_28_gram36_run0 0 0 1 11 (40051258604355) true = box19941_28_gram36_right := by decide +kernel

theorem box19941_28_gram57_run : box19941_28_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram7_right

def box19941_28_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram7_right 0 0 3 11 (-141507325715166) false).map Grid.toRows)
def box19941_28_gram57_left : Option (Grid 12) := box19941_28_gram57_leftRows.map Grid.ofRows
theorem box19941_28_gram57_left_eq : splitChild? row19941Orientation.signs box19941_28_gram7_right 0 0 3 11 (-141507325715166) false = box19941_28_gram57_left := by decide +kernel

def box19941_28_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram7_right 0 0 3 11 (-141507325715166) true).map Grid.toRows)
def box19941_28_gram57_right : Option (Grid 12) := box19941_28_gram57_rightRows.map Grid.ofRows
theorem box19941_28_gram57_right_eq : splitChild? row19941Orientation.signs box19941_28_gram7_right 0 0 3 11 (-141507325715166) true = box19941_28_gram57_right := by decide +kernel

theorem box19941_28_gram59_run : box19941_28_gram57_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram57_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram57_right

def box19941_28_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram57_right 0 0 4 11 (51324154950001) false).map Grid.toRows)
def box19941_28_gram59_left : Option (Grid 12) := box19941_28_gram59_leftRows.map Grid.ofRows
theorem box19941_28_gram59_left_eq : splitChild? row19941Orientation.signs box19941_28_gram57_right 0 0 4 11 (51324154950001) false = box19941_28_gram59_left := by decide +kernel

def box19941_28_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram57_right 0 0 4 11 (51324154950001) true).map Grid.toRows)
def box19941_28_gram59_right : Option (Grid 12) := box19941_28_gram59_rightRows.map Grid.ofRows
theorem box19941_28_gram59_right_eq : splitChild? row19941Orientation.signs box19941_28_gram57_right 0 0 4 11 (51324154950001) true = box19941_28_gram59_right := by decide +kernel

theorem box19941_28_gram60_run : box19941_28_gram59_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram59_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram59_left

def box19941_28_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram59_left 0 0 1 11 (62597051295646) false).map Grid.toRows)
def box19941_28_gram60_left : Option (Grid 12) := box19941_28_gram60_leftRows.map Grid.ofRows
theorem box19941_28_gram60_left_eq : splitChild? row19941Orientation.signs box19941_28_gram59_left 0 0 1 11 (62597051295646) false = box19941_28_gram60_left := by decide +kernel

def box19941_28_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram59_left 0 0 1 11 (62597051295646) true).map Grid.toRows)
def box19941_28_gram60_right : Option (Grid 12) := box19941_28_gram60_rightRows.map Grid.ofRows
theorem box19941_28_gram60_right_eq : splitChild? row19941Orientation.signs box19941_28_gram59_left 0 0 1 11 (62597051295646) true = box19941_28_gram60_right := by decide +kernel

theorem box19941_28_gram97_run : box19941_28_gram59_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram59_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram59_right

def box19941_28_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram59_right 0 0 1 11 (62597051295646) false).map Grid.toRows)
def box19941_28_gram97_left : Option (Grid 12) := box19941_28_gram97_leftRows.map Grid.ofRows
theorem box19941_28_gram97_left_eq : splitChild? row19941Orientation.signs box19941_28_gram59_right 0 0 1 11 (62597051295646) false = box19941_28_gram97_left := by decide +kernel

def box19941_28_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram59_right 0 0 1 11 (62597051295646) true).map Grid.toRows)
def box19941_28_gram97_right : Option (Grid 12) := box19941_28_gram97_rightRows.map Grid.ofRows
theorem box19941_28_gram97_right_eq : splitChild? row19941Orientation.signs box19941_28_gram59_right 0 0 1 11 (62597051295646) true = box19941_28_gram97_right := by decide +kernel

theorem box19941_28_gram149_run : box19941_28_gram3_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram3_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram3_right

def box19941_28_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram3_right 0 0 4 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram149_left : Option (Grid 12) := box19941_28_gram149_leftRows.map Grid.ofRows
theorem box19941_28_gram149_left_eq : splitChild? row19941Orientation.signs box19941_28_gram3_right 0 0 4 11 (73869947641292) false = box19941_28_gram149_left := by decide +kernel

def box19941_28_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram3_right 0 0 4 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram149_right : Option (Grid 12) := box19941_28_gram149_rightRows.map Grid.ofRows
theorem box19941_28_gram149_right_eq : splitChild? row19941Orientation.signs box19941_28_gram3_right 0 0 4 11 (73869947641292) true = box19941_28_gram149_right := by decide +kernel

theorem box19941_28_gram201_run : box19941_28_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram1_right

def box19941_28_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_right 0 0 4 11 (118961533023874) false).map Grid.toRows)
def box19941_28_gram201_left : Option (Grid 12) := box19941_28_gram201_leftRows.map Grid.ofRows
theorem box19941_28_gram201_left_eq : splitChild? row19941Orientation.signs box19941_28_gram1_right 0 0 4 11 (118961533023874) false = box19941_28_gram201_left := by decide +kernel

def box19941_28_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram1_right 0 0 4 11 (118961533023874) true).map Grid.toRows)
def box19941_28_gram201_right : Option (Grid 12) := box19941_28_gram201_rightRows.map Grid.ofRows
theorem box19941_28_gram201_right_eq : splitChild? row19941Orientation.signs box19941_28_gram1_right 0 0 4 11 (118961533023874) true = box19941_28_gram201_right := by decide +kernel

theorem box19941_28_gram202_run : box19941_28_gram201_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram201_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram201_left

def box19941_28_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram201_left 0 0 3 11 (-73869947641293) false).map Grid.toRows)
def box19941_28_gram202_left : Option (Grid 12) := box19941_28_gram202_leftRows.map Grid.ofRows
theorem box19941_28_gram202_left_eq : splitChild? row19941Orientation.signs box19941_28_gram201_left 0 0 3 11 (-73869947641293) false = box19941_28_gram202_left := by decide +kernel

def box19941_28_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram201_left 0 0 3 11 (-73869947641293) true).map Grid.toRows)
def box19941_28_gram202_right : Option (Grid 12) := box19941_28_gram202_rightRows.map Grid.ofRows
theorem box19941_28_gram202_right_eq : splitChild? row19941Orientation.signs box19941_28_gram201_left 0 0 3 11 (-73869947641293) true = box19941_28_gram202_right := by decide +kernel

theorem box19941_28_gram203_run : box19941_28_gram202_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram202_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram202_left

def box19941_28_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram202_left 0 0 1 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram203_left : Option (Grid 12) := box19941_28_gram203_leftRows.map Grid.ofRows
theorem box19941_28_gram203_left_eq : splitChild? row19941Orientation.signs box19941_28_gram202_left 0 0 1 11 (73869947641292) false = box19941_28_gram203_left := by decide +kernel

def box19941_28_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram202_left 0 0 1 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram203_right : Option (Grid 12) := box19941_28_gram203_rightRows.map Grid.ofRows
theorem box19941_28_gram203_right_eq : splitChild? row19941Orientation.signs box19941_28_gram202_left 0 0 1 11 (73869947641292) true = box19941_28_gram203_right := by decide +kernel

theorem box19941_28_gram204_run : box19941_28_gram203_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram203_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram203_left

def box19941_28_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram203_left 0 0 4 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram204_left : Option (Grid 12) := box19941_28_gram204_leftRows.map Grid.ofRows
theorem box19941_28_gram204_left_eq : splitChild? row19941Orientation.signs box19941_28_gram203_left 0 0 4 11 (73869947641292) false = box19941_28_gram204_left := by decide +kernel

def box19941_28_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram203_left 0 0 4 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram204_right : Option (Grid 12) := box19941_28_gram204_rightRows.map Grid.ofRows
theorem box19941_28_gram204_right_eq : splitChild? row19941Orientation.signs box19941_28_gram203_left 0 0 4 11 (73869947641292) true = box19941_28_gram204_right := by decide +kernel

theorem box19941_28_gram271_run : box19941_28_gram203_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram203_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram203_right

def box19941_28_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram203_right 0 0 4 11 (73869947641292) false).map Grid.toRows)
def box19941_28_gram271_left : Option (Grid 12) := box19941_28_gram271_leftRows.map Grid.ofRows
theorem box19941_28_gram271_left_eq : splitChild? row19941Orientation.signs box19941_28_gram203_right 0 0 4 11 (73869947641292) false = box19941_28_gram271_left := by decide +kernel

def box19941_28_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram203_right 0 0 4 11 (73869947641292) true).map Grid.toRows)
def box19941_28_gram271_right : Option (Grid 12) := box19941_28_gram271_rightRows.map Grid.ofRows
theorem box19941_28_gram271_right_eq : splitChild? row19941Orientation.signs box19941_28_gram203_right 0 0 4 11 (73869947641292) true = box19941_28_gram271_right := by decide +kernel

theorem box19941_28_gram272_run : box19941_28_gram271_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram271_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram271_left

def box19941_28_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram271_left 0 0 1 11 (96415740332583) false).map Grid.toRows)
def box19941_28_gram272_left : Option (Grid 12) := box19941_28_gram272_leftRows.map Grid.ofRows
theorem box19941_28_gram272_left_eq : splitChild? row19941Orientation.signs box19941_28_gram271_left 0 0 1 11 (96415740332583) false = box19941_28_gram272_left := by decide +kernel

def box19941_28_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram271_left 0 0 1 11 (96415740332583) true).map Grid.toRows)
def box19941_28_gram272_right : Option (Grid 12) := box19941_28_gram272_rightRows.map Grid.ofRows
theorem box19941_28_gram272_right_eq : splitChild? row19941Orientation.signs box19941_28_gram271_left 0 0 1 11 (96415740332583) true = box19941_28_gram272_right := by decide +kernel

theorem box19941_28_gram273_run : box19941_28_gram272_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram272_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram272_left

def box19941_28_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram272_left 0 0 3 11 (-96415740332584) false).map Grid.toRows)
def box19941_28_gram273_left : Option (Grid 12) := box19941_28_gram273_leftRows.map Grid.ofRows
theorem box19941_28_gram273_left_eq : splitChild? row19941Orientation.signs box19941_28_gram272_left 0 0 3 11 (-96415740332584) false = box19941_28_gram273_left := by decide +kernel

def box19941_28_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram272_left 0 0 3 11 (-96415740332584) true).map Grid.toRows)
def box19941_28_gram273_right : Option (Grid 12) := box19941_28_gram273_rightRows.map Grid.ofRows
theorem box19941_28_gram273_right_eq : splitChild? row19941Orientation.signs box19941_28_gram272_left 0 0 3 11 (-96415740332584) true = box19941_28_gram273_right := by decide +kernel

theorem box19941_28_gram274_run : box19941_28_gram273_left.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram273_left :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram273_left

def box19941_28_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram273_left 0 0 4 11 (51324154950001) false).map Grid.toRows)
def box19941_28_gram274_left : Option (Grid 12) := box19941_28_gram274_leftRows.map Grid.ofRows
theorem box19941_28_gram274_left_eq : splitChild? row19941Orientation.signs box19941_28_gram273_left 0 0 4 11 (51324154950001) false = box19941_28_gram274_left := by decide +kernel

def box19941_28_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram273_left 0 0 4 11 (51324154950001) true).map Grid.toRows)
def box19941_28_gram274_right : Option (Grid 12) := box19941_28_gram274_rightRows.map Grid.ofRows
theorem box19941_28_gram274_right_eq : splitChild? row19941Orientation.signs box19941_28_gram273_left 0 0 4 11 (51324154950001) true = box19941_28_gram274_right := by decide +kernel

theorem box19941_28_gram288_run : box19941_28_gram274_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram274_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram274_right

def box19941_28_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram274_right 0 0 1 11 (85142843986937) false).map Grid.toRows)
def box19941_28_gram288_left : Option (Grid 12) := box19941_28_gram288_leftRows.map Grid.ofRows
theorem box19941_28_gram288_left_eq : splitChild? row19941Orientation.signs box19941_28_gram274_right 0 0 1 11 (85142843986937) false = box19941_28_gram288_left := by decide +kernel

def box19941_28_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram274_right 0 0 1 11 (85142843986937) true).map Grid.toRows)
def box19941_28_gram288_right : Option (Grid 12) := box19941_28_gram288_rightRows.map Grid.ofRows
theorem box19941_28_gram288_right_eq : splitChild? row19941Orientation.signs box19941_28_gram274_right 0 0 1 11 (85142843986937) true = box19941_28_gram288_right := by decide +kernel

theorem box19941_28_gram347_run : box19941_28_gram271_right.bind (run row19941Orientation.signs 0 0x0) = box19941_28_gram271_right :=
  run_from_zero row19941Orientation.signs 0 box19941_28_gram271_right

def box19941_28_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram271_right 0 0 1 11 (96415740332583) false).map Grid.toRows)
def box19941_28_gram347_left : Option (Grid 12) := box19941_28_gram347_leftRows.map Grid.ofRows
theorem box19941_28_gram347_left_eq : splitChild? row19941Orientation.signs box19941_28_gram271_right 0 0 1 11 (96415740332583) false = box19941_28_gram347_left := by decide +kernel

def box19941_28_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram271_right 0 0 1 11 (96415740332583) true).map Grid.toRows)
def box19941_28_gram347_right : Option (Grid 12) := box19941_28_gram347_rightRows.map Grid.ofRows
theorem box19941_28_gram347_right_eq : splitChild? row19941Orientation.signs box19941_28_gram271_right 0 0 1 11 (96415740332583) true = box19941_28_gram347_right := by decide +kernel

def box19941_28_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram347_right.bind (run row19941Orientation.signs 2 0xb251b051))).map Grid.toRows)
def box19941_28_gram371_run0 : Option (Grid 12) := box19941_28_gram371_run0Rows.map Grid.ofRows
theorem box19941_28_gram371_run0_eq : (box19941_28_gram347_right.bind (run row19941Orientation.signs 2 0xb251b051)) = box19941_28_gram371_run0 := by decide +kernel

theorem box19941_28_gram371_run : box19941_28_gram347_right.bind (run row19941Orientation.signs 2 0xb251b051) = box19941_28_gram371_run0 :=
  box19941_28_gram371_run0_eq

def box19941_28_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram371_run0 0 0 3 11 (-96415740332584) false).map Grid.toRows)
def box19941_28_gram371_left : Option (Grid 12) := box19941_28_gram371_leftRows.map Grid.ofRows
theorem box19941_28_gram371_left_eq : splitChild? row19941Orientation.signs box19941_28_gram371_run0 0 0 3 11 (-96415740332584) false = box19941_28_gram371_left := by decide +kernel

def box19941_28_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram371_run0 0 0 3 11 (-96415740332584) true).map Grid.toRows)
def box19941_28_gram371_right : Option (Grid 12) := box19941_28_gram371_rightRows.map Grid.ofRows
theorem box19941_28_gram371_right_eq : splitChild? row19941Orientation.signs box19941_28_gram371_run0 0 0 3 11 (-96415740332584) true = box19941_28_gram371_right := by decide +kernel

def box19941_28_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram0_right.bind (run row19941Orientation.signs 27 0x65712130612042103210725361532153605260325021213032102153213032102153213032102153213032102153b351b25121303210))).map Grid.toRows)
def box19941_28_gram456_run0 : Option (Grid 12) := box19941_28_gram456_run0Rows.map Grid.ofRows
theorem box19941_28_gram456_run0_eq : (box19941_28_gram0_right.bind (run row19941Orientation.signs 27 0x65712130612042103210725361532153605260325021213032102153213032102153213032102153213032102153b351b25121303210)) = box19941_28_gram456_run0 := by decide +kernel

theorem box19941_28_gram456_run : box19941_28_gram0_right.bind (run row19941Orientation.signs 27 0x65712130612042103210725361532153605260325021213032102153213032102153213032102153213032102153b351b25121303210) = box19941_28_gram456_run0 :=
  box19941_28_gram456_run0_eq

def box19941_28_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_run0 0 0 4 11 (118961533023874) false).map Grid.toRows)
def box19941_28_gram456_left : Option (Grid 12) := box19941_28_gram456_leftRows.map Grid.ofRows
theorem box19941_28_gram456_left_eq : splitChild? row19941Orientation.signs box19941_28_gram456_run0 0 0 4 11 (118961533023874) false = box19941_28_gram456_left := by decide +kernel

def box19941_28_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram456_run0 0 0 4 11 (118961533023874) true).map Grid.toRows)
def box19941_28_gram456_right : Option (Grid 12) := box19941_28_gram456_rightRows.map Grid.ofRows
theorem box19941_28_gram456_right_eq : splitChild? row19941Orientation.signs box19941_28_gram456_run0 0 0 4 11 (118961533023874) true = box19941_28_gram456_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
