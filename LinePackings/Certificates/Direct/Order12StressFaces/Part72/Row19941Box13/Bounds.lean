module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (206189216533576, 206373934487043)))).map Grid.toRows)
def box19941_13_start : Option (Grid 12) := box19941_13_startRows.map Grid.ofRows
theorem box19941_13_start_eq : (some (angleStart row19941Pattern row19941Cuts (206189216533576, 206373934487043))) = box19941_13_start := by decide +kernel

def box19941_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_start.bind (run row19941Orientation.signs 22 0x2153213032102153213032102153213032102153213032102153213032102153213032102153325175312130))).map Grid.toRows)
def box19941_13_gram0_run0 : Option (Grid 12) := box19941_13_gram0_run0Rows.map Grid.ofRows
theorem box19941_13_gram0_run0_eq : (box19941_13_start.bind (run row19941Orientation.signs 22 0x2153213032102153213032102153213032102153213032102153213032102153213032102153325175312130)) = box19941_13_gram0_run0 := by decide +kernel

theorem box19941_13_gram0_run : box19941_13_start.bind (run row19941Orientation.signs 22 0x2153213032102153213032102153213032102153213032102153213032102153213032102153325175312130) = box19941_13_gram0_run0 :=
  box19941_13_gram0_run0_eq

def box19941_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram0_run0 0 0 1 11 (113489523412052) false).map Grid.toRows)
def box19941_13_gram0_left : Option (Grid 12) := box19941_13_gram0_leftRows.map Grid.ofRows
theorem box19941_13_gram0_left_eq : splitChild? row19941Orientation.signs box19941_13_gram0_run0 0 0 1 11 (113489523412052) false = box19941_13_gram0_left := by decide +kernel

def box19941_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram0_run0 0 0 1 11 (113489523412052) true).map Grid.toRows)
def box19941_13_gram0_right : Option (Grid 12) := box19941_13_gram0_rightRows.map Grid.ofRows
theorem box19941_13_gram0_right_eq : splitChild? row19941Orientation.signs box19941_13_gram0_run0 0 0 1 11 (113489523412052) true = box19941_13_gram0_right := by decide +kernel

def box19941_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram0_left.bind (run row19941Orientation.signs 24 0x657163204210321061532153213061203210215382302130321021536052703260325021213032107253215321303210))).map Grid.toRows)
def box19941_13_gram1_run0 : Option (Grid 12) := box19941_13_gram1_run0Rows.map Grid.ofRows
theorem box19941_13_gram1_run0_eq : (box19941_13_gram0_left.bind (run row19941Orientation.signs 24 0x657163204210321061532153213061203210215382302130321021536052703260325021213032107253215321303210)) = box19941_13_gram1_run0 := by decide +kernel

theorem box19941_13_gram1_run : box19941_13_gram0_left.bind (run row19941Orientation.signs 24 0x657163204210321061532153213061203210215382302130321021536052703260325021213032107253215321303210) = box19941_13_gram1_run0 :=
  box19941_13_gram1_run0_eq

def box19941_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram1_run0 0 0 3 11 (-113489523412053) false).map Grid.toRows)
def box19941_13_gram1_left : Option (Grid 12) := box19941_13_gram1_leftRows.map Grid.ofRows
theorem box19941_13_gram1_left_eq : splitChild? row19941Orientation.signs box19941_13_gram1_run0 0 0 3 11 (-113489523412053) false = box19941_13_gram1_left := by decide +kernel

def box19941_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram1_run0 0 0 3 11 (-113489523412053) true).map Grid.toRows)
def box19941_13_gram1_right : Option (Grid 12) := box19941_13_gram1_rightRows.map Grid.ofRows
theorem box19941_13_gram1_right_eq : splitChild? row19941Orientation.signs box19941_13_gram1_run0 0 0 3 11 (-113489523412053) true = box19941_13_gram1_right := by decide +kernel

def box19941_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_13_gram2_run0 : Option (Grid 12) := box19941_13_gram2_run0Rows.map Grid.ofRows
theorem box19941_13_gram2_run0_eq : (box19941_13_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_13_gram2_run0 := by decide +kernel

theorem box19941_13_gram2_run : box19941_13_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_13_gram2_run0 :=
  box19941_13_gram2_run0_eq

def box19941_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_run0 0 0 4 11 (113489523412052) false).map Grid.toRows)
def box19941_13_gram2_left : Option (Grid 12) := box19941_13_gram2_leftRows.map Grid.ofRows
theorem box19941_13_gram2_left_eq : splitChild? row19941Orientation.signs box19941_13_gram2_run0 0 0 4 11 (113489523412052) false = box19941_13_gram2_left := by decide +kernel

def box19941_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_run0 0 0 4 11 (113489523412052) true).map Grid.toRows)
def box19941_13_gram2_right : Option (Grid 12) := box19941_13_gram2_rightRows.map Grid.ofRows
theorem box19941_13_gram2_right_eq : splitChild? row19941Orientation.signs box19941_13_gram2_run0 0 0 4 11 (113489523412052) true = box19941_13_gram2_right := by decide +kernel

theorem box19941_13_gram3_run : box19941_13_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram2_left

def box19941_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_left 0 0 1 11 (67047317874557) false).map Grid.toRows)
def box19941_13_gram3_left : Option (Grid 12) := box19941_13_gram3_leftRows.map Grid.ofRows
theorem box19941_13_gram3_left_eq : splitChild? row19941Orientation.signs box19941_13_gram2_left 0 0 1 11 (67047317874557) false = box19941_13_gram3_left := by decide +kernel

def box19941_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram2_left 0 0 1 11 (67047317874557) true).map Grid.toRows)
def box19941_13_gram3_right : Option (Grid 12) := box19941_13_gram3_rightRows.map Grid.ofRows
theorem box19941_13_gram3_right_eq : splitChild? row19941Orientation.signs box19941_13_gram2_left 0 0 1 11 (67047317874557) true = box19941_13_gram3_right := by decide +kernel

theorem box19941_13_gram4_run : box19941_13_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram3_left

def box19941_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram3_left 0 0 3 11 (-159931728949548) false).map Grid.toRows)
def box19941_13_gram4_left : Option (Grid 12) := box19941_13_gram4_leftRows.map Grid.ofRows
theorem box19941_13_gram4_left_eq : splitChild? row19941Orientation.signs box19941_13_gram3_left 0 0 3 11 (-159931728949548) false = box19941_13_gram4_left := by decide +kernel

def box19941_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram3_left 0 0 3 11 (-159931728949548) true).map Grid.toRows)
def box19941_13_gram4_right : Option (Grid 12) := box19941_13_gram4_rightRows.map Grid.ofRows
theorem box19941_13_gram4_right_eq : splitChild? row19941Orientation.signs box19941_13_gram3_left 0 0 3 11 (-159931728949548) true = box19941_13_gram4_right := by decide +kernel

theorem box19941_13_gram16_run : box19941_13_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram4_right

def box19941_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram4_right 0 0 4 11 (67047317874557) false).map Grid.toRows)
def box19941_13_gram16_left : Option (Grid 12) := box19941_13_gram16_leftRows.map Grid.ofRows
theorem box19941_13_gram16_left_eq : splitChild? row19941Orientation.signs box19941_13_gram4_right 0 0 4 11 (67047317874557) false = box19941_13_gram16_left := by decide +kernel

def box19941_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram4_right 0 0 4 11 (67047317874557) true).map Grid.toRows)
def box19941_13_gram16_right : Option (Grid 12) := box19941_13_gram16_rightRows.map Grid.ofRows
theorem box19941_13_gram16_right_eq : splitChild? row19941Orientation.signs box19941_13_gram4_right 0 0 4 11 (67047317874557) true = box19941_13_gram16_right := by decide +kernel

theorem box19941_13_gram17_run : box19941_13_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram16_left

def box19941_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram16_left 0 0 1 11 (43826215105809) false).map Grid.toRows)
def box19941_13_gram17_left : Option (Grid 12) := box19941_13_gram17_leftRows.map Grid.ofRows
theorem box19941_13_gram17_left_eq : splitChild? row19941Orientation.signs box19941_13_gram16_left 0 0 1 11 (43826215105809) false = box19941_13_gram17_left := by decide +kernel

def box19941_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram16_left 0 0 1 11 (43826215105809) true).map Grid.toRows)
def box19941_13_gram17_right : Option (Grid 12) := box19941_13_gram17_rightRows.map Grid.ofRows
theorem box19941_13_gram17_right_eq : splitChild? row19941Orientation.signs box19941_13_gram16_left 0 0 1 11 (43826215105809) true = box19941_13_gram17_right := by decide +kernel

def box19941_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_13_gram105_run0 : Option (Grid 12) := box19941_13_gram105_run0Rows.map Grid.ofRows
theorem box19941_13_gram105_run0_eq : (box19941_13_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_13_gram105_run0 := by decide +kernel

theorem box19941_13_gram105_run : box19941_13_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_13_gram105_run0 :=
  box19941_13_gram105_run0_eq

def box19941_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram105_run0 0 0 4 11 (67047317874557) false).map Grid.toRows)
def box19941_13_gram105_left : Option (Grid 12) := box19941_13_gram105_leftRows.map Grid.ofRows
theorem box19941_13_gram105_left_eq : splitChild? row19941Orientation.signs box19941_13_gram105_run0 0 0 4 11 (67047317874557) false = box19941_13_gram105_left := by decide +kernel

def box19941_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram105_run0 0 0 4 11 (67047317874557) true).map Grid.toRows)
def box19941_13_gram105_right : Option (Grid 12) := box19941_13_gram105_rightRows.map Grid.ofRows
theorem box19941_13_gram105_right_eq : splitChild? row19941Orientation.signs box19941_13_gram105_run0 0 0 4 11 (67047317874557) true = box19941_13_gram105_right := by decide +kernel

theorem box19941_13_gram106_run : box19941_13_gram105_left.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram105_left :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram105_left

def box19941_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram105_left 0 0 3 11 (-138734995149208) false).map Grid.toRows)
def box19941_13_gram106_left : Option (Grid 12) := box19941_13_gram106_leftRows.map Grid.ofRows
theorem box19941_13_gram106_left_eq : splitChild? row19941Orientation.signs box19941_13_gram105_left 0 0 3 11 (-138734995149208) false = box19941_13_gram106_left := by decide +kernel

def box19941_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram105_left 0 0 3 11 (-138734995149208) true).map Grid.toRows)
def box19941_13_gram106_right : Option (Grid 12) := box19941_13_gram106_rightRows.map Grid.ofRows
theorem box19941_13_gram106_right_eq : splitChild? row19941Orientation.signs box19941_13_gram105_left 0 0 3 11 (-138734995149208) true = box19941_13_gram106_right := by decide +kernel

theorem box19941_13_gram108_run : box19941_13_gram106_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram106_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram106_right

def box19941_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram106_right 0 0 1 11 (90268420643304) false).map Grid.toRows)
def box19941_13_gram108_left : Option (Grid 12) := box19941_13_gram108_leftRows.map Grid.ofRows
theorem box19941_13_gram108_left_eq : splitChild? row19941Orientation.signs box19941_13_gram106_right 0 0 1 11 (90268420643304) false = box19941_13_gram108_left := by decide +kernel

def box19941_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram106_right 0 0 1 11 (90268420643304) true).map Grid.toRows)
def box19941_13_gram108_right : Option (Grid 12) := box19941_13_gram108_rightRows.map Grid.ofRows
theorem box19941_13_gram108_right_eq : splitChild? row19941Orientation.signs box19941_13_gram106_right 0 0 1 11 (90268420643304) true = box19941_13_gram108_right := by decide +kernel

def box19941_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram108_left.bind (run row19941Orientation.signs 2 0xb051b731))).map Grid.toRows)
def box19941_13_gram109_run0 : Option (Grid 12) := box19941_13_gram109_run0Rows.map Grid.ofRows
theorem box19941_13_gram109_run0_eq : (box19941_13_gram108_left.bind (run row19941Orientation.signs 2 0xb051b731)) = box19941_13_gram109_run0 := by decide +kernel

theorem box19941_13_gram109_run : box19941_13_gram108_left.bind (run row19941Orientation.signs 2 0xb051b731) = box19941_13_gram109_run0 :=
  box19941_13_gram109_run0_eq

def box19941_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram109_run0 0 0 4 11 (43826215105809) false).map Grid.toRows)
def box19941_13_gram109_left : Option (Grid 12) := box19941_13_gram109_leftRows.map Grid.ofRows
theorem box19941_13_gram109_left_eq : splitChild? row19941Orientation.signs box19941_13_gram109_run0 0 0 4 11 (43826215105809) false = box19941_13_gram109_left := by decide +kernel

def box19941_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram109_run0 0 0 4 11 (43826215105809) true).map Grid.toRows)
def box19941_13_gram109_right : Option (Grid 12) := box19941_13_gram109_rightRows.map Grid.ofRows
theorem box19941_13_gram109_right_eq : splitChild? row19941Orientation.signs box19941_13_gram109_run0 0 0 4 11 (43826215105809) true = box19941_13_gram109_right := by decide +kernel

def box19941_13_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_13_gram155_run0 : Option (Grid 12) := box19941_13_gram155_run0Rows.map Grid.ofRows
theorem box19941_13_gram155_run0_eq : (box19941_13_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_13_gram155_run0 := by decide +kernel

theorem box19941_13_gram155_run : box19941_13_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_13_gram155_run0 :=
  box19941_13_gram155_run0_eq

def box19941_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_run0 0 0 4 11 (113489523412052) false).map Grid.toRows)
def box19941_13_gram155_left : Option (Grid 12) := box19941_13_gram155_leftRows.map Grid.ofRows
theorem box19941_13_gram155_left_eq : splitChild? row19941Orientation.signs box19941_13_gram155_run0 0 0 4 11 (113489523412052) false = box19941_13_gram155_left := by decide +kernel

def box19941_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram155_run0 0 0 4 11 (113489523412052) true).map Grid.toRows)
def box19941_13_gram155_right : Option (Grid 12) := box19941_13_gram155_rightRows.map Grid.ofRows
theorem box19941_13_gram155_right_eq : splitChild? row19941Orientation.signs box19941_13_gram155_run0 0 0 4 11 (113489523412052) true = box19941_13_gram155_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
