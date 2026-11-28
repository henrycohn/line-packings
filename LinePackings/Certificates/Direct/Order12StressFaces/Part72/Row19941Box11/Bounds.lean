module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (205819780626643, 206004498580110)))).map Grid.toRows)
def box19941_11_start : Option (Grid 12) := box19941_11_startRows.map Grid.ofRows
theorem box19941_11_start_eq : (some (angleStart row19941Pattern row19941Cuts (205819780626643, 206004498580110))) = box19941_11_start := by decide +kernel

def box19941_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_start.bind (run row19941Orientation.signs 26 0x2153213032102153213032102153213032102153213032102153213032102153213032102153213032102153b652325175312130))).map Grid.toRows)
def box19941_11_gram0_run0 : Option (Grid 12) := box19941_11_gram0_run0Rows.map Grid.ofRows
theorem box19941_11_gram0_run0_eq : (box19941_11_start.bind (run row19941Orientation.signs 26 0x2153213032102153213032102153213032102153213032102153213032102153213032102153213032102153b652325175312130)) = box19941_11_gram0_run0 := by decide +kernel

theorem box19941_11_gram0_run : box19941_11_start.bind (run row19941Orientation.signs 26 0x2153213032102153213032102153213032102153213032102153213032102153213032102153213032102153b652325175312130) = box19941_11_gram0_run0 :=
  box19941_11_gram0_run0_eq

def box19941_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram0_run0 0 0 1 11 (112764043649813) false).map Grid.toRows)
def box19941_11_gram0_left : Option (Grid 12) := box19941_11_gram0_leftRows.map Grid.ofRows
theorem box19941_11_gram0_left_eq : splitChild? row19941Orientation.signs box19941_11_gram0_run0 0 0 1 11 (112764043649813) false = box19941_11_gram0_left := by decide +kernel

def box19941_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram0_run0 0 0 1 11 (112764043649813) true).map Grid.toRows)
def box19941_11_gram0_right : Option (Grid 12) := box19941_11_gram0_rightRows.map Grid.ofRows
theorem box19941_11_gram0_right_eq : splitChild? row19941Orientation.signs box19941_11_gram0_run0 0 0 1 11 (112764043649813) true = box19941_11_gram0_right := by decide +kernel

def box19941_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421072538230213032106153215321303210215321303210215360526032502121303210215321303210))).map Grid.toRows)
def box19941_11_gram1_run0 : Option (Grid 12) := box19941_11_gram1_run0Rows.map Grid.ofRows
theorem box19941_11_gram1_run0_eq : (box19941_11_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421072538230213032106153215321303210215321303210215360526032502121303210215321303210)) = box19941_11_gram1_run0 := by decide +kernel

theorem box19941_11_gram1_run : box19941_11_gram0_left.bind (run row19941Orientation.signs 24 0x657163206120421072538230213032106153215321303210215321303210215360526032502121303210215321303210) = box19941_11_gram1_run0 :=
  box19941_11_gram1_run0_eq

def box19941_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram1_run0 0 0 3 11 (-112764043649813) false).map Grid.toRows)
def box19941_11_gram1_left : Option (Grid 12) := box19941_11_gram1_leftRows.map Grid.ofRows
theorem box19941_11_gram1_left_eq : splitChild? row19941Orientation.signs box19941_11_gram1_run0 0 0 3 11 (-112764043649813) false = box19941_11_gram1_left := by decide +kernel

def box19941_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram1_run0 0 0 3 11 (-112764043649813) true).map Grid.toRows)
def box19941_11_gram1_right : Option (Grid 12) := box19941_11_gram1_rightRows.map Grid.ofRows
theorem box19941_11_gram1_right_eq : splitChild? row19941Orientation.signs box19941_11_gram1_run0 0 0 3 11 (-112764043649813) true = box19941_11_gram1_right := by decide +kernel

def box19941_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram1_left.bind (run row19941Orientation.signs 1 0x93b8))).map Grid.toRows)
def box19941_11_gram2_run0 : Option (Grid 12) := box19941_11_gram2_run0Rows.map Grid.ofRows
theorem box19941_11_gram2_run0_eq : (box19941_11_gram1_left.bind (run row19941Orientation.signs 1 0x93b8)) = box19941_11_gram2_run0 := by decide +kernel

theorem box19941_11_gram2_run : box19941_11_gram1_left.bind (run row19941Orientation.signs 1 0x93b8) = box19941_11_gram2_run0 :=
  box19941_11_gram2_run0_eq

def box19941_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_run0 0 0 4 11 (112764043649813) false).map Grid.toRows)
def box19941_11_gram2_left : Option (Grid 12) := box19941_11_gram2_leftRows.map Grid.ofRows
theorem box19941_11_gram2_left_eq : splitChild? row19941Orientation.signs box19941_11_gram2_run0 0 0 4 11 (112764043649813) false = box19941_11_gram2_left := by decide +kernel

def box19941_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_run0 0 0 4 11 (112764043649813) true).map Grid.toRows)
def box19941_11_gram2_right : Option (Grid 12) := box19941_11_gram2_rightRows.map Grid.ofRows
theorem box19941_11_gram2_right_eq : splitChild? row19941Orientation.signs box19941_11_gram2_run0 0 0 4 11 (112764043649813) true = box19941_11_gram2_right := by decide +kernel

theorem box19941_11_gram3_run : box19941_11_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram2_left

def box19941_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_left 0 0 1 11 (66143816184664) false).map Grid.toRows)
def box19941_11_gram3_left : Option (Grid 12) := box19941_11_gram3_leftRows.map Grid.ofRows
theorem box19941_11_gram3_left_eq : splitChild? row19941Orientation.signs box19941_11_gram2_left 0 0 1 11 (66143816184664) false = box19941_11_gram3_left := by decide +kernel

def box19941_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram2_left 0 0 1 11 (66143816184664) true).map Grid.toRows)
def box19941_11_gram3_right : Option (Grid 12) := box19941_11_gram3_rightRows.map Grid.ofRows
theorem box19941_11_gram3_right_eq : splitChild? row19941Orientation.signs box19941_11_gram2_left 0 0 1 11 (66143816184664) true = box19941_11_gram3_right := by decide +kernel

def box19941_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram3_left.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_11_gram4_run0 : Option (Grid 12) := box19941_11_gram4_run0Rows.map Grid.ofRows
theorem box19941_11_gram4_run0_eq : (box19941_11_gram3_left.bind (run row19941Orientation.signs 1 0xb731)) = box19941_11_gram4_run0 := by decide +kernel

theorem box19941_11_gram4_run : box19941_11_gram3_left.bind (run row19941Orientation.signs 1 0xb731) = box19941_11_gram4_run0 :=
  box19941_11_gram4_run0_eq

def box19941_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram4_run0 0 0 3 11 (-159384271114962) false).map Grid.toRows)
def box19941_11_gram4_left : Option (Grid 12) := box19941_11_gram4_leftRows.map Grid.ofRows
theorem box19941_11_gram4_left_eq : splitChild? row19941Orientation.signs box19941_11_gram4_run0 0 0 3 11 (-159384271114962) false = box19941_11_gram4_left := by decide +kernel

def box19941_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram4_run0 0 0 3 11 (-159384271114962) true).map Grid.toRows)
def box19941_11_gram4_right : Option (Grid 12) := box19941_11_gram4_rightRows.map Grid.ofRows
theorem box19941_11_gram4_right_eq : splitChild? row19941Orientation.signs box19941_11_gram4_run0 0 0 3 11 (-159384271114962) true = box19941_11_gram4_right := by decide +kernel

theorem box19941_11_gram16_run : box19941_11_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram4_right

def box19941_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram4_right 0 0 4 11 (66143816184664) false).map Grid.toRows)
def box19941_11_gram16_left : Option (Grid 12) := box19941_11_gram16_leftRows.map Grid.ofRows
theorem box19941_11_gram16_left_eq : splitChild? row19941Orientation.signs box19941_11_gram4_right 0 0 4 11 (66143816184664) false = box19941_11_gram16_left := by decide +kernel

def box19941_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram4_right 0 0 4 11 (66143816184664) true).map Grid.toRows)
def box19941_11_gram16_right : Option (Grid 12) := box19941_11_gram16_rightRows.map Grid.ofRows
theorem box19941_11_gram16_right_eq : splitChild? row19941Orientation.signs box19941_11_gram4_right 0 0 4 11 (66143816184664) true = box19941_11_gram16_right := by decide +kernel

theorem box19941_11_gram17_run : box19941_11_gram16_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram16_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram16_left

def box19941_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram16_left 0 0 3 11 (-136074157382388) false).map Grid.toRows)
def box19941_11_gram17_left : Option (Grid 12) := box19941_11_gram17_leftRows.map Grid.ofRows
theorem box19941_11_gram17_left_eq : splitChild? row19941Orientation.signs box19941_11_gram16_left 0 0 3 11 (-136074157382388) false = box19941_11_gram17_left := by decide +kernel

def box19941_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram16_left 0 0 3 11 (-136074157382388) true).map Grid.toRows)
def box19941_11_gram17_right : Option (Grid 12) := box19941_11_gram17_rightRows.map Grid.ofRows
theorem box19941_11_gram17_right_eq : splitChild? row19941Orientation.signs box19941_11_gram16_left 0 0 3 11 (-136074157382388) true = box19941_11_gram17_right := by decide +kernel

def box19941_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
def box19941_11_gram83_run0 : Option (Grid 12) := box19941_11_gram83_run0Rows.map Grid.ofRows
theorem box19941_11_gram83_run0_eq : (box19941_11_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_11_gram83_run0 := by decide +kernel

theorem box19941_11_gram83_run : box19941_11_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_11_gram83_run0 :=
  box19941_11_gram83_run0_eq

def box19941_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram83_run0 0 0 4 11 (66143816184664) false).map Grid.toRows)
def box19941_11_gram83_left : Option (Grid 12) := box19941_11_gram83_leftRows.map Grid.ofRows
theorem box19941_11_gram83_left_eq : splitChild? row19941Orientation.signs box19941_11_gram83_run0 0 0 4 11 (66143816184664) false = box19941_11_gram83_left := by decide +kernel

def box19941_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram83_run0 0 0 4 11 (66143816184664) true).map Grid.toRows)
def box19941_11_gram83_right : Option (Grid 12) := box19941_11_gram83_rightRows.map Grid.ofRows
theorem box19941_11_gram83_right_eq : splitChild? row19941Orientation.signs box19941_11_gram83_run0 0 0 4 11 (66143816184664) true = box19941_11_gram83_right := by decide +kernel

theorem box19941_11_gram84_run : box19941_11_gram83_left.bind (run row19941Orientation.signs 0 0x0) = box19941_11_gram83_left :=
  run_from_zero row19941Orientation.signs 0 box19941_11_gram83_left

def box19941_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram83_left 0 0 3 11 (-139084910003713) false).map Grid.toRows)
def box19941_11_gram84_left : Option (Grid 12) := box19941_11_gram84_leftRows.map Grid.ofRows
theorem box19941_11_gram84_left_eq : splitChild? row19941Orientation.signs box19941_11_gram83_left 0 0 3 11 (-139084910003713) false = box19941_11_gram84_left := by decide +kernel

def box19941_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram83_left 0 0 3 11 (-139084910003713) true).map Grid.toRows)
def box19941_11_gram84_right : Option (Grid 12) := box19941_11_gram84_rightRows.map Grid.ofRows
theorem box19941_11_gram84_right_eq : splitChild? row19941Orientation.signs box19941_11_gram83_left 0 0 3 11 (-139084910003713) true = box19941_11_gram84_right := by decide +kernel

def box19941_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram84_right.bind (run row19941Orientation.signs 2 0x817387b3))).map Grid.toRows)
def box19941_11_gram86_run0 : Option (Grid 12) := box19941_11_gram86_run0Rows.map Grid.ofRows
theorem box19941_11_gram86_run0_eq : (box19941_11_gram84_right.bind (run row19941Orientation.signs 2 0x817387b3)) = box19941_11_gram86_run0 := by decide +kernel

theorem box19941_11_gram86_run : box19941_11_gram84_right.bind (run row19941Orientation.signs 2 0x817387b3) = box19941_11_gram86_run0 :=
  box19941_11_gram86_run0_eq

def box19941_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram86_run0 0 0 1 11 (89453929917238) false).map Grid.toRows)
def box19941_11_gram86_left : Option (Grid 12) := box19941_11_gram86_leftRows.map Grid.ofRows
theorem box19941_11_gram86_left_eq : splitChild? row19941Orientation.signs box19941_11_gram86_run0 0 0 1 11 (89453929917238) false = box19941_11_gram86_left := by decide +kernel

def box19941_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram86_run0 0 0 1 11 (89453929917238) true).map Grid.toRows)
def box19941_11_gram86_right : Option (Grid 12) := box19941_11_gram86_rightRows.map Grid.ofRows
theorem box19941_11_gram86_right_eq : splitChild? row19941Orientation.signs box19941_11_gram86_run0 0 0 1 11 (89453929917238) true = box19941_11_gram86_right := by decide +kernel

def box19941_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_11_gram1_right.bind (run row19941Orientation.signs 1 0xb083))).map Grid.toRows)
def box19941_11_gram135_run0 : Option (Grid 12) := box19941_11_gram135_run0Rows.map Grid.ofRows
theorem box19941_11_gram135_run0_eq : (box19941_11_gram1_right.bind (run row19941Orientation.signs 1 0xb083)) = box19941_11_gram135_run0 := by decide +kernel

theorem box19941_11_gram135_run : box19941_11_gram1_right.bind (run row19941Orientation.signs 1 0xb083) = box19941_11_gram135_run0 :=
  box19941_11_gram135_run0_eq

def box19941_11_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_run0 0 0 4 11 (112764043649813) false).map Grid.toRows)
def box19941_11_gram135_left : Option (Grid 12) := box19941_11_gram135_leftRows.map Grid.ofRows
theorem box19941_11_gram135_left_eq : splitChild? row19941Orientation.signs box19941_11_gram135_run0 0 0 4 11 (112764043649813) false = box19941_11_gram135_left := by decide +kernel

def box19941_11_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_11_gram135_run0 0 0 4 11 (112764043649813) true).map Grid.toRows)
def box19941_11_gram135_right : Option (Grid 12) := box19941_11_gram135_rightRows.map Grid.ofRows
theorem box19941_11_gram135_right_eq : splitChild? row19941Orientation.signs box19941_11_gram135_run0 0 0 4 11 (112764043649813) true = box19941_11_gram135_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
