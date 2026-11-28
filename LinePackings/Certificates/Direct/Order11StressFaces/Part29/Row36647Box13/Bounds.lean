module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (199805979788291, 200235844854287)))).map Grid.toRows)
def box36647_13_start : Option (Grid 11) := box36647_13_startRows.map Grid.ofRows
theorem box36647_13_start_eq : (some (angleStart row36647Pattern row36647Cuts (199805979788291, 200235844854287))) = box36647_13_start := by decide +kernel

def box36647_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_start.bind (run row36647Orientation.signs 2 0x63723270))).map Grid.toRows)
def box36647_13_gram0_run0 : Option (Grid 11) := box36647_13_gram0_run0Rows.map Grid.ofRows
theorem box36647_13_gram0_run0_eq : (box36647_13_start.bind (run row36647Orientation.signs 2 0x63723270)) = box36647_13_gram0_run0 := by decide +kernel

theorem box36647_13_gram0_run : box36647_13_start.bind (run row36647Orientation.signs 2 0x63723270) = box36647_13_gram0_run0 :=
  box36647_13_gram0_run0_eq

def box36647_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram0_run0 0 0 4 5 (101213395657588) false).map Grid.toRows)
def box36647_13_gram0_left : Option (Grid 11) := box36647_13_gram0_leftRows.map Grid.ofRows
theorem box36647_13_gram0_left_eq : splitChild? row36647Orientation.signs box36647_13_gram0_run0 0 0 4 5 (101213395657588) false = box36647_13_gram0_left := by decide +kernel

def box36647_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram0_run0 0 0 4 5 (101213395657588) true).map Grid.toRows)
def box36647_13_gram0_right : Option (Grid 11) := box36647_13_gram0_rightRows.map Grid.ofRows
theorem box36647_13_gram0_right_eq : splitChild? row36647Orientation.signs box36647_13_gram0_run0 0 0 4 5 (101213395657588) true = box36647_13_gram0_right := by decide +kernel

theorem box36647_13_gram1_run : box36647_13_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram0_left

def box36647_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram0_left 0 0 4 6 (-101213395657589) false).map Grid.toRows)
def box36647_13_gram1_left : Option (Grid 11) := box36647_13_gram1_leftRows.map Grid.ofRows
theorem box36647_13_gram1_left_eq : splitChild? row36647Orientation.signs box36647_13_gram0_left 0 0 4 6 (-101213395657589) false = box36647_13_gram1_left := by decide +kernel

def box36647_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram0_left 0 0 4 6 (-101213395657589) true).map Grid.toRows)
def box36647_13_gram1_right : Option (Grid 11) := box36647_13_gram1_rightRows.map Grid.ofRows
theorem box36647_13_gram1_right_eq : splitChild? row36647Orientation.signs box36647_13_gram0_left 0 0 4 6 (-101213395657589) true = box36647_13_gram1_right := by decide +kernel

theorem box36647_13_gram2_run : box36647_13_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram1_left

def box36647_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1_left 0 0 5 6 (101213395657588) false).map Grid.toRows)
def box36647_13_gram2_left : Option (Grid 11) := box36647_13_gram2_leftRows.map Grid.ofRows
theorem box36647_13_gram2_left_eq : splitChild? row36647Orientation.signs box36647_13_gram1_left 0 0 5 6 (101213395657588) false = box36647_13_gram2_left := by decide +kernel

def box36647_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram1_left 0 0 5 6 (101213395657588) true).map Grid.toRows)
def box36647_13_gram2_right : Option (Grid 11) := box36647_13_gram2_rightRows.map Grid.ofRows
theorem box36647_13_gram2_right_eq : splitChild? row36647Orientation.signs box36647_13_gram1_left 0 0 5 6 (101213395657588) true = box36647_13_gram2_right := by decide +kernel

def box36647_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_13_gram3_run0 : Option (Grid 11) := box36647_13_gram3_run0Rows.map Grid.ofRows
theorem box36647_13_gram3_run0_eq : (box36647_13_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_13_gram3_run0 := by decide +kernel

theorem box36647_13_gram3_run : box36647_13_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_13_gram3_run0 :=
  box36647_13_gram3_run0_eq

def box36647_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_run0 0 0 4 5 (51702171059239) false).map Grid.toRows)
def box36647_13_gram3_left : Option (Grid 11) := box36647_13_gram3_leftRows.map Grid.ofRows
theorem box36647_13_gram3_left_eq : splitChild? row36647Orientation.signs box36647_13_gram3_run0 0 0 4 5 (51702171059239) false = box36647_13_gram3_left := by decide +kernel

def box36647_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_run0 0 0 4 5 (51702171059239) true).map Grid.toRows)
def box36647_13_gram3_right : Option (Grid 11) := box36647_13_gram3_rightRows.map Grid.ofRows
theorem box36647_13_gram3_right_eq : splitChild? row36647Orientation.signs box36647_13_gram3_run0 0 0 4 5 (51702171059239) true = box36647_13_gram3_right := by decide +kernel

theorem box36647_13_gram4_run : box36647_13_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram3_left

def box36647_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_left 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram4_left : Option (Grid 11) := box36647_13_gram4_leftRows.map Grid.ofRows
theorem box36647_13_gram4_left_eq : splitChild? row36647Orientation.signs box36647_13_gram3_left 0 0 4 6 (-150724620255938) false = box36647_13_gram4_left := by decide +kernel

def box36647_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_left 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram4_right : Option (Grid 11) := box36647_13_gram4_rightRows.map Grid.ofRows
theorem box36647_13_gram4_right_eq : splitChild? row36647Orientation.signs box36647_13_gram3_left 0 0 4 6 (-150724620255938) true = box36647_13_gram4_right := by decide +kernel

def box36647_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram4_left.bind (run row36647Orientation.signs 1 0x8694))).map Grid.toRows)
def box36647_13_gram5_run0 : Option (Grid 11) := box36647_13_gram5_run0Rows.map Grid.ofRows
theorem box36647_13_gram5_run0_eq : (box36647_13_gram4_left.bind (run row36647Orientation.signs 1 0x8694)) = box36647_13_gram5_run0 := by decide +kernel

theorem box36647_13_gram5_run : box36647_13_gram4_left.bind (run row36647Orientation.signs 1 0x8694) = box36647_13_gram5_run0 :=
  box36647_13_gram5_run0_eq

def box36647_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram5_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
def box36647_13_gram5_left : Option (Grid 11) := box36647_13_gram5_leftRows.map Grid.ofRows
theorem box36647_13_gram5_left_eq : splitChild? row36647Orientation.signs box36647_13_gram5_run0 0 0 5 6 (51702171059239) false = box36647_13_gram5_left := by decide +kernel

def box36647_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram5_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
def box36647_13_gram5_right : Option (Grid 11) := box36647_13_gram5_rightRows.map Grid.ofRows
theorem box36647_13_gram5_right_eq : splitChild? row36647Orientation.signs box36647_13_gram5_run0 0 0 5 6 (51702171059239) true = box36647_13_gram5_right := by decide +kernel

theorem box36647_13_gram23_run : box36647_13_gram5_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram5_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram5_right

def box36647_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram5_right 0 0 4 5 (26946558760064) false).map Grid.toRows)
def box36647_13_gram23_left : Option (Grid 11) := box36647_13_gram23_leftRows.map Grid.ofRows
theorem box36647_13_gram23_left_eq : splitChild? row36647Orientation.signs box36647_13_gram5_right 0 0 4 5 (26946558760064) false = box36647_13_gram23_left := by decide +kernel

def box36647_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram5_right 0 0 4 5 (26946558760064) true).map Grid.toRows)
def box36647_13_gram23_right : Option (Grid 11) := box36647_13_gram23_rightRows.map Grid.ofRows
theorem box36647_13_gram23_right_eq : splitChild? row36647Orientation.signs box36647_13_gram5_right 0 0 4 5 (26946558760064) true = box36647_13_gram23_right := by decide +kernel

def box36647_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram23_left.bind (run row36647Orientation.signs 5 0x91549564a45174519541))).map Grid.toRows)
def box36647_13_gram24_run0 : Option (Grid 11) := box36647_13_gram24_run0Rows.map Grid.ofRows
theorem box36647_13_gram24_run0_eq : (box36647_13_gram23_left.bind (run row36647Orientation.signs 5 0x91549564a45174519541)) = box36647_13_gram24_run0 := by decide +kernel

theorem box36647_13_gram24_run : box36647_13_gram23_left.bind (run row36647Orientation.signs 5 0x91549564a45174519541) = box36647_13_gram24_run0 :=
  box36647_13_gram24_run0_eq

def box36647_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram24_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram24_left : Option (Grid 11) := box36647_13_gram24_leftRows.map Grid.ofRows
theorem box36647_13_gram24_left_eq : splitChild? row36647Orientation.signs box36647_13_gram24_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram24_left := by decide +kernel

def box36647_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram24_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram24_right : Option (Grid 11) := box36647_13_gram24_rightRows.map Grid.ofRows
theorem box36647_13_gram24_right_eq : splitChild? row36647Orientation.signs box36647_13_gram24_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram24_right := by decide +kernel

def box36647_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram23_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
def box36647_13_gram61_run0 : Option (Grid 11) := box36647_13_gram61_run0Rows.map Grid.ofRows
theorem box36647_13_gram61_run0_eq : (box36647_13_gram23_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_13_gram61_run0 := by decide +kernel

theorem box36647_13_gram61_run : box36647_13_gram23_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_13_gram61_run0 :=
  box36647_13_gram61_run0_eq

def box36647_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram61_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram61_left : Option (Grid 11) := box36647_13_gram61_leftRows.map Grid.ofRows
theorem box36647_13_gram61_left_eq : splitChild? row36647Orientation.signs box36647_13_gram61_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram61_left := by decide +kernel

def box36647_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram61_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram61_right : Option (Grid 11) := box36647_13_gram61_rightRows.map Grid.ofRows
theorem box36647_13_gram61_right_eq : splitChild? row36647Orientation.signs box36647_13_gram61_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram61_right := by decide +kernel

def box36647_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram61_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564))).map Grid.toRows)
def box36647_13_gram62_run0 : Option (Grid 11) := box36647_13_gram62_run0Rows.map Grid.ofRows
theorem box36647_13_gram62_run0_eq : (box36647_13_gram61_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564)) = box36647_13_gram62_run0 := by decide +kernel

theorem box36647_13_gram62_run : box36647_13_gram61_left.bind (run row36647Orientation.signs 6 0x21a661949154a49686949564) = box36647_13_gram62_run0 :=
  box36647_13_gram62_run0_eq

def box36647_13_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram62_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
def box36647_13_gram62_left : Option (Grid 11) := box36647_13_gram62_leftRows.map Grid.ofRows
theorem box36647_13_gram62_left_eq : splitChild? row36647Orientation.signs box36647_13_gram62_run0 0 0 5 6 (76457783358413) false = box36647_13_gram62_left := by decide +kernel

def box36647_13_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram62_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
def box36647_13_gram62_right : Option (Grid 11) := box36647_13_gram62_rightRows.map Grid.ofRows
theorem box36647_13_gram62_right_eq : splitChild? row36647Orientation.signs box36647_13_gram62_run0 0 0 5 6 (76457783358413) true = box36647_13_gram62_right := by decide +kernel

def box36647_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
def box36647_13_gram110_run0 : Option (Grid 11) := box36647_13_gram110_run0Rows.map Grid.ofRows
theorem box36647_13_gram110_run0_eq : (box36647_13_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_13_gram110_run0 := by decide +kernel

theorem box36647_13_gram110_run : box36647_13_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_13_gram110_run0 :=
  box36647_13_gram110_run0_eq

def box36647_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram110_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
def box36647_13_gram110_left : Option (Grid 11) := box36647_13_gram110_leftRows.map Grid.ofRows
theorem box36647_13_gram110_left_eq : splitChild? row36647Orientation.signs box36647_13_gram110_run0 0 0 5 6 (51702171059239) false = box36647_13_gram110_left := by decide +kernel

def box36647_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram110_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
def box36647_13_gram110_right : Option (Grid 11) := box36647_13_gram110_rightRows.map Grid.ofRows
theorem box36647_13_gram110_right_eq : splitChild? row36647Orientation.signs box36647_13_gram110_run0 0 0 5 6 (51702171059239) true = box36647_13_gram110_right := by decide +kernel

def box36647_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram110_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152))).map Grid.toRows)
def box36647_13_gram118_run0 : Option (Grid 11) := box36647_13_gram118_run0Rows.map Grid.ofRows
theorem box36647_13_gram118_run0_eq : (box36647_13_gram110_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152)) = box36647_13_gram118_run0 := by decide +kernel

theorem box36647_13_gram118_run : box36647_13_gram110_right.bind (run row36647Orientation.signs 4 0x21a6a26542656152) = box36647_13_gram118_run0 :=
  box36647_13_gram118_run0_eq

def box36647_13_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram118_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
def box36647_13_gram118_left : Option (Grid 11) := box36647_13_gram118_leftRows.map Grid.ofRows
theorem box36647_13_gram118_left_eq : splitChild? row36647Orientation.signs box36647_13_gram118_run0 0 0 4 5 (26946558760064) false = box36647_13_gram118_left := by decide +kernel

def box36647_13_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram118_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
def box36647_13_gram118_right : Option (Grid 11) := box36647_13_gram118_rightRows.map Grid.ofRows
theorem box36647_13_gram118_right_eq : splitChild? row36647Orientation.signs box36647_13_gram118_run0 0 0 4 5 (26946558760064) true = box36647_13_gram118_right := by decide +kernel

theorem box36647_13_gram151_run : box36647_13_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram3_right

def box36647_13_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_right 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram151_left : Option (Grid 11) := box36647_13_gram151_leftRows.map Grid.ofRows
theorem box36647_13_gram151_left_eq : splitChild? row36647Orientation.signs box36647_13_gram3_right 0 0 4 6 (-150724620255938) false = box36647_13_gram151_left := by decide +kernel

def box36647_13_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram3_right 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram151_right : Option (Grid 11) := box36647_13_gram151_rightRows.map Grid.ofRows
theorem box36647_13_gram151_right_eq : splitChild? row36647Orientation.signs box36647_13_gram3_right 0 0 4 6 (-150724620255938) true = box36647_13_gram151_right := by decide +kernel

def box36647_13_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram151_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_13_gram152_run0 : Option (Grid 11) := box36647_13_gram152_run0Rows.map Grid.ofRows
theorem box36647_13_gram152_run0_eq : (box36647_13_gram151_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram152_run0 := by decide +kernel

theorem box36647_13_gram152_run : box36647_13_gram151_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram152_run0 :=
  box36647_13_gram152_run0_eq

def box36647_13_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram152_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
def box36647_13_gram152_left : Option (Grid 11) := box36647_13_gram152_leftRows.map Grid.ofRows
theorem box36647_13_gram152_left_eq : splitChild? row36647Orientation.signs box36647_13_gram152_run0 0 0 5 6 (51702171059239) false = box36647_13_gram152_left := by decide +kernel

def box36647_13_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram152_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
def box36647_13_gram152_right : Option (Grid 11) := box36647_13_gram152_rightRows.map Grid.ofRows
theorem box36647_13_gram152_right_eq : splitChild? row36647Orientation.signs box36647_13_gram152_run0 0 0 5 6 (51702171059239) true = box36647_13_gram152_right := by decide +kernel

theorem box36647_13_gram174_run : box36647_13_gram152_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram152_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram152_right

def box36647_13_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram152_right 0 0 4 5 (76457783358413) false).map Grid.toRows)
def box36647_13_gram174_left : Option (Grid 11) := box36647_13_gram174_leftRows.map Grid.ofRows
theorem box36647_13_gram174_left_eq : splitChild? row36647Orientation.signs box36647_13_gram152_right 0 0 4 5 (76457783358413) false = box36647_13_gram174_left := by decide +kernel

def box36647_13_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram152_right 0 0 4 5 (76457783358413) true).map Grid.toRows)
def box36647_13_gram174_right : Option (Grid 11) := box36647_13_gram174_rightRows.map Grid.ofRows
theorem box36647_13_gram174_right_eq : splitChild? row36647Orientation.signs box36647_13_gram152_right 0 0 4 5 (76457783358413) true = box36647_13_gram174_right := by decide +kernel

theorem box36647_13_gram175_run : box36647_13_gram174_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram174_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram174_left

def box36647_13_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram174_left 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram175_left : Option (Grid 11) := box36647_13_gram175_leftRows.map Grid.ofRows
theorem box36647_13_gram175_left_eq : splitChild? row36647Orientation.signs box36647_13_gram174_left 0 0 4 6 (-175480232555113) false = box36647_13_gram175_left := by decide +kernel

def box36647_13_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram174_left 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram175_right : Option (Grid 11) := box36647_13_gram175_rightRows.map Grid.ofRows
theorem box36647_13_gram175_right_eq : splitChild? row36647Orientation.signs box36647_13_gram174_left 0 0 4 6 (-175480232555113) true = box36647_13_gram175_right := by decide +kernel

def box36647_13_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram175_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564))).map Grid.toRows)
def box36647_13_gram176_run0 : Option (Grid 11) := box36647_13_gram176_run0Rows.map Grid.ofRows
theorem box36647_13_gram176_run0_eq : (box36647_13_gram175_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564)) = box36647_13_gram176_run0 := by decide +kernel

theorem box36647_13_gram176_run : box36647_13_gram175_left.bind (run row36647Orientation.signs 5 0x61949154a49686949564) = box36647_13_gram176_run0 :=
  box36647_13_gram176_run0_eq

def box36647_13_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram176_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
def box36647_13_gram176_left : Option (Grid 11) := box36647_13_gram176_leftRows.map Grid.ofRows
theorem box36647_13_gram176_left_eq : splitChild? row36647Orientation.signs box36647_13_gram176_run0 0 0 5 6 (76457783358413) false = box36647_13_gram176_left := by decide +kernel

def box36647_13_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram176_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
def box36647_13_gram176_right : Option (Grid 11) := box36647_13_gram176_rightRows.map Grid.ofRows
theorem box36647_13_gram176_right_eq : splitChild? row36647Orientation.signs box36647_13_gram176_run0 0 0 5 6 (76457783358413) true = box36647_13_gram176_right := by decide +kernel

def box36647_13_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram174_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_13_gram230_run0 : Option (Grid 11) := box36647_13_gram230_run0Rows.map Grid.ofRows
theorem box36647_13_gram230_run0_eq : (box36647_13_gram174_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_13_gram230_run0 := by decide +kernel

theorem box36647_13_gram230_run : box36647_13_gram174_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_13_gram230_run0 :=
  box36647_13_gram230_run0_eq

def box36647_13_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram230_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram230_left : Option (Grid 11) := box36647_13_gram230_leftRows.map Grid.ofRows
theorem box36647_13_gram230_left_eq : splitChild? row36647Orientation.signs box36647_13_gram230_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram230_left := by decide +kernel

def box36647_13_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram230_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram230_right : Option (Grid 11) := box36647_13_gram230_rightRows.map Grid.ofRows
theorem box36647_13_gram230_right_eq : splitChild? row36647Orientation.signs box36647_13_gram230_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram230_right := by decide +kernel

def box36647_13_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram230_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_13_gram231_run0 : Option (Grid 11) := box36647_13_gram231_run0Rows.map Grid.ofRows
theorem box36647_13_gram231_run0_eq : (box36647_13_gram230_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_13_gram231_run0 := by decide +kernel

theorem box36647_13_gram231_run : box36647_13_gram230_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_13_gram231_run0 :=
  box36647_13_gram231_run0_eq

def box36647_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram231_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
def box36647_13_gram231_left : Option (Grid 11) := box36647_13_gram231_leftRows.map Grid.ofRows
theorem box36647_13_gram231_left_eq : splitChild? row36647Orientation.signs box36647_13_gram231_run0 0 0 5 6 (76457783358413) false = box36647_13_gram231_left := by decide +kernel

def box36647_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram231_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
def box36647_13_gram231_right : Option (Grid 11) := box36647_13_gram231_rightRows.map Grid.ofRows
theorem box36647_13_gram231_right_eq : splitChild? row36647Orientation.signs box36647_13_gram231_run0 0 0 5 6 (76457783358413) true = box36647_13_gram231_right := by decide +kernel

def box36647_13_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram2_right.bind (run row36647Orientation.signs 1 0x5062))).map Grid.toRows)
def box36647_13_gram288_run0 : Option (Grid 11) := box36647_13_gram288_run0Rows.map Grid.ofRows
theorem box36647_13_gram288_run0_eq : (box36647_13_gram2_right.bind (run row36647Orientation.signs 1 0x5062)) = box36647_13_gram288_run0 := by decide +kernel

theorem box36647_13_gram288_run : box36647_13_gram2_right.bind (run row36647Orientation.signs 1 0x5062) = box36647_13_gram288_run0 :=
  box36647_13_gram288_run0_eq

def box36647_13_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram288_run0 0 0 5 6 (150724620255937) false).map Grid.toRows)
def box36647_13_gram288_left : Option (Grid 11) := box36647_13_gram288_leftRows.map Grid.ofRows
theorem box36647_13_gram288_left_eq : splitChild? row36647Orientation.signs box36647_13_gram288_run0 0 0 5 6 (150724620255937) false = box36647_13_gram288_left := by decide +kernel

def box36647_13_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram288_run0 0 0 5 6 (150724620255937) true).map Grid.toRows)
def box36647_13_gram288_right : Option (Grid 11) := box36647_13_gram288_rightRows.map Grid.ofRows
theorem box36647_13_gram288_right_eq : splitChild? row36647Orientation.signs box36647_13_gram288_run0 0 0 5 6 (150724620255937) true = box36647_13_gram288_right := by decide +kernel

def box36647_13_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram288_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
def box36647_13_gram289_run0 : Option (Grid 11) := box36647_13_gram289_run0Rows.map Grid.ofRows
theorem box36647_13_gram289_run0_eq : (box36647_13_gram288_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_13_gram289_run0 := by decide +kernel

theorem box36647_13_gram289_run : box36647_13_gram288_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_13_gram289_run0 :=
  box36647_13_gram289_run0_eq

def box36647_13_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_run0 0 0 4 5 (51702171059239) false).map Grid.toRows)
def box36647_13_gram289_left : Option (Grid 11) := box36647_13_gram289_leftRows.map Grid.ofRows
theorem box36647_13_gram289_left_eq : splitChild? row36647Orientation.signs box36647_13_gram289_run0 0 0 4 5 (51702171059239) false = box36647_13_gram289_left := by decide +kernel

def box36647_13_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_run0 0 0 4 5 (51702171059239) true).map Grid.toRows)
def box36647_13_gram289_right : Option (Grid 11) := box36647_13_gram289_rightRows.map Grid.ofRows
theorem box36647_13_gram289_right_eq : splitChild? row36647Orientation.signs box36647_13_gram289_run0 0 0 4 5 (51702171059239) true = box36647_13_gram289_right := by decide +kernel

theorem box36647_13_gram290_run : box36647_13_gram289_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram289_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram289_left

def box36647_13_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_left 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram290_left : Option (Grid 11) := box36647_13_gram290_leftRows.map Grid.ofRows
theorem box36647_13_gram290_left_eq : splitChild? row36647Orientation.signs box36647_13_gram289_left 0 0 4 6 (-150724620255938) false = box36647_13_gram290_left := by decide +kernel

def box36647_13_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_left 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram290_right : Option (Grid 11) := box36647_13_gram290_rightRows.map Grid.ofRows
theorem box36647_13_gram290_right_eq : splitChild? row36647Orientation.signs box36647_13_gram289_left 0 0 4 6 (-150724620255938) true = box36647_13_gram290_right := by decide +kernel

def box36647_13_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram290_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_13_gram291_run0 : Option (Grid 11) := box36647_13_gram291_run0Rows.map Grid.ofRows
theorem box36647_13_gram291_run0_eq : (box36647_13_gram290_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_13_gram291_run0 := by decide +kernel

theorem box36647_13_gram291_run : box36647_13_gram290_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_13_gram291_run0 :=
  box36647_13_gram291_run0_eq

def box36647_13_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram291_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
def box36647_13_gram291_left : Option (Grid 11) := box36647_13_gram291_leftRows.map Grid.ofRows
theorem box36647_13_gram291_left_eq : splitChild? row36647Orientation.signs box36647_13_gram291_run0 0 0 4 5 (26946558760064) false = box36647_13_gram291_left := by decide +kernel

def box36647_13_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram291_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
def box36647_13_gram291_right : Option (Grid 11) := box36647_13_gram291_rightRows.map Grid.ofRows
theorem box36647_13_gram291_right_eq : splitChild? row36647Orientation.signs box36647_13_gram291_run0 0 0 4 5 (26946558760064) true = box36647_13_gram291_right := by decide +kernel

def box36647_13_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram291_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_13_gram292_run0 : Option (Grid 11) := box36647_13_gram292_run0Rows.map Grid.ofRows
theorem box36647_13_gram292_run0_eq : (box36647_13_gram291_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_13_gram292_run0 := by decide +kernel

theorem box36647_13_gram292_run : box36647_13_gram291_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_13_gram292_run0 :=
  box36647_13_gram292_run0_eq

def box36647_13_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram292_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram292_left : Option (Grid 11) := box36647_13_gram292_leftRows.map Grid.ofRows
theorem box36647_13_gram292_left_eq : splitChild? row36647Orientation.signs box36647_13_gram292_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram292_left := by decide +kernel

def box36647_13_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram292_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram292_right : Option (Grid 11) := box36647_13_gram292_rightRows.map Grid.ofRows
theorem box36647_13_gram292_right_eq : splitChild? row36647Orientation.signs box36647_13_gram292_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram292_right := by decide +kernel

def box36647_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram292_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
def box36647_13_gram322_run0 : Option (Grid 11) := box36647_13_gram322_run0Rows.map Grid.ofRows
theorem box36647_13_gram322_run0_eq : (box36647_13_gram292_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_13_gram322_run0 := by decide +kernel

theorem box36647_13_gram322_run : box36647_13_gram292_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_13_gram322_run0 :=
  box36647_13_gram322_run0_eq

def box36647_13_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram322_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
def box36647_13_gram322_left : Option (Grid 11) := box36647_13_gram322_leftRows.map Grid.ofRows
theorem box36647_13_gram322_left_eq : splitChild? row36647Orientation.signs box36647_13_gram322_run0 0 0 5 6 (125969007956762) false = box36647_13_gram322_left := by decide +kernel

def box36647_13_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram322_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
def box36647_13_gram322_right : Option (Grid 11) := box36647_13_gram322_rightRows.map Grid.ofRows
theorem box36647_13_gram322_right_eq : splitChild? row36647Orientation.signs box36647_13_gram322_run0 0 0 5 6 (125969007956762) true = box36647_13_gram322_right := by decide +kernel

theorem box36647_13_gram357_run : box36647_13_gram291_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram291_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram291_right

def box36647_13_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram291_right 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram357_left : Option (Grid 11) := box36647_13_gram357_leftRows.map Grid.ofRows
theorem box36647_13_gram357_left_eq : splitChild? row36647Orientation.signs box36647_13_gram291_right 0 0 4 6 (-175480232555113) false = box36647_13_gram357_left := by decide +kernel

def box36647_13_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram291_right 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram357_right : Option (Grid 11) := box36647_13_gram357_rightRows.map Grid.ofRows
theorem box36647_13_gram357_right_eq : splitChild? row36647Orientation.signs box36647_13_gram291_right 0 0 4 6 (-175480232555113) true = box36647_13_gram357_right := by decide +kernel

def box36647_13_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram357_left.bind (run row36647Orientation.signs 3 0xa49686949864))).map Grid.toRows)
def box36647_13_gram358_run0 : Option (Grid 11) := box36647_13_gram358_run0Rows.map Grid.ofRows
theorem box36647_13_gram358_run0_eq : (box36647_13_gram357_left.bind (run row36647Orientation.signs 3 0xa49686949864)) = box36647_13_gram358_run0 := by decide +kernel

theorem box36647_13_gram358_run : box36647_13_gram357_left.bind (run row36647Orientation.signs 3 0xa49686949864) = box36647_13_gram358_run0 :=
  box36647_13_gram358_run0_eq

def box36647_13_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram358_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
def box36647_13_gram358_left : Option (Grid 11) := box36647_13_gram358_leftRows.map Grid.ofRows
theorem box36647_13_gram358_left_eq : splitChild? row36647Orientation.signs box36647_13_gram358_run0 0 0 5 6 (125969007956762) false = box36647_13_gram358_left := by decide +kernel

def box36647_13_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram358_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
def box36647_13_gram358_right : Option (Grid 11) := box36647_13_gram358_rightRows.map Grid.ofRows
theorem box36647_13_gram358_right_eq : splitChild? row36647Orientation.signs box36647_13_gram358_run0 0 0 5 6 (125969007956762) true = box36647_13_gram358_right := by decide +kernel

def box36647_13_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram358_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_13_gram359_run0 : Option (Grid 11) := box36647_13_gram359_run0Rows.map Grid.ofRows
theorem box36647_13_gram359_run0_eq : (box36647_13_gram358_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram359_run0 := by decide +kernel

theorem box36647_13_gram359_run : box36647_13_gram358_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram359_run0 :=
  box36647_13_gram359_run0_eq

def box36647_13_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram359_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
def box36647_13_gram359_left : Option (Grid 11) := box36647_13_gram359_leftRows.map Grid.ofRows
theorem box36647_13_gram359_left_eq : splitChild? row36647Orientation.signs box36647_13_gram359_run0 0 0 4 5 (39324364909651) false = box36647_13_gram359_left := by decide +kernel

def box36647_13_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram359_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
def box36647_13_gram359_right : Option (Grid 11) := box36647_13_gram359_rightRows.map Grid.ofRows
theorem box36647_13_gram359_right_eq : splitChild? row36647Orientation.signs box36647_13_gram359_run0 0 0 4 5 (39324364909651) true = box36647_13_gram359_right := by decide +kernel

theorem box36647_13_gram386_run : box36647_13_gram358_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram358_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram358_right

def box36647_13_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram358_right 0 0 4 5 (39324364909651) false).map Grid.toRows)
def box36647_13_gram386_left : Option (Grid 11) := box36647_13_gram386_leftRows.map Grid.ofRows
theorem box36647_13_gram386_left_eq : splitChild? row36647Orientation.signs box36647_13_gram358_right 0 0 4 5 (39324364909651) false = box36647_13_gram386_left := by decide +kernel

def box36647_13_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram358_right 0 0 4 5 (39324364909651) true).map Grid.toRows)
def box36647_13_gram386_right : Option (Grid 11) := box36647_13_gram386_rightRows.map Grid.ofRows
theorem box36647_13_gram386_right_eq : splitChild? row36647Orientation.signs box36647_13_gram358_right 0 0 4 5 (39324364909651) true = box36647_13_gram386_right := by decide +kernel

theorem box36647_13_gram447_run : box36647_13_gram289_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram289_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram289_right

def box36647_13_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_right 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram447_left : Option (Grid 11) := box36647_13_gram447_leftRows.map Grid.ofRows
theorem box36647_13_gram447_left_eq : splitChild? row36647Orientation.signs box36647_13_gram289_right 0 0 4 6 (-150724620255938) false = box36647_13_gram447_left := by decide +kernel

def box36647_13_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram289_right 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram447_right : Option (Grid 11) := box36647_13_gram447_rightRows.map Grid.ofRows
theorem box36647_13_gram447_right_eq : splitChild? row36647Orientation.signs box36647_13_gram289_right 0 0 4 6 (-150724620255938) true = box36647_13_gram447_right := by decide +kernel

def box36647_13_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram447_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_13_gram448_run0 : Option (Grid 11) := box36647_13_gram448_run0Rows.map Grid.ofRows
theorem box36647_13_gram448_run0_eq : (box36647_13_gram447_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram448_run0 := by decide +kernel

theorem box36647_13_gram448_run : box36647_13_gram447_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram448_run0 :=
  box36647_13_gram448_run0_eq

def box36647_13_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_run0 0 0 4 5 (76457783358413) false).map Grid.toRows)
def box36647_13_gram448_left : Option (Grid 11) := box36647_13_gram448_leftRows.map Grid.ofRows
theorem box36647_13_gram448_left_eq : splitChild? row36647Orientation.signs box36647_13_gram448_run0 0 0 4 5 (76457783358413) false = box36647_13_gram448_left := by decide +kernel

def box36647_13_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_run0 0 0 4 5 (76457783358413) true).map Grid.toRows)
def box36647_13_gram448_right : Option (Grid 11) := box36647_13_gram448_rightRows.map Grid.ofRows
theorem box36647_13_gram448_right_eq : splitChild? row36647Orientation.signs box36647_13_gram448_run0 0 0 4 5 (76457783358413) true = box36647_13_gram448_right := by decide +kernel

theorem box36647_13_gram449_run : box36647_13_gram448_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram448_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram448_left

def box36647_13_gram449_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_left 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram449_left : Option (Grid 11) := box36647_13_gram449_leftRows.map Grid.ofRows
theorem box36647_13_gram449_left_eq : splitChild? row36647Orientation.signs box36647_13_gram448_left 0 0 4 6 (-175480232555113) false = box36647_13_gram449_left := by decide +kernel

def box36647_13_gram449_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_left 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram449_right : Option (Grid 11) := box36647_13_gram449_rightRows.map Grid.ofRows
theorem box36647_13_gram449_right_eq : splitChild? row36647Orientation.signs box36647_13_gram448_left 0 0 4 6 (-175480232555113) true = box36647_13_gram449_right := by decide +kernel

def box36647_13_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram449_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_13_gram450_run0 : Option (Grid 11) := box36647_13_gram450_run0Rows.map Grid.ofRows
theorem box36647_13_gram450_run0_eq : (box36647_13_gram449_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_13_gram450_run0 := by decide +kernel

theorem box36647_13_gram450_run : box36647_13_gram449_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_13_gram450_run0 :=
  box36647_13_gram450_run0_eq

def box36647_13_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram450_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
def box36647_13_gram450_left : Option (Grid 11) := box36647_13_gram450_leftRows.map Grid.ofRows
theorem box36647_13_gram450_left_eq : splitChild? row36647Orientation.signs box36647_13_gram450_run0 0 0 5 6 (125969007956762) false = box36647_13_gram450_left := by decide +kernel

def box36647_13_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram450_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
def box36647_13_gram450_right : Option (Grid 11) := box36647_13_gram450_rightRows.map Grid.ofRows
theorem box36647_13_gram450_right_eq : splitChild? row36647Orientation.signs box36647_13_gram450_run0 0 0 5 6 (125969007956762) true = box36647_13_gram450_right := by decide +kernel

def box36647_13_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram450_left.bind (run row36647Orientation.signs 3 0x82a69276a265))).map Grid.toRows)
def box36647_13_gram451_run0 : Option (Grid 11) := box36647_13_gram451_run0Rows.map Grid.ofRows
theorem box36647_13_gram451_run0_eq : (box36647_13_gram450_left.bind (run row36647Orientation.signs 3 0x82a69276a265)) = box36647_13_gram451_run0 := by decide +kernel

theorem box36647_13_gram451_run : box36647_13_gram450_left.bind (run row36647Orientation.signs 3 0x82a69276a265) = box36647_13_gram451_run0 :=
  box36647_13_gram451_run0_eq

def box36647_13_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram451_run0 0 0 4 5 (64079977208826) false).map Grid.toRows)
def box36647_13_gram451_left : Option (Grid 11) := box36647_13_gram451_leftRows.map Grid.ofRows
theorem box36647_13_gram451_left_eq : splitChild? row36647Orientation.signs box36647_13_gram451_run0 0 0 4 5 (64079977208826) false = box36647_13_gram451_left := by decide +kernel

def box36647_13_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram451_run0 0 0 4 5 (64079977208826) true).map Grid.toRows)
def box36647_13_gram451_right : Option (Grid 11) := box36647_13_gram451_rightRows.map Grid.ofRows
theorem box36647_13_gram451_right_eq : splitChild? row36647Orientation.signs box36647_13_gram451_run0 0 0 4 5 (64079977208826) true = box36647_13_gram451_right := by decide +kernel

theorem box36647_13_gram504_run : box36647_13_gram448_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram448_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram448_right

def box36647_13_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_right 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram504_left : Option (Grid 11) := box36647_13_gram504_leftRows.map Grid.ofRows
theorem box36647_13_gram504_left_eq : splitChild? row36647Orientation.signs box36647_13_gram448_right 0 0 4 6 (-175480232555113) false = box36647_13_gram504_left := by decide +kernel

def box36647_13_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram448_right 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram504_right : Option (Grid 11) := box36647_13_gram504_rightRows.map Grid.ofRows
theorem box36647_13_gram504_right_eq : splitChild? row36647Orientation.signs box36647_13_gram448_right 0 0 4 6 (-175480232555113) true = box36647_13_gram504_right := by decide +kernel

def box36647_13_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram504_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_13_gram505_run0 : Option (Grid 11) := box36647_13_gram505_run0Rows.map Grid.ofRows
theorem box36647_13_gram505_run0_eq : (box36647_13_gram504_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram505_run0 := by decide +kernel

theorem box36647_13_gram505_run : box36647_13_gram504_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram505_run0 :=
  box36647_13_gram505_run0_eq

def box36647_13_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram505_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
def box36647_13_gram505_left : Option (Grid 11) := box36647_13_gram505_leftRows.map Grid.ofRows
theorem box36647_13_gram505_left_eq : splitChild? row36647Orientation.signs box36647_13_gram505_run0 0 0 5 6 (125969007956762) false = box36647_13_gram505_left := by decide +kernel

def box36647_13_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram505_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
def box36647_13_gram505_right : Option (Grid 11) := box36647_13_gram505_rightRows.map Grid.ofRows
theorem box36647_13_gram505_right_eq : splitChild? row36647Orientation.signs box36647_13_gram505_run0 0 0 5 6 (125969007956762) true = box36647_13_gram505_right := by decide +kernel

def box36647_13_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram505_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_13_gram506_run0 : Option (Grid 11) := box36647_13_gram506_run0Rows.map Grid.ofRows
theorem box36647_13_gram506_run0_eq : (box36647_13_gram505_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram506_run0 := by decide +kernel

theorem box36647_13_gram506_run : box36647_13_gram505_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram506_run0 :=
  box36647_13_gram506_run0_eq

def box36647_13_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram506_run0 0 0 4 5 (88835589508000) false).map Grid.toRows)
def box36647_13_gram506_left : Option (Grid 11) := box36647_13_gram506_leftRows.map Grid.ofRows
theorem box36647_13_gram506_left_eq : splitChild? row36647Orientation.signs box36647_13_gram506_run0 0 0 4 5 (88835589508000) false = box36647_13_gram506_left := by decide +kernel

def box36647_13_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram506_run0 0 0 4 5 (88835589508000) true).map Grid.toRows)
def box36647_13_gram506_right : Option (Grid 11) := box36647_13_gram506_rightRows.map Grid.ofRows
theorem box36647_13_gram506_right_eq : splitChild? row36647Orientation.signs box36647_13_gram506_run0 0 0 4 5 (88835589508000) true = box36647_13_gram506_right := by decide +kernel

def box36647_13_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram288_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052))).map Grid.toRows)
def box36647_13_gram554_run0 : Option (Grid 11) := box36647_13_gram554_run0Rows.map Grid.ofRows
theorem box36647_13_gram554_run0_eq : (box36647_13_gram288_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052)) = box36647_13_gram554_run0 := by decide +kernel

theorem box36647_13_gram554_run : box36647_13_gram288_right.bind (run row36647Orientation.signs 7 0x5062605295a69276506276526052) = box36647_13_gram554_run0 :=
  box36647_13_gram554_run0_eq

def box36647_13_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram554_run0 0 0 4 5 (51702171059239) false).map Grid.toRows)
def box36647_13_gram554_left : Option (Grid 11) := box36647_13_gram554_leftRows.map Grid.ofRows
theorem box36647_13_gram554_left_eq : splitChild? row36647Orientation.signs box36647_13_gram554_run0 0 0 4 5 (51702171059239) false = box36647_13_gram554_left := by decide +kernel

def box36647_13_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram554_run0 0 0 4 5 (51702171059239) true).map Grid.toRows)
def box36647_13_gram554_right : Option (Grid 11) := box36647_13_gram554_rightRows.map Grid.ofRows
theorem box36647_13_gram554_right_eq : splitChild? row36647Orientation.signs box36647_13_gram554_run0 0 0 4 5 (51702171059239) true = box36647_13_gram554_right := by decide +kernel

theorem box36647_13_gram555_run : box36647_13_gram554_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram554_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram554_left

def box36647_13_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram554_left 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram555_left : Option (Grid 11) := box36647_13_gram555_leftRows.map Grid.ofRows
theorem box36647_13_gram555_left_eq : splitChild? row36647Orientation.signs box36647_13_gram554_left 0 0 4 6 (-150724620255938) false = box36647_13_gram555_left := by decide +kernel

def box36647_13_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram554_left 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram555_right : Option (Grid 11) := box36647_13_gram555_rightRows.map Grid.ofRows
theorem box36647_13_gram555_right_eq : splitChild? row36647Orientation.signs box36647_13_gram554_left 0 0 4 6 (-150724620255938) true = box36647_13_gram555_right := by decide +kernel

def box36647_13_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram555_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_13_gram556_run0 : Option (Grid 11) := box36647_13_gram556_run0Rows.map Grid.ofRows
theorem box36647_13_gram556_run0_eq : (box36647_13_gram555_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_13_gram556_run0 := by decide +kernel

theorem box36647_13_gram556_run : box36647_13_gram555_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_13_gram556_run0 :=
  box36647_13_gram556_run0_eq

def box36647_13_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram556_run0 0 0 5 6 (175480232555112) false).map Grid.toRows)
def box36647_13_gram556_left : Option (Grid 11) := box36647_13_gram556_leftRows.map Grid.ofRows
theorem box36647_13_gram556_left_eq : splitChild? row36647Orientation.signs box36647_13_gram556_run0 0 0 5 6 (175480232555112) false = box36647_13_gram556_left := by decide +kernel

def box36647_13_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram556_run0 0 0 5 6 (175480232555112) true).map Grid.toRows)
def box36647_13_gram556_right : Option (Grid 11) := box36647_13_gram556_rightRows.map Grid.ofRows
theorem box36647_13_gram556_right_eq : splitChild? row36647Orientation.signs box36647_13_gram556_run0 0 0 5 6 (175480232555112) true = box36647_13_gram556_right := by decide +kernel

def box36647_13_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram556_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_13_gram557_run0 : Option (Grid 11) := box36647_13_gram557_run0Rows.map Grid.ofRows
theorem box36647_13_gram557_run0_eq : (box36647_13_gram556_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram557_run0 := by decide +kernel

theorem box36647_13_gram557_run : box36647_13_gram556_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram557_run0 :=
  box36647_13_gram557_run0_eq

def box36647_13_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram557_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
def box36647_13_gram557_left : Option (Grid 11) := box36647_13_gram557_leftRows.map Grid.ofRows
theorem box36647_13_gram557_left_eq : splitChild? row36647Orientation.signs box36647_13_gram557_run0 0 0 4 5 (26946558760064) false = box36647_13_gram557_left := by decide +kernel

def box36647_13_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram557_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
def box36647_13_gram557_right : Option (Grid 11) := box36647_13_gram557_rightRows.map Grid.ofRows
theorem box36647_13_gram557_right_eq : splitChild? row36647Orientation.signs box36647_13_gram557_run0 0 0 4 5 (26946558760064) true = box36647_13_gram557_right := by decide +kernel

def box36647_13_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram557_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_13_gram558_run0 : Option (Grid 11) := box36647_13_gram558_run0Rows.map Grid.ofRows
theorem box36647_13_gram558_run0_eq : (box36647_13_gram557_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_13_gram558_run0 := by decide +kernel

theorem box36647_13_gram558_run : box36647_13_gram557_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_13_gram558_run0 :=
  box36647_13_gram558_run0_eq

def box36647_13_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram558_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram558_left : Option (Grid 11) := box36647_13_gram558_leftRows.map Grid.ofRows
theorem box36647_13_gram558_left_eq : splitChild? row36647Orientation.signs box36647_13_gram558_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram558_left := by decide +kernel

def box36647_13_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram558_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram558_right : Option (Grid 11) := box36647_13_gram558_rightRows.map Grid.ofRows
theorem box36647_13_gram558_right_eq : splitChild? row36647Orientation.signs box36647_13_gram558_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram558_right := by decide +kernel

def box36647_13_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram556_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265))).map Grid.toRows)
def box36647_13_gram642_run0 : Option (Grid 11) := box36647_13_gram642_run0Rows.map Grid.ofRows
theorem box36647_13_gram642_run0_eq : (box36647_13_gram556_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265)) = box36647_13_gram642_run0 := by decide +kernel

theorem box36647_13_gram642_run : box36647_13_gram556_right.bind (run row36647Orientation.signs 4 0x76a5a75221a5a265) = box36647_13_gram642_run0 :=
  box36647_13_gram642_run0_eq

def box36647_13_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram642_run0 0 0 4 5 (26946558760064) false).map Grid.toRows)
def box36647_13_gram642_left : Option (Grid 11) := box36647_13_gram642_leftRows.map Grid.ofRows
theorem box36647_13_gram642_left_eq : splitChild? row36647Orientation.signs box36647_13_gram642_run0 0 0 4 5 (26946558760064) false = box36647_13_gram642_left := by decide +kernel

def box36647_13_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram642_run0 0 0 4 5 (26946558760064) true).map Grid.toRows)
def box36647_13_gram642_right : Option (Grid 11) := box36647_13_gram642_rightRows.map Grid.ofRows
theorem box36647_13_gram642_right_eq : splitChild? row36647Orientation.signs box36647_13_gram642_run0 0 0 4 5 (26946558760064) true = box36647_13_gram642_right := by decide +kernel

def box36647_13_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_13_gram782_run0 : Option (Grid 11) := box36647_13_gram782_run0Rows.map Grid.ofRows
theorem box36647_13_gram782_run0_eq : (box36647_13_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_13_gram782_run0 := by decide +kernel

theorem box36647_13_gram782_run : box36647_13_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_13_gram782_run0 :=
  box36647_13_gram782_run0_eq

def box36647_13_gram782_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_run0 0 0 4 6 (-101213395657589) false).map Grid.toRows)
def box36647_13_gram782_left : Option (Grid 11) := box36647_13_gram782_leftRows.map Grid.ofRows
theorem box36647_13_gram782_left_eq : splitChild? row36647Orientation.signs box36647_13_gram782_run0 0 0 4 6 (-101213395657589) false = box36647_13_gram782_left := by decide +kernel

def box36647_13_gram782_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_run0 0 0 4 6 (-101213395657589) true).map Grid.toRows)
def box36647_13_gram782_right : Option (Grid 11) := box36647_13_gram782_rightRows.map Grid.ofRows
theorem box36647_13_gram782_right_eq : splitChild? row36647Orientation.signs box36647_13_gram782_run0 0 0 4 6 (-101213395657589) true = box36647_13_gram782_right := by decide +kernel

theorem box36647_13_gram783_run : box36647_13_gram782_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram782_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram782_left

def box36647_13_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_left 0 0 5 6 (101213395657588) false).map Grid.toRows)
def box36647_13_gram783_left : Option (Grid 11) := box36647_13_gram783_leftRows.map Grid.ofRows
theorem box36647_13_gram783_left_eq : splitChild? row36647Orientation.signs box36647_13_gram782_left 0 0 5 6 (101213395657588) false = box36647_13_gram783_left := by decide +kernel

def box36647_13_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram782_left 0 0 5 6 (101213395657588) true).map Grid.toRows)
def box36647_13_gram783_right : Option (Grid 11) := box36647_13_gram783_rightRows.map Grid.ofRows
theorem box36647_13_gram783_right_eq : splitChild? row36647Orientation.signs box36647_13_gram782_left 0 0 5 6 (101213395657588) true = box36647_13_gram783_right := by decide +kernel

def box36647_13_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram783_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_13_gram784_run0 : Option (Grid 11) := box36647_13_gram784_run0Rows.map Grid.ofRows
theorem box36647_13_gram784_run0_eq : (box36647_13_gram783_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_13_gram784_run0 := by decide +kernel

theorem box36647_13_gram784_run : box36647_13_gram783_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_13_gram784_run0 :=
  box36647_13_gram784_run0_eq

def box36647_13_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram784_run0 0 0 4 5 (150724620255937) false).map Grid.toRows)
def box36647_13_gram784_left : Option (Grid 11) := box36647_13_gram784_leftRows.map Grid.ofRows
theorem box36647_13_gram784_left_eq : splitChild? row36647Orientation.signs box36647_13_gram784_run0 0 0 4 5 (150724620255937) false = box36647_13_gram784_left := by decide +kernel

def box36647_13_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram784_run0 0 0 4 5 (150724620255937) true).map Grid.toRows)
def box36647_13_gram784_right : Option (Grid 11) := box36647_13_gram784_rightRows.map Grid.ofRows
theorem box36647_13_gram784_right_eq : splitChild? row36647Orientation.signs box36647_13_gram784_run0 0 0 4 5 (150724620255937) true = box36647_13_gram784_right := by decide +kernel

def box36647_13_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram784_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_13_gram785_run0 : Option (Grid 11) := box36647_13_gram785_run0Rows.map Grid.ofRows
theorem box36647_13_gram785_run0_eq : (box36647_13_gram784_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_13_gram785_run0 := by decide +kernel

theorem box36647_13_gram785_run : box36647_13_gram784_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_13_gram785_run0 :=
  box36647_13_gram785_run0_eq

def box36647_13_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram785_run0 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram785_left : Option (Grid 11) := box36647_13_gram785_leftRows.map Grid.ofRows
theorem box36647_13_gram785_left_eq : splitChild? row36647Orientation.signs box36647_13_gram785_run0 0 0 4 6 (-150724620255938) false = box36647_13_gram785_left := by decide +kernel

def box36647_13_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram785_run0 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram785_right : Option (Grid 11) := box36647_13_gram785_rightRows.map Grid.ofRows
theorem box36647_13_gram785_right_eq : splitChild? row36647Orientation.signs box36647_13_gram785_run0 0 0 4 6 (-150724620255938) true = box36647_13_gram785_right := by decide +kernel

def box36647_13_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram785_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_13_gram786_run0 : Option (Grid 11) := box36647_13_gram786_run0Rows.map Grid.ofRows
theorem box36647_13_gram786_run0_eq : (box36647_13_gram785_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram786_run0 := by decide +kernel

theorem box36647_13_gram786_run : box36647_13_gram785_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram786_run0 :=
  box36647_13_gram786_run0_eq

def box36647_13_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram786_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
def box36647_13_gram786_left : Option (Grid 11) := box36647_13_gram786_leftRows.map Grid.ofRows
theorem box36647_13_gram786_left_eq : splitChild? row36647Orientation.signs box36647_13_gram786_run0 0 0 5 6 (51702171059239) false = box36647_13_gram786_left := by decide +kernel

def box36647_13_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram786_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
def box36647_13_gram786_right : Option (Grid 11) := box36647_13_gram786_rightRows.map Grid.ofRows
theorem box36647_13_gram786_right_eq : splitChild? row36647Orientation.signs box36647_13_gram786_run0 0 0 5 6 (51702171059239) true = box36647_13_gram786_right := by decide +kernel

theorem box36647_13_gram800_run : box36647_13_gram786_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram786_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram786_right

def box36647_13_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram786_right 0 0 4 5 (125969007956762) false).map Grid.toRows)
def box36647_13_gram800_left : Option (Grid 11) := box36647_13_gram800_leftRows.map Grid.ofRows
theorem box36647_13_gram800_left_eq : splitChild? row36647Orientation.signs box36647_13_gram786_right 0 0 4 5 (125969007956762) false = box36647_13_gram800_left := by decide +kernel

def box36647_13_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram786_right 0 0 4 5 (125969007956762) true).map Grid.toRows)
def box36647_13_gram800_right : Option (Grid 11) := box36647_13_gram800_rightRows.map Grid.ofRows
theorem box36647_13_gram800_right_eq : splitChild? row36647Orientation.signs box36647_13_gram786_right 0 0 4 5 (125969007956762) true = box36647_13_gram800_right := by decide +kernel

theorem box36647_13_gram801_run : box36647_13_gram800_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram800_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram800_left

def box36647_13_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram800_left 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram801_left : Option (Grid 11) := box36647_13_gram801_leftRows.map Grid.ofRows
theorem box36647_13_gram801_left_eq : splitChild? row36647Orientation.signs box36647_13_gram800_left 0 0 4 6 (-175480232555113) false = box36647_13_gram801_left := by decide +kernel

def box36647_13_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram800_left 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram801_right : Option (Grid 11) := box36647_13_gram801_rightRows.map Grid.ofRows
theorem box36647_13_gram801_right_eq : splitChild? row36647Orientation.signs box36647_13_gram800_left 0 0 4 6 (-175480232555113) true = box36647_13_gram801_right := by decide +kernel

def box36647_13_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram801_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_13_gram802_run0 : Option (Grid 11) := box36647_13_gram802_run0Rows.map Grid.ofRows
theorem box36647_13_gram802_run0_eq : (box36647_13_gram801_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_13_gram802_run0 := by decide +kernel

theorem box36647_13_gram802_run : box36647_13_gram801_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_13_gram802_run0 :=
  box36647_13_gram802_run0_eq

def box36647_13_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram802_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
def box36647_13_gram802_left : Option (Grid 11) := box36647_13_gram802_leftRows.map Grid.ofRows
theorem box36647_13_gram802_left_eq : splitChild? row36647Orientation.signs box36647_13_gram802_run0 0 0 5 6 (76457783358413) false = box36647_13_gram802_left := by decide +kernel

def box36647_13_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram802_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
def box36647_13_gram802_right : Option (Grid 11) := box36647_13_gram802_rightRows.map Grid.ofRows
theorem box36647_13_gram802_right_eq : splitChild? row36647Orientation.signs box36647_13_gram802_run0 0 0 5 6 (76457783358413) true = box36647_13_gram802_right := by decide +kernel

def box36647_13_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram800_right.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
def box36647_13_gram850_run0 : Option (Grid 11) := box36647_13_gram850_run0Rows.map Grid.ofRows
theorem box36647_13_gram850_run0_eq : (box36647_13_gram800_right.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_13_gram850_run0 := by decide +kernel

theorem box36647_13_gram850_run : box36647_13_gram800_right.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_13_gram850_run0 :=
  box36647_13_gram850_run0_eq

def box36647_13_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram850_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram850_left : Option (Grid 11) := box36647_13_gram850_leftRows.map Grid.ofRows
theorem box36647_13_gram850_left_eq : splitChild? row36647Orientation.signs box36647_13_gram850_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram850_left := by decide +kernel

def box36647_13_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram850_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram850_right : Option (Grid 11) := box36647_13_gram850_rightRows.map Grid.ofRows
theorem box36647_13_gram850_right_eq : splitChild? row36647Orientation.signs box36647_13_gram850_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram850_right := by decide +kernel

def box36647_13_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram850_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654))).map Grid.toRows)
def box36647_13_gram851_run0 : Option (Grid 11) := box36647_13_gram851_run0Rows.map Grid.ofRows
theorem box36647_13_gram851_run0_eq : (box36647_13_gram850_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654)) = box36647_13_gram851_run0 := by decide +kernel

theorem box36647_13_gram851_run : box36647_13_gram850_left.bind (run row36647Orientation.signs 5 0x81a9a964a49698648654) = box36647_13_gram851_run0 :=
  box36647_13_gram851_run0_eq

def box36647_13_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram851_run0 0 0 5 6 (76457783358413) false).map Grid.toRows)
def box36647_13_gram851_left : Option (Grid 11) := box36647_13_gram851_leftRows.map Grid.ofRows
theorem box36647_13_gram851_left_eq : splitChild? row36647Orientation.signs box36647_13_gram851_run0 0 0 5 6 (76457783358413) false = box36647_13_gram851_left := by decide +kernel

def box36647_13_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram851_run0 0 0 5 6 (76457783358413) true).map Grid.toRows)
def box36647_13_gram851_right : Option (Grid 11) := box36647_13_gram851_rightRows.map Grid.ofRows
theorem box36647_13_gram851_right_eq : splitChild? row36647Orientation.signs box36647_13_gram851_run0 0 0 5 6 (76457783358413) true = box36647_13_gram851_right := by decide +kernel

def box36647_13_gram902_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram784_right.bind (run row36647Orientation.signs 2 0xa4514051))).map Grid.toRows)
def box36647_13_gram902_run0 : Option (Grid 11) := box36647_13_gram902_run0Rows.map Grid.ofRows
theorem box36647_13_gram902_run0_eq : (box36647_13_gram784_right.bind (run row36647Orientation.signs 2 0xa4514051)) = box36647_13_gram902_run0 := by decide +kernel

theorem box36647_13_gram902_run : box36647_13_gram784_right.bind (run row36647Orientation.signs 2 0xa4514051) = box36647_13_gram902_run0 :=
  box36647_13_gram902_run0_eq

def box36647_13_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram902_run0 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram902_left : Option (Grid 11) := box36647_13_gram902_leftRows.map Grid.ofRows
theorem box36647_13_gram902_left_eq : splitChild? row36647Orientation.signs box36647_13_gram902_run0 0 0 4 6 (-150724620255938) false = box36647_13_gram902_left := by decide +kernel

def box36647_13_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram902_run0 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram902_right : Option (Grid 11) := box36647_13_gram902_rightRows.map Grid.ofRows
theorem box36647_13_gram902_right_eq : splitChild? row36647Orientation.signs box36647_13_gram902_run0 0 0 4 6 (-150724620255938) true = box36647_13_gram902_right := by decide +kernel

def box36647_13_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram902_left.bind (run row36647Orientation.signs 3 0x9864a49686a4))).map Grid.toRows)
def box36647_13_gram903_run0 : Option (Grid 11) := box36647_13_gram903_run0Rows.map Grid.ofRows
theorem box36647_13_gram903_run0_eq : (box36647_13_gram902_left.bind (run row36647Orientation.signs 3 0x9864a49686a4)) = box36647_13_gram903_run0 := by decide +kernel

theorem box36647_13_gram903_run : box36647_13_gram902_left.bind (run row36647Orientation.signs 3 0x9864a49686a4) = box36647_13_gram903_run0 :=
  box36647_13_gram903_run0_eq

def box36647_13_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram903_run0 0 0 5 6 (51702171059239) false).map Grid.toRows)
def box36647_13_gram903_left : Option (Grid 11) := box36647_13_gram903_leftRows.map Grid.ofRows
theorem box36647_13_gram903_left_eq : splitChild? row36647Orientation.signs box36647_13_gram903_run0 0 0 5 6 (51702171059239) false = box36647_13_gram903_left := by decide +kernel

def box36647_13_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram903_run0 0 0 5 6 (51702171059239) true).map Grid.toRows)
def box36647_13_gram903_right : Option (Grid 11) := box36647_13_gram903_rightRows.map Grid.ofRows
theorem box36647_13_gram903_right_eq : splitChild? row36647Orientation.signs box36647_13_gram903_run0 0 0 5 6 (51702171059239) true = box36647_13_gram903_right := by decide +kernel

def box36647_13_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram783_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
def box36647_13_gram943_run0 : Option (Grid 11) := box36647_13_gram943_run0Rows.map Grid.ofRows
theorem box36647_13_gram943_run0_eq : (box36647_13_gram783_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_13_gram943_run0 := by decide +kernel

theorem box36647_13_gram943_run : box36647_13_gram783_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_13_gram943_run0 :=
  box36647_13_gram943_run0_eq

def box36647_13_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram943_run0 0 0 4 5 (150724620255937) false).map Grid.toRows)
def box36647_13_gram943_left : Option (Grid 11) := box36647_13_gram943_leftRows.map Grid.ofRows
theorem box36647_13_gram943_left_eq : splitChild? row36647Orientation.signs box36647_13_gram943_run0 0 0 4 5 (150724620255937) false = box36647_13_gram943_left := by decide +kernel

def box36647_13_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram943_run0 0 0 4 5 (150724620255937) true).map Grid.toRows)
def box36647_13_gram943_right : Option (Grid 11) := box36647_13_gram943_rightRows.map Grid.ofRows
theorem box36647_13_gram943_right_eq : splitChild? row36647Orientation.signs box36647_13_gram943_run0 0 0 4 5 (150724620255937) true = box36647_13_gram943_right := by decide +kernel

theorem box36647_13_gram944_run : box36647_13_gram943_left.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram943_left :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram943_left

def box36647_13_gram944_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram943_left 0 0 5 6 (150724620255937) false).map Grid.toRows)
def box36647_13_gram944_left : Option (Grid 11) := box36647_13_gram944_leftRows.map Grid.ofRows
theorem box36647_13_gram944_left_eq : splitChild? row36647Orientation.signs box36647_13_gram943_left 0 0 5 6 (150724620255937) false = box36647_13_gram944_left := by decide +kernel

def box36647_13_gram944_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram943_left 0 0 5 6 (150724620255937) true).map Grid.toRows)
def box36647_13_gram944_right : Option (Grid 11) := box36647_13_gram944_rightRows.map Grid.ofRows
theorem box36647_13_gram944_right_eq : splitChild? row36647Orientation.signs box36647_13_gram943_left 0 0 5 6 (150724620255937) true = box36647_13_gram944_right := by decide +kernel

def box36647_13_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram944_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_13_gram945_run0 : Option (Grid 11) := box36647_13_gram945_run0Rows.map Grid.ofRows
theorem box36647_13_gram945_run0_eq : (box36647_13_gram944_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_13_gram945_run0 := by decide +kernel

theorem box36647_13_gram945_run : box36647_13_gram944_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_13_gram945_run0 :=
  box36647_13_gram945_run0_eq

def box36647_13_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram945_run0 0 0 4 6 (-150724620255938) false).map Grid.toRows)
def box36647_13_gram945_left : Option (Grid 11) := box36647_13_gram945_leftRows.map Grid.ofRows
theorem box36647_13_gram945_left_eq : splitChild? row36647Orientation.signs box36647_13_gram945_run0 0 0 4 6 (-150724620255938) false = box36647_13_gram945_left := by decide +kernel

def box36647_13_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram945_run0 0 0 4 6 (-150724620255938) true).map Grid.toRows)
def box36647_13_gram945_right : Option (Grid 11) := box36647_13_gram945_rightRows.map Grid.ofRows
theorem box36647_13_gram945_right_eq : splitChild? row36647Orientation.signs box36647_13_gram945_run0 0 0 4 6 (-150724620255938) true = box36647_13_gram945_right := by decide +kernel

def box36647_13_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram945_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_13_gram946_run0 : Option (Grid 11) := box36647_13_gram946_run0Rows.map Grid.ofRows
theorem box36647_13_gram946_run0_eq : (box36647_13_gram945_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_13_gram946_run0 := by decide +kernel

theorem box36647_13_gram946_run : box36647_13_gram945_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_13_gram946_run0 :=
  box36647_13_gram946_run0_eq

def box36647_13_gram946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram946_run0 0 0 4 5 (125969007956762) false).map Grid.toRows)
def box36647_13_gram946_left : Option (Grid 11) := box36647_13_gram946_leftRows.map Grid.ofRows
theorem box36647_13_gram946_left_eq : splitChild? row36647Orientation.signs box36647_13_gram946_run0 0 0 4 5 (125969007956762) false = box36647_13_gram946_left := by decide +kernel

def box36647_13_gram946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram946_run0 0 0 4 5 (125969007956762) true).map Grid.toRows)
def box36647_13_gram946_right : Option (Grid 11) := box36647_13_gram946_rightRows.map Grid.ofRows
theorem box36647_13_gram946_right_eq : splitChild? row36647Orientation.signs box36647_13_gram946_run0 0 0 4 5 (125969007956762) true = box36647_13_gram946_right := by decide +kernel

def box36647_13_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram946_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_13_gram947_run0 : Option (Grid 11) := box36647_13_gram947_run0Rows.map Grid.ofRows
theorem box36647_13_gram947_run0_eq : (box36647_13_gram946_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_13_gram947_run0 := by decide +kernel

theorem box36647_13_gram947_run : box36647_13_gram946_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_13_gram947_run0 :=
  box36647_13_gram947_run0_eq

def box36647_13_gram947_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram947_run0 0 0 4 6 (-175480232555113) false).map Grid.toRows)
def box36647_13_gram947_left : Option (Grid 11) := box36647_13_gram947_leftRows.map Grid.ofRows
theorem box36647_13_gram947_left_eq : splitChild? row36647Orientation.signs box36647_13_gram947_run0 0 0 4 6 (-175480232555113) false = box36647_13_gram947_left := by decide +kernel

def box36647_13_gram947_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram947_run0 0 0 4 6 (-175480232555113) true).map Grid.toRows)
def box36647_13_gram947_right : Option (Grid 11) := box36647_13_gram947_rightRows.map Grid.ofRows
theorem box36647_13_gram947_right_eq : splitChild? row36647Orientation.signs box36647_13_gram947_run0 0 0 4 6 (-175480232555113) true = box36647_13_gram947_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
