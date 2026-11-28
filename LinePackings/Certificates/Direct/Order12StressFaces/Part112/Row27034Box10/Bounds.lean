module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27034_10_start : Option (Grid 12) := box27034_10_startRows.map Grid.ofRows
theorem box27034_10_start_eq : (some (angleStart row27034Pattern row27034Cuts (207482242207841, 207851678114774))) = box27034_10_start := by decide +kernel

def box27034_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_start.bind (run row27034Orientation.signs 11 0x32104230213032102130321021303210b05121303210))).map Grid.toRows)
def box27034_10_gram0_run0 : Option (Grid 12) := box27034_10_gram0_run0Rows.map Grid.ofRows
theorem box27034_10_gram0_run0_eq : (box27034_10_start.bind (run row27034Orientation.signs 11 0x32104230213032102130321021303210b05121303210)) = box27034_10_gram0_run0 := by decide +kernel

theorem box27034_10_gram0_run : box27034_10_start.bind (run row27034Orientation.signs 11 0x32104230213032102130321021303210b05121303210) = box27034_10_gram0_run0 :=
  box27034_10_gram0_run0_eq

def box27034_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_run0 0 0 0 11 (20290998710776) false).map Grid.toRows)
def box27034_10_gram0_left : Option (Grid 12) := box27034_10_gram0_leftRows.map Grid.ofRows
theorem box27034_10_gram0_left_eq : splitChild? row27034Orientation.signs box27034_10_gram0_run0 0 0 0 11 (20290998710776) false = box27034_10_gram0_left := by decide +kernel

def box27034_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_run0 0 0 0 11 (20290998710776) true).map Grid.toRows)
def box27034_10_gram0_right : Option (Grid 12) := box27034_10_gram0_rightRows.map Grid.ofRows
theorem box27034_10_gram0_right_eq : splitChild? row27034Orientation.signs box27034_10_gram0_run0 0 0 0 11 (20290998710776) true = box27034_10_gram0_right := by decide +kernel

theorem box27034_10_gram1_run : box27034_10_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram0_left

def box27034_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_left 0 0 0 11 (-73489340991223) false).map Grid.toRows)
def box27034_10_gram1_left : Option (Grid 12) := box27034_10_gram1_leftRows.map Grid.ofRows
theorem box27034_10_gram1_left_eq : splitChild? row27034Orientation.signs box27034_10_gram0_left 0 0 0 11 (-73489340991223) false = box27034_10_gram1_left := by decide +kernel

def box27034_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_left 0 0 0 11 (-73489340991223) true).map Grid.toRows)
def box27034_10_gram1_right : Option (Grid 12) := box27034_10_gram1_rightRows.map Grid.ofRows
theorem box27034_10_gram1_right_eq : splitChild? row27034Orientation.signs box27034_10_gram0_left 0 0 0 11 (-73489340991223) true = box27034_10_gram1_right := by decide +kernel

theorem box27034_10_gram5_run : box27034_10_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram1_right

def box27034_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram1_right 0 0 4 6 (-116128698489512) false).map Grid.toRows)
def box27034_10_gram5_left : Option (Grid 12) := box27034_10_gram5_leftRows.map Grid.ofRows
theorem box27034_10_gram5_left_eq : splitChild? row27034Orientation.signs box27034_10_gram1_right 0 0 4 6 (-116128698489512) false = box27034_10_gram5_left := by decide +kernel

def box27034_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram1_right 0 0 4 6 (-116128698489512) true).map Grid.toRows)
def box27034_10_gram5_right : Option (Grid 12) := box27034_10_gram5_rightRows.map Grid.ofRows
theorem box27034_10_gram5_right_eq : splitChild? row27034Orientation.signs box27034_10_gram1_right 0 0 4 6 (-116128698489512) true = box27034_10_gram5_right := by decide +kernel

theorem box27034_10_gram132_run : box27034_10_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram0_right

def box27034_10_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_right 0 0 0 11 (114071338412775) false).map Grid.toRows)
def box27034_10_gram132_left : Option (Grid 12) := box27034_10_gram132_leftRows.map Grid.ofRows
theorem box27034_10_gram132_left_eq : splitChild? row27034Orientation.signs box27034_10_gram0_right 0 0 0 11 (114071338412775) false = box27034_10_gram132_left := by decide +kernel

def box27034_10_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram0_right 0 0 0 11 (114071338412775) true).map Grid.toRows)
def box27034_10_gram132_right : Option (Grid 12) := box27034_10_gram132_rightRows.map Grid.ofRows
theorem box27034_10_gram132_right_eq : splitChild? row27034Orientation.signs box27034_10_gram0_right 0 0 0 11 (114071338412775) true = box27034_10_gram132_right := by decide +kernel

theorem box27034_10_gram133_run : box27034_10_gram132_left.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram132_left :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram132_left

def box27034_10_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram132_left 0 0 0 6 (116128698489512) false).map Grid.toRows)
def box27034_10_gram133_left : Option (Grid 12) := box27034_10_gram133_leftRows.map Grid.ofRows
theorem box27034_10_gram133_left_eq : splitChild? row27034Orientation.signs box27034_10_gram132_left 0 0 0 6 (116128698489512) false = box27034_10_gram133_left := by decide +kernel

def box27034_10_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram132_left 0 0 0 6 (116128698489512) true).map Grid.toRows)
def box27034_10_gram133_right : Option (Grid 12) := box27034_10_gram133_rightRows.map Grid.ofRows
theorem box27034_10_gram133_right_eq : splitChild? row27034Orientation.signs box27034_10_gram132_left 0 0 0 6 (116128698489512) true = box27034_10_gram133_right := by decide +kernel

def box27034_10_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram133_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_10_gram223_run0 : Option (Grid 12) := box27034_10_gram223_run0Rows.map Grid.ofRows
theorem box27034_10_gram223_run0_eq : (box27034_10_gram133_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_10_gram223_run0 := by decide +kernel

theorem box27034_10_gram223_run : box27034_10_gram133_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_10_gram223_run0 :=
  box27034_10_gram223_run0_eq

def box27034_10_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram223_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
def box27034_10_gram223_left : Option (Grid 12) := box27034_10_gram223_leftRows.map Grid.ofRows
theorem box27034_10_gram223_left_eq : splitChild? row27034Orientation.signs box27034_10_gram223_run0 0 0 4 6 (-116128698489512) false = box27034_10_gram223_left := by decide +kernel

def box27034_10_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram223_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
def box27034_10_gram223_right : Option (Grid 12) := box27034_10_gram223_rightRows.map Grid.ofRows
theorem box27034_10_gram223_right_eq : splitChild? row27034Orientation.signs box27034_10_gram223_run0 0 0 4 6 (-116128698489512) true = box27034_10_gram223_right := by decide +kernel

theorem box27034_10_gram366_run : box27034_10_gram132_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram132_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram132_right

def box27034_10_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram132_right 0 0 0 6 (116128698489512) false).map Grid.toRows)
def box27034_10_gram366_left : Option (Grid 12) := box27034_10_gram366_leftRows.map Grid.ofRows
theorem box27034_10_gram366_left_eq : splitChild? row27034Orientation.signs box27034_10_gram132_right 0 0 0 6 (116128698489512) false = box27034_10_gram366_left := by decide +kernel

def box27034_10_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram132_right 0 0 0 6 (116128698489512) true).map Grid.toRows)
def box27034_10_gram366_right : Option (Grid 12) := box27034_10_gram366_rightRows.map Grid.ofRows
theorem box27034_10_gram366_right_eq : splitChild? row27034Orientation.signs box27034_10_gram132_right 0 0 0 6 (116128698489512) true = box27034_10_gram366_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
