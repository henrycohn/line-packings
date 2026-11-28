module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27031_10_start : Option (Grid 12) := box27031_10_startRows.map Grid.ofRows
theorem box27031_10_start_eq : (some (angleStart row27031Pattern row27031Cuts (207482242207841, 207851678114774))) = box27031_10_start := by decide +kernel

def box27031_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_start.bind (run row27031Orientation.signs 10 0x213042103210213032102130321021303210a083))).map Grid.toRows)
def box27031_10_gram0_run0 : Option (Grid 12) := box27031_10_gram0_run0Rows.map Grid.ofRows
theorem box27031_10_gram0_run0_eq : (box27031_10_start.bind (run row27031Orientation.signs 10 0x213042103210213032102130321021303210a083)) = box27031_10_gram0_run0 := by decide +kernel

theorem box27031_10_gram0_run : box27031_10_start.bind (run row27031Orientation.signs 10 0x213042103210213032102130321021303210a083) = box27031_10_gram0_run0 :=
  box27031_10_gram0_run0_eq

def box27031_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_run0 0 0 0 10 (-20290998710776) false).map Grid.toRows)
def box27031_10_gram0_left : Option (Grid 12) := box27031_10_gram0_leftRows.map Grid.ofRows
theorem box27031_10_gram0_left_eq : splitChild? row27031Orientation.signs box27031_10_gram0_run0 0 0 0 10 (-20290998710776) false = box27031_10_gram0_left := by decide +kernel

def box27031_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_run0 0 0 0 10 (-20290998710776) true).map Grid.toRows)
def box27031_10_gram0_right : Option (Grid 12) := box27031_10_gram0_rightRows.map Grid.ofRows
theorem box27031_10_gram0_right_eq : splitChild? row27031Orientation.signs box27031_10_gram0_run0 0 0 0 10 (-20290998710776) true = box27031_10_gram0_right := by decide +kernel

theorem box27031_10_gram1_run : box27031_10_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram0_left

def box27031_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_left 0 0 0 10 (-114071338412775) false).map Grid.toRows)
def box27031_10_gram1_left : Option (Grid 12) := box27031_10_gram1_leftRows.map Grid.ofRows
theorem box27031_10_gram1_left_eq : splitChild? row27031Orientation.signs box27031_10_gram0_left 0 0 0 10 (-114071338412775) false = box27031_10_gram1_left := by decide +kernel

def box27031_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_left 0 0 0 10 (-114071338412775) true).map Grid.toRows)
def box27031_10_gram1_right : Option (Grid 12) := box27031_10_gram1_rightRows.map Grid.ofRows
theorem box27031_10_gram1_right_eq : splitChild? row27031Orientation.signs box27031_10_gram0_left 0 0 0 10 (-114071338412775) true = box27031_10_gram1_right := by decide +kernel

theorem box27031_10_gram2_run : box27031_10_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram1_left

def box27031_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram1_left 0 0 0 7 (116128698489512) false).map Grid.toRows)
def box27031_10_gram2_left : Option (Grid 12) := box27031_10_gram2_leftRows.map Grid.ofRows
theorem box27031_10_gram2_left_eq : splitChild? row27031Orientation.signs box27031_10_gram1_left 0 0 0 7 (116128698489512) false = box27031_10_gram2_left := by decide +kernel

def box27031_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram1_left 0 0 0 7 (116128698489512) true).map Grid.toRows)
def box27031_10_gram2_right : Option (Grid 12) := box27031_10_gram2_rightRows.map Grid.ofRows
theorem box27031_10_gram2_right_eq : splitChild? row27031Orientation.signs box27031_10_gram1_left 0 0 0 7 (116128698489512) true = box27031_10_gram2_right := by decide +kernel

theorem box27031_10_gram117_run : box27031_10_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram1_right

def box27031_10_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram1_right 0 0 0 7 (116128698489512) false).map Grid.toRows)
def box27031_10_gram117_left : Option (Grid 12) := box27031_10_gram117_leftRows.map Grid.ofRows
theorem box27031_10_gram117_left_eq : splitChild? row27031Orientation.signs box27031_10_gram1_right 0 0 0 7 (116128698489512) false = box27031_10_gram117_left := by decide +kernel

def box27031_10_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram1_right 0 0 0 7 (116128698489512) true).map Grid.toRows)
def box27031_10_gram117_right : Option (Grid 12) := box27031_10_gram117_rightRows.map Grid.ofRows
theorem box27031_10_gram117_right_eq : splitChild? row27031Orientation.signs box27031_10_gram1_right 0 0 0 7 (116128698489512) true = box27031_10_gram117_right := by decide +kernel

def box27031_10_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_10_gram117_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_10_gram209_run0 : Option (Grid 12) := box27031_10_gram209_run0Rows.map Grid.ofRows
theorem box27031_10_gram209_run0_eq : (box27031_10_gram117_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_10_gram209_run0 := by decide +kernel

theorem box27031_10_gram209_run : box27031_10_gram117_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_10_gram209_run0 :=
  box27031_10_gram209_run0_eq

def box27031_10_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram209_run0 0 0 4 7 (-116128698489512) false).map Grid.toRows)
def box27031_10_gram209_left : Option (Grid 12) := box27031_10_gram209_leftRows.map Grid.ofRows
theorem box27031_10_gram209_left_eq : splitChild? row27031Orientation.signs box27031_10_gram209_run0 0 0 4 7 (-116128698489512) false = box27031_10_gram209_left := by decide +kernel

def box27031_10_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram209_run0 0 0 4 7 (-116128698489512) true).map Grid.toRows)
def box27031_10_gram209_right : Option (Grid 12) := box27031_10_gram209_rightRows.map Grid.ofRows
theorem box27031_10_gram209_right_eq : splitChild? row27031Orientation.signs box27031_10_gram209_run0 0 0 4 7 (-116128698489512) true = box27031_10_gram209_right := by decide +kernel

theorem box27031_10_gram352_run : box27031_10_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram0_right

def box27031_10_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_right 0 0 0 10 (73489340991223) false).map Grid.toRows)
def box27031_10_gram352_left : Option (Grid 12) := box27031_10_gram352_leftRows.map Grid.ofRows
theorem box27031_10_gram352_left_eq : splitChild? row27031Orientation.signs box27031_10_gram0_right 0 0 0 10 (73489340991223) false = box27031_10_gram352_left := by decide +kernel

def box27031_10_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram0_right 0 0 0 10 (73489340991223) true).map Grid.toRows)
def box27031_10_gram352_right : Option (Grid 12) := box27031_10_gram352_rightRows.map Grid.ofRows
theorem box27031_10_gram352_right_eq : splitChild? row27031Orientation.signs box27031_10_gram0_right 0 0 0 10 (73489340991223) true = box27031_10_gram352_right := by decide +kernel

theorem box27031_10_gram353_run : box27031_10_gram352_left.bind (run row27031Orientation.signs 0 0x0) = box27031_10_gram352_left :=
  run_from_zero row27031Orientation.signs 0 box27031_10_gram352_left

def box27031_10_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram352_left 0 0 4 7 (-116128698489512) false).map Grid.toRows)
def box27031_10_gram353_left : Option (Grid 12) := box27031_10_gram353_leftRows.map Grid.ofRows
theorem box27031_10_gram353_left_eq : splitChild? row27031Orientation.signs box27031_10_gram352_left 0 0 4 7 (-116128698489512) false = box27031_10_gram353_left := by decide +kernel

def box27031_10_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_10_gram352_left 0 0 4 7 (-116128698489512) true).map Grid.toRows)
def box27031_10_gram353_right : Option (Grid 12) := box27031_10_gram353_rightRows.map Grid.ofRows
theorem box27031_10_gram353_right_eq : splitChild? row27031Orientation.signs box27031_10_gram352_left 0 0 4 7 (-116128698489512) true = box27031_10_gram353_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
