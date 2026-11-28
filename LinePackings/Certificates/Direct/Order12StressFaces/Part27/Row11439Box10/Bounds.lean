module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box11439_10_start : Option (Grid 12) := box11439_10_startRows.map Grid.ofRows
theorem box11439_10_start_eq : (some (angleStart row11439Pattern row11439Cuts (207482242207841, 207851678114774))) = box11439_10_start := by decide +kernel

def box11439_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_10_start.bind (run row11439Orientation.signs 5 0x42536372403121303210))).map Grid.toRows)
def box11439_10_gram0_run0 : Option (Grid 12) := box11439_10_gram0_run0Rows.map Grid.ofRows
theorem box11439_10_gram0_run0_eq : (box11439_10_start.bind (run row11439Orientation.signs 5 0x42536372403121303210)) = box11439_10_gram0_run0 := by decide +kernel

theorem box11439_10_gram0_run : box11439_10_start.bind (run row11439Orientation.signs 5 0x42536372403121303210) = box11439_10_gram0_run0 :=
  box11439_10_gram0_run0_eq

def box11439_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram0_run0 0 0 3 5 (-116128698489512) false).map Grid.toRows)
def box11439_10_gram0_left : Option (Grid 12) := box11439_10_gram0_leftRows.map Grid.ofRows
theorem box11439_10_gram0_left_eq : splitChild? row11439Orientation.signs box11439_10_gram0_run0 0 0 3 5 (-116128698489512) false = box11439_10_gram0_left := by decide +kernel

def box11439_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram0_run0 0 0 3 5 (-116128698489512) true).map Grid.toRows)
def box11439_10_gram0_right : Option (Grid 12) := box11439_10_gram0_rightRows.map Grid.ofRows
theorem box11439_10_gram0_right_eq : splitChild? row11439Orientation.signs box11439_10_gram0_run0 0 0 3 5 (-116128698489512) true = box11439_10_gram0_right := by decide +kernel

theorem box11439_10_gram2_run : box11439_10_gram0_right.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram0_right :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram0_right

def box11439_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram0_right 0 0 3 10 (-116128698489512) false).map Grid.toRows)
def box11439_10_gram2_left : Option (Grid 12) := box11439_10_gram2_leftRows.map Grid.ofRows
theorem box11439_10_gram2_left_eq : splitChild? row11439Orientation.signs box11439_10_gram0_right 0 0 3 10 (-116128698489512) false = box11439_10_gram2_left := by decide +kernel

def box11439_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram0_right 0 0 3 10 (-116128698489512) true).map Grid.toRows)
def box11439_10_gram2_right : Option (Grid 12) := box11439_10_gram2_rightRows.map Grid.ofRows
theorem box11439_10_gram2_right_eq : splitChild? row11439Orientation.signs box11439_10_gram0_right 0 0 3 10 (-116128698489512) true = box11439_10_gram2_right := by decide +kernel

theorem box11439_10_gram3_run : box11439_10_gram2_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram2_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram2_left

def box11439_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram2_left 0 0 0 5 (113523452323222) false).map Grid.toRows)
def box11439_10_gram3_left : Option (Grid 12) := box11439_10_gram3_leftRows.map Grid.ofRows
theorem box11439_10_gram3_left_eq : splitChild? row11439Orientation.signs box11439_10_gram2_left 0 0 0 5 (113523452323222) false = box11439_10_gram3_left := by decide +kernel

def box11439_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram2_left 0 0 0 5 (113523452323222) true).map Grid.toRows)
def box11439_10_gram3_right : Option (Grid 12) := box11439_10_gram3_rightRows.map Grid.ofRows
theorem box11439_10_gram3_right_eq : splitChild? row11439Orientation.signs box11439_10_gram2_left 0 0 0 5 (113523452323222) true = box11439_10_gram3_right := by decide +kernel

theorem box11439_10_gram4_run : box11439_10_gram3_left.bind (run row11439Orientation.signs 0 0x0) = box11439_10_gram3_left :=
  run_from_zero row11439Orientation.signs 0 box11439_10_gram3_left

def box11439_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram3_left 0 0 3 5 (-70267208676881) false).map Grid.toRows)
def box11439_10_gram4_left : Option (Grid 12) := box11439_10_gram4_leftRows.map Grid.ofRows
theorem box11439_10_gram4_left_eq : splitChild? row11439Orientation.signs box11439_10_gram3_left 0 0 3 5 (-70267208676881) false = box11439_10_gram4_left := by decide +kernel

def box11439_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_10_gram3_left 0 0 3 5 (-70267208676881) true).map Grid.toRows)
def box11439_10_gram4_right : Option (Grid 12) := box11439_10_gram4_rightRows.map Grid.ofRows
theorem box11439_10_gram4_right_eq : splitChild? row11439Orientation.signs box11439_10_gram3_left 0 0 3 5 (-70267208676881) true = box11439_10_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
