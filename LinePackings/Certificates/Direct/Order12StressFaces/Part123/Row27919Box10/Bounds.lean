module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27919_10_start : Option (Grid 12) := box27919_10_startRows.map Grid.ofRows
theorem box27919_10_start_eq : (some (angleStart row27919Pattern row27919Cuts (207482242207841, 207851678114774))) = box27919_10_start := by decide +kernel

def box27919_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_start.bind (run row27919Orientation.signs 2 0x92b5b152))).map Grid.toRows)
def box27919_10_gram0_run0 : Option (Grid 12) := box27919_10_gram0_run0Rows.map Grid.ofRows
theorem box27919_10_gram0_run0_eq : (box27919_10_start.bind (run row27919Orientation.signs 2 0x92b5b152)) = box27919_10_gram0_run0 := by decide +kernel

theorem box27919_10_gram0_run : box27919_10_start.bind (run row27919Orientation.signs 2 0x92b5b152) = box27919_10_gram0_run0 :=
  box27919_10_gram0_run0_eq

def box27919_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram0_run0 0 0 3 7 (116128698489512) false).map Grid.toRows)
def box27919_10_gram0_left : Option (Grid 12) := box27919_10_gram0_leftRows.map Grid.ofRows
theorem box27919_10_gram0_left_eq : splitChild? row27919Orientation.signs box27919_10_gram0_run0 0 0 3 7 (116128698489512) false = box27919_10_gram0_left := by decide +kernel

def box27919_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram0_run0 0 0 3 7 (116128698489512) true).map Grid.toRows)
def box27919_10_gram0_right : Option (Grid 12) := box27919_10_gram0_rightRows.map Grid.ofRows
theorem box27919_10_gram0_right_eq : splitChild? row27919Orientation.signs box27919_10_gram0_run0 0 0 3 7 (116128698489512) true = box27919_10_gram0_right := by decide +kernel

theorem box27919_10_gram1_run : box27919_10_gram0_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram0_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram0_left

def box27919_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram0_left 0 0 1 7 (-114965182942013) false).map Grid.toRows)
def box27919_10_gram1_left : Option (Grid 12) := box27919_10_gram1_leftRows.map Grid.ofRows
theorem box27919_10_gram1_left_eq : splitChild? row27919Orientation.signs box27919_10_gram0_left 0 0 1 7 (-114965182942013) false = box27919_10_gram1_left := by decide +kernel

def box27919_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram0_left 0 0 1 7 (-114965182942013) true).map Grid.toRows)
def box27919_10_gram1_right : Option (Grid 12) := box27919_10_gram1_rightRows.map Grid.ofRows
theorem box27919_10_gram1_right_eq : splitChild? row27919Orientation.signs box27919_10_gram0_left 0 0 1 7 (-114965182942013) true = box27919_10_gram1_right := by decide +kernel

theorem box27919_10_gram17_run : box27919_10_gram1_right.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram1_right :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram1_right

def box27919_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram1_right 0 0 3 7 (70267208676881) false).map Grid.toRows)
def box27919_10_gram17_left : Option (Grid 12) := box27919_10_gram17_leftRows.map Grid.ofRows
theorem box27919_10_gram17_left_eq : splitChild? row27919Orientation.signs box27919_10_gram1_right 0 0 3 7 (70267208676881) false = box27919_10_gram17_left := by decide +kernel

def box27919_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram1_right 0 0 3 7 (70267208676881) true).map Grid.toRows)
def box27919_10_gram17_right : Option (Grid 12) := box27919_10_gram17_rightRows.map Grid.ofRows
theorem box27919_10_gram17_right_eq : splitChild? row27919Orientation.signs box27919_10_gram1_right 0 0 3 7 (70267208676881) true = box27919_10_gram17_right := by decide +kernel

theorem box27919_10_gram18_run : box27919_10_gram17_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram17_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram17_left

def box27919_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram17_left 0 0 1 7 (-69685450903132) false).map Grid.toRows)
def box27919_10_gram18_left : Option (Grid 12) := box27919_10_gram18_leftRows.map Grid.ofRows
theorem box27919_10_gram18_left_eq : splitChild? row27919Orientation.signs box27919_10_gram17_left 0 0 1 7 (-69685450903132) false = box27919_10_gram18_left := by decide +kernel

def box27919_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram17_left 0 0 1 7 (-69685450903132) true).map Grid.toRows)
def box27919_10_gram18_right : Option (Grid 12) := box27919_10_gram18_rightRows.map Grid.ofRows
theorem box27919_10_gram18_right_eq : splitChild? row27919Orientation.signs box27919_10_gram17_left 0 0 1 7 (-69685450903132) true = box27919_10_gram18_right := by decide +kernel

def box27919_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram18_left.bind (run row27919Orientation.signs 1 0x5471))).map Grid.toRows)
def box27919_10_gram19_run0 : Option (Grid 12) := box27919_10_gram19_run0Rows.map Grid.ofRows
theorem box27919_10_gram19_run0_eq : (box27919_10_gram18_left.bind (run row27919Orientation.signs 1 0x5471)) = box27919_10_gram19_run0 := by decide +kernel

theorem box27919_10_gram19_run : box27919_10_gram18_left.bind (run row27919Orientation.signs 1 0x5471) = box27919_10_gram19_run0 :=
  box27919_10_gram19_run0_eq

def box27919_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram19_run0 0 0 3 7 (47336463770565) false).map Grid.toRows)
def box27919_10_gram19_left : Option (Grid 12) := box27919_10_gram19_leftRows.map Grid.ofRows
theorem box27919_10_gram19_left_eq : splitChild? row27919Orientation.signs box27919_10_gram19_run0 0 0 3 7 (47336463770565) false = box27919_10_gram19_left := by decide +kernel

def box27919_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram19_run0 0 0 3 7 (47336463770565) true).map Grid.toRows)
def box27919_10_gram19_right : Option (Grid 12) := box27919_10_gram19_rightRows.map Grid.ofRows
theorem box27919_10_gram19_right_eq : splitChild? row27919Orientation.signs box27919_10_gram19_run0 0 0 3 7 (47336463770565) true = box27919_10_gram19_right := by decide +kernel

def box27919_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram19_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
def box27919_10_gram49_run0 : Option (Grid 12) := box27919_10_gram49_run0Rows.map Grid.ofRows
theorem box27919_10_gram49_run0_eq : (box27919_10_gram19_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_10_gram49_run0 := by decide +kernel

theorem box27919_10_gram49_run : box27919_10_gram19_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_10_gram49_run0 :=
  box27919_10_gram49_run0_eq

def box27919_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram49_run0 0 0 1 7 (-92325316922573) false).map Grid.toRows)
def box27919_10_gram49_left : Option (Grid 12) := box27919_10_gram49_leftRows.map Grid.ofRows
theorem box27919_10_gram49_left_eq : splitChild? row27919Orientation.signs box27919_10_gram49_run0 0 0 1 7 (-92325316922573) false = box27919_10_gram49_left := by decide +kernel

def box27919_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram49_run0 0 0 1 7 (-92325316922573) true).map Grid.toRows)
def box27919_10_gram49_right : Option (Grid 12) := box27919_10_gram49_rightRows.map Grid.ofRows
theorem box27919_10_gram49_right_eq : splitChild? row27919Orientation.signs box27919_10_gram49_run0 0 0 1 7 (-92325316922573) true = box27919_10_gram49_right := by decide +kernel

theorem box27919_10_gram99_run : box27919_10_gram17_right.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram17_right :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram17_right

def box27919_10_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram17_right 0 0 1 7 (-69685450903132) false).map Grid.toRows)
def box27919_10_gram99_left : Option (Grid 12) := box27919_10_gram99_leftRows.map Grid.ofRows
theorem box27919_10_gram99_left_eq : splitChild? row27919Orientation.signs box27919_10_gram17_right 0 0 1 7 (-69685450903132) false = box27919_10_gram99_left := by decide +kernel

def box27919_10_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram17_right 0 0 1 7 (-69685450903132) true).map Grid.toRows)
def box27919_10_gram99_right : Option (Grid 12) := box27919_10_gram99_rightRows.map Grid.ofRows
theorem box27919_10_gram99_right_eq : splitChild? row27919Orientation.signs box27919_10_gram17_right 0 0 1 7 (-69685450903132) true = box27919_10_gram99_right := by decide +kernel

def box27919_10_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_10_gram99_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_10_gram100_run0 : Option (Grid 12) := box27919_10_gram100_run0Rows.map Grid.ofRows
theorem box27919_10_gram100_run0_eq : (box27919_10_gram99_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_10_gram100_run0 := by decide +kernel

theorem box27919_10_gram100_run : box27919_10_gram99_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_10_gram100_run0 :=
  box27919_10_gram100_run0_eq

def box27919_10_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram100_run0 0 0 3 7 (93197953583196) false).map Grid.toRows)
def box27919_10_gram100_left : Option (Grid 12) := box27919_10_gram100_leftRows.map Grid.ofRows
theorem box27919_10_gram100_left_eq : splitChild? row27919Orientation.signs box27919_10_gram100_run0 0 0 3 7 (93197953583196) false = box27919_10_gram100_left := by decide +kernel

def box27919_10_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram100_run0 0 0 3 7 (93197953583196) true).map Grid.toRows)
def box27919_10_gram100_right : Option (Grid 12) := box27919_10_gram100_rightRows.map Grid.ofRows
theorem box27919_10_gram100_right_eq : splitChild? row27919Orientation.signs box27919_10_gram100_run0 0 0 3 7 (93197953583196) true = box27919_10_gram100_right := by decide +kernel

theorem box27919_10_gram101_run : box27919_10_gram100_left.bind (run row27919Orientation.signs 0 0x0) = box27919_10_gram100_left :=
  run_from_zero row27919Orientation.signs 0 box27919_10_gram100_left

def box27919_10_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram100_left 0 0 1 7 (-92325316922573) false).map Grid.toRows)
def box27919_10_gram101_left : Option (Grid 12) := box27919_10_gram101_leftRows.map Grid.ofRows
theorem box27919_10_gram101_left_eq : splitChild? row27919Orientation.signs box27919_10_gram100_left 0 0 1 7 (-92325316922573) false = box27919_10_gram101_left := by decide +kernel

def box27919_10_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_10_gram100_left 0 0 1 7 (-92325316922573) true).map Grid.toRows)
def box27919_10_gram101_right : Option (Grid 12) := box27919_10_gram101_rightRows.map Grid.ofRows
theorem box27919_10_gram101_right_eq : splitChild? row27919Orientation.signs box27919_10_gram100_left 0 0 1 7 (-92325316922573) true = box27919_10_gram101_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
