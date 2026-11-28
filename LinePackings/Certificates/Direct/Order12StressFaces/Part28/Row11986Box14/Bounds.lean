module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box11986_14_start : Option (Grid 12) := box11986_14_startRows.map Grid.ofRows
theorem box11986_14_start_eq : (some (angleStart row11986Pattern row11986Cuts (208959985835573, 209329421742506))) = box11986_14_start := by decide +kernel

def box11986_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_start.bind (run row11986Orientation.signs 9 0x21305187a385a08551737053b07240313270))).map Grid.toRows)
def box11986_14_gram0_run0 : Option (Grid 12) := box11986_14_gram0_run0Rows.map Grid.ofRows
theorem box11986_14_gram0_run0_eq : (box11986_14_start.bind (run row11986Orientation.signs 9 0x21305187a385a08551737053b07240313270)) = box11986_14_gram0_run0 := by decide +kernel

theorem box11986_14_gram0_run : box11986_14_start.bind (run row11986Orientation.signs 9 0x21305187a385a08551737053b07240313270) = box11986_14_gram0_run0 :=
  box11986_14_gram0_run0_eq

def box11986_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram0_run0 0 0 0 10 (67378316482951) false).map Grid.toRows)
def box11986_14_gram0_left : Option (Grid 12) := box11986_14_gram0_leftRows.map Grid.ofRows
theorem box11986_14_gram0_left_eq : splitChild? row11986Orientation.signs box11986_14_gram0_run0 0 0 0 10 (67378316482951) false = box11986_14_gram0_left := by decide +kernel

def box11986_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram0_run0 0 0 0 10 (67378316482951) true).map Grid.toRows)
def box11986_14_gram0_right : Option (Grid 12) := box11986_14_gram0_rightRows.map Grid.ofRows
theorem box11986_14_gram0_right_eq : splitChild? row11986Orientation.signs box11986_14_gram0_run0 0 0 0 10 (67378316482951) true = box11986_14_gram0_right := by decide +kernel

theorem box11986_14_gram16_run : box11986_14_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_14_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_14_gram0_right

def box11986_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram0_right 0 0 0 5 (102645823534564) false).map Grid.toRows)
def box11986_14_gram16_left : Option (Grid 12) := box11986_14_gram16_leftRows.map Grid.ofRows
theorem box11986_14_gram16_left_eq : splitChild? row11986Orientation.signs box11986_14_gram0_right 0 0 0 5 (102645823534564) false = box11986_14_gram16_left := by decide +kernel

def box11986_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram0_right 0 0 0 5 (102645823534564) true).map Grid.toRows)
def box11986_14_gram16_right : Option (Grid 12) := box11986_14_gram16_rightRows.map Grid.ofRows
theorem box11986_14_gram16_right_eq : splitChild? row11986Orientation.signs box11986_14_gram0_right 0 0 0 5 (102645823534564) true = box11986_14_gram16_right := by decide +kernel

def box11986_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram16_right.bind (run row11986Orientation.signs 2 0x81707053))).map Grid.toRows)
def box11986_14_gram30_run0 : Option (Grid 12) := box11986_14_gram30_run0Rows.map Grid.ofRows
theorem box11986_14_gram30_run0_eq : (box11986_14_gram16_right.bind (run row11986Orientation.signs 2 0x81707053)) = box11986_14_gram30_run0 := by decide +kernel

theorem box11986_14_gram30_run : box11986_14_gram16_right.bind (run row11986Orientation.signs 2 0x81707053) = box11986_14_gram30_run0 :=
  box11986_14_gram30_run0_eq

def box11986_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram30_run0 0 0 0 10 (138353869112728) false).map Grid.toRows)
def box11986_14_gram30_left : Option (Grid 12) := box11986_14_gram30_leftRows.map Grid.ofRows
theorem box11986_14_gram30_left_eq : splitChild? row11986Orientation.signs box11986_14_gram30_run0 0 0 0 10 (138353869112728) false = box11986_14_gram30_left := by decide +kernel

def box11986_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram30_run0 0 0 0 10 (138353869112728) true).map Grid.toRows)
def box11986_14_gram30_right : Option (Grid 12) := box11986_14_gram30_rightRows.map Grid.ofRows
theorem box11986_14_gram30_right_eq : splitChild? row11986Orientation.signs box11986_14_gram30_run0 0 0 0 10 (138353869112728) true = box11986_14_gram30_right := by decide +kernel

theorem box11986_14_gram31_run : box11986_14_gram30_left.bind (run row11986Orientation.signs 0 0x0) = box11986_14_gram30_left :=
  run_from_zero row11986Orientation.signs 0 box11986_14_gram30_left

def box11986_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram30_left 0 0 0 10 (102866092797839) false).map Grid.toRows)
def box11986_14_gram31_left : Option (Grid 12) := box11986_14_gram31_leftRows.map Grid.ofRows
theorem box11986_14_gram31_left_eq : splitChild? row11986Orientation.signs box11986_14_gram30_left 0 0 0 10 (102866092797839) false = box11986_14_gram31_left := by decide +kernel

def box11986_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram30_left 0 0 0 10 (102866092797839) true).map Grid.toRows)
def box11986_14_gram31_right : Option (Grid 12) := box11986_14_gram31_rightRows.map Grid.ofRows
theorem box11986_14_gram31_right_eq : splitChild? row11986Orientation.signs box11986_14_gram30_left 0 0 0 10 (102866092797839) true = box11986_14_gram31_right := by decide +kernel

def box11986_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_14_gram31_right.bind (run row11986Orientation.signs 2 0xa130a310))).map Grid.toRows)
def box11986_14_gram41_run0 : Option (Grid 12) := box11986_14_gram41_run0Rows.map Grid.ofRows
theorem box11986_14_gram41_run0_eq : (box11986_14_gram31_right.bind (run row11986Orientation.signs 2 0xa130a310)) = box11986_14_gram41_run0 := by decide +kernel

theorem box11986_14_gram41_run : box11986_14_gram31_right.bind (run row11986Orientation.signs 2 0xa130a310) = box11986_14_gram41_run0 :=
  box11986_14_gram41_run0_eq

def box11986_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram41_run0 0 0 0 5 (133861382835939) false).map Grid.toRows)
def box11986_14_gram41_left : Option (Grid 12) := box11986_14_gram41_leftRows.map Grid.ofRows
theorem box11986_14_gram41_left_eq : splitChild? row11986Orientation.signs box11986_14_gram41_run0 0 0 0 5 (133861382835939) false = box11986_14_gram41_left := by decide +kernel

def box11986_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram41_run0 0 0 0 5 (133861382835939) true).map Grid.toRows)
def box11986_14_gram41_right : Option (Grid 12) := box11986_14_gram41_rightRows.map Grid.ofRows
theorem box11986_14_gram41_right_eq : splitChild? row11986Orientation.signs box11986_14_gram41_run0 0 0 0 5 (133861382835939) true = box11986_14_gram41_right := by decide +kernel

theorem box11986_14_gram42_run : box11986_14_gram41_left.bind (run row11986Orientation.signs 0 0x0) = box11986_14_gram41_left :=
  run_from_zero row11986Orientation.signs 0 box11986_14_gram41_left

def box11986_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram41_left 0 0 0 10 (120609980955283) false).map Grid.toRows)
def box11986_14_gram42_left : Option (Grid 12) := box11986_14_gram42_leftRows.map Grid.ofRows
theorem box11986_14_gram42_left_eq : splitChild? row11986Orientation.signs box11986_14_gram41_left 0 0 0 10 (120609980955283) false = box11986_14_gram42_left := by decide +kernel

def box11986_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_14_gram41_left 0 0 0 10 (120609980955283) true).map Grid.toRows)
def box11986_14_gram42_right : Option (Grid 12) := box11986_14_gram42_rightRows.map Grid.ofRows
theorem box11986_14_gram42_right_eq : splitChild? row11986Orientation.signs box11986_14_gram41_left 0 0 0 10 (120609980955283) true = box11986_14_gram42_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
