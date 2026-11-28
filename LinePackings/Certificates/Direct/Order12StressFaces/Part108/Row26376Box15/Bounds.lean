module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26376_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box26376_15_start : Option (Grid 12) := box26376_15_startRows.map Grid.ofRows
theorem box26376_15_start_eq : (some (angleStart row26376Pattern row26376Cuts (209329421742506, 209698857649439))) = box26376_15_start := by decide +kernel

def box26376_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_start.bind (run row26376Orientation.signs 4 0x2160b3959043b061))).map Grid.toRows)
def box26376_15_gram0_run0 : Option (Grid 12) := box26376_15_gram0_run0Rows.map Grid.ofRows
theorem box26376_15_gram0_run0_eq : (box26376_15_start.bind (run row26376Orientation.signs 4 0x2160b3959043b061)) = box26376_15_gram0_run0 := by decide +kernel

theorem box26376_15_gram0_run : box26376_15_start.bind (run row26376Orientation.signs 4 0x2160b3959043b061) = box26376_15_gram0_run0 :=
  box26376_15_gram0_run0_eq

def box26376_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram0_run0 0 0 3 11 (-104378767073559) false).map Grid.toRows)
def box26376_15_gram0_left : Option (Grid 12) := box26376_15_gram0_leftRows.map Grid.ofRows
theorem box26376_15_gram0_left_eq : splitChild? row26376Orientation.signs box26376_15_gram0_run0 0 0 3 11 (-104378767073559) false = box26376_15_gram0_left := by decide +kernel

def box26376_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram0_run0 0 0 3 11 (-104378767073559) true).map Grid.toRows)
def box26376_15_gram0_right : Option (Grid 12) := box26376_15_gram0_rightRows.map Grid.ofRows
theorem box26376_15_gram0_right_eq : splitChild? row26376Orientation.signs box26376_15_gram0_run0 0 0 3 11 (-104378767073559) true = box26376_15_gram0_right := by decide +kernel

theorem box26376_15_gram4_run : box26376_15_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram0_right

def box26376_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram0_right 0 0 1 11 (88603992373895) false).map Grid.toRows)
def box26376_15_gram4_left : Option (Grid 12) := box26376_15_gram4_leftRows.map Grid.ofRows
theorem box26376_15_gram4_left_eq : splitChild? row26376Orientation.signs box26376_15_gram0_right 0 0 1 11 (88603992373895) false = box26376_15_gram4_left := by decide +kernel

def box26376_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram0_right 0 0 1 11 (88603992373895) true).map Grid.toRows)
def box26376_15_gram4_right : Option (Grid 12) := box26376_15_gram4_rightRows.map Grid.ofRows
theorem box26376_15_gram4_right_eq : splitChild? row26376Orientation.signs box26376_15_gram0_right 0 0 1 11 (88603992373895) true = box26376_15_gram4_right := by decide +kernel

def box26376_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_15_gram4_right.bind (run row26376Orientation.signs 5 0x91b5b165ba81b261b041))).map Grid.toRows)
def box26376_15_gram22_run0 : Option (Grid 12) := box26376_15_gram22_run0Rows.map Grid.ofRows
theorem box26376_15_gram22_run0_eq : (box26376_15_gram4_right.bind (run row26376Orientation.signs 5 0x91b5b165ba81b261b041)) = box26376_15_gram22_run0 := by decide +kernel

theorem box26376_15_gram22_run : box26376_15_gram4_right.bind (run row26376Orientation.signs 5 0x91b5b165ba81b261b041) = box26376_15_gram22_run0 :=
  box26376_15_gram22_run0_eq

def box26376_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram22_run0 0 0 3 11 (-67127569513581) false).map Grid.toRows)
def box26376_15_gram22_left : Option (Grid 12) := box26376_15_gram22_leftRows.map Grid.ofRows
theorem box26376_15_gram22_left_eq : splitChild? row26376Orientation.signs box26376_15_gram22_run0 0 0 3 11 (-67127569513581) false = box26376_15_gram22_left := by decide +kernel

def box26376_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram22_run0 0 0 3 11 (-67127569513581) true).map Grid.toRows)
def box26376_15_gram22_right : Option (Grid 12) := box26376_15_gram22_rightRows.map Grid.ofRows
theorem box26376_15_gram22_right_eq : splitChild? row26376Orientation.signs box26376_15_gram22_run0 0 0 3 11 (-67127569513581) true = box26376_15_gram22_right := by decide +kernel

theorem box26376_15_gram32_run : box26376_15_gram22_right.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram22_right :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram22_right

def box26376_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram22_right 0 0 1 11 (112804524767059) false).map Grid.toRows)
def box26376_15_gram32_left : Option (Grid 12) := box26376_15_gram32_leftRows.map Grid.ofRows
theorem box26376_15_gram32_left_eq : splitChild? row26376Orientation.signs box26376_15_gram22_right 0 0 1 11 (112804524767059) false = box26376_15_gram32_left := by decide +kernel

def box26376_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram22_right 0 0 1 11 (112804524767059) true).map Grid.toRows)
def box26376_15_gram32_right : Option (Grid 12) := box26376_15_gram32_rightRows.map Grid.ofRows
theorem box26376_15_gram32_right_eq : splitChild? row26376Orientation.signs box26376_15_gram22_right 0 0 1 11 (112804524767059) true = box26376_15_gram32_right := by decide +kernel

theorem box26376_15_gram33_run : box26376_15_gram32_left.bind (run row26376Orientation.signs 0 0x0) = box26376_15_gram32_left :=
  run_from_zero row26376Orientation.signs 0 box26376_15_gram32_left

def box26376_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram32_left 0 0 3 11 (-48501970733592) false).map Grid.toRows)
def box26376_15_gram33_left : Option (Grid 12) := box26376_15_gram33_leftRows.map Grid.ofRows
theorem box26376_15_gram33_left_eq : splitChild? row26376Orientation.signs box26376_15_gram32_left 0 0 3 11 (-48501970733592) false = box26376_15_gram33_left := by decide +kernel

def box26376_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_15_gram32_left 0 0 3 11 (-48501970733592) true).map Grid.toRows)
def box26376_15_gram33_right : Option (Grid 12) := box26376_15_gram33_rightRows.map Grid.ofRows
theorem box26376_15_gram33_right_eq : splitChild? row26376Orientation.signs box26376_15_gram32_left 0 0 3 11 (-48501970733592) true = box26376_15_gram33_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
