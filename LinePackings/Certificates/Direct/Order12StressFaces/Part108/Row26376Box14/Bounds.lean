module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26376 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26376_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26376Pattern row26376Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box26376_14_start : Option (Grid 12) := box26376_14_startRows.map Grid.ofRows
theorem box26376_14_start_eq : (some (angleStart row26376Pattern row26376Cuts (208959985835573, 209329421742506))) = box26376_14_start := by decide +kernel

def box26376_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_start.bind (run row26376Orientation.signs 3 0x2160b3959043))).map Grid.toRows)
def box26376_14_gram0_run0 : Option (Grid 12) := box26376_14_gram0_run0Rows.map Grid.ofRows
theorem box26376_14_gram0_run0_eq : (box26376_14_start.bind (run row26376Orientation.signs 3 0x2160b3959043)) = box26376_14_gram0_run0 := by decide +kernel

theorem box26376_14_gram0_run : box26376_14_start.bind (run row26376Orientation.signs 3 0x2160b3959043) = box26376_14_gram0_run0 :=
  box26376_14_gram0_run0_eq

def box26376_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram0_run0 0 0 3 11 (-104314338025382) false).map Grid.toRows)
def box26376_14_gram0_left : Option (Grid 12) := box26376_14_gram0_leftRows.map Grid.ofRows
theorem box26376_14_gram0_left_eq : splitChild? row26376Orientation.signs box26376_14_gram0_run0 0 0 3 11 (-104314338025382) false = box26376_14_gram0_left := by decide +kernel

def box26376_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram0_run0 0 0 3 11 (-104314338025382) true).map Grid.toRows)
def box26376_14_gram0_right : Option (Grid 12) := box26376_14_gram0_rightRows.map Grid.ofRows
theorem box26376_14_gram0_right_eq : splitChild? row26376Orientation.signs box26376_14_gram0_run0 0 0 3 11 (-104314338025382) true = box26376_14_gram0_right := by decide +kernel

theorem box26376_14_gram4_run : box26376_14_gram0_right.bind (run row26376Orientation.signs 0 0x0) = box26376_14_gram0_right :=
  run_from_zero row26376Orientation.signs 0 box26376_14_gram0_right

def box26376_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram0_right 0 0 1 11 (88108504872408) false).map Grid.toRows)
def box26376_14_gram4_left : Option (Grid 12) := box26376_14_gram4_leftRows.map Grid.ofRows
theorem box26376_14_gram4_left_eq : splitChild? row26376Orientation.signs box26376_14_gram0_right 0 0 1 11 (88108504872408) false = box26376_14_gram4_left := by decide +kernel

def box26376_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram0_right 0 0 1 11 (88108504872408) true).map Grid.toRows)
def box26376_14_gram4_right : Option (Grid 12) := box26376_14_gram4_rightRows.map Grid.ofRows
theorem box26376_14_gram4_right_eq : splitChild? row26376Orientation.signs box26376_14_gram0_right 0 0 1 11 (88108504872408) true = box26376_14_gram4_right := by decide +kernel

def box26376_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_14_gram4_right.bind (run row26376Orientation.signs 4 0xb165ba81b261b041))).map Grid.toRows)
def box26376_14_gram20_run0 : Option (Grid 12) := box26376_14_gram20_run0Rows.map Grid.ofRows
theorem box26376_14_gram20_run0_eq : (box26376_14_gram4_right.bind (run row26376Orientation.signs 4 0xb165ba81b261b041)) = box26376_14_gram20_run0 := by decide +kernel

theorem box26376_14_gram20_run : box26376_14_gram4_right.bind (run row26376Orientation.signs 4 0xb165ba81b261b041) = box26376_14_gram20_run0 :=
  box26376_14_gram20_run0_eq

def box26376_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram20_run0 0 0 3 11 (-66546350142046) false).map Grid.toRows)
def box26376_14_gram20_left : Option (Grid 12) := box26376_14_gram20_leftRows.map Grid.ofRows
theorem box26376_14_gram20_left_eq : splitChild? row26376Orientation.signs box26376_14_gram20_run0 0 0 3 11 (-66546350142046) false = box26376_14_gram20_left := by decide +kernel

def box26376_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram20_run0 0 0 3 11 (-66546350142046) true).map Grid.toRows)
def box26376_14_gram20_right : Option (Grid 12) := box26376_14_gram20_rightRows.map Grid.ofRows
theorem box26376_14_gram20_right_eq : splitChild? row26376Orientation.signs box26376_14_gram20_run0 0 0 3 11 (-66546350142046) true = box26376_14_gram20_right := by decide +kernel

theorem box26376_14_gram30_run : box26376_14_gram20_right.bind (run row26376Orientation.signs 0 0x0) = box26376_14_gram20_right :=
  run_from_zero row26376Orientation.signs 0 box26376_14_gram20_right

def box26376_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram20_right 0 0 1 11 (112713152112521) false).map Grid.toRows)
def box26376_14_gram30_left : Option (Grid 12) := box26376_14_gram30_leftRows.map Grid.ofRows
theorem box26376_14_gram30_left_eq : splitChild? row26376Orientation.signs box26376_14_gram20_right 0 0 1 11 (112713152112521) false = box26376_14_gram30_left := by decide +kernel

def box26376_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_14_gram20_right 0 0 1 11 (112713152112521) true).map Grid.toRows)
def box26376_14_gram30_right : Option (Grid 12) := box26376_14_gram30_rightRows.map Grid.ofRows
theorem box26376_14_gram30_right_eq : splitChild? row26376Orientation.signs box26376_14_gram20_right 0 0 1 11 (112713152112521) true = box26376_14_gram30_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
