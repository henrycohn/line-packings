module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27696Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27696 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27696_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27696Pattern row27696Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27696_10_start : Option (Grid 12) := box27696_10_startRows.map Grid.ofRows
theorem box27696_10_start_eq : (some (angleStart row27696Pattern row27696Cuts (207851678114774, 208221114021707))) = box27696_10_start := by decide +kernel

def box27696_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_start.bind (run row27696Orientation.signs 4 0x7395618485638531))).map Grid.toRows)
def box27696_10_gram0_run0 : Option (Grid 12) := box27696_10_gram0_run0Rows.map Grid.ofRows
theorem box27696_10_gram0_run0_eq : (box27696_10_start.bind (run row27696Orientation.signs 4 0x7395618485638531)) = box27696_10_gram0_run0 := by decide +kernel

theorem box27696_10_gram0_run : box27696_10_start.bind (run row27696Orientation.signs 4 0x7395618485638531) = box27696_10_gram0_run0 :=
  box27696_10_gram0_run0_eq

def box27696_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram0_run0 0 0 7 11 (-110941069327914) false).map Grid.toRows)
def box27696_10_gram0_left : Option (Grid 12) := box27696_10_gram0_leftRows.map Grid.ofRows
theorem box27696_10_gram0_left_eq : splitChild? row27696Orientation.signs box27696_10_gram0_run0 0 0 7 11 (-110941069327914) false = box27696_10_gram0_left := by decide +kernel

def box27696_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram0_run0 0 0 7 11 (-110941069327914) true).map Grid.toRows)
def box27696_10_gram0_right : Option (Grid 12) := box27696_10_gram0_rightRows.map Grid.ofRows
theorem box27696_10_gram0_right_eq : splitChild? row27696Orientation.signs box27696_10_gram0_run0 0 0 7 11 (-110941069327914) true = box27696_10_gram0_right := by decide +kernel

theorem box27696_10_gram4_run : box27696_10_gram0_right.bind (run row27696Orientation.signs 0 0x0) = box27696_10_gram0_right :=
  run_from_zero row27696Orientation.signs 0 box27696_10_gram0_right

def box27696_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram0_right 0 0 6 7 (97617380831736) false).map Grid.toRows)
def box27696_10_gram4_left : Option (Grid 12) := box27696_10_gram4_leftRows.map Grid.ofRows
theorem box27696_10_gram4_left_eq : splitChild? row27696Orientation.signs box27696_10_gram0_right 0 0 6 7 (97617380831736) false = box27696_10_gram4_left := by decide +kernel

def box27696_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram0_right 0 0 6 7 (97617380831736) true).map Grid.toRows)
def box27696_10_gram4_right : Option (Grid 12) := box27696_10_gram4_rightRows.map Grid.ofRows
theorem box27696_10_gram4_right_eq : splitChild? row27696Orientation.signs box27696_10_gram0_right 0 0 6 7 (97617380831736) true = box27696_10_gram4_right := by decide +kernel

def box27696_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram4_left.bind (run row27696Orientation.signs 1 0x7386))).map Grid.toRows)
def box27696_10_gram5_run0 : Option (Grid 12) := box27696_10_gram5_run0Rows.map Grid.ofRows
theorem box27696_10_gram5_run0_eq : (box27696_10_gram4_left.bind (run row27696Orientation.signs 1 0x7386)) = box27696_10_gram5_run0 := by decide +kernel

theorem box27696_10_gram5_run : box27696_10_gram4_left.bind (run row27696Orientation.signs 1 0x7386) = box27696_10_gram5_run0 :=
  box27696_10_gram5_run0_eq

def box27696_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram5_run0 0 0 7 11 (-68218519866506) false).map Grid.toRows)
def box27696_10_gram5_left : Option (Grid 12) := box27696_10_gram5_leftRows.map Grid.ofRows
theorem box27696_10_gram5_left_eq : splitChild? row27696Orientation.signs box27696_10_gram5_run0 0 0 7 11 (-68218519866506) false = box27696_10_gram5_left := by decide +kernel

def box27696_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram5_run0 0 0 7 11 (-68218519866506) true).map Grid.toRows)
def box27696_10_gram5_right : Option (Grid 12) := box27696_10_gram5_rightRows.map Grid.ofRows
theorem box27696_10_gram5_right_eq : splitChild? row27696Orientation.signs box27696_10_gram5_run0 0 0 7 11 (-68218519866506) true = box27696_10_gram5_right := by decide +kernel

def box27696_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27696_10_gram5_left.bind (run row27696Orientation.signs 2 0xa8b7b397))).map Grid.toRows)
def box27696_10_gram6_run0 : Option (Grid 12) := box27696_10_gram6_run0Rows.map Grid.ofRows
theorem box27696_10_gram6_run0_eq : (box27696_10_gram5_left.bind (run row27696Orientation.signs 2 0xa8b7b397)) = box27696_10_gram6_run0 := by decide +kernel

theorem box27696_10_gram6_run : box27696_10_gram5_left.bind (run row27696Orientation.signs 2 0xa8b7b397) = box27696_10_gram6_run0 :=
  box27696_10_gram6_run0_eq

def box27696_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram6_run0 0 0 6 7 (61556675618417) false).map Grid.toRows)
def box27696_10_gram6_left : Option (Grid 12) := box27696_10_gram6_leftRows.map Grid.ofRows
theorem box27696_10_gram6_left_eq : splitChild? row27696Orientation.signs box27696_10_gram6_run0 0 0 6 7 (61556675618417) false = box27696_10_gram6_left := by decide +kernel

def box27696_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27696Orientation.signs box27696_10_gram6_run0 0 0 6 7 (61556675618417) true).map Grid.toRows)
def box27696_10_gram6_right : Option (Grid 12) := box27696_10_gram6_rightRows.map Grid.ofRows
theorem box27696_10_gram6_right_eq : splitChild? row27696Orientation.signs box27696_10_gram6_run0 0 0 6 7 (61556675618417) true = box27696_10_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
