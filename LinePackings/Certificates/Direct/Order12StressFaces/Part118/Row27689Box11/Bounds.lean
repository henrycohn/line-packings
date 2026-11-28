module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27689_11_start : Option (Grid 12) := box27689_11_startRows.map Grid.ofRows
theorem box27689_11_start_eq : (some (angleStart row27689Pattern row27689Cuts (207851678114774, 208221114021707))) = box27689_11_start := by decide +kernel

def box27689_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_start.bind (run row27689Orientation.signs 5 0x97b476b2b27676b264b7))).map Grid.toRows)
def box27689_11_gram0_run0 : Option (Grid 12) := box27689_11_gram0_run0Rows.map Grid.ofRows
theorem box27689_11_gram0_run0_eq : (box27689_11_start.bind (run row27689Orientation.signs 5 0x97b476b2b27676b264b7)) = box27689_11_gram0_run0 := by decide +kernel

theorem box27689_11_gram0_run : box27689_11_start.bind (run row27689Orientation.signs 5 0x97b476b2b27676b264b7) = box27689_11_gram0_run0 :=
  box27689_11_gram0_run0_eq

def box27689_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram0_run0 0 0 1 7 (-115052523533645) false).map Grid.toRows)
def box27689_11_gram0_left : Option (Grid 12) := box27689_11_gram0_leftRows.map Grid.ofRows
theorem box27689_11_gram0_left_eq : splitChild? row27689Orientation.signs box27689_11_gram0_run0 0 0 1 7 (-115052523533645) false = box27689_11_gram0_left := by decide +kernel

def box27689_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram0_run0 0 0 1 7 (-115052523533645) true).map Grid.toRows)
def box27689_11_gram0_right : Option (Grid 12) := box27689_11_gram0_rightRows.map Grid.ofRows
theorem box27689_11_gram0_right_eq : splitChild? row27689Orientation.signs box27689_11_gram0_run0 0 0 1 7 (-115052523533645) true = box27689_11_gram0_right := by decide +kernel

theorem box27689_11_gram2_run : box27689_11_gram0_right.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram0_right :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram0_right

def box27689_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram0_right 0 0 3 7 (118922601472234) false).map Grid.toRows)
def box27689_11_gram2_left : Option (Grid 12) := box27689_11_gram2_leftRows.map Grid.ofRows
theorem box27689_11_gram2_left_eq : splitChild? row27689Orientation.signs box27689_11_gram0_right 0 0 3 7 (118922601472234) false = box27689_11_gram2_left := by decide +kernel

def box27689_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram0_right 0 0 3 7 (118922601472234) true).map Grid.toRows)
def box27689_11_gram2_right : Option (Grid 12) := box27689_11_gram2_rightRows.map Grid.ofRows
theorem box27689_11_gram2_right_eq : splitChild? row27689Orientation.signs box27689_11_gram0_right 0 0 3 7 (118922601472234) true = box27689_11_gram2_right := by decide +kernel

theorem box27689_11_gram3_run : box27689_11_gram2_left.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram2_left :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram2_left

def box27689_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram2_left 0 0 1 7 (-70274246969372) false).map Grid.toRows)
def box27689_11_gram3_left : Option (Grid 12) := box27689_11_gram3_leftRows.map Grid.ofRows
theorem box27689_11_gram3_left_eq : splitChild? row27689Orientation.signs box27689_11_gram2_left 0 0 1 7 (-70274246969372) false = box27689_11_gram3_left := by decide +kernel

def box27689_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram2_left 0 0 1 7 (-70274246969372) true).map Grid.toRows)
def box27689_11_gram3_right : Option (Grid 12) := box27689_11_gram3_rightRows.map Grid.ofRows
theorem box27689_11_gram3_right_eq : splitChild? row27689Orientation.signs box27689_11_gram2_left 0 0 1 7 (-70274246969372) true = box27689_11_gram3_right := by decide +kernel

def box27689_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram3_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
def box27689_11_gram4_run0 : Option (Grid 12) := box27689_11_gram4_run0Rows.map Grid.ofRows
theorem box27689_11_gram4_run0_eq : (box27689_11_gram3_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_11_gram4_run0 := by decide +kernel

theorem box27689_11_gram4_run : box27689_11_gram3_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_11_gram4_run0 :=
  box27689_11_gram4_run0_eq

def box27689_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram4_run0 0 0 3 7 (74273345197498) false).map Grid.toRows)
def box27689_11_gram4_left : Option (Grid 12) := box27689_11_gram4_leftRows.map Grid.ofRows
theorem box27689_11_gram4_left_eq : splitChild? row27689Orientation.signs box27689_11_gram4_run0 0 0 3 7 (74273345197498) false = box27689_11_gram4_left := by decide +kernel

def box27689_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram4_run0 0 0 3 7 (74273345197498) true).map Grid.toRows)
def box27689_11_gram4_right : Option (Grid 12) := box27689_11_gram4_rightRows.map Grid.ofRows
theorem box27689_11_gram4_right_eq : splitChild? row27689Orientation.signs box27689_11_gram4_run0 0 0 3 7 (74273345197498) true = box27689_11_gram4_right := by decide +kernel

theorem box27689_11_gram5_run : box27689_11_gram4_left.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram4_left :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram4_left

def box27689_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram4_left 0 0 1 7 (-92663385251509) false).map Grid.toRows)
def box27689_11_gram5_left : Option (Grid 12) := box27689_11_gram5_leftRows.map Grid.ofRows
theorem box27689_11_gram5_left_eq : splitChild? row27689Orientation.signs box27689_11_gram4_left 0 0 1 7 (-92663385251509) false = box27689_11_gram5_left := by decide +kernel

def box27689_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram4_left 0 0 1 7 (-92663385251509) true).map Grid.toRows)
def box27689_11_gram5_right : Option (Grid 12) := box27689_11_gram5_rightRows.map Grid.ofRows
theorem box27689_11_gram5_right_eq : splitChild? row27689Orientation.signs box27689_11_gram4_left 0 0 1 7 (-92663385251509) true = box27689_11_gram5_right := by decide +kernel

def box27689_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram3_right.bind (run row27689Orientation.signs 1 0x9174))).map Grid.toRows)
def box27689_11_gram39_run0 : Option (Grid 12) := box27689_11_gram39_run0Rows.map Grid.ofRows
theorem box27689_11_gram39_run0_eq : (box27689_11_gram3_right.bind (run row27689Orientation.signs 1 0x9174)) = box27689_11_gram39_run0 := by decide +kernel

theorem box27689_11_gram39_run : box27689_11_gram3_right.bind (run row27689Orientation.signs 1 0x9174) = box27689_11_gram39_run0 :=
  box27689_11_gram39_run0_eq

def box27689_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram39_run0 0 0 3 7 (74273345197498) false).map Grid.toRows)
def box27689_11_gram39_left : Option (Grid 12) := box27689_11_gram39_leftRows.map Grid.ofRows
theorem box27689_11_gram39_left_eq : splitChild? row27689Orientation.signs box27689_11_gram39_run0 0 0 3 7 (74273345197498) false = box27689_11_gram39_left := by decide +kernel

def box27689_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram39_run0 0 0 3 7 (74273345197498) true).map Grid.toRows)
def box27689_11_gram39_right : Option (Grid 12) := box27689_11_gram39_rightRows.map Grid.ofRows
theorem box27689_11_gram39_right_eq : splitChild? row27689Orientation.signs box27689_11_gram39_run0 0 0 3 7 (74273345197498) true = box27689_11_gram39_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
