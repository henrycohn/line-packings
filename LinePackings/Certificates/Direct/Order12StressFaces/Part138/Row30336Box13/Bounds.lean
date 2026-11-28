module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30336_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30336_13_start : Option (Grid 12) := box30336_13_startRows.map Grid.ofRows
theorem box30336_13_start_eq : (some (angleStart row30336Pattern row30336Cuts (208590549928640, 208959985835573))) = box30336_13_start := by decide +kernel

def box30336_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_start.bind (run row30336Orientation.signs 3 0x91b482a37263))).map Grid.toRows)
def box30336_13_gram0_run0 : Option (Grid 12) := box30336_13_gram0_run0Rows.map Grid.ofRows
theorem box30336_13_gram0_run0_eq : (box30336_13_start.bind (run row30336Orientation.signs 3 0x91b482a37263)) = box30336_13_gram0_run0 := by decide +kernel

theorem box30336_13_gram0_run : box30336_13_start.bind (run row30336Orientation.signs 3 0x91b482a37263) = box30336_13_gram0_run0 :=
  box30336_13_gram0_run0_eq

def box30336_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram0_run0 0 0 4 7 (-115210183657350) false).map Grid.toRows)
def box30336_13_gram0_left : Option (Grid 12) := box30336_13_gram0_leftRows.map Grid.ofRows
theorem box30336_13_gram0_left_eq : splitChild? row30336Orientation.signs box30336_13_gram0_run0 0 0 4 7 (-115210183657350) false = box30336_13_gram0_left := by decide +kernel

def box30336_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram0_run0 0 0 4 7 (-115210183657350) true).map Grid.toRows)
def box30336_13_gram0_right : Option (Grid 12) := box30336_13_gram0_rightRows.map Grid.ofRows
theorem box30336_13_gram0_right_eq : splitChild? row30336Orientation.signs box30336_13_gram0_run0 0 0 4 7 (-115210183657350) true = box30336_13_gram0_right := by decide +kernel

def box30336_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram0_right.bind (run row30336Orientation.signs 1 0xa974))).map Grid.toRows)
def box30336_13_gram6_run0 : Option (Grid 12) := box30336_13_gram6_run0Rows.map Grid.ofRows
theorem box30336_13_gram6_run0_eq : (box30336_13_gram0_right.bind (run row30336Orientation.signs 1 0xa974)) = box30336_13_gram6_run0 := by decide +kernel

theorem box30336_13_gram6_run : box30336_13_gram0_right.bind (run row30336Orientation.signs 1 0xa974) = box30336_13_gram6_run0 :=
  box30336_13_gram6_run0_eq

def box30336_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram6_run0 0 0 7 8 (115210183657349) false).map Grid.toRows)
def box30336_13_gram6_left : Option (Grid 12) := box30336_13_gram6_leftRows.map Grid.ofRows
theorem box30336_13_gram6_left_eq : splitChild? row30336Orientation.signs box30336_13_gram6_run0 0 0 7 8 (115210183657349) false = box30336_13_gram6_left := by decide +kernel

def box30336_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram6_run0 0 0 7 8 (115210183657349) true).map Grid.toRows)
def box30336_13_gram6_right : Option (Grid 12) := box30336_13_gram6_rightRows.map Grid.ofRows
theorem box30336_13_gram6_right_eq : splitChild? row30336Orientation.signs box30336_13_gram6_run0 0 0 7 8 (115210183657349) true = box30336_13_gram6_right := by decide +kernel

theorem box30336_13_gram7_run : box30336_13_gram6_left.bind (run row30336Orientation.signs 0 0x0) = box30336_13_gram6_left :=
  run_from_zero row30336Orientation.signs 0 box30336_13_gram6_left

def box30336_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram6_left 0 0 4 7 (-71446237879839) false).map Grid.toRows)
def box30336_13_gram7_left : Option (Grid 12) := box30336_13_gram7_leftRows.map Grid.ofRows
theorem box30336_13_gram7_left_eq : splitChild? row30336Orientation.signs box30336_13_gram6_left 0 0 4 7 (-71446237879839) false = box30336_13_gram7_left := by decide +kernel

def box30336_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram6_left 0 0 4 7 (-71446237879839) true).map Grid.toRows)
def box30336_13_gram7_right : Option (Grid 12) := box30336_13_gram7_rightRows.map Grid.ofRows
theorem box30336_13_gram7_right_eq : splitChild? row30336Orientation.signs box30336_13_gram6_left 0 0 4 7 (-71446237879839) true = box30336_13_gram7_right := by decide +kernel

def box30336_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b471a4))).map Grid.toRows)
def box30336_13_gram8_run0 : Option (Grid 12) := box30336_13_gram8_run0Rows.map Grid.ofRows
theorem box30336_13_gram8_run0_eq : (box30336_13_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b471a4)) = box30336_13_gram8_run0 := by decide +kernel

theorem box30336_13_gram8_run : box30336_13_gram7_left.bind (run row30336Orientation.signs 5 0xa19771a4a19771b471a4) = box30336_13_gram8_run0 :=
  box30336_13_gram8_run0_eq

def box30336_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram8_run0 0 0 7 8 (71446237879838) false).map Grid.toRows)
def box30336_13_gram8_left : Option (Grid 12) := box30336_13_gram8_leftRows.map Grid.ofRows
theorem box30336_13_gram8_left_eq : splitChild? row30336Orientation.signs box30336_13_gram8_run0 0 0 7 8 (71446237879838) false = box30336_13_gram8_left := by decide +kernel

def box30336_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram8_run0 0 0 7 8 (71446237879838) true).map Grid.toRows)
def box30336_13_gram8_right : Option (Grid 12) := box30336_13_gram8_rightRows.map Grid.ofRows
theorem box30336_13_gram8_right_eq : splitChild? row30336Orientation.signs box30336_13_gram8_run0 0 0 7 8 (71446237879838) true = box30336_13_gram8_right := by decide +kernel

def box30336_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
def box30336_13_gram10_run0 : Option (Grid 12) := box30336_13_gram10_run0Rows.map Grid.ofRows
theorem box30336_13_gram10_run0_eq : (box30336_13_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_13_gram10_run0 := by decide +kernel

theorem box30336_13_gram10_run : box30336_13_gram8_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_13_gram10_run0 :=
  box30336_13_gram10_run0_eq

def box30336_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram10_run0 0 0 4 7 (-93328210768595) false).map Grid.toRows)
def box30336_13_gram10_left : Option (Grid 12) := box30336_13_gram10_leftRows.map Grid.ofRows
theorem box30336_13_gram10_left_eq : splitChild? row30336Orientation.signs box30336_13_gram10_run0 0 0 4 7 (-93328210768595) false = box30336_13_gram10_left := by decide +kernel

def box30336_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram10_run0 0 0 4 7 (-93328210768595) true).map Grid.toRows)
def box30336_13_gram10_right : Option (Grid 12) := box30336_13_gram10_rightRows.map Grid.ofRows
theorem box30336_13_gram10_right_eq : splitChild? row30336Orientation.signs box30336_13_gram10_run0 0 0 4 7 (-93328210768595) true = box30336_13_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
