module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12268 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12268_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12268Pattern row12268Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12268_13_start : Option (Grid 12) := box12268_13_startRows.map Grid.ofRows
theorem box12268_13_start_eq : (some (angleStart row12268Pattern row12268Cuts (208590549928640, 208959985835573))) = box12268_13_start := by decide +kernel

def box12268_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_13_start.bind (run row12268Orientation.signs 10 0x3210213032102130321082b5b2a5213074b98753))).map Grid.toRows)
def box12268_13_gram0_run0 : Option (Grid 12) := box12268_13_gram0_run0Rows.map Grid.ofRows
theorem box12268_13_gram0_run0_eq : (box12268_13_start.bind (run row12268Orientation.signs 10 0x3210213032102130321082b5b2a5213074b98753)) = box12268_13_gram0_run0 := by decide +kernel

theorem box12268_13_gram0_run : box12268_13_start.bind (run row12268Orientation.signs 10 0x3210213032102130321082b5b2a5213074b98753) = box12268_13_gram0_run0 :=
  box12268_13_gram0_run0_eq

def box12268_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram0_run0 0 0 6 8 (-115210183657350) false).map Grid.toRows)
def box12268_13_gram0_left : Option (Grid 12) := box12268_13_gram0_leftRows.map Grid.ofRows
theorem box12268_13_gram0_left_eq : splitChild? row12268Orientation.signs box12268_13_gram0_run0 0 0 6 8 (-115210183657350) false = box12268_13_gram0_left := by decide +kernel

def box12268_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram0_run0 0 0 6 8 (-115210183657350) true).map Grid.toRows)
def box12268_13_gram0_right : Option (Grid 12) := box12268_13_gram0_rightRows.map Grid.ofRows
theorem box12268_13_gram0_right_eq : splitChild? row12268Orientation.signs box12268_13_gram0_run0 0 0 6 8 (-115210183657350) true = box12268_13_gram0_right := by decide +kernel

theorem box12268_13_gram2_run : box12268_13_gram0_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram0_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram0_right

def box12268_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram0_right 0 0 6 11 (-115210183657350) false).map Grid.toRows)
def box12268_13_gram2_left : Option (Grid 12) := box12268_13_gram2_leftRows.map Grid.ofRows
theorem box12268_13_gram2_left_eq : splitChild? row12268Orientation.signs box12268_13_gram0_right 0 0 6 11 (-115210183657350) false = box12268_13_gram2_left := by decide +kernel

def box12268_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram0_right 0 0 6 11 (-115210183657350) true).map Grid.toRows)
def box12268_13_gram2_right : Option (Grid 12) := box12268_13_gram2_rightRows.map Grid.ofRows
theorem box12268_13_gram2_right_eq : splitChild? row12268Orientation.signs box12268_13_gram0_right 0 0 6 11 (-115210183657350) true = box12268_13_gram2_right := by decide +kernel

theorem box12268_13_gram12_run : box12268_13_gram2_right.bind (run row12268Orientation.signs 0 0x0) = box12268_13_gram2_right :=
  run_from_zero row12268Orientation.signs 0 box12268_13_gram2_right

def box12268_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram2_right 0 0 6 8 (-71446237879839) false).map Grid.toRows)
def box12268_13_gram12_left : Option (Grid 12) := box12268_13_gram12_leftRows.map Grid.ofRows
theorem box12268_13_gram12_left_eq : splitChild? row12268Orientation.signs box12268_13_gram2_right 0 0 6 8 (-71446237879839) false = box12268_13_gram12_left := by decide +kernel

def box12268_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_13_gram2_right 0 0 6 8 (-71446237879839) true).map Grid.toRows)
def box12268_13_gram12_right : Option (Grid 12) := box12268_13_gram12_rightRows.map Grid.ofRows
theorem box12268_13_gram12_right_eq : splitChild? row12268Orientation.signs box12268_13_gram2_right 0 0 6 8 (-71446237879839) true = box12268_13_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
