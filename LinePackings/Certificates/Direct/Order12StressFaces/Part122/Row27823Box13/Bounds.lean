module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27823 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27823_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27823Pattern row27823Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27823_13_start : Option (Grid 12) := box27823_13_startRows.map Grid.ofRows
theorem box27823_13_start_eq : (some (angleStart row27823Pattern row27823Cuts (208590549928640, 208959985835573))) = box27823_13_start := by decide +kernel

def box27823_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_start.bind (run row27823Orientation.signs 7 0xb1a861a892b5b352b152b0529140))).map Grid.toRows)
def box27823_13_gram0_run0 : Option (Grid 12) := box27823_13_gram0_run0Rows.map Grid.ofRows
theorem box27823_13_gram0_run0_eq : (box27823_13_start.bind (run row27823Orientation.signs 7 0xb1a861a892b5b352b152b0529140)) = box27823_13_gram0_run0 := by decide +kernel

theorem box27823_13_gram0_run : box27823_13_start.bind (run row27823Orientation.signs 7 0xb1a861a892b5b352b152b0529140) = box27823_13_gram0_run0 :=
  box27823_13_gram0_run0_eq

def box27823_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram0_run0 0 0 3 11 (-96455493595635) false).map Grid.toRows)
def box27823_13_gram0_left : Option (Grid 12) := box27823_13_gram0_leftRows.map Grid.ofRows
theorem box27823_13_gram0_left_eq : splitChild? row27823Orientation.signs box27823_13_gram0_run0 0 0 3 11 (-96455493595635) false = box27823_13_gram0_left := by decide +kernel

def box27823_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram0_run0 0 0 3 11 (-96455493595635) true).map Grid.toRows)
def box27823_13_gram0_right : Option (Grid 12) := box27823_13_gram0_rightRows.map Grid.ofRows
theorem box27823_13_gram0_right_eq : splitChild? row27823Orientation.signs box27823_13_gram0_run0 0 0 3 11 (-96455493595635) true = box27823_13_gram0_right := by decide +kernel

def box27823_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_13_gram0_right.bind (run row27823Orientation.signs 2 0xa3b898b3))).map Grid.toRows)
def box27823_13_gram22_run0 : Option (Grid 12) := box27823_13_gram22_run0Rows.map Grid.ofRows
theorem box27823_13_gram22_run0_eq : (box27823_13_gram0_right.bind (run row27823Orientation.signs 2 0xa3b898b3)) = box27823_13_gram22_run0 := by decide +kernel

theorem box27823_13_gram22_run : box27823_13_gram0_right.bind (run row27823Orientation.signs 2 0xa3b898b3) = box27823_13_gram22_run0 :=
  box27823_13_gram22_run0_eq

def box27823_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram22_run0 0 0 1 11 (105369267758398) false).map Grid.toRows)
def box27823_13_gram22_left : Option (Grid 12) := box27823_13_gram22_leftRows.map Grid.ofRows
theorem box27823_13_gram22_left_eq : splitChild? row27823Orientation.signs box27823_13_gram22_run0 0 0 1 11 (105369267758398) false = box27823_13_gram22_left := by decide +kernel

def box27823_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_13_gram22_run0 0 0 1 11 (105369267758398) true).map Grid.toRows)
def box27823_13_gram22_right : Option (Grid 12) := box27823_13_gram22_rightRows.map Grid.ofRows
theorem box27823_13_gram22_right_eq : splitChild? row27823Orientation.signs box27823_13_gram22_run0 0 0 1 11 (105369267758398) true = box27823_13_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
