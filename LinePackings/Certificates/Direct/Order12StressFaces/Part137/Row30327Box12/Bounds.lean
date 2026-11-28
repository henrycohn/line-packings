module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30327 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30327_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30327Pattern row30327Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30327_12_start : Option (Grid 12) := box30327_12_startRows.map Grid.ofRows
theorem box30327_12_start_eq : (some (angleStart row30327Pattern row30327Cuts (208221114021707, 208590549928640))) = box30327_12_start := by decide +kernel

def box30327_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a5a18565a2))).map Grid.toRows)
def box30327_12_gram0_run0 : Option (Grid 12) := box30327_12_gram0_run0Rows.map Grid.ofRows
theorem box30327_12_gram0_run0_eq : (box30327_12_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a5a18565a2)) = box30327_12_gram0_run0 := by decide +kernel

theorem box30327_12_gram0_run : box30327_12_start.bind (run row30327Orientation.signs 8 0x218553b8a3b781b582a542a5a18565a2) = box30327_12_gram0_run0 :=
  box30327_12_gram0_run0_eq

def box30327_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram0_run0 0 0 0 5 (117589355706549) false).map Grid.toRows)
def box30327_12_gram0_left : Option (Grid 12) := box30327_12_gram0_leftRows.map Grid.ofRows
theorem box30327_12_gram0_left_eq : splitChild? row30327Orientation.signs box30327_12_gram0_run0 0 0 0 5 (117589355706549) false = box30327_12_gram0_left := by decide +kernel

def box30327_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram0_run0 0 0 0 5 (117589355706549) true).map Grid.toRows)
def box30327_12_gram0_right : Option (Grid 12) := box30327_12_gram0_rightRows.map Grid.ofRows
theorem box30327_12_gram0_right_eq : splitChild? row30327Orientation.signs box30327_12_gram0_run0 0 0 0 5 (117589355706549) true = box30327_12_gram0_right := by decide +kernel

def box30327_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_12_gram0_right.bind (run row30327Orientation.signs 1 0x4051))).map Grid.toRows)
def box30327_12_gram14_run0 : Option (Grid 12) := box30327_12_gram14_run0Rows.map Grid.ofRows
theorem box30327_12_gram14_run0_eq : (box30327_12_gram0_right.bind (run row30327Orientation.signs 1 0x4051)) = box30327_12_gram14_run0 := by decide +kernel

theorem box30327_12_gram14_run : box30327_12_gram0_right.bind (run row30327Orientation.signs 1 0x4051) = box30327_12_gram14_run0 :=
  box30327_12_gram14_run0_eq

def box30327_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_run0 0 0 0 8 (117589355706549) false).map Grid.toRows)
def box30327_12_gram14_left : Option (Grid 12) := box30327_12_gram14_leftRows.map Grid.ofRows
theorem box30327_12_gram14_left_eq : splitChild? row30327Orientation.signs box30327_12_gram14_run0 0 0 0 8 (117589355706549) false = box30327_12_gram14_left := by decide +kernel

def box30327_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_run0 0 0 0 8 (117589355706549) true).map Grid.toRows)
def box30327_12_gram14_right : Option (Grid 12) := box30327_12_gram14_rightRows.map Grid.ofRows
theorem box30327_12_gram14_right_eq : splitChild? row30327Orientation.signs box30327_12_gram14_run0 0 0 0 8 (117589355706549) true = box30327_12_gram14_right := by decide +kernel

theorem box30327_12_gram24_run : box30327_12_gram14_right.bind (run row30327Orientation.signs 0 0x0) = box30327_12_gram14_right :=
  run_from_zero row30327Orientation.signs 0 box30327_12_gram14_right

def box30327_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_right 0 0 0 5 (163089952817594) false).map Grid.toRows)
def box30327_12_gram24_left : Option (Grid 12) := box30327_12_gram24_leftRows.map Grid.ofRows
theorem box30327_12_gram24_left_eq : splitChild? row30327Orientation.signs box30327_12_gram14_right 0 0 0 5 (163089952817594) false = box30327_12_gram24_left := by decide +kernel

def box30327_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_12_gram14_right 0 0 0 5 (163089952817594) true).map Grid.toRows)
def box30327_12_gram24_right : Option (Grid 12) := box30327_12_gram24_rightRows.map Grid.ofRows
theorem box30327_12_gram24_right_eq : splitChild? row30327Orientation.signs box30327_12_gram14_right 0 0 0 5 (163089952817594) true = box30327_12_gram24_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
