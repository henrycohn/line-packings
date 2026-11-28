module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box30378_6_start : Option (Grid 12) := box30378_6_startRows.map Grid.ofRows
theorem box30378_6_start_eq : (some (angleStart row30378Pattern row30378Cuts (206004498580110, 206373934487043))) = box30378_6_start := by decide +kernel

def box30378_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_start.bind (run row30378Orientation.signs 8 0xb7a9a9b73260b7a9a9b7b796b2866082))).map Grid.toRows)
def box30378_6_gram0_run0 : Option (Grid 12) := box30378_6_gram0_run0Rows.map Grid.ofRows
theorem box30378_6_gram0_run0_eq : (box30378_6_start.bind (run row30378Orientation.signs 8 0xb7a9a9b73260b7a9a9b7b796b2866082)) = box30378_6_gram0_run0 := by decide +kernel

theorem box30378_6_gram0_run : box30378_6_start.bind (run row30378Orientation.signs 8 0xb7a9a9b73260b7a9a9b7b796b2866082) = box30378_6_gram0_run0 :=
  box30378_6_gram0_run0_eq

def box30378_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram0_run0 0 0 7 8 (122069691633419) false).map Grid.toRows)
def box30378_6_gram0_left : Option (Grid 12) := box30378_6_gram0_leftRows.map Grid.ofRows
theorem box30378_6_gram0_left_eq : splitChild? row30378Orientation.signs box30378_6_gram0_run0 0 0 7 8 (122069691633419) false = box30378_6_gram0_left := by decide +kernel

def box30378_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram0_run0 0 0 7 8 (122069691633419) true).map Grid.toRows)
def box30378_6_gram0_right : Option (Grid 12) := box30378_6_gram0_rightRows.map Grid.ofRows
theorem box30378_6_gram0_right_eq : splitChild? row30378Orientation.signs box30378_6_gram0_run0 0 0 7 8 (122069691633419) true = box30378_6_gram0_right := by decide +kernel

def box30378_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_6_gram0_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
def box30378_6_gram8_run0 : Option (Grid 12) := box30378_6_gram8_run0Rows.map Grid.ofRows
theorem box30378_6_gram8_run0_eq : (box30378_6_gram0_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_6_gram8_run0 := by decide +kernel

theorem box30378_6_gram8_run : box30378_6_gram0_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_6_gram8_run0 :=
  box30378_6_gram8_run0_eq

def box30378_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram8_run0 0 0 7 8 (164221813060231) false).map Grid.toRows)
def box30378_6_gram8_left : Option (Grid 12) := box30378_6_gram8_leftRows.map Grid.ofRows
theorem box30378_6_gram8_left_eq : splitChild? row30378Orientation.signs box30378_6_gram8_run0 0 0 7 8 (164221813060231) false = box30378_6_gram8_left := by decide +kernel

def box30378_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_6_gram8_run0 0 0 7 8 (164221813060231) true).map Grid.toRows)
def box30378_6_gram8_right : Option (Grid 12) := box30378_6_gram8_rightRows.map Grid.ofRows
theorem box30378_6_gram8_right_eq : splitChild? row30378Orientation.signs box30378_6_gram8_run0 0 0 7 8 (164221813060231) true = box30378_6_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
