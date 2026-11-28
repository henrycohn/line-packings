module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30654_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box30654_3_start : Option (Grid 12) := box30654_3_startRows.map Grid.ofRows
theorem box30654_3_start_eq : (some (angleStart row30654Pattern row30654Cuts (204896190859312, 205265626766245))) = box30654_3_start := by decide +kernel

def box30654_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_start.bind (run row30654Orientation.signs 1 0xa384))).map Grid.toRows)
def box30654_3_gram0_run0 : Option (Grid 12) := box30654_3_gram0_run0Rows.map Grid.ofRows
theorem box30654_3_gram0_run0_eq : (box30654_3_start.bind (run row30654Orientation.signs 1 0xa384)) = box30654_3_gram0_run0 := by decide +kernel

theorem box30654_3_gram0_run : box30654_3_start.bind (run row30654Orientation.signs 1 0xa384) = box30654_3_gram0_run0 :=
  box30654_3_gram0_run0_eq

def box30654_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram0_run0 0 0 6 7 (111046945961443) false).map Grid.toRows)
def box30654_3_gram0_left : Option (Grid 12) := box30654_3_gram0_leftRows.map Grid.ofRows
theorem box30654_3_gram0_left_eq : splitChild? row30654Orientation.signs box30654_3_gram0_run0 0 0 6 7 (111046945961443) false = box30654_3_gram0_left := by decide +kernel

def box30654_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram0_run0 0 0 6 7 (111046945961443) true).map Grid.toRows)
def box30654_3_gram0_right : Option (Grid 12) := box30654_3_gram0_rightRows.map Grid.ofRows
theorem box30654_3_gram0_right_eq : splitChild? row30654Orientation.signs box30654_3_gram0_run0 0 0 6 7 (111046945961443) true = box30654_3_gram0_right := by decide +kernel

def box30654_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram0_left.bind (run row30654Orientation.signs 1 0x6472))).map Grid.toRows)
def box30654_3_gram1_run0 : Option (Grid 12) := box30654_3_gram1_run0Rows.map Grid.ofRows
theorem box30654_3_gram1_run0_eq : (box30654_3_gram0_left.bind (run row30654Orientation.signs 1 0x6472)) = box30654_3_gram1_run0 := by decide +kernel

theorem box30654_3_gram1_run : box30654_3_gram0_left.bind (run row30654Orientation.signs 1 0x6472) = box30654_3_gram1_run0 :=
  box30654_3_gram1_run0_eq

def box30654_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram1_run0 0 0 6 8 (-111046945961444) false).map Grid.toRows)
def box30654_3_gram1_left : Option (Grid 12) := box30654_3_gram1_leftRows.map Grid.ofRows
theorem box30654_3_gram1_left_eq : splitChild? row30654Orientation.signs box30654_3_gram1_run0 0 0 6 8 (-111046945961444) false = box30654_3_gram1_left := by decide +kernel

def box30654_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram1_run0 0 0 6 8 (-111046945961444) true).map Grid.toRows)
def box30654_3_gram1_right : Option (Grid 12) := box30654_3_gram1_rightRows.map Grid.ofRows
theorem box30654_3_gram1_right_eq : splitChild? row30654Orientation.signs box30654_3_gram1_run0 0 0 6 8 (-111046945961444) true = box30654_3_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
