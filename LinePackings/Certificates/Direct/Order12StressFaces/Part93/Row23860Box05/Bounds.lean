module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (204711472905845, 204896190859312)))).map Grid.toRows)
def box23860_5_start : Option (Grid 12) := box23860_5_startRows.map Grid.ofRows
theorem box23860_5_start_eq : (some (angleStart row23860Pattern row23860Cuts (204711472905845, 204896190859312))) = box23860_5_start := by decide +kernel

def box23860_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_5_start.bind (run row23860Orientation.signs 9 0x215321303210215321303210215394602130))).map Grid.toRows)
def box23860_5_gram0_run0 : Option (Grid 12) := box23860_5_gram0_run0Rows.map Grid.ofRows
theorem box23860_5_gram0_run0_eq : (box23860_5_start.bind (run row23860Orientation.signs 9 0x215321303210215321303210215394602130)) = box23860_5_gram0_run0 := by decide +kernel

theorem box23860_5_gram0_run : box23860_5_start.bind (run row23860Orientation.signs 9 0x215321303210215321303210215394602130) = box23860_5_gram0_run0 :=
  box23860_5_gram0_run0_eq

def box23860_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram0_run0 0 0 1 11 (110593422978630) false).map Grid.toRows)
def box23860_5_gram0_left : Option (Grid 12) := box23860_5_gram0_leftRows.map Grid.ofRows
theorem box23860_5_gram0_left_eq : splitChild? row23860Orientation.signs box23860_5_gram0_run0 0 0 1 11 (110593422978630) false = box23860_5_gram0_left := by decide +kernel

def box23860_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_5_gram0_run0 0 0 1 11 (110593422978630) true).map Grid.toRows)
def box23860_5_gram0_right : Option (Grid 12) := box23860_5_gram0_rightRows.map Grid.ofRows
theorem box23860_5_gram0_right_eq : splitChild? row23860Orientation.signs box23860_5_gram0_run0 0 0 1 11 (110593422978630) true = box23860_5_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
