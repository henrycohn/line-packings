module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30612_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30612_6_start : Option (Grid 12) := box30612_6_startRows.map Grid.ofRows
theorem box30612_6_start_eq : (some (angleStart row30612Pattern row30612Cuts (208590549928640, 208959985835573))) = box30612_6_start := by decide +kernel

def box30612_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_6_start.bind (run row30612Orientation.signs 8 0xa2b7a297914395b24061403131603140))).map Grid.toRows)
def box30612_6_gram0_run0 : Option (Grid 12) := box30612_6_gram0_run0Rows.map Grid.ofRows
theorem box30612_6_gram0_run0_eq : (box30612_6_start.bind (run row30612Orientation.signs 8 0xa2b7a297914395b24061403131603140)) = box30612_6_gram0_run0 := by decide +kernel

theorem box30612_6_gram0_run : box30612_6_start.bind (run row30612Orientation.signs 8 0xa2b7a297914395b24061403131603140) = box30612_6_gram0_run0 :=
  box30612_6_gram0_run0_eq

def box30612_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_run0 0 0 8 10 (-115210183657350) false).map Grid.toRows)
def box30612_6_gram0_left : Option (Grid 12) := box30612_6_gram0_leftRows.map Grid.ofRows
theorem box30612_6_gram0_left_eq : splitChild? row30612Orientation.signs box30612_6_gram0_run0 0 0 8 10 (-115210183657350) false = box30612_6_gram0_left := by decide +kernel

def box30612_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_6_gram0_run0 0 0 8 10 (-115210183657350) true).map Grid.toRows)
def box30612_6_gram0_right : Option (Grid 12) := box30612_6_gram0_rightRows.map Grid.ofRows
theorem box30612_6_gram0_right_eq : splitChild? row30612Orientation.signs box30612_6_gram0_run0 0 0 8 10 (-115210183657350) true = box30612_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
