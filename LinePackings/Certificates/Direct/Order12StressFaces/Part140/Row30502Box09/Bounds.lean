module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30502_9_start : Option (Grid 12) := box30502_9_startRows.map Grid.ofRows
theorem box30502_9_start_eq : (some (angleStart row30502Pattern row30502Cuts (207112806300908, 207482242207841))) = box30502_9_start := by decide +kernel

def box30502_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_9_start.bind (run row30502Orientation.signs 8 0x769232979276a9747692b68250612160))).map Grid.toRows)
def box30502_9_gram0_run0 : Option (Grid 12) := box30502_9_gram0_run0Rows.map Grid.ofRows
theorem box30502_9_gram0_run0_eq : (box30502_9_start.bind (run row30502Orientation.signs 8 0x769232979276a9747692b68250612160)) = box30502_9_gram0_run0 := by decide +kernel

theorem box30502_9_gram0_run : box30502_9_start.bind (run row30502Orientation.signs 8 0x769232979276a9747692b68250612160) = box30502_9_gram0_run0 :=
  box30502_9_gram0_run0_eq

def box30502_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram0_run0 0 0 2 3 (113417175218204) false).map Grid.toRows)
def box30502_9_gram0_left : Option (Grid 12) := box30502_9_gram0_leftRows.map Grid.ofRows
theorem box30502_9_gram0_left_eq : splitChild? row30502Orientation.signs box30502_9_gram0_run0 0 0 2 3 (113417175218204) false = box30502_9_gram0_left := by decide +kernel

def box30502_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_9_gram0_run0 0 0 2 3 (113417175218204) true).map Grid.toRows)
def box30502_9_gram0_right : Option (Grid 12) := box30502_9_gram0_rightRows.map Grid.ofRows
theorem box30502_9_gram0_right_eq : splitChild? row30502Orientation.signs box30502_9_gram0_run0 0 0 2 3 (113417175218204) true = box30502_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
