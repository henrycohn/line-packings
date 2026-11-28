module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box30373_5_start : Option (Grid 12) := box30373_5_startRows.map Grid.ofRows
theorem box30373_5_start_eq : (some (angleStart row30373Pattern row30373Cuts (205635062673177, 206004498580110))) = box30373_5_start := by decide +kernel

def box30373_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_5_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
def box30373_5_gram0_run0 : Option (Grid 12) := box30373_5_gram0_run0Rows.map Grid.ofRows
theorem box30373_5_gram0_run0_eq : (box30373_5_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_5_gram0_run0 := by decide +kernel

theorem box30373_5_gram0_run : box30373_5_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_5_gram0_run0 :=
  box30373_5_gram0_run0_eq

def box30373_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram0_run0 0 0 0 9 (119754075766823) false).map Grid.toRows)
def box30373_5_gram0_left : Option (Grid 12) := box30373_5_gram0_leftRows.map Grid.ofRows
theorem box30373_5_gram0_left_eq : splitChild? row30373Orientation.signs box30373_5_gram0_run0 0 0 0 9 (119754075766823) false = box30373_5_gram0_left := by decide +kernel

def box30373_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_5_gram0_run0 0 0 0 9 (119754075766823) true).map Grid.toRows)
def box30373_5_gram0_right : Option (Grid 12) := box30373_5_gram0_rightRows.map Grid.ofRows
theorem box30373_5_gram0_right_eq : splitChild? row30373Orientation.signs box30373_5_gram0_run0 0 0 0 9 (119754075766823) true = box30373_5_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
