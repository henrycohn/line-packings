module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box21110_0_start : Option (Grid 12) := box21110_0_startRows.map Grid.ofRows
theorem box21110_0_start_eq : (some (angleStart row21110Pattern row21110Cuts (203787883138514, 204157319045446))) = box21110_0_start := by decide +kernel

def box21110_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_0_start.bind (run row21110Orientation.signs 14 0x54324231213032108463215386439043853132606340213063103210))).map Grid.toRows)
def box21110_0_gram0_run0 : Option (Grid 12) := box21110_0_gram0_run0Rows.map Grid.ofRows
theorem box21110_0_gram0_run0_eq : (box21110_0_start.bind (run row21110Orientation.signs 14 0x54324231213032108463215386439043853132606340213063103210)) = box21110_0_gram0_run0 := by decide +kernel

theorem box21110_0_gram0_run : box21110_0_start.bind (run row21110Orientation.signs 14 0x54324231213032108463215386439043853132606340213063103210) = box21110_0_gram0_run0 :=
  box21110_0_gram0_run0_eq

def box21110_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram0_run0 0 0 0 7 (124109100037614) false).map Grid.toRows)
def box21110_0_gram0_left : Option (Grid 12) := box21110_0_gram0_leftRows.map Grid.ofRows
theorem box21110_0_gram0_left_eq : splitChild? row21110Orientation.signs box21110_0_gram0_run0 0 0 0 7 (124109100037614) false = box21110_0_gram0_left := by decide +kernel

def box21110_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_0_gram0_run0 0 0 0 7 (124109100037614) true).map Grid.toRows)
def box21110_0_gram0_right : Option (Grid 12) := box21110_0_gram0_rightRows.map Grid.ofRows
theorem box21110_0_gram0_right_eq : splitChild? row21110Orientation.signs box21110_0_gram0_run0 0 0 0 7 (124109100037614) true = box21110_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
