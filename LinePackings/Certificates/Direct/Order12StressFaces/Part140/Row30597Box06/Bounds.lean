module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30597Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30597 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30597_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30597Pattern row30597Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box30597_6_start : Option (Grid 12) := box30597_6_startRows.map Grid.ofRows
theorem box30597_6_start_eq : (some (angleStart row30597Pattern row30597Cuts (206004498580110, 206373934487043))) = box30597_6_start := by decide +kernel

def box30597_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30597_6_start.bind (run row30597Orientation.signs 10 0xa675a17521757154a7b2a6b2b7a2b5a254712160))).map Grid.toRows)
def box30597_6_gram0_run0 : Option (Grid 12) := box30597_6_gram0_run0Rows.map Grid.ofRows
theorem box30597_6_gram0_run0_eq : (box30597_6_start.bind (run row30597Orientation.signs 10 0xa675a17521757154a7b2a6b2b7a2b5a254712160)) = box30597_6_gram0_run0 := by decide +kernel

theorem box30597_6_gram0_run : box30597_6_start.bind (run row30597Orientation.signs 10 0xa675a17521757154a7b2a6b2b7a2b5a254712160) = box30597_6_gram0_run0 :=
  box30597_6_gram0_run0_eq

def box30597_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram0_run0 0 0 1 10 (131012947928668) false).map Grid.toRows)
def box30597_6_gram0_left : Option (Grid 12) := box30597_6_gram0_leftRows.map Grid.ofRows
theorem box30597_6_gram0_left_eq : splitChild? row30597Orientation.signs box30597_6_gram0_run0 0 0 1 10 (131012947928668) false = box30597_6_gram0_left := by decide +kernel

def box30597_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30597Orientation.signs box30597_6_gram0_run0 0 0 1 10 (131012947928668) true).map Grid.toRows)
def box30597_6_gram0_right : Option (Grid 12) := box30597_6_gram0_rightRows.map Grid.ofRows
theorem box30597_6_gram0_right_eq : splitChild? row30597Orientation.signs box30597_6_gram0_run0 0 0 1 10 (131012947928668) true = box30597_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
