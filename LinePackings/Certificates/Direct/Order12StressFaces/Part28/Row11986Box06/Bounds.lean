module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box11986_6_start : Option (Grid 12) := box11986_6_startRows.map Grid.ofRows
theorem box11986_6_start_eq : (some (angleStart row11986Pattern row11986Cuts (206004498580110, 206373934487043))) = box11986_6_start := by decide +kernel

def box11986_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_6_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270))).map Grid.toRows)
def box11986_6_gram0_run0 : Option (Grid 12) := box11986_6_gram0_run0Rows.map Grid.ofRows
theorem box11986_6_gram0_run0_eq : (box11986_6_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270)) = box11986_6_gram0_run0 := by decide +kernel

theorem box11986_6_gram0_run : box11986_6_start.bind (run row11986Orientation.signs 8 0x2130a053b5a8a3855173b07240313270) = box11986_6_gram0_run0 :=
  box11986_6_gram0_run0_eq

def box11986_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram0_run0 0 0 0 10 (58244882734867) false).map Grid.toRows)
def box11986_6_gram0_left : Option (Grid 12) := box11986_6_gram0_leftRows.map Grid.ofRows
theorem box11986_6_gram0_left_eq : splitChild? row11986Orientation.signs box11986_6_gram0_run0 0 0 0 10 (58244882734867) false = box11986_6_gram0_left := by decide +kernel

def box11986_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_6_gram0_run0 0 0 0 10 (58244882734867) true).map Grid.toRows)
def box11986_6_gram0_right : Option (Grid 12) := box11986_6_gram0_rightRows.map Grid.ofRows
theorem box11986_6_gram0_right_eq : splitChild? row11986Orientation.signs box11986_6_gram0_run0 0 0 0 10 (58244882734867) true = box11986_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
