module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13231 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13231_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13231Pattern row13231Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box13231_6_start : Option (Grid 12) := box13231_6_startRows.map Grid.ofRows
theorem box13231_6_start_eq : (some (angleStart row13231Pattern row13231Cuts (206004498580110, 206373934487043))) = box13231_6_start := by decide +kernel

def box13231_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_6_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697))).map Grid.toRows)
def box13231_6_gram0_run0 : Option (Grid 12) := box13231_6_gram0_run0Rows.map Grid.ofRows
theorem box13231_6_gram0_run0_eq : (box13231_6_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697)) = box13231_6_gram0_run0 := by decide +kernel

theorem box13231_6_gram0_run : box13231_6_start.bind (run row13231Orientation.signs 8 0x2130321021303210213032102130b697) = box13231_6_gram0_run0 :=
  box13231_6_gram0_run0_eq

def box13231_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram0_run0 0 0 4 7 (-113219021286511) false).map Grid.toRows)
def box13231_6_gram0_left : Option (Grid 12) := box13231_6_gram0_leftRows.map Grid.ofRows
theorem box13231_6_gram0_left_eq : splitChild? row13231Orientation.signs box13231_6_gram0_run0 0 0 4 7 (-113219021286511) false = box13231_6_gram0_left := by decide +kernel

def box13231_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_6_gram0_run0 0 0 4 7 (-113219021286511) true).map Grid.toRows)
def box13231_6_gram0_right : Option (Grid 12) := box13231_6_gram0_rightRows.map Grid.ofRows
theorem box13231_6_gram0_right_eq : splitChild? row13231Orientation.signs box13231_6_gram0_run0 0 0 4 7 (-113219021286511) true = box13231_6_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
