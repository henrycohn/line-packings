module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box30498_1_start : Option (Grid 12) := box30498_1_startRows.map Grid.ofRows
theorem box30498_1_start_eq : (some (angleStart row30498Pattern row30498Cuts (204157319045446, 204526754952379))) = box30498_1_start := by decide +kernel

def box30498_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_1_start.bind (run row30498Orientation.signs 2 0x54979574))).map Grid.toRows)
def box30498_1_gram0_run0 : Option (Grid 12) := box30498_1_gram0_run0Rows.map Grid.ofRows
theorem box30498_1_gram0_run0_eq : (box30498_1_start.bind (run row30498Orientation.signs 2 0x54979574)) = box30498_1_gram0_run0 := by decide +kernel

theorem box30498_1_gram0_run : box30498_1_start.bind (run row30498Orientation.signs 2 0x54979574) = box30498_1_gram0_run0 :=
  box30498_1_gram0_run0_eq

def box30498_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram0_run0 0 0 2 10 (-109603744591010) false).map Grid.toRows)
def box30498_1_gram0_left : Option (Grid 12) := box30498_1_gram0_leftRows.map Grid.ofRows
theorem box30498_1_gram0_left_eq : splitChild? row30498Orientation.signs box30498_1_gram0_run0 0 0 2 10 (-109603744591010) false = box30498_1_gram0_left := by decide +kernel

def box30498_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram0_run0 0 0 2 10 (-109603744591010) true).map Grid.toRows)
def box30498_1_gram0_right : Option (Grid 12) := box30498_1_gram0_rightRows.map Grid.ofRows
theorem box30498_1_gram0_right_eq : splitChild? row30498Orientation.signs box30498_1_gram0_run0 0 0 2 10 (-109603744591010) true = box30498_1_gram0_right := by decide +kernel

theorem box30498_1_gram10_run : box30498_1_gram0_right.bind (run row30498Orientation.signs 0 0x0) = box30498_1_gram0_right :=
  run_from_zero row30498Orientation.signs 0 box30498_1_gram0_right

def box30498_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram0_right 0 0 5 10 (101807177052907) false).map Grid.toRows)
def box30498_1_gram10_left : Option (Grid 12) := box30498_1_gram10_leftRows.map Grid.ofRows
theorem box30498_1_gram10_left_eq : splitChild? row30498Orientation.signs box30498_1_gram0_right 0 0 5 10 (101807177052907) false = box30498_1_gram10_left := by decide +kernel

def box30498_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_1_gram0_right 0 0 5 10 (101807177052907) true).map Grid.toRows)
def box30498_1_gram10_right : Option (Grid 12) := box30498_1_gram10_rightRows.map Grid.ofRows
theorem box30498_1_gram10_right_eq : splitChild? row30498Orientation.signs box30498_1_gram0_right 0 0 5 10 (101807177052907) true = box30498_1_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
