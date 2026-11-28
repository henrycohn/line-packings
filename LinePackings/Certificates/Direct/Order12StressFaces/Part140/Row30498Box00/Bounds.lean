module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30498 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30498_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30498Pattern row30498Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box30498_0_start : Option (Grid 12) := box30498_0_startRows.map Grid.ofRows
theorem box30498_0_start_eq : (some (angleStart row30498Pattern row30498Cuts (203787883138514, 204157319045446))) = box30498_0_start := by decide +kernel

def box30498_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_0_start.bind (run row30498Orientation.signs 2 0x54979574))).map Grid.toRows)
def box30498_0_gram0_run0 : Option (Grid 12) := box30498_0_gram0_run0Rows.map Grid.ofRows
theorem box30498_0_gram0_run0_eq : (box30498_0_start.bind (run row30498Orientation.signs 2 0x54979574)) = box30498_0_gram0_run0 := by decide +kernel

theorem box30498_0_gram0_run : box30498_0_start.bind (run row30498Orientation.signs 2 0x54979574) = box30498_0_gram0_run0 :=
  box30498_0_gram0_run0_eq

def box30498_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram0_run0 0 0 2 10 (-108883598559678) false).map Grid.toRows)
def box30498_0_gram0_left : Option (Grid 12) := box30498_0_gram0_leftRows.map Grid.ofRows
theorem box30498_0_gram0_left_eq : splitChild? row30498Orientation.signs box30498_0_gram0_run0 0 0 2 10 (-108883598559678) false = box30498_0_gram0_left := by decide +kernel

def box30498_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram0_run0 0 0 2 10 (-108883598559678) true).map Grid.toRows)
def box30498_0_gram0_right : Option (Grid 12) := box30498_0_gram0_rightRows.map Grid.ofRows
theorem box30498_0_gram0_right_eq : splitChild? row30498Orientation.signs box30498_0_gram0_run0 0 0 2 10 (-108883598559678) true = box30498_0_gram0_right := by decide +kernel

theorem box30498_0_gram12_run : box30498_0_gram0_right.bind (run row30498Orientation.signs 0 0x0) = box30498_0_gram0_right :=
  run_from_zero row30498Orientation.signs 0 box30498_0_gram0_right

def box30498_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram0_right 0 0 5 10 (102021719629092) false).map Grid.toRows)
def box30498_0_gram12_left : Option (Grid 12) := box30498_0_gram12_leftRows.map Grid.ofRows
theorem box30498_0_gram12_left_eq : splitChild? row30498Orientation.signs box30498_0_gram0_right 0 0 5 10 (102021719629092) false = box30498_0_gram12_left := by decide +kernel

def box30498_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_0_gram0_right 0 0 5 10 (102021719629092) true).map Grid.toRows)
def box30498_0_gram12_right : Option (Grid 12) := box30498_0_gram12_rightRows.map Grid.ofRows
theorem box30498_0_gram12_right_eq : splitChild? row30498Orientation.signs box30498_0_gram0_right 0 0 5 10 (102021719629092) true = box30498_0_gram12_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
