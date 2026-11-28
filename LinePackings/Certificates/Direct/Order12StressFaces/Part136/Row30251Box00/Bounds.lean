module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30251Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30251 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30251_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30251Pattern row30251Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box30251_0_start : Option (Grid 12) := box30251_0_startRows.map Grid.ofRows
theorem box30251_0_start_eq : (some (angleStart row30251Pattern row30251Cuts (203787883138514, 204157319045446))) = box30251_0_start := by decide +kernel

def box30251_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30251_0_start.bind (run row30251Orientation.signs 5 0xa6526582826565823180))).map Grid.toRows)
def box30251_0_gram0_run0 : Option (Grid 12) := box30251_0_gram0_run0Rows.map Grid.ofRows
theorem box30251_0_gram0_run0_eq : (box30251_0_start.bind (run row30251Orientation.signs 5 0xa6526582826565823180)) = box30251_0_gram0_run0 := by decide +kernel

theorem box30251_0_gram0_run : box30251_0_start.bind (run row30251Orientation.signs 5 0xa6526582826565823180) = box30251_0_gram0_run0 :=
  box30251_0_gram0_run0_eq

def box30251_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram0_run0 0 0 0 5 (108883598559678) false).map Grid.toRows)
def box30251_0_gram0_left : Option (Grid 12) := box30251_0_gram0_leftRows.map Grid.ofRows
theorem box30251_0_gram0_left_eq : splitChild? row30251Orientation.signs box30251_0_gram0_run0 0 0 0 5 (108883598559678) false = box30251_0_gram0_left := by decide +kernel

def box30251_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30251Orientation.signs box30251_0_gram0_run0 0 0 0 5 (108883598559678) true).map Grid.toRows)
def box30251_0_gram0_right : Option (Grid 12) := box30251_0_gram0_rightRows.map Grid.ofRows
theorem box30251_0_gram0_right_eq : splitChild? row30251Orientation.signs box30251_0_gram0_run0 0 0 0 5 (108883598559678) true = box30251_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
