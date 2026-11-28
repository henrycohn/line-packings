module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box21995_0_start : Option (Grid 12) := box21995_0_startRows.map Grid.ofRows
theorem box21995_0_start_eq : (some (angleStart row21995Pattern row21995Cuts (203787883138514, 204157319045446))) = box21995_0_start := by decide +kernel

def box21995_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_0_start.bind (run row21995Orientation.signs 17 0x21532130321021532130321021537183805150212130321073852153946021303210))).map Grid.toRows)
def box21995_0_gram0_run0 : Option (Grid 12) := box21995_0_gram0_run0Rows.map Grid.ofRows
theorem box21995_0_gram0_run0_eq : (box21995_0_start.bind (run row21995Orientation.signs 17 0x21532130321021532130321021537183805150212130321073852153946021303210)) = box21995_0_gram0_run0 := by decide +kernel

theorem box21995_0_gram0_run : box21995_0_start.bind (run row21995Orientation.signs 17 0x21532130321021532130321021537183805150212130321073852153946021303210) = box21995_0_gram0_run0 :=
  box21995_0_gram0_run0_eq

def box21995_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram0_run0 0 0 1 11 (108883598559678) false).map Grid.toRows)
def box21995_0_gram0_left : Option (Grid 12) := box21995_0_gram0_leftRows.map Grid.ofRows
theorem box21995_0_gram0_left_eq : splitChild? row21995Orientation.signs box21995_0_gram0_run0 0 0 1 11 (108883598559678) false = box21995_0_gram0_left := by decide +kernel

def box21995_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_0_gram0_run0 0 0 1 11 (108883598559678) true).map Grid.toRows)
def box21995_0_gram0_right : Option (Grid 12) := box21995_0_gram0_rightRows.map Grid.ofRows
theorem box21995_0_gram0_right_eq : splitChild? row21995Orientation.signs box21995_0_gram0_run0 0 0 1 11 (108883598559678) true = box21995_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
