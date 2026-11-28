module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box27970_0_start : Option (Grid 12) := box27970_0_startRows.map Grid.ofRows
theorem box27970_0_start_eq : (some (angleStart row27970Pattern row27970Cuts (203787883138514, 204157319045446))) = box27970_0_start := by decide +kernel

def box27970_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_0_start.bind (run row27970Orientation.signs 12 0x3210213032102130321021303210a093213061b8a3958271))).map Grid.toRows)
def box27970_0_gram0_run0 : Option (Grid 12) := box27970_0_gram0_run0Rows.map Grid.ofRows
theorem box27970_0_gram0_run0_eq : (box27970_0_start.bind (run row27970Orientation.signs 12 0x3210213032102130321021303210a093213061b8a3958271)) = box27970_0_gram0_run0 := by decide +kernel

theorem box27970_0_gram0_run : box27970_0_start.bind (run row27970Orientation.signs 12 0x3210213032102130321021303210a093213061b8a3958271) = box27970_0_gram0_run0 :=
  box27970_0_gram0_run0_eq

def box27970_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram0_run0 0 0 1 11 (108883598559678) false).map Grid.toRows)
def box27970_0_gram0_left : Option (Grid 12) := box27970_0_gram0_leftRows.map Grid.ofRows
theorem box27970_0_gram0_left_eq : splitChild? row27970Orientation.signs box27970_0_gram0_run0 0 0 1 11 (108883598559678) false = box27970_0_gram0_left := by decide +kernel

def box27970_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram0_run0 0 0 1 11 (108883598559678) true).map Grid.toRows)
def box27970_0_gram0_right : Option (Grid 12) := box27970_0_gram0_rightRows.map Grid.ofRows
theorem box27970_0_gram0_right_eq : splitChild? row27970Orientation.signs box27970_0_gram0_run0 0 0 1 11 (108883598559678) true = box27970_0_gram0_right := by decide +kernel

theorem box27970_0_gram1_run : box27970_0_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_0_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_0_gram0_left

def box27970_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram0_left 0 0 3 11 (-108883598559678) false).map Grid.toRows)
def box27970_0_gram1_left : Option (Grid 12) := box27970_0_gram1_leftRows.map Grid.ofRows
theorem box27970_0_gram1_left_eq : splitChild? row27970Orientation.signs box27970_0_gram0_left 0 0 3 11 (-108883598559678) false = box27970_0_gram1_left := by decide +kernel

def box27970_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_0_gram0_left 0 0 3 11 (-108883598559678) true).map Grid.toRows)
def box27970_0_gram1_right : Option (Grid 12) := box27970_0_gram1_rightRows.map Grid.ofRows
theorem box27970_0_gram1_right_eq : splitChild? row27970Orientation.signs box27970_0_gram0_left 0 0 3 11 (-108883598559678) true = box27970_0_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
