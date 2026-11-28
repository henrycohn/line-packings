module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box12134_0_start : Option (Grid 12) := box12134_0_startRows.map Grid.ofRows
theorem box12134_0_start_eq : (some (angleStart row12134Pattern row12134Cuts (203787883138514, 204157319045446))) = box12134_0_start := by decide +kernel

def box12134_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_0_start.bind (run row12134Orientation.signs 6 0x32102130321065b221303210))).map Grid.toRows)
def box12134_0_gram0_run0 : Option (Grid 12) := box12134_0_gram0_run0Rows.map Grid.ofRows
theorem box12134_0_gram0_run0_eq : (box12134_0_start.bind (run row12134Orientation.signs 6 0x32102130321065b221303210)) = box12134_0_gram0_run0 := by decide +kernel

theorem box12134_0_gram0_run : box12134_0_start.bind (run row12134Orientation.signs 6 0x32102130321065b221303210) = box12134_0_gram0_run0 :=
  box12134_0_gram0_run0_eq

def box12134_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_run0 0 0 3 9 (108883598559678) false).map Grid.toRows)
def box12134_0_gram0_left : Option (Grid 12) := box12134_0_gram0_leftRows.map Grid.ofRows
theorem box12134_0_gram0_left_eq : splitChild? row12134Orientation.signs box12134_0_gram0_run0 0 0 3 9 (108883598559678) false = box12134_0_gram0_left := by decide +kernel

def box12134_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_run0 0 0 3 9 (108883598559678) true).map Grid.toRows)
def box12134_0_gram0_right : Option (Grid 12) := box12134_0_gram0_rightRows.map Grid.ofRows
theorem box12134_0_gram0_right_eq : splitChild? row12134Orientation.signs box12134_0_gram0_run0 0 0 3 9 (108883598559678) true = box12134_0_gram0_right := by decide +kernel

theorem box12134_0_gram1_run : box12134_0_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_0_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_0_gram0_left

def box12134_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_left 0 0 3 10 (-108883598559678) false).map Grid.toRows)
def box12134_0_gram1_left : Option (Grid 12) := box12134_0_gram1_leftRows.map Grid.ofRows
theorem box12134_0_gram1_left_eq : splitChild? row12134Orientation.signs box12134_0_gram0_left 0 0 3 10 (-108883598559678) false = box12134_0_gram1_left := by decide +kernel

def box12134_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_0_gram0_left 0 0 3 10 (-108883598559678) true).map Grid.toRows)
def box12134_0_gram1_right : Option (Grid 12) := box12134_0_gram1_rightRows.map Grid.ofRows
theorem box12134_0_gram1_right_eq : splitChild? row12134Orientation.signs box12134_0_gram0_left 0 0 3 10 (-108883598559678) true = box12134_0_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
