module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box5674_0_start : Option (Grid 12) := box5674_0_startRows.map Grid.ofRows
theorem box5674_0_start_eq : (some (angleStart row5674Pattern row5674Cuts (203787883138514, 204157319045446))) = box5674_0_start := by decide +kernel

def box5674_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_start.bind (run row5674Orientation.signs 8 0x2130326121303210213032612130321072a5a295b163))).map Grid.toRows)
def box5674_0_gram0_run0 : Option (Grid 12) := box5674_0_gram0_run0Rows.map Grid.ofRows
theorem box5674_0_gram0_run0_eq : (box5674_0_start.bind (run row5674Orientation.signs 8 0x2130326121303210213032612130321072a5a295b163)) = box5674_0_gram0_run0 := by decide +kernel

def box5674_0_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_0_gram0_run0.bind (run row5674Orientation.signs 3 0x213032612130))).map Grid.toRows)
def box5674_0_gram0_run8 : Option (Grid 12) := box5674_0_gram0_run8Rows.map Grid.ofRows
theorem box5674_0_gram0_run8_eq : (box5674_0_gram0_run0.bind (run row5674Orientation.signs 3 0x213032612130)) = box5674_0_gram0_run8 := by decide +kernel

theorem box5674_0_gram0_run : box5674_0_start.bind (run row5674Orientation.signs 11 0x2130326121303210213032612130321072a5a295b163) = box5674_0_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0x2130326121303210213032612130321072a5a295b163 box5674_0_gram0_run0_eq (box5674_0_gram0_run8_eq)

def box5674_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram0_run8 0 0 7 9 (-108883598559678) false).map Grid.toRows)
def box5674_0_gram0_left : Option (Grid 12) := box5674_0_gram0_leftRows.map Grid.ofRows
theorem box5674_0_gram0_left_eq : splitChild? row5674Orientation.signs box5674_0_gram0_run8 0 0 7 9 (-108883598559678) false = box5674_0_gram0_left := by decide +kernel

def box5674_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_0_gram0_run8 0 0 7 9 (-108883598559678) true).map Grid.toRows)
def box5674_0_gram0_right : Option (Grid 12) := box5674_0_gram0_rightRows.map Grid.ofRows
theorem box5674_0_gram0_right_eq : splitChild? row5674Orientation.signs box5674_0_gram0_run8 0 0 7 9 (-108883598559678) true = box5674_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
