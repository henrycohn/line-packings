module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26365 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box26365_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26365Pattern row26365Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box26365_6_start : Option (Grid 12) := box26365_6_startRows.map Grid.ofRows
theorem box26365_6_start_eq : (some (angleStart row26365Pattern row26365Cuts (206004498580110, 206373934487043))) = box26365_6_start := by decide +kernel

def box26365_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_start.bind (run row26365Orientation.signs 6 0x9043b382b082608152618061))).map Grid.toRows)
def box26365_6_gram0_run0 : Option (Grid 12) := box26365_6_gram0_run0Rows.map Grid.ofRows
theorem box26365_6_gram0_run0_eq : (box26365_6_start.bind (run row26365Orientation.signs 6 0x9043b382b082608152618061)) = box26365_6_gram0_run0 := by decide +kernel

theorem box26365_6_gram0_run : box26365_6_start.bind (run row26365Orientation.signs 6 0x9043b382b082608152618061) = box26365_6_gram0_run0 :=
  box26365_6_gram0_run0_eq

def box26365_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_run0 0 0 2 9 (-113219021286511) false).map Grid.toRows)
def box26365_6_gram0_left : Option (Grid 12) := box26365_6_gram0_leftRows.map Grid.ofRows
theorem box26365_6_gram0_left_eq : splitChild? row26365Orientation.signs box26365_6_gram0_run0 0 0 2 9 (-113219021286511) false = box26365_6_gram0_left := by decide +kernel

def box26365_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_run0 0 0 2 9 (-113219021286511) true).map Grid.toRows)
def box26365_6_gram0_right : Option (Grid 12) := box26365_6_gram0_rightRows.map Grid.ofRows
theorem box26365_6_gram0_right_eq : splitChild? row26365Orientation.signs box26365_6_gram0_run0 0 0 2 9 (-113219021286511) true = box26365_6_gram0_right := by decide +kernel

theorem box26365_6_gram1_run : box26365_6_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_6_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_6_gram0_left

def box26365_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_left 0 0 2 4 (-109603206743019) false).map Grid.toRows)
def box26365_6_gram1_left : Option (Grid 12) := box26365_6_gram1_leftRows.map Grid.ofRows
theorem box26365_6_gram1_left_eq : splitChild? row26365Orientation.signs box26365_6_gram0_left 0 0 2 4 (-109603206743019) false = box26365_6_gram1_left := by decide +kernel

def box26365_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram0_left 0 0 2 4 (-109603206743019) true).map Grid.toRows)
def box26365_6_gram1_right : Option (Grid 12) := box26365_6_gram1_rightRows.map Grid.ofRows
theorem box26365_6_gram1_right_eq : splitChild? row26365Orientation.signs box26365_6_gram0_left 0 0 2 4 (-109603206743019) true = box26365_6_gram1_right := by decide +kernel

def box26365_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_6_gram1_left.bind (run row26365Orientation.signs 2 0x32402140))).map Grid.toRows)
def box26365_6_gram2_run0 : Option (Grid 12) := box26365_6_gram2_run0Rows.map Grid.ofRows
theorem box26365_6_gram2_run0_eq : (box26365_6_gram1_left.bind (run row26365Orientation.signs 2 0x32402140)) = box26365_6_gram2_run0 := by decide +kernel

theorem box26365_6_gram2_run : box26365_6_gram1_left.bind (run row26365Orientation.signs 2 0x32402140) = box26365_6_gram2_run0 :=
  box26365_6_gram2_run0_eq

def box26365_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_run0 0 0 2 9 (-159796477886777) false).map Grid.toRows)
def box26365_6_gram2_left : Option (Grid 12) := box26365_6_gram2_leftRows.map Grid.ofRows
theorem box26365_6_gram2_left_eq : splitChild? row26365Orientation.signs box26365_6_gram2_run0 0 0 2 9 (-159796477886777) false = box26365_6_gram2_left := by decide +kernel

def box26365_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_6_gram2_run0 0 0 2 9 (-159796477886777) true).map Grid.toRows)
def box26365_6_gram2_right : Option (Grid 12) := box26365_6_gram2_rightRows.map Grid.ofRows
theorem box26365_6_gram2_right_eq : splitChild? row26365Orientation.signs box26365_6_gram2_run0 0 0 2 9 (-159796477886777) true = box26365_6_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
