module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box12134_6_start : Option (Grid 12) := box12134_6_startRows.map Grid.ofRows
theorem box12134_6_start_eq : (some (angleStart row12134Pattern row12134Cuts (206004498580110, 206373934487043))) = box12134_6_start := by decide +kernel

def box12134_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_start.bind (run row12134Orientation.signs 11 0x32102130321021303210213096b586b592b5b76565b2))).map Grid.toRows)
def box12134_6_gram0_run0 : Option (Grid 12) := box12134_6_gram0_run0Rows.map Grid.ofRows
theorem box12134_6_gram0_run0_eq : (box12134_6_start.bind (run row12134Orientation.signs 11 0x32102130321021303210213096b586b592b5b76565b2)) = box12134_6_gram0_run0 := by decide +kernel

theorem box12134_6_gram0_run : box12134_6_start.bind (run row12134Orientation.signs 11 0x32102130321021303210213096b586b592b5b76565b2) = box12134_6_gram0_run0 :=
  box12134_6_gram0_run0_eq

def box12134_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram0_run0 0 0 3 9 (113219021286510) false).map Grid.toRows)
def box12134_6_gram0_left : Option (Grid 12) := box12134_6_gram0_leftRows.map Grid.ofRows
theorem box12134_6_gram0_left_eq : splitChild? row12134Orientation.signs box12134_6_gram0_run0 0 0 3 9 (113219021286510) false = box12134_6_gram0_left := by decide +kernel

def box12134_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram0_run0 0 0 3 9 (113219021286510) true).map Grid.toRows)
def box12134_6_gram0_right : Option (Grid 12) := box12134_6_gram0_rightRows.map Grid.ofRows
theorem box12134_6_gram0_right_eq : splitChild? row12134Orientation.signs box12134_6_gram0_run0 0 0 3 9 (113219021286510) true = box12134_6_gram0_right := by decide +kernel

def box12134_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram0_left.bind (run row12134Orientation.signs 1 0xb398))).map Grid.toRows)
def box12134_6_gram1_run0 : Option (Grid 12) := box12134_6_gram1_run0Rows.map Grid.ofRows
theorem box12134_6_gram1_run0_eq : (box12134_6_gram0_left.bind (run row12134Orientation.signs 1 0xb398)) = box12134_6_gram1_run0 := by decide +kernel

theorem box12134_6_gram1_run : box12134_6_gram0_left.bind (run row12134Orientation.signs 1 0xb398) = box12134_6_gram1_run0 :=
  box12134_6_gram1_run0_eq

def box12134_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram1_run0 0 0 3 10 (-113219021286511) false).map Grid.toRows)
def box12134_6_gram1_left : Option (Grid 12) := box12134_6_gram1_leftRows.map Grid.ofRows
theorem box12134_6_gram1_left_eq : splitChild? row12134Orientation.signs box12134_6_gram1_run0 0 0 3 10 (-113219021286511) false = box12134_6_gram1_left := by decide +kernel

def box12134_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram1_run0 0 0 3 10 (-113219021286511) true).map Grid.toRows)
def box12134_6_gram1_right : Option (Grid 12) := box12134_6_gram1_rightRows.map Grid.ofRows
theorem box12134_6_gram1_right_eq : splitChild? row12134Orientation.signs box12134_6_gram1_run0 0 0 3 10 (-113219021286511) true = box12134_6_gram1_right := by decide +kernel

theorem box12134_6_gram43_run : box12134_6_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram1_right

def box12134_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram1_right 0 0 9 10 (113219021286510) false).map Grid.toRows)
def box12134_6_gram43_left : Option (Grid 12) := box12134_6_gram43_leftRows.map Grid.ofRows
theorem box12134_6_gram43_left_eq : splitChild? row12134Orientation.signs box12134_6_gram1_right 0 0 9 10 (113219021286510) false = box12134_6_gram43_left := by decide +kernel

def box12134_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram1_right 0 0 9 10 (113219021286510) true).map Grid.toRows)
def box12134_6_gram43_right : Option (Grid 12) := box12134_6_gram43_rightRows.map Grid.ofRows
theorem box12134_6_gram43_right_eq : splitChild? row12134Orientation.signs box12134_6_gram1_right 0 0 9 10 (113219021286510) true = box12134_6_gram43_right := by decide +kernel

def box12134_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_6_gram0_right.bind (run row12134Orientation.signs 1 0x5398))).map Grid.toRows)
def box12134_6_gram100_run0 : Option (Grid 12) := box12134_6_gram100_run0Rows.map Grid.ofRows
theorem box12134_6_gram100_run0_eq : (box12134_6_gram0_right.bind (run row12134Orientation.signs 1 0x5398)) = box12134_6_gram100_run0 := by decide +kernel

theorem box12134_6_gram100_run : box12134_6_gram0_right.bind (run row12134Orientation.signs 1 0x5398) = box12134_6_gram100_run0 :=
  box12134_6_gram100_run0_eq

def box12134_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram100_run0 0 0 3 10 (-113219021286511) false).map Grid.toRows)
def box12134_6_gram100_left : Option (Grid 12) := box12134_6_gram100_leftRows.map Grid.ofRows
theorem box12134_6_gram100_left_eq : splitChild? row12134Orientation.signs box12134_6_gram100_run0 0 0 3 10 (-113219021286511) false = box12134_6_gram100_left := by decide +kernel

def box12134_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram100_run0 0 0 3 10 (-113219021286511) true).map Grid.toRows)
def box12134_6_gram100_right : Option (Grid 12) := box12134_6_gram100_rightRows.map Grid.ofRows
theorem box12134_6_gram100_right_eq : splitChild? row12134Orientation.signs box12134_6_gram100_run0 0 0 3 10 (-113219021286511) true = box12134_6_gram100_right := by decide +kernel

theorem box12134_6_gram132_run : box12134_6_gram100_right.bind (run row12134Orientation.signs 0 0x0) = box12134_6_gram100_right :=
  run_from_zero row12134Orientation.signs 0 box12134_6_gram100_right

def box12134_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram100_right 0 0 9 10 (113219021286510) false).map Grid.toRows)
def box12134_6_gram132_left : Option (Grid 12) := box12134_6_gram132_leftRows.map Grid.ofRows
theorem box12134_6_gram132_left_eq : splitChild? row12134Orientation.signs box12134_6_gram100_right 0 0 9 10 (113219021286510) false = box12134_6_gram132_left := by decide +kernel

def box12134_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_6_gram100_right 0 0 9 10 (113219021286510) true).map Grid.toRows)
def box12134_6_gram132_right : Option (Grid 12) := box12134_6_gram132_rightRows.map Grid.ofRows
theorem box12134_6_gram132_right_eq : splitChild? row12134Orientation.signs box12134_6_gram100_right 0 0 9 10 (113219021286510) true = box12134_6_gram132_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
