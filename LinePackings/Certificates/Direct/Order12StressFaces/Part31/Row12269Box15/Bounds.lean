module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12269 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12269_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12269Pattern row12269Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box12269_15_start : Option (Grid 12) := box12269_15_startRows.map Grid.ofRows
theorem box12269_15_start_eq : (some (angleStart row12269Pattern row12269Cuts (209329421742506, 209698857649439))) = box12269_15_start := by decide +kernel

def box12269_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_15_start.bind (run row12269Orientation.signs 5 0x321082b5b28582b584b9))).map Grid.toRows)
def box12269_15_gram0_run0 : Option (Grid 12) := box12269_15_gram0_run0Rows.map Grid.ofRows
theorem box12269_15_gram0_run0_eq : (box12269_15_start.bind (run row12269Orientation.signs 5 0x321082b5b28582b584b9)) = box12269_15_gram0_run0 := by decide +kernel

theorem box12269_15_gram0_run : box12269_15_start.bind (run row12269Orientation.signs 5 0x321082b5b28582b584b9) = box12269_15_gram0_run0 :=
  box12269_15_gram0_run0_eq

def box12269_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram0_run0 0 0 3 6 (119787614801520) false).map Grid.toRows)
def box12269_15_gram0_left : Option (Grid 12) := box12269_15_gram0_leftRows.map Grid.ofRows
theorem box12269_15_gram0_left_eq : splitChild? row12269Orientation.signs box12269_15_gram0_run0 0 0 3 6 (119787614801520) false = box12269_15_gram0_left := by decide +kernel

def box12269_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram0_run0 0 0 3 6 (119787614801520) true).map Grid.toRows)
def box12269_15_gram0_right : Option (Grid 12) := box12269_15_gram0_rightRows.map Grid.ofRows
theorem box12269_15_gram0_right_eq : splitChild? row12269Orientation.signs box12269_15_gram0_run0 0 0 3 6 (119787614801520) true = box12269_15_gram0_right := by decide +kernel

theorem box12269_15_gram1_run : box12269_15_gram0_left.bind (run row12269Orientation.signs 0 0x0) = box12269_15_gram0_left :=
  run_from_zero row12269Orientation.signs 0 box12269_15_gram0_left

def box12269_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram0_left 0 0 2 3 (93259581761167) false).map Grid.toRows)
def box12269_15_gram1_left : Option (Grid 12) := box12269_15_gram1_leftRows.map Grid.ofRows
theorem box12269_15_gram1_left_eq : splitChild? row12269Orientation.signs box12269_15_gram0_left 0 0 2 3 (93259581761167) false = box12269_15_gram1_left := by decide +kernel

def box12269_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_15_gram0_left 0 0 2 3 (93259581761167) true).map Grid.toRows)
def box12269_15_gram1_right : Option (Grid 12) := box12269_15_gram1_rightRows.map Grid.ofRows
theorem box12269_15_gram1_right_eq : splitChild? row12269Orientation.signs box12269_15_gram0_left 0 0 2 3 (93259581761167) true = box12269_15_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
