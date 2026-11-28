module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11439_15_start : Option (Grid 12) := box11439_15_startRows.map Grid.ofRows
theorem box11439_15_start_eq : (some (angleStart row11439Pattern row11439Cuts (209329421742506, 209698857649439))) = box11439_15_start := by decide +kernel

def box11439_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_15_start.bind (run row11439Orientation.signs 8 0x2130403132704253b372637250724371))).map Grid.toRows)
def box11439_15_gram0_run0 : Option (Grid 12) := box11439_15_gram0_run0Rows.map Grid.ofRows
theorem box11439_15_gram0_run0_eq : (box11439_15_start.bind (run row11439Orientation.signs 8 0x2130403132704253b372637250724371)) = box11439_15_gram0_run0 := by decide +kernel

theorem box11439_15_gram0_run : box11439_15_start.bind (run row11439Orientation.signs 8 0x2130403132704253b372637250724371) = box11439_15_gram0_run0 :=
  box11439_15_gram0_run0_eq

def box11439_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_run0 0 0 3 10 (-119787614801521) false).map Grid.toRows)
def box11439_15_gram0_left : Option (Grid 12) := box11439_15_gram0_leftRows.map Grid.ofRows
theorem box11439_15_gram0_left_eq : splitChild? row11439Orientation.signs box11439_15_gram0_run0 0 0 3 10 (-119787614801521) false = box11439_15_gram0_left := by decide +kernel

def box11439_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_run0 0 0 3 10 (-119787614801521) true).map Grid.toRows)
def box11439_15_gram0_right : Option (Grid 12) := box11439_15_gram0_rightRows.map Grid.ofRows
theorem box11439_15_gram0_right_eq : splitChild? row11439Orientation.signs box11439_15_gram0_run0 0 0 3 10 (-119787614801521) true = box11439_15_gram0_right := by decide +kernel

theorem box11439_15_gram1_run : box11439_15_gram0_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram0_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram0_left

def box11439_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_left 0 0 3 5 (-114391044435157) false).map Grid.toRows)
def box11439_15_gram1_left : Option (Grid 12) := box11439_15_gram1_leftRows.map Grid.ofRows
theorem box11439_15_gram1_left_eq : splitChild? row11439Orientation.signs box11439_15_gram0_left 0 0 3 5 (-114391044435157) false = box11439_15_gram1_left := by decide +kernel

def box11439_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram0_left 0 0 3 5 (-114391044435157) true).map Grid.toRows)
def box11439_15_gram1_right : Option (Grid 12) := box11439_15_gram1_rightRows.map Grid.ofRows
theorem box11439_15_gram1_right_eq : splitChild? row11439Orientation.signs box11439_15_gram0_left 0 0 3 5 (-114391044435157) true = box11439_15_gram1_right := by decide +kernel

theorem box11439_15_gram3_run : box11439_15_gram1_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram1_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram1_right

def box11439_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram1_right 0 0 0 5 (113967486704656) false).map Grid.toRows)
def box11439_15_gram3_left : Option (Grid 12) := box11439_15_gram3_leftRows.map Grid.ofRows
theorem box11439_15_gram3_left_eq : splitChild? row11439Orientation.signs box11439_15_gram1_right 0 0 0 5 (113967486704656) false = box11439_15_gram3_left := by decide +kernel

def box11439_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram1_right 0 0 0 5 (113967486704656) true).map Grid.toRows)
def box11439_15_gram3_right : Option (Grid 12) := box11439_15_gram3_rightRows.map Grid.ofRows
theorem box11439_15_gram3_right_eq : splitChild? row11439Orientation.signs box11439_15_gram1_right 0 0 0 5 (113967486704656) true = box11439_15_gram3_right := by decide +kernel

theorem box11439_15_gram4_run : box11439_15_gram3_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram3_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram3_left

def box11439_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram3_left 0 0 3 10 (-164743236225480) false).map Grid.toRows)
def box11439_15_gram4_left : Option (Grid 12) := box11439_15_gram4_leftRows.map Grid.ofRows
theorem box11439_15_gram4_left_eq : splitChild? row11439Orientation.signs box11439_15_gram3_left 0 0 3 10 (-164743236225480) false = box11439_15_gram4_left := by decide +kernel

def box11439_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram3_left 0 0 3 10 (-164743236225480) true).map Grid.toRows)
def box11439_15_gram4_right : Option (Grid 12) := box11439_15_gram4_rightRows.map Grid.ofRows
theorem box11439_15_gram4_right_eq : splitChild? row11439Orientation.signs box11439_15_gram3_left 0 0 3 10 (-164743236225480) true = box11439_15_gram4_right := by decide +kernel

theorem box11439_15_gram5_run : box11439_15_gram4_left.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram4_left :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram4_left

def box11439_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram4_left 0 0 3 5 (-72133708194380) false).map Grid.toRows)
def box11439_15_gram5_left : Option (Grid 12) := box11439_15_gram5_leftRows.map Grid.ofRows
theorem box11439_15_gram5_left_eq : splitChild? row11439Orientation.signs box11439_15_gram4_left 0 0 3 5 (-72133708194380) false = box11439_15_gram5_left := by decide +kernel

def box11439_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram4_left 0 0 3 5 (-72133708194380) true).map Grid.toRows)
def box11439_15_gram5_right : Option (Grid 12) := box11439_15_gram5_rightRows.map Grid.ofRows
theorem box11439_15_gram5_right_eq : splitChild? row11439Orientation.signs box11439_15_gram4_left 0 0 3 5 (-72133708194380) true = box11439_15_gram5_right := by decide +kernel

theorem box11439_15_gram34_run : box11439_15_gram4_right.bind (run row11439Orientation.signs 0 0x0) = box11439_15_gram4_right :=
  run_from_zero row11439Orientation.signs 0 box11439_15_gram4_right

def box11439_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram4_right 0 0 3 5 (-72133708194380) false).map Grid.toRows)
def box11439_15_gram34_left : Option (Grid 12) := box11439_15_gram34_leftRows.map Grid.ofRows
theorem box11439_15_gram34_left_eq : splitChild? row11439Orientation.signs box11439_15_gram4_right 0 0 3 5 (-72133708194380) false = box11439_15_gram34_left := by decide +kernel

def box11439_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_15_gram4_right 0 0 3 5 (-72133708194380) true).map Grid.toRows)
def box11439_15_gram34_right : Option (Grid 12) := box11439_15_gram34_rightRows.map Grid.ofRows
theorem box11439_15_gram34_right_eq : splitChild? row11439Orientation.signs box11439_15_gram4_right 0 0 3 5 (-72133708194380) true = box11439_15_gram34_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
