module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box11986_15_start : Option (Grid 12) := box11986_15_startRows.map Grid.ofRows
theorem box11986_15_start_eq : (some (angleStart row11986Pattern row11986Cuts (209329421742506, 209698857649439))) = box11986_15_start := by decide +kernel

def box11986_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_start.bind (run row11986Orientation.signs 8 0xa385a08551737053b072403132702130))).map Grid.toRows)
def box11986_15_gram0_run0 : Option (Grid 12) := box11986_15_gram0_run0Rows.map Grid.ofRows
theorem box11986_15_gram0_run0_eq : (box11986_15_start.bind (run row11986Orientation.signs 8 0xa385a08551737053b072403132702130)) = box11986_15_gram0_run0 := by decide +kernel

theorem box11986_15_gram0_run : box11986_15_start.bind (run row11986Orientation.signs 8 0xa385a08551737053b072403132702130) = box11986_15_gram0_run0 :=
  box11986_15_gram0_run0_eq

def box11986_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram0_run0 0 0 0 10 (68588685271030) false).map Grid.toRows)
def box11986_15_gram0_left : Option (Grid 12) := box11986_15_gram0_leftRows.map Grid.ofRows
theorem box11986_15_gram0_left_eq : splitChild? row11986Orientation.signs box11986_15_gram0_run0 0 0 0 10 (68588685271030) false = box11986_15_gram0_left := by decide +kernel

def box11986_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram0_run0 0 0 0 10 (68588685271030) true).map Grid.toRows)
def box11986_15_gram0_right : Option (Grid 12) := box11986_15_gram0_rightRows.map Grid.ofRows
theorem box11986_15_gram0_right_eq : splitChild? row11986Orientation.signs box11986_15_gram0_run0 0 0 0 10 (68588685271030) true = box11986_15_gram0_right := by decide +kernel

theorem box11986_15_gram16_run : box11986_15_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_15_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_15_gram0_right

def box11986_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram0_right 0 0 0 5 (102442533839450) false).map Grid.toRows)
def box11986_15_gram16_left : Option (Grid 12) := box11986_15_gram16_leftRows.map Grid.ofRows
theorem box11986_15_gram16_left_eq : splitChild? row11986Orientation.signs box11986_15_gram0_right 0 0 0 5 (102442533839450) false = box11986_15_gram16_left := by decide +kernel

def box11986_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram0_right 0 0 0 5 (102442533839450) true).map Grid.toRows)
def box11986_15_gram16_right : Option (Grid 12) := box11986_15_gram16_rightRows.map Grid.ofRows
theorem box11986_15_gram16_right_eq : splitChild? row11986Orientation.signs box11986_15_gram0_right 0 0 0 5 (102442533839450) true = box11986_15_gram16_right := by decide +kernel

def box11986_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_15_gram16_right.bind (run row11986Orientation.signs 2 0x81707053))).map Grid.toRows)
def box11986_15_gram36_run0 : Option (Grid 12) := box11986_15_gram36_run0Rows.map Grid.ofRows
theorem box11986_15_gram36_run0_eq : (box11986_15_gram16_right.bind (run row11986Orientation.signs 2 0x81707053)) = box11986_15_gram36_run0 := by decide +kernel

theorem box11986_15_gram36_run : box11986_15_gram16_right.bind (run row11986Orientation.signs 2 0x81707053) = box11986_15_gram36_run0 :=
  box11986_15_gram36_run0_eq

def box11986_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_run0 0 0 0 10 (139143771460234) false).map Grid.toRows)
def box11986_15_gram36_left : Option (Grid 12) := box11986_15_gram36_leftRows.map Grid.ofRows
theorem box11986_15_gram36_left_eq : splitChild? row11986Orientation.signs box11986_15_gram36_run0 0 0 0 10 (139143771460234) false = box11986_15_gram36_left := by decide +kernel

def box11986_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_run0 0 0 0 10 (139143771460234) true).map Grid.toRows)
def box11986_15_gram36_right : Option (Grid 12) := box11986_15_gram36_rightRows.map Grid.ofRows
theorem box11986_15_gram36_right_eq : splitChild? row11986Orientation.signs box11986_15_gram36_run0 0 0 0 10 (139143771460234) true = box11986_15_gram36_right := by decide +kernel

theorem box11986_15_gram37_run : box11986_15_gram36_left.bind (run row11986Orientation.signs 0 0x0) = box11986_15_gram36_left :=
  run_from_zero row11986Orientation.signs 0 box11986_15_gram36_left

def box11986_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_left 0 0 0 10 (103866228365632) false).map Grid.toRows)
def box11986_15_gram37_left : Option (Grid 12) := box11986_15_gram37_leftRows.map Grid.ofRows
theorem box11986_15_gram37_left_eq : splitChild? row11986Orientation.signs box11986_15_gram36_left 0 0 0 10 (103866228365632) false = box11986_15_gram37_left := by decide +kernel

def box11986_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_left 0 0 0 10 (103866228365632) true).map Grid.toRows)
def box11986_15_gram37_right : Option (Grid 12) := box11986_15_gram37_rightRows.map Grid.ofRows
theorem box11986_15_gram37_right_eq : splitChild? row11986Orientation.signs box11986_15_gram36_left 0 0 0 10 (103866228365632) true = box11986_15_gram37_right := by decide +kernel

theorem box11986_15_gram49_run : box11986_15_gram37_right.bind (run row11986Orientation.signs 0 0x0) = box11986_15_gram37_right :=
  run_from_zero row11986Orientation.signs 0 box11986_15_gram37_right

def box11986_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram37_right 0 0 0 5 (132812140036813) false).map Grid.toRows)
def box11986_15_gram49_left : Option (Grid 12) := box11986_15_gram49_leftRows.map Grid.ofRows
theorem box11986_15_gram49_left_eq : splitChild? row11986Orientation.signs box11986_15_gram37_right 0 0 0 5 (132812140036813) false = box11986_15_gram49_left := by decide +kernel

def box11986_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram37_right 0 0 0 5 (132812140036813) true).map Grid.toRows)
def box11986_15_gram49_right : Option (Grid 12) := box11986_15_gram49_rightRows.map Grid.ofRows
theorem box11986_15_gram49_right_eq : splitChild? row11986Orientation.signs box11986_15_gram37_right 0 0 0 5 (132812140036813) true = box11986_15_gram49_right := by decide +kernel

theorem box11986_15_gram50_run : box11986_15_gram49_left.bind (run row11986Orientation.signs 0 0x0) = box11986_15_gram49_left :=
  run_from_zero row11986Orientation.signs 0 box11986_15_gram49_left

def box11986_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram49_left 0 0 0 10 (121504999912933) false).map Grid.toRows)
def box11986_15_gram50_left : Option (Grid 12) := box11986_15_gram50_leftRows.map Grid.ofRows
theorem box11986_15_gram50_left_eq : splitChild? row11986Orientation.signs box11986_15_gram49_left 0 0 0 10 (121504999912933) false = box11986_15_gram50_left := by decide +kernel

def box11986_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram49_left 0 0 0 10 (121504999912933) true).map Grid.toRows)
def box11986_15_gram50_right : Option (Grid 12) := box11986_15_gram50_rightRows.map Grid.ofRows
theorem box11986_15_gram50_right_eq : splitChild? row11986Orientation.signs box11986_15_gram49_left 0 0 0 10 (121504999912933) true = box11986_15_gram50_right := by decide +kernel

theorem box11986_15_gram76_run : box11986_15_gram36_right.bind (run row11986Orientation.signs 0 0x0) = box11986_15_gram36_right :=
  run_from_zero row11986Orientation.signs 0 box11986_15_gram36_right

def box11986_15_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_right 0 0 0 10 (174421314554836) false).map Grid.toRows)
def box11986_15_gram76_left : Option (Grid 12) := box11986_15_gram76_leftRows.map Grid.ofRows
theorem box11986_15_gram76_left_eq : splitChild? row11986Orientation.signs box11986_15_gram36_right 0 0 0 10 (174421314554836) false = box11986_15_gram76_left := by decide +kernel

def box11986_15_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_15_gram36_right 0 0 0 10 (174421314554836) true).map Grid.toRows)
def box11986_15_gram76_right : Option (Grid 12) := box11986_15_gram76_rightRows.map Grid.ofRows
theorem box11986_15_gram76_right_eq : splitChild? row11986Orientation.signs box11986_15_gram36_right 0 0 0 10 (174421314554836) true = box11986_15_gram76_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
