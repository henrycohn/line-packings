module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box14881_12_start : Option (Grid 12) := box14881_12_startRows.map Grid.ofRows
theorem box14881_12_start_eq : (some (angleStart row14881Pattern row14881Cuts (208221114021707, 208590549928640))) = box14881_12_start := by decide +kernel

def box14881_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_start.bind (run row14881Orientation.signs 18 0x21303210b2852130321082b5b2852130321082b5b28521303210948021303210b0814081))).map Grid.toRows)
def box14881_12_gram0_run0 : Option (Grid 12) := box14881_12_gram0_run0Rows.map Grid.ofRows
theorem box14881_12_gram0_run0_eq : (box14881_12_start.bind (run row14881Orientation.signs 18 0x21303210b2852130321082b5b2852130321082b5b28521303210948021303210b0814081)) = box14881_12_gram0_run0 := by decide +kernel

theorem box14881_12_gram0_run : box14881_12_start.bind (run row14881Orientation.signs 18 0x21303210b2852130321082b5b2852130321082b5b28521303210948021303210b0814081) = box14881_12_gram0_run0 :=
  box14881_12_gram0_run0_eq

def box14881_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram0_run0 0 0 3 11 (-132312094032806) false).map Grid.toRows)
def box14881_12_gram0_left : Option (Grid 12) := box14881_12_gram0_leftRows.map Grid.ofRows
theorem box14881_12_gram0_left_eq : splitChild? row14881Orientation.signs box14881_12_gram0_run0 0 0 3 11 (-132312094032806) false = box14881_12_gram0_left := by decide +kernel

def box14881_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram0_run0 0 0 3 11 (-132312094032806) true).map Grid.toRows)
def box14881_12_gram0_right : Option (Grid 12) := box14881_12_gram0_rightRows.map Grid.ofRows
theorem box14881_12_gram0_right_eq : splitChild? row14881Orientation.signs box14881_12_gram0_run0 0 0 3 11 (-132312094032806) true = box14881_12_gram0_right := by decide +kernel

def box14881_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_12_gram0_right.bind (run row14881Orientation.signs 1 0x5183))).map Grid.toRows)
def box14881_12_gram4_run0 : Option (Grid 12) := box14881_12_gram4_run0Rows.map Grid.ofRows
theorem box14881_12_gram4_run0_eq : (box14881_12_gram0_right.bind (run row14881Orientation.signs 1 0x5183)) = box14881_12_gram4_run0 := by decide +kernel

theorem box14881_12_gram4_run : box14881_12_gram0_right.bind (run row14881Orientation.signs 1 0x5183) = box14881_12_gram4_run0 :=
  box14881_12_gram4_run0_eq

def box14881_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_run0 0 0 1 11 (101135818239406) false).map Grid.toRows)
def box14881_12_gram4_left : Option (Grid 12) := box14881_12_gram4_leftRows.map Grid.ofRows
theorem box14881_12_gram4_left_eq : splitChild? row14881Orientation.signs box14881_12_gram4_run0 0 0 1 11 (101135818239406) false = box14881_12_gram4_left := by decide +kernel

def box14881_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_run0 0 0 1 11 (101135818239406) true).map Grid.toRows)
def box14881_12_gram4_right : Option (Grid 12) := box14881_12_gram4_rightRows.map Grid.ofRows
theorem box14881_12_gram4_right_eq : splitChild? row14881Orientation.signs box14881_12_gram4_run0 0 0 1 11 (101135818239406) true = box14881_12_gram4_right := by decide +kernel

theorem box14881_12_gram18_run : box14881_12_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram4_right

def box14881_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_right 0 0 3 11 (-94172866084889) false).map Grid.toRows)
def box14881_12_gram18_left : Option (Grid 12) := box14881_12_gram18_leftRows.map Grid.ofRows
theorem box14881_12_gram18_left_eq : splitChild? row14881Orientation.signs box14881_12_gram4_right 0 0 3 11 (-94172866084889) false = box14881_12_gram18_left := by decide +kernel

def box14881_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram4_right 0 0 3 11 (-94172866084889) true).map Grid.toRows)
def box14881_12_gram18_right : Option (Grid 12) := box14881_12_gram18_rightRows.map Grid.ofRows
theorem box14881_12_gram18_right_eq : splitChild? row14881Orientation.signs box14881_12_gram4_right 0 0 3 11 (-94172866084889) true = box14881_12_gram18_right := by decide +kernel

theorem box14881_12_gram28_run : box14881_12_gram18_right.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram18_right :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram18_right

def box14881_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram18_right 0 0 1 11 (130899484674331) false).map Grid.toRows)
def box14881_12_gram28_left : Option (Grid 12) := box14881_12_gram28_leftRows.map Grid.ofRows
theorem box14881_12_gram28_left_eq : splitChild? row14881Orientation.signs box14881_12_gram18_right 0 0 1 11 (130899484674331) false = box14881_12_gram28_left := by decide +kernel

def box14881_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram18_right 0 0 1 11 (130899484674331) true).map Grid.toRows)
def box14881_12_gram28_right : Option (Grid 12) := box14881_12_gram28_rightRows.map Grid.ofRows
theorem box14881_12_gram28_right_eq : splitChild? row14881Orientation.signs box14881_12_gram18_right 0 0 1 11 (130899484674331) true = box14881_12_gram28_right := by decide +kernel

theorem box14881_12_gram29_run : box14881_12_gram28_left.bind (run row14881Orientation.signs 0 0x0) = box14881_12_gram28_left :=
  run_from_zero row14881Orientation.signs 0 box14881_12_gram28_left

def box14881_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram28_left 0 0 3 11 (-76730844651024) false).map Grid.toRows)
def box14881_12_gram29_left : Option (Grid 12) := box14881_12_gram29_leftRows.map Grid.ofRows
theorem box14881_12_gram29_left_eq : splitChild? row14881Orientation.signs box14881_12_gram28_left 0 0 3 11 (-76730844651024) false = box14881_12_gram29_left := by decide +kernel

def box14881_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_12_gram28_left 0 0 3 11 (-76730844651024) true).map Grid.toRows)
def box14881_12_gram29_right : Option (Grid 12) := box14881_12_gram29_rightRows.map Grid.ofRows
theorem box14881_12_gram29_right_eq : splitChild? row14881Orientation.signs box14881_12_gram28_left 0 0 3 11 (-76730844651024) true = box14881_12_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
