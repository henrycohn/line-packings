module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box14881_14_start : Option (Grid 12) := box14881_14_startRows.map Grid.ofRows
theorem box14881_14_start_eq : (some (angleStart row14881Pattern row14881Cuts (208959985835573, 209329421742506))) = box14881_14_start := by decide +kernel

def box14881_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28582b5b285948021303210b08140814031))).map Grid.toRows)
def box14881_14_gram0_run0 : Option (Grid 12) := box14881_14_gram0_run0Rows.map Grid.ofRows
theorem box14881_14_gram0_run0_eq : (box14881_14_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28582b5b285948021303210b08140814031)) = box14881_14_gram0_run0 := by decide +kernel

theorem box14881_14_gram0_run : box14881_14_start.bind (run row14881Orientation.signs 16 0xb285321082b5b2852130321082b5b28582b5b285948021303210b08140814031) = box14881_14_gram0_run0 :=
  box14881_14_gram0_run0_eq

def box14881_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram0_run0 0 0 3 11 (-133595745351539) false).map Grid.toRows)
def box14881_14_gram0_left : Option (Grid 12) := box14881_14_gram0_leftRows.map Grid.ofRows
theorem box14881_14_gram0_left_eq : splitChild? row14881Orientation.signs box14881_14_gram0_run0 0 0 3 11 (-133595745351539) false = box14881_14_gram0_left := by decide +kernel

def box14881_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram0_run0 0 0 3 11 (-133595745351539) true).map Grid.toRows)
def box14881_14_gram0_right : Option (Grid 12) := box14881_14_gram0_rightRows.map Grid.ofRows
theorem box14881_14_gram0_right_eq : splitChild? row14881Orientation.signs box14881_14_gram0_run0 0 0 3 11 (-133595745351539) true = box14881_14_gram0_right := by decide +kernel

def box14881_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram0_right.bind (run row14881Orientation.signs 1 0x5183))).map Grid.toRows)
def box14881_14_gram4_run0 : Option (Grid 12) := box14881_14_gram4_run0Rows.map Grid.ofRows
theorem box14881_14_gram4_run0_eq : (box14881_14_gram0_right.bind (run row14881Orientation.signs 1 0x5183)) = box14881_14_gram4_run0 := by decide +kernel

theorem box14881_14_gram4_run : box14881_14_gram0_right.bind (run row14881Orientation.signs 1 0x5183) = box14881_14_gram4_run0 :=
  box14881_14_gram4_run0_eq

def box14881_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_run0 0 0 1 11 (100796613138729) false).map Grid.toRows)
def box14881_14_gram4_left : Option (Grid 12) := box14881_14_gram4_leftRows.map Grid.ofRows
theorem box14881_14_gram4_left_eq : splitChild? row14881Orientation.signs box14881_14_gram4_run0 0 0 1 11 (100796613138729) false = box14881_14_gram4_left := by decide +kernel

def box14881_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_run0 0 0 1 11 (100796613138729) true).map Grid.toRows)
def box14881_14_gram4_right : Option (Grid 12) := box14881_14_gram4_rightRows.map Grid.ofRows
theorem box14881_14_gram4_right_eq : splitChild? row14881Orientation.signs box14881_14_gram4_run0 0 0 1 11 (100796613138729) true = box14881_14_gram4_right := by decide +kernel

theorem box14881_14_gram24_run : box14881_14_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram4_right

def box14881_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_right 0 0 3 11 (-95728907156056) false).map Grid.toRows)
def box14881_14_gram24_left : Option (Grid 12) := box14881_14_gram24_leftRows.map Grid.ofRows
theorem box14881_14_gram24_left_eq : splitChild? row14881Orientation.signs box14881_14_gram4_right 0 0 3 11 (-95728907156056) false = box14881_14_gram24_left := by decide +kernel

def box14881_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram4_right 0 0 3 11 (-95728907156056) true).map Grid.toRows)
def box14881_14_gram24_right : Option (Grid 12) := box14881_14_gram24_rightRows.map Grid.ofRows
theorem box14881_14_gram24_right_eq : splitChild? row14881Orientation.signs box14881_14_gram4_right 0 0 3 11 (-95728907156056) true = box14881_14_gram24_right := by decide +kernel

theorem box14881_14_gram32_run : box14881_14_gram24_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram24_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram24_right

def box14881_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram24_right 0 0 1 11 (129231461397250) false).map Grid.toRows)
def box14881_14_gram32_left : Option (Grid 12) := box14881_14_gram32_leftRows.map Grid.ofRows
theorem box14881_14_gram32_left_eq : splitChild? row14881Orientation.signs box14881_14_gram24_right 0 0 1 11 (129231461397250) false = box14881_14_gram32_left := by decide +kernel

def box14881_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram24_right 0 0 1 11 (129231461397250) true).map Grid.toRows)
def box14881_14_gram32_right : Option (Grid 12) := box14881_14_gram32_rightRows.map Grid.ofRows
theorem box14881_14_gram32_right_eq : splitChild? row14881Orientation.signs box14881_14_gram24_right 0 0 1 11 (129231461397250) true = box14881_14_gram32_right := by decide +kernel

theorem box14881_14_gram33_run : box14881_14_gram32_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram32_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram32_left

def box14881_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram32_left 0 0 3 11 (-78492931115791) false).map Grid.toRows)
def box14881_14_gram33_left : Option (Grid 12) := box14881_14_gram33_leftRows.map Grid.ofRows
theorem box14881_14_gram33_left_eq : splitChild? row14881Orientation.signs box14881_14_gram32_left 0 0 3 11 (-78492931115791) false = box14881_14_gram33_left := by decide +kernel

def box14881_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram32_left 0 0 3 11 (-78492931115791) true).map Grid.toRows)
def box14881_14_gram33_right : Option (Grid 12) := box14881_14_gram33_rightRows.map Grid.ofRows
theorem box14881_14_gram33_right_eq : splitChild? row14881Orientation.signs box14881_14_gram32_left 0 0 3 11 (-78492931115791) true = box14881_14_gram33_right := by decide +kernel

theorem box14881_14_gram34_run : box14881_14_gram33_left.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram33_left :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram33_left

def box14881_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram33_left 0 0 1 11 (115014037267989) false).map Grid.toRows)
def box14881_14_gram34_left : Option (Grid 12) := box14881_14_gram34_leftRows.map Grid.ofRows
theorem box14881_14_gram34_left_eq : splitChild? row14881Orientation.signs box14881_14_gram33_left 0 0 1 11 (115014037267989) false = box14881_14_gram34_left := by decide +kernel

def box14881_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram33_left 0 0 1 11 (115014037267989) true).map Grid.toRows)
def box14881_14_gram34_right : Option (Grid 12) := box14881_14_gram34_rightRows.map Grid.ofRows
theorem box14881_14_gram34_right_eq : splitChild? row14881Orientation.signs box14881_14_gram33_left 0 0 1 11 (115014037267989) true = box14881_14_gram34_right := by decide +kernel

def box14881_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_14_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b397))).map Grid.toRows)
def box14881_14_gram63_run0 : Option (Grid 12) := box14881_14_gram63_run0Rows.map Grid.ofRows
theorem box14881_14_gram63_run0_eq : (box14881_14_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b397)) = box14881_14_gram63_run0 := by decide +kernel

theorem box14881_14_gram63_run : box14881_14_gram33_right.bind (run row14881Orientation.signs 8 0xb397b097978387b3b397978387b3b397) = box14881_14_gram63_run0 :=
  box14881_14_gram63_run0_eq

def box14881_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_run0 0 0 1 11 (115014037267989) false).map Grid.toRows)
def box14881_14_gram63_left : Option (Grid 12) := box14881_14_gram63_leftRows.map Grid.ofRows
theorem box14881_14_gram63_left_eq : splitChild? row14881Orientation.signs box14881_14_gram63_run0 0 0 1 11 (115014037267989) false = box14881_14_gram63_left := by decide +kernel

def box14881_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_run0 0 0 1 11 (115014037267989) true).map Grid.toRows)
def box14881_14_gram63_right : Option (Grid 12) := box14881_14_gram63_rightRows.map Grid.ofRows
theorem box14881_14_gram63_right_eq : splitChild? row14881Orientation.signs box14881_14_gram63_run0 0 0 1 11 (115014037267989) true = box14881_14_gram63_right := by decide +kernel

theorem box14881_14_gram73_run : box14881_14_gram63_right.bind (run row14881Orientation.signs 0 0x0) = box14881_14_gram63_right :=
  run_from_zero row14881Orientation.signs 0 box14881_14_gram63_right

def box14881_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_right 0 0 1 11 (122122749332619) false).map Grid.toRows)
def box14881_14_gram73_left : Option (Grid 12) := box14881_14_gram73_leftRows.map Grid.ofRows
theorem box14881_14_gram73_left_eq : splitChild? row14881Orientation.signs box14881_14_gram63_right 0 0 1 11 (122122749332619) false = box14881_14_gram73_left := by decide +kernel

def box14881_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_14_gram63_right 0 0 1 11 (122122749332619) true).map Grid.toRows)
def box14881_14_gram73_right : Option (Grid 12) := box14881_14_gram73_rightRows.map Grid.ofRows
theorem box14881_14_gram73_right_eq : splitChild? row14881Orientation.signs box14881_14_gram63_right 0 0 1 11 (122122749332619) true = box14881_14_gram73_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
