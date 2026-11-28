module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box14881_11_start : Option (Grid 12) := box14881_11_startRows.map Grid.ofRows
theorem box14881_11_start_eq : (some (angleStart row14881Pattern row14881Cuts (207851678114774, 208221114021707))) = box14881_11_start := by decide +kernel

def box14881_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_start.bind (run row14881Orientation.signs 18 0xb285321082b5b2852130321082b5b28582b5b285948021303210b09782b5b2754081b041))).map Grid.toRows)
def box14881_11_gram0_run0 : Option (Grid 12) := box14881_11_gram0_run0Rows.map Grid.ofRows
theorem box14881_11_gram0_run0_eq : (box14881_11_start.bind (run row14881Orientation.signs 18 0xb285321082b5b2852130321082b5b28582b5b285948021303210b09782b5b2754081b041)) = box14881_11_gram0_run0 := by decide +kernel

theorem box14881_11_gram0_run : box14881_11_start.bind (run row14881Orientation.signs 18 0xb285321082b5b2852130321082b5b28582b5b285948021303210b09782b5b2754081b041) = box14881_11_gram0_run0 :=
  box14881_11_gram0_run0_eq

def box14881_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram0_run0 0 0 3 11 (-131671306096734) false).map Grid.toRows)
def box14881_11_gram0_left : Option (Grid 12) := box14881_11_gram0_leftRows.map Grid.ofRows
theorem box14881_11_gram0_left_eq : splitChild? row14881Orientation.signs box14881_11_gram0_run0 0 0 3 11 (-131671306096734) false = box14881_11_gram0_left := by decide +kernel

def box14881_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram0_run0 0 0 3 11 (-131671306096734) true).map Grid.toRows)
def box14881_11_gram0_right : Option (Grid 12) := box14881_11_gram0_rightRows.map Grid.ofRows
theorem box14881_11_gram0_right_eq : splitChild? row14881Orientation.signs box14881_11_gram0_run0 0 0 3 11 (-131671306096734) true = box14881_11_gram0_right := by decide +kernel

def box14881_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_11_gram0_right.bind (run row14881Orientation.signs 1 0x5183))).map Grid.toRows)
def box14881_11_gram4_run0 : Option (Grid 12) := box14881_11_gram4_run0Rows.map Grid.ofRows
theorem box14881_11_gram4_run0_eq : (box14881_11_gram0_right.bind (run row14881Orientation.signs 1 0x5183)) = box14881_11_gram4_run0 := by decide +kernel

theorem box14881_11_gram4_run : box14881_11_gram0_right.bind (run row14881Orientation.signs 1 0x5183) = box14881_11_gram4_run0 :=
  box14881_11_gram4_run0_eq

def box14881_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_run0 0 0 1 11 (101301570918105) false).map Grid.toRows)
def box14881_11_gram4_left : Option (Grid 12) := box14881_11_gram4_leftRows.map Grid.ofRows
theorem box14881_11_gram4_left_eq : splitChild? row14881Orientation.signs box14881_11_gram4_run0 0 0 1 11 (101301570918105) false = box14881_11_gram4_left := by decide +kernel

def box14881_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_run0 0 0 1 11 (101301570918105) true).map Grid.toRows)
def box14881_11_gram4_right : Option (Grid 12) := box14881_11_gram4_rightRows.map Grid.ofRows
theorem box14881_11_gram4_right_eq : splitChild? row14881Orientation.signs box14881_11_gram4_run0 0 0 1 11 (101301570918105) true = box14881_11_gram4_right := by decide +kernel

theorem box14881_11_gram16_run : box14881_11_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram4_right

def box14881_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_right 0 0 3 11 (-93396402134247) false).map Grid.toRows)
def box14881_11_gram16_left : Option (Grid 12) := box14881_11_gram16_leftRows.map Grid.ofRows
theorem box14881_11_gram16_left_eq : splitChild? row14881Orientation.signs box14881_11_gram4_right 0 0 3 11 (-93396402134247) false = box14881_11_gram16_left := by decide +kernel

def box14881_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram4_right 0 0 3 11 (-93396402134247) true).map Grid.toRows)
def box14881_11_gram16_right : Option (Grid 12) := box14881_11_gram16_rightRows.map Grid.ofRows
theorem box14881_11_gram16_right_eq : splitChild? row14881Orientation.signs box14881_11_gram4_right 0 0 3 11 (-93396402134247) true = box14881_11_gram16_right := by decide +kernel

theorem box14881_11_gram26_run : box14881_11_gram16_right.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram16_right :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram16_right

def box14881_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram16_right 0 0 1 11 (131726018455499) false).map Grid.toRows)
def box14881_11_gram26_left : Option (Grid 12) := box14881_11_gram26_leftRows.map Grid.ofRows
theorem box14881_11_gram26_left_eq : splitChild? row14881Orientation.signs box14881_11_gram16_right 0 0 1 11 (131726018455499) false = box14881_11_gram26_left := by decide +kernel

def box14881_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram16_right 0 0 1 11 (131726018455499) true).map Grid.toRows)
def box14881_11_gram26_right : Option (Grid 12) := box14881_11_gram26_rightRows.map Grid.ofRows
theorem box14881_11_gram26_right_eq : splitChild? row14881Orientation.signs box14881_11_gram16_right 0 0 1 11 (131726018455499) true = box14881_11_gram26_right := by decide +kernel

theorem box14881_11_gram27_run : box14881_11_gram26_left.bind (run row14881Orientation.signs 0 0x0) = box14881_11_gram26_left :=
  run_from_zero row14881Orientation.signs 0 box14881_11_gram26_left

def box14881_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram26_left 0 0 3 11 (-75851772542383) false).map Grid.toRows)
def box14881_11_gram27_left : Option (Grid 12) := box14881_11_gram27_leftRows.map Grid.ofRows
theorem box14881_11_gram27_left_eq : splitChild? row14881Orientation.signs box14881_11_gram26_left 0 0 3 11 (-75851772542383) false = box14881_11_gram27_left := by decide +kernel

def box14881_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_11_gram26_left 0 0 3 11 (-75851772542383) true).map Grid.toRows)
def box14881_11_gram27_right : Option (Grid 12) := box14881_11_gram27_rightRows.map Grid.ofRows
theorem box14881_11_gram27_right_eq : splitChild? row14881Orientation.signs box14881_11_gram26_left 0 0 3 11 (-75851772542383) true = box14881_11_gram27_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
