module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part47.Row14881Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14881 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14881_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14881Pattern row14881Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box14881_13_start : Option (Grid 12) := box14881_13_startRows.map Grid.ofRows
theorem box14881_13_start_eq : (some (angleStart row14881Pattern row14881Cuts (208590549928640, 208959985835573))) = box14881_13_start := by decide +kernel

def box14881_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_start.bind (run row14881Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28582b5b0814081))).map Grid.toRows)
def box14881_13_gram0_run0 : Option (Grid 12) := box14881_13_gram0_run0Rows.map Grid.ofRows
theorem box14881_13_gram0_run0_eq : (box14881_13_start.bind (run row14881Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28582b5b0814081)) = box14881_13_gram0_run0 := by decide +kernel

theorem box14881_13_gram0_run : box14881_13_start.bind (run row14881Orientation.signs 12 0xb2852130321082b5b2852130321082b5b28582b5b0814081) = box14881_13_gram0_run0 :=
  box14881_13_gram0_run0_eq

def box14881_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram0_run0 0 0 3 11 (-132953571114188) false).map Grid.toRows)
def box14881_13_gram0_left : Option (Grid 12) := box14881_13_gram0_leftRows.map Grid.ofRows
theorem box14881_13_gram0_left_eq : splitChild? row14881Orientation.signs box14881_13_gram0_run0 0 0 3 11 (-132953571114188) false = box14881_13_gram0_left := by decide +kernel

def box14881_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram0_run0 0 0 3 11 (-132953571114188) true).map Grid.toRows)
def box14881_13_gram0_right : Option (Grid 12) := box14881_13_gram0_rightRows.map Grid.ofRows
theorem box14881_13_gram0_right_eq : splitChild? row14881Orientation.signs box14881_13_gram0_run0 0 0 3 11 (-132953571114188) true = box14881_13_gram0_right := by decide +kernel

def box14881_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14881_13_gram0_right.bind (run row14881Orientation.signs 1 0x5183))).map Grid.toRows)
def box14881_13_gram4_run0 : Option (Grid 12) := box14881_13_gram4_run0Rows.map Grid.ofRows
theorem box14881_13_gram4_run0_eq : (box14881_13_gram0_right.bind (run row14881Orientation.signs 1 0x5183)) = box14881_13_gram4_run0 := by decide +kernel

theorem box14881_13_gram4_run : box14881_13_gram0_right.bind (run row14881Orientation.signs 1 0x5183) = box14881_13_gram4_run0 :=
  box14881_13_gram4_run0_eq

def box14881_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_run0 0 0 1 11 (100967502390311) false).map Grid.toRows)
def box14881_13_gram4_left : Option (Grid 12) := box14881_13_gram4_leftRows.map Grid.ofRows
theorem box14881_13_gram4_left_eq : splitChild? row14881Orientation.signs box14881_13_gram4_run0 0 0 1 11 (100967502390311) false = box14881_13_gram4_left := by decide +kernel

def box14881_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_run0 0 0 1 11 (100967502390311) true).map Grid.toRows)
def box14881_13_gram4_right : Option (Grid 12) := box14881_13_gram4_rightRows.map Grid.ofRows
theorem box14881_13_gram4_right_eq : splitChild? row14881Orientation.signs box14881_13_gram4_run0 0 0 1 11 (100967502390311) true = box14881_13_gram4_right := by decide +kernel

theorem box14881_13_gram22_run : box14881_13_gram4_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram4_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram4_right

def box14881_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_right 0 0 3 11 (-94950363753496) false).map Grid.toRows)
def box14881_13_gram22_left : Option (Grid 12) := box14881_13_gram22_leftRows.map Grid.ofRows
theorem box14881_13_gram22_left_eq : splitChild? row14881Orientation.signs box14881_13_gram4_right 0 0 3 11 (-94950363753496) false = box14881_13_gram22_left := by decide +kernel

def box14881_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram4_right 0 0 3 11 (-94950363753496) true).map Grid.toRows)
def box14881_13_gram22_right : Option (Grid 12) := box14881_13_gram22_rightRows.map Grid.ofRows
theorem box14881_13_gram22_right_eq : splitChild? row14881Orientation.signs box14881_13_gram4_right 0 0 3 11 (-94950363753496) true = box14881_13_gram22_right := by decide +kernel

theorem box14881_13_gram30_run : box14881_13_gram22_right.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram22_right :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram22_right

def box14881_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram22_right 0 0 1 11 (130067968862316) false).map Grid.toRows)
def box14881_13_gram30_left : Option (Grid 12) := box14881_13_gram30_leftRows.map Grid.ofRows
theorem box14881_13_gram30_left_eq : splitChild? row14881Orientation.signs box14881_13_gram22_right 0 0 1 11 (130067968862316) false = box14881_13_gram30_left := by decide +kernel

def box14881_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram22_right 0 0 1 11 (130067968862316) true).map Grid.toRows)
def box14881_13_gram30_right : Option (Grid 12) := box14881_13_gram30_rightRows.map Grid.ofRows
theorem box14881_13_gram30_right_eq : splitChild? row14881Orientation.signs box14881_13_gram22_right 0 0 1 11 (130067968862316) true = box14881_13_gram30_right := by decide +kernel

theorem box14881_13_gram31_run : box14881_13_gram30_left.bind (run row14881Orientation.signs 0 0x0) = box14881_13_gram30_left :=
  run_from_zero row14881Orientation.signs 0 box14881_13_gram30_left

def box14881_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram30_left 0 0 3 11 (-77611228554257) false).map Grid.toRows)
def box14881_13_gram31_left : Option (Grid 12) := box14881_13_gram31_leftRows.map Grid.ofRows
theorem box14881_13_gram31_left_eq : splitChild? row14881Orientation.signs box14881_13_gram30_left 0 0 3 11 (-77611228554257) false = box14881_13_gram31_left := by decide +kernel

def box14881_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14881Orientation.signs box14881_13_gram30_left 0 0 3 11 (-77611228554257) true).map Grid.toRows)
def box14881_13_gram31_right : Option (Grid 12) := box14881_13_gram31_rightRows.map Grid.ofRows
theorem box14881_13_gram31_right_eq : splitChild? row14881Orientation.signs box14881_13_gram30_left 0 0 3 11 (-77611228554257) true = box14881_13_gram31_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
