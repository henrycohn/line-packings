module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12134Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12134 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12134_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12134Pattern row12134Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12134_13_start : Option (Grid 12) := box12134_13_startRows.map Grid.ofRows
theorem box12134_13_start_eq : (some (angleStart row12134Pattern row12134Cuts (208590549928640, 208959985835573))) = box12134_13_start := by decide +kernel

def box12134_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12134_13_start.bind (run row12134Orientation.signs 15 0x321021303210b895213032102130321095b865b2213096b586b592b5b765))).map Grid.toRows)
def box12134_13_gram0_run0 : Option (Grid 12) := box12134_13_gram0_run0Rows.map Grid.ofRows
theorem box12134_13_gram0_run0_eq : (box12134_13_start.bind (run row12134Orientation.signs 15 0x321021303210b895213032102130321095b865b2213096b586b592b5b765)) = box12134_13_gram0_run0 := by decide +kernel

theorem box12134_13_gram0_run : box12134_13_start.bind (run row12134Orientation.signs 15 0x321021303210b895213032102130321095b865b2213096b586b592b5b765) = box12134_13_gram0_run0 :=
  box12134_13_gram0_run0_eq

def box12134_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_run0 0 0 3 9 (118321138968950) false).map Grid.toRows)
def box12134_13_gram0_left : Option (Grid 12) := box12134_13_gram0_leftRows.map Grid.ofRows
theorem box12134_13_gram0_left_eq : splitChild? row12134Orientation.signs box12134_13_gram0_run0 0 0 3 9 (118321138968950) false = box12134_13_gram0_left := by decide +kernel

def box12134_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_run0 0 0 3 9 (118321138968950) true).map Grid.toRows)
def box12134_13_gram0_right : Option (Grid 12) := box12134_13_gram0_rightRows.map Grid.ofRows
theorem box12134_13_gram0_right_eq : splitChild? row12134Orientation.signs box12134_13_gram0_run0 0 0 3 9 (118321138968950) true = box12134_13_gram0_right := by decide +kernel

theorem box12134_13_gram1_run : box12134_13_gram0_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram0_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram0_left

def box12134_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_left 0 0 3 10 (-118321138968951) false).map Grid.toRows)
def box12134_13_gram1_left : Option (Grid 12) := box12134_13_gram1_leftRows.map Grid.ofRows
theorem box12134_13_gram1_left_eq : splitChild? row12134Orientation.signs box12134_13_gram0_left 0 0 3 10 (-118321138968951) false = box12134_13_gram1_left := by decide +kernel

def box12134_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_left 0 0 3 10 (-118321138968951) true).map Grid.toRows)
def box12134_13_gram1_right : Option (Grid 12) := box12134_13_gram1_rightRows.map Grid.ofRows
theorem box12134_13_gram1_right_eq : splitChild? row12134Orientation.signs box12134_13_gram0_left 0 0 3 10 (-118321138968951) true = box12134_13_gram1_right := by decide +kernel

theorem box12134_13_gram33_run : box12134_13_gram1_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram1_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram1_right

def box12134_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram1_right 0 0 9 10 (118321138968950) false).map Grid.toRows)
def box12134_13_gram33_left : Option (Grid 12) := box12134_13_gram33_leftRows.map Grid.ofRows
theorem box12134_13_gram33_left_eq : splitChild? row12134Orientation.signs box12134_13_gram1_right 0 0 9 10 (118321138968950) false = box12134_13_gram33_left := by decide +kernel

def box12134_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram1_right 0 0 9 10 (118321138968950) true).map Grid.toRows)
def box12134_13_gram33_right : Option (Grid 12) := box12134_13_gram33_rightRows.map Grid.ofRows
theorem box12134_13_gram33_right_eq : splitChild? row12134Orientation.signs box12134_13_gram1_right 0 0 9 10 (118321138968950) true = box12134_13_gram33_right := by decide +kernel

theorem box12134_13_gram110_run : box12134_13_gram0_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram0_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram0_right

def box12134_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_right 0 0 3 10 (-118321138968951) false).map Grid.toRows)
def box12134_13_gram110_left : Option (Grid 12) := box12134_13_gram110_leftRows.map Grid.ofRows
theorem box12134_13_gram110_left_eq : splitChild? row12134Orientation.signs box12134_13_gram0_right 0 0 3 10 (-118321138968951) false = box12134_13_gram110_left := by decide +kernel

def box12134_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram0_right 0 0 3 10 (-118321138968951) true).map Grid.toRows)
def box12134_13_gram110_right : Option (Grid 12) := box12134_13_gram110_rightRows.map Grid.ofRows
theorem box12134_13_gram110_right_eq : splitChild? row12134Orientation.signs box12134_13_gram0_right 0 0 3 10 (-118321138968951) true = box12134_13_gram110_right := by decide +kernel

theorem box12134_13_gram140_run : box12134_13_gram110_right.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram110_right :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram110_right

def box12134_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram110_right 0 0 9 10 (118321138968950) false).map Grid.toRows)
def box12134_13_gram140_left : Option (Grid 12) := box12134_13_gram140_leftRows.map Grid.ofRows
theorem box12134_13_gram140_left_eq : splitChild? row12134Orientation.signs box12134_13_gram110_right 0 0 9 10 (118321138968950) false = box12134_13_gram140_left := by decide +kernel

def box12134_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram110_right 0 0 9 10 (118321138968950) true).map Grid.toRows)
def box12134_13_gram140_right : Option (Grid 12) := box12134_13_gram140_rightRows.map Grid.ofRows
theorem box12134_13_gram140_right_eq : splitChild? row12134Orientation.signs box12134_13_gram110_right 0 0 9 10 (118321138968950) true = box12134_13_gram140_right := by decide +kernel

theorem box12134_13_gram141_run : box12134_13_gram140_left.bind (run row12134Orientation.signs 0 0x0) = box12134_13_gram140_left :=
  run_from_zero row12134Orientation.signs 0 box12134_13_gram140_left

def box12134_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram140_left 0 0 3 9 (163640562402261) false).map Grid.toRows)
def box12134_13_gram141_left : Option (Grid 12) := box12134_13_gram141_leftRows.map Grid.ofRows
theorem box12134_13_gram141_left_eq : splitChild? row12134Orientation.signs box12134_13_gram140_left 0 0 3 9 (163640562402261) false = box12134_13_gram141_left := by decide +kernel

def box12134_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12134Orientation.signs box12134_13_gram140_left 0 0 3 9 (163640562402261) true).map Grid.toRows)
def box12134_13_gram141_right : Option (Grid 12) := box12134_13_gram141_rightRows.map Grid.ofRows
theorem box12134_13_gram141_right_eq : splitChild? row12134Orientation.signs box12134_13_gram140_left 0 0 3 9 (163640562402261) true = box12134_13_gram141_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
