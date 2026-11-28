module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27034 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27034_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27034Pattern row27034Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27034_13_start : Option (Grid 12) := box27034_13_startRows.map Grid.ofRows
theorem box27034_13_start_eq : (some (angleStart row27034Pattern row27034Cuts (208590549928640, 208959985835573))) = box27034_13_start := by decide +kernel

def box27034_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_start.bind (run row27034Orientation.signs 9 0x42103210213032102130321021303210b051))).map Grid.toRows)
def box27034_13_gram0_run0 : Option (Grid 12) := box27034_13_gram0_run0Rows.map Grid.ofRows
theorem box27034_13_gram0_run0_eq : (box27034_13_start.bind (run row27034Orientation.signs 9 0x42103210213032102130321021303210b051)) = box27034_13_gram0_run0 := by decide +kernel

theorem box27034_13_gram0_run : box27034_13_start.bind (run row27034Orientation.signs 9 0x42103210213032102130321021303210b051) = box27034_13_gram0_run0 :=
  box27034_13_gram0_run0_eq

def box27034_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_run0 0 0 0 11 (22680978096615) false).map Grid.toRows)
def box27034_13_gram0_left : Option (Grid 12) := box27034_13_gram0_leftRows.map Grid.ofRows
theorem box27034_13_gram0_left_eq : splitChild? row27034Orientation.signs box27034_13_gram0_run0 0 0 0 11 (22680978096615) false = box27034_13_gram0_left := by decide +kernel

def box27034_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_run0 0 0 0 11 (22680978096615) true).map Grid.toRows)
def box27034_13_gram0_right : Option (Grid 12) := box27034_13_gram0_rightRows.map Grid.ofRows
theorem box27034_13_gram0_right_eq : splitChild? row27034Orientation.signs box27034_13_gram0_run0 0 0 0 11 (22680978096615) true = box27034_13_gram0_right := by decide +kernel

theorem box27034_13_gram1_run : box27034_13_gram0_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram0_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram0_left

def box27034_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_left 0 0 0 11 (-70458525772864) false).map Grid.toRows)
def box27034_13_gram1_left : Option (Grid 12) := box27034_13_gram1_leftRows.map Grid.ofRows
theorem box27034_13_gram1_left_eq : splitChild? row27034Orientation.signs box27034_13_gram0_left 0 0 0 11 (-70458525772864) false = box27034_13_gram1_left := by decide +kernel

def box27034_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_left 0 0 0 11 (-70458525772864) true).map Grid.toRows)
def box27034_13_gram1_right : Option (Grid 12) := box27034_13_gram1_rightRows.map Grid.ofRows
theorem box27034_13_gram1_right_eq : splitChild? row27034Orientation.signs box27034_13_gram0_left 0 0 0 11 (-70458525772864) true = box27034_13_gram1_right := by decide +kernel

theorem box27034_13_gram5_run : box27034_13_gram1_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram1_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram1_right

def box27034_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram1_right 0 0 4 6 (-118321138968951) false).map Grid.toRows)
def box27034_13_gram5_left : Option (Grid 12) := box27034_13_gram5_leftRows.map Grid.ofRows
theorem box27034_13_gram5_left_eq : splitChild? row27034Orientation.signs box27034_13_gram1_right 0 0 4 6 (-118321138968951) false = box27034_13_gram5_left := by decide +kernel

def box27034_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram1_right 0 0 4 6 (-118321138968951) true).map Grid.toRows)
def box27034_13_gram5_right : Option (Grid 12) := box27034_13_gram5_rightRows.map Grid.ofRows
theorem box27034_13_gram5_right_eq : splitChild? row27034Orientation.signs box27034_13_gram1_right 0 0 4 6 (-118321138968951) true = box27034_13_gram5_right := by decide +kernel

theorem box27034_13_gram140_run : box27034_13_gram0_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram0_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram0_right

def box27034_13_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_right 0 0 0 11 (115820481966094) false).map Grid.toRows)
def box27034_13_gram140_left : Option (Grid 12) := box27034_13_gram140_leftRows.map Grid.ofRows
theorem box27034_13_gram140_left_eq : splitChild? row27034Orientation.signs box27034_13_gram0_right 0 0 0 11 (115820481966094) false = box27034_13_gram140_left := by decide +kernel

def box27034_13_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram0_right 0 0 0 11 (115820481966094) true).map Grid.toRows)
def box27034_13_gram140_right : Option (Grid 12) := box27034_13_gram140_rightRows.map Grid.ofRows
theorem box27034_13_gram140_right_eq : splitChild? row27034Orientation.signs box27034_13_gram0_right 0 0 0 11 (115820481966094) true = box27034_13_gram140_right := by decide +kernel

theorem box27034_13_gram141_run : box27034_13_gram140_left.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram140_left :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram140_left

def box27034_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram140_left 0 0 0 6 (118321138968950) false).map Grid.toRows)
def box27034_13_gram141_left : Option (Grid 12) := box27034_13_gram141_leftRows.map Grid.ofRows
theorem box27034_13_gram141_left_eq : splitChild? row27034Orientation.signs box27034_13_gram140_left 0 0 0 6 (118321138968950) false = box27034_13_gram141_left := by decide +kernel

def box27034_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram140_left 0 0 0 6 (118321138968950) true).map Grid.toRows)
def box27034_13_gram141_right : Option (Grid 12) := box27034_13_gram141_rightRows.map Grid.ofRows
theorem box27034_13_gram141_right_eq : splitChild? row27034Orientation.signs box27034_13_gram140_left 0 0 0 6 (118321138968950) true = box27034_13_gram141_right := by decide +kernel

def box27034_13_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_13_gram141_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
def box27034_13_gram243_run0 : Option (Grid 12) := box27034_13_gram243_run0Rows.map Grid.ofRows
theorem box27034_13_gram243_run0_eq : (box27034_13_gram141_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_13_gram243_run0 := by decide +kernel

theorem box27034_13_gram243_run : box27034_13_gram141_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_13_gram243_run0 :=
  box27034_13_gram243_run0_eq

def box27034_13_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram243_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
def box27034_13_gram243_left : Option (Grid 12) := box27034_13_gram243_leftRows.map Grid.ofRows
theorem box27034_13_gram243_left_eq : splitChild? row27034Orientation.signs box27034_13_gram243_run0 0 0 4 6 (-118321138968951) false = box27034_13_gram243_left := by decide +kernel

def box27034_13_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram243_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
def box27034_13_gram243_right : Option (Grid 12) := box27034_13_gram243_rightRows.map Grid.ofRows
theorem box27034_13_gram243_right_eq : splitChild? row27034Orientation.signs box27034_13_gram243_run0 0 0 4 6 (-118321138968951) true = box27034_13_gram243_right := by decide +kernel

theorem box27034_13_gram384_run : box27034_13_gram140_right.bind (run row27034Orientation.signs 0 0x0) = box27034_13_gram140_right :=
  run_from_zero row27034Orientation.signs 0 box27034_13_gram140_right

def box27034_13_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram140_right 0 0 0 6 (118321138968950) false).map Grid.toRows)
def box27034_13_gram384_left : Option (Grid 12) := box27034_13_gram384_leftRows.map Grid.ofRows
theorem box27034_13_gram384_left_eq : splitChild? row27034Orientation.signs box27034_13_gram140_right 0 0 0 6 (118321138968950) false = box27034_13_gram384_left := by decide +kernel

def box27034_13_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_13_gram140_right 0 0 0 6 (118321138968950) true).map Grid.toRows)
def box27034_13_gram384_right : Option (Grid 12) := box27034_13_gram384_rightRows.map Grid.ofRows
theorem box27034_13_gram384_right_eq : splitChild? row27034Orientation.signs box27034_13_gram140_right 0 0 0 6 (118321138968950) true = box27034_13_gram384_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
