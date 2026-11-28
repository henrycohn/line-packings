module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27031_13_start : Option (Grid 12) := box27031_13_startRows.map Grid.ofRows
theorem box27031_13_start_eq : (some (angleStart row27031Pattern row27031Cuts (208590549928640, 208959985835573))) = box27031_13_start := by decide +kernel

def box27031_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_start.bind (run row27031Orientation.signs 9 0x42302130321021303210213032102130a083))).map Grid.toRows)
def box27031_13_gram0_run0 : Option (Grid 12) := box27031_13_gram0_run0Rows.map Grid.ofRows
theorem box27031_13_gram0_run0_eq : (box27031_13_start.bind (run row27031Orientation.signs 9 0x42302130321021303210213032102130a083)) = box27031_13_gram0_run0 := by decide +kernel

theorem box27031_13_gram0_run : box27031_13_start.bind (run row27031Orientation.signs 9 0x42302130321021303210213032102130a083) = box27031_13_gram0_run0 :=
  box27031_13_gram0_run0_eq

def box27031_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_run0 0 0 0 10 (-22680978096615) false).map Grid.toRows)
def box27031_13_gram0_left : Option (Grid 12) := box27031_13_gram0_leftRows.map Grid.ofRows
theorem box27031_13_gram0_left_eq : splitChild? row27031Orientation.signs box27031_13_gram0_run0 0 0 0 10 (-22680978096615) false = box27031_13_gram0_left := by decide +kernel

def box27031_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_run0 0 0 0 10 (-22680978096615) true).map Grid.toRows)
def box27031_13_gram0_right : Option (Grid 12) := box27031_13_gram0_rightRows.map Grid.ofRows
theorem box27031_13_gram0_right_eq : splitChild? row27031Orientation.signs box27031_13_gram0_run0 0 0 0 10 (-22680978096615) true = box27031_13_gram0_right := by decide +kernel

theorem box27031_13_gram1_run : box27031_13_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram0_left

def box27031_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_left 0 0 0 10 (-115820481966094) false).map Grid.toRows)
def box27031_13_gram1_left : Option (Grid 12) := box27031_13_gram1_leftRows.map Grid.ofRows
theorem box27031_13_gram1_left_eq : splitChild? row27031Orientation.signs box27031_13_gram0_left 0 0 0 10 (-115820481966094) false = box27031_13_gram1_left := by decide +kernel

def box27031_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_left 0 0 0 10 (-115820481966094) true).map Grid.toRows)
def box27031_13_gram1_right : Option (Grid 12) := box27031_13_gram1_rightRows.map Grid.ofRows
theorem box27031_13_gram1_right_eq : splitChild? row27031Orientation.signs box27031_13_gram0_left 0 0 0 10 (-115820481966094) true = box27031_13_gram1_right := by decide +kernel

theorem box27031_13_gram2_run : box27031_13_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram1_left

def box27031_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram1_left 0 0 0 7 (118321138968950) false).map Grid.toRows)
def box27031_13_gram2_left : Option (Grid 12) := box27031_13_gram2_leftRows.map Grid.ofRows
theorem box27031_13_gram2_left_eq : splitChild? row27031Orientation.signs box27031_13_gram1_left 0 0 0 7 (118321138968950) false = box27031_13_gram2_left := by decide +kernel

def box27031_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram1_left 0 0 0 7 (118321138968950) true).map Grid.toRows)
def box27031_13_gram2_right : Option (Grid 12) := box27031_13_gram2_rightRows.map Grid.ofRows
theorem box27031_13_gram2_right_eq : splitChild? row27031Orientation.signs box27031_13_gram1_left 0 0 0 7 (118321138968950) true = box27031_13_gram2_right := by decide +kernel

theorem box27031_13_gram105_run : box27031_13_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram1_right

def box27031_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram1_right 0 0 0 7 (118321138968950) false).map Grid.toRows)
def box27031_13_gram105_left : Option (Grid 12) := box27031_13_gram105_leftRows.map Grid.ofRows
theorem box27031_13_gram105_left_eq : splitChild? row27031Orientation.signs box27031_13_gram1_right 0 0 0 7 (118321138968950) false = box27031_13_gram105_left := by decide +kernel

def box27031_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram1_right 0 0 0 7 (118321138968950) true).map Grid.toRows)
def box27031_13_gram105_right : Option (Grid 12) := box27031_13_gram105_rightRows.map Grid.ofRows
theorem box27031_13_gram105_right_eq : splitChild? row27031Orientation.signs box27031_13_gram1_right 0 0 0 7 (118321138968950) true = box27031_13_gram105_right := by decide +kernel

def box27031_13_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_13_gram105_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_13_gram207_run0 : Option (Grid 12) := box27031_13_gram207_run0Rows.map Grid.ofRows
theorem box27031_13_gram207_run0_eq : (box27031_13_gram105_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_13_gram207_run0 := by decide +kernel

theorem box27031_13_gram207_run : box27031_13_gram105_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_13_gram207_run0 :=
  box27031_13_gram207_run0_eq

def box27031_13_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram207_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
def box27031_13_gram207_left : Option (Grid 12) := box27031_13_gram207_leftRows.map Grid.ofRows
theorem box27031_13_gram207_left_eq : splitChild? row27031Orientation.signs box27031_13_gram207_run0 0 0 4 7 (-118321138968951) false = box27031_13_gram207_left := by decide +kernel

def box27031_13_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram207_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
def box27031_13_gram207_right : Option (Grid 12) := box27031_13_gram207_rightRows.map Grid.ofRows
theorem box27031_13_gram207_right_eq : splitChild? row27031Orientation.signs box27031_13_gram207_run0 0 0 4 7 (-118321138968951) true = box27031_13_gram207_right := by decide +kernel

theorem box27031_13_gram352_run : box27031_13_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram0_right

def box27031_13_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_right 0 0 0 10 (70458525772864) false).map Grid.toRows)
def box27031_13_gram352_left : Option (Grid 12) := box27031_13_gram352_leftRows.map Grid.ofRows
theorem box27031_13_gram352_left_eq : splitChild? row27031Orientation.signs box27031_13_gram0_right 0 0 0 10 (70458525772864) false = box27031_13_gram352_left := by decide +kernel

def box27031_13_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram0_right 0 0 0 10 (70458525772864) true).map Grid.toRows)
def box27031_13_gram352_right : Option (Grid 12) := box27031_13_gram352_rightRows.map Grid.ofRows
theorem box27031_13_gram352_right_eq : splitChild? row27031Orientation.signs box27031_13_gram0_right 0 0 0 10 (70458525772864) true = box27031_13_gram352_right := by decide +kernel

theorem box27031_13_gram353_run : box27031_13_gram352_left.bind (run row27031Orientation.signs 0 0x0) = box27031_13_gram352_left :=
  run_from_zero row27031Orientation.signs 0 box27031_13_gram352_left

def box27031_13_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram352_left 0 0 4 7 (-118321138968951) false).map Grid.toRows)
def box27031_13_gram353_left : Option (Grid 12) := box27031_13_gram353_leftRows.map Grid.ofRows
theorem box27031_13_gram353_left_eq : splitChild? row27031Orientation.signs box27031_13_gram352_left 0 0 4 7 (-118321138968951) false = box27031_13_gram353_left := by decide +kernel

def box27031_13_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_13_gram352_left 0 0 4 7 (-118321138968951) true).map Grid.toRows)
def box27031_13_gram353_right : Option (Grid 12) := box27031_13_gram353_rightRows.map Grid.ofRows
theorem box27031_13_gram353_right_eq : splitChild? row27031Orientation.signs box27031_13_gram352_left 0 0 4 7 (-118321138968951) true = box27031_13_gram353_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
