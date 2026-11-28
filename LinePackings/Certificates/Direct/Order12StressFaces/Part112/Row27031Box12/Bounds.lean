module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27031_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27031Pattern row27031Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27031_12_start : Option (Grid 12) := box27031_12_startRows.map Grid.ofRows
theorem box27031_12_start_eq : (some (angleStart row27031Pattern row27031Cuts (208221114021707, 208590549928640))) = box27031_12_start := by decide +kernel

def box27031_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_start.bind (run row27031Orientation.signs 7 0x213042103210213032102130a083))).map Grid.toRows)
def box27031_12_gram0_run0 : Option (Grid 12) := box27031_12_gram0_run0Rows.map Grid.ofRows
theorem box27031_12_gram0_run0_eq : (box27031_12_start.bind (run row27031Orientation.signs 7 0x213042103210213032102130a083)) = box27031_12_gram0_run0 := by decide +kernel

theorem box27031_12_gram0_run : box27031_12_start.bind (run row27031Orientation.signs 7 0x213042103210213032102130a083) = box27031_12_gram0_run0 :=
  box27031_12_gram0_run0_eq

def box27031_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_run0 0 0 0 10 (-21879687275173) false).map Grid.toRows)
def box27031_12_gram0_left : Option (Grid 12) := box27031_12_gram0_leftRows.map Grid.ofRows
theorem box27031_12_gram0_left_eq : splitChild? row27031Orientation.signs box27031_12_gram0_run0 0 0 0 10 (-21879687275173) false = box27031_12_gram0_left := by decide +kernel

def box27031_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_run0 0 0 0 10 (-21879687275173) true).map Grid.toRows)
def box27031_12_gram0_right : Option (Grid 12) := box27031_12_gram0_rightRows.map Grid.ofRows
theorem box27031_12_gram0_right_eq : splitChild? row27031Orientation.signs box27031_12_gram0_run0 0 0 0 10 (-21879687275173) true = box27031_12_gram0_right := by decide +kernel

theorem box27031_12_gram1_run : box27031_12_gram0_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram0_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram0_left

def box27031_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_left 0 0 0 10 (-115235118601907) false).map Grid.toRows)
def box27031_12_gram1_left : Option (Grid 12) := box27031_12_gram1_leftRows.map Grid.ofRows
theorem box27031_12_gram1_left_eq : splitChild? row27031Orientation.signs box27031_12_gram0_left 0 0 0 10 (-115235118601907) false = box27031_12_gram1_left := by decide +kernel

def box27031_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_left 0 0 0 10 (-115235118601907) true).map Grid.toRows)
def box27031_12_gram1_right : Option (Grid 12) := box27031_12_gram1_rightRows.map Grid.ofRows
theorem box27031_12_gram1_right_eq : splitChild? row27031Orientation.signs box27031_12_gram0_left 0 0 0 10 (-115235118601907) true = box27031_12_gram1_right := by decide +kernel

theorem box27031_12_gram2_run : box27031_12_gram1_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram1_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram1_left

def box27031_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram1_left 0 0 0 7 (117589355706549) false).map Grid.toRows)
def box27031_12_gram2_left : Option (Grid 12) := box27031_12_gram2_leftRows.map Grid.ofRows
theorem box27031_12_gram2_left_eq : splitChild? row27031Orientation.signs box27031_12_gram1_left 0 0 0 7 (117589355706549) false = box27031_12_gram2_left := by decide +kernel

def box27031_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram1_left 0 0 0 7 (117589355706549) true).map Grid.toRows)
def box27031_12_gram2_right : Option (Grid 12) := box27031_12_gram2_rightRows.map Grid.ofRows
theorem box27031_12_gram2_right_eq : splitChild? row27031Orientation.signs box27031_12_gram1_left 0 0 0 7 (117589355706549) true = box27031_12_gram2_right := by decide +kernel

theorem box27031_12_gram107_run : box27031_12_gram1_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram1_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram1_right

def box27031_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram1_right 0 0 0 7 (117589355706549) false).map Grid.toRows)
def box27031_12_gram107_left : Option (Grid 12) := box27031_12_gram107_leftRows.map Grid.ofRows
theorem box27031_12_gram107_left_eq : splitChild? row27031Orientation.signs box27031_12_gram1_right 0 0 0 7 (117589355706549) false = box27031_12_gram107_left := by decide +kernel

def box27031_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram1_right 0 0 0 7 (117589355706549) true).map Grid.toRows)
def box27031_12_gram107_right : Option (Grid 12) := box27031_12_gram107_rightRows.map Grid.ofRows
theorem box27031_12_gram107_right_eq : splitChild? row27031Orientation.signs box27031_12_gram1_right 0 0 0 7 (117589355706549) true = box27031_12_gram107_right := by decide +kernel

def box27031_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram107_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
def box27031_12_gram199_run0 : Option (Grid 12) := box27031_12_gram199_run0Rows.map Grid.ofRows
theorem box27031_12_gram199_run0_eq : (box27031_12_gram107_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram199_run0 := by decide +kernel

theorem box27031_12_gram199_run : box27031_12_gram107_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram199_run0 :=
  box27031_12_gram199_run0_eq

def box27031_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram199_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
def box27031_12_gram199_left : Option (Grid 12) := box27031_12_gram199_leftRows.map Grid.ofRows
theorem box27031_12_gram199_left_eq : splitChild? row27031Orientation.signs box27031_12_gram199_run0 0 0 4 7 (-117589355706549) false = box27031_12_gram199_left := by decide +kernel

def box27031_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram199_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
def box27031_12_gram199_right : Option (Grid 12) := box27031_12_gram199_rightRows.map Grid.ofRows
theorem box27031_12_gram199_right_eq : splitChild? row27031Orientation.signs box27031_12_gram199_run0 0 0 4 7 (-117589355706549) true = box27031_12_gram199_right := by decide +kernel

theorem box27031_12_gram346_run : box27031_12_gram0_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram0_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram0_right

def box27031_12_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_right 0 0 0 10 (71475744051560) false).map Grid.toRows)
def box27031_12_gram346_left : Option (Grid 12) := box27031_12_gram346_leftRows.map Grid.ofRows
theorem box27031_12_gram346_left_eq : splitChild? row27031Orientation.signs box27031_12_gram0_right 0 0 0 10 (71475744051560) false = box27031_12_gram346_left := by decide +kernel

def box27031_12_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram0_right 0 0 0 10 (71475744051560) true).map Grid.toRows)
def box27031_12_gram346_right : Option (Grid 12) := box27031_12_gram346_rightRows.map Grid.ofRows
theorem box27031_12_gram346_right_eq : splitChild? row27031Orientation.signs box27031_12_gram0_right 0 0 0 10 (71475744051560) true = box27031_12_gram346_right := by decide +kernel

theorem box27031_12_gram347_run : box27031_12_gram346_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram346_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram346_left

def box27031_12_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram346_left 0 0 4 7 (-117589355706549) false).map Grid.toRows)
def box27031_12_gram347_left : Option (Grid 12) := box27031_12_gram347_leftRows.map Grid.ofRows
theorem box27031_12_gram347_left_eq : splitChild? row27031Orientation.signs box27031_12_gram346_left 0 0 4 7 (-117589355706549) false = box27031_12_gram347_left := by decide +kernel

def box27031_12_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram346_left 0 0 4 7 (-117589355706549) true).map Grid.toRows)
def box27031_12_gram347_right : Option (Grid 12) := box27031_12_gram347_rightRows.map Grid.ofRows
theorem box27031_12_gram347_right_eq : splitChild? row27031Orientation.signs box27031_12_gram346_left 0 0 4 7 (-117589355706549) true = box27031_12_gram347_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
