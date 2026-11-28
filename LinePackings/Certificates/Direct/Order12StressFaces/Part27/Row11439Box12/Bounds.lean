module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11439Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11439 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11439_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11439Pattern row11439Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11439_12_start : Option (Grid 12) := box11439_12_startRows.map Grid.ofRows
theorem box11439_12_start_eq : (some (angleStart row11439Pattern row11439Cuts (208221114021707, 208590549928640))) = box11439_12_start := by decide +kernel

def box11439_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11439_12_start.bind (run row11439Orientation.signs 5 0x21304253637240313270))).map Grid.toRows)
def box11439_12_gram0_run0 : Option (Grid 12) := box11439_12_gram0_run0Rows.map Grid.ofRows
theorem box11439_12_gram0_run0_eq : (box11439_12_start.bind (run row11439Orientation.signs 5 0x21304253637240313270)) = box11439_12_gram0_run0 := by decide +kernel

theorem box11439_12_gram0_run : box11439_12_start.bind (run row11439Orientation.signs 5 0x21304253637240313270) = box11439_12_gram0_run0 :=
  box11439_12_gram0_run0_eq

def box11439_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_run0 0 0 3 10 (-117589355706549) false).map Grid.toRows)
def box11439_12_gram0_left : Option (Grid 12) := box11439_12_gram0_leftRows.map Grid.ofRows
theorem box11439_12_gram0_left_eq : splitChild? row11439Orientation.signs box11439_12_gram0_run0 0 0 3 10 (-117589355706549) false = box11439_12_gram0_left := by decide +kernel

def box11439_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_run0 0 0 3 10 (-117589355706549) true).map Grid.toRows)
def box11439_12_gram0_right : Option (Grid 12) := box11439_12_gram0_rightRows.map Grid.ofRows
theorem box11439_12_gram0_right_eq : splitChild? row11439Orientation.signs box11439_12_gram0_run0 0 0 3 10 (-117589355706549) true = box11439_12_gram0_right := by decide +kernel

theorem box11439_12_gram1_run : box11439_12_gram0_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram0_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram0_left

def box11439_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_left 0 0 3 5 (-115628117891555) false).map Grid.toRows)
def box11439_12_gram1_left : Option (Grid 12) := box11439_12_gram1_leftRows.map Grid.ofRows
theorem box11439_12_gram1_left_eq : splitChild? row11439Orientation.signs box11439_12_gram0_left 0 0 3 5 (-115628117891555) false = box11439_12_gram1_left := by decide +kernel

def box11439_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram0_left 0 0 3 5 (-115628117891555) true).map Grid.toRows)
def box11439_12_gram1_right : Option (Grid 12) := box11439_12_gram1_rightRows.map Grid.ofRows
theorem box11439_12_gram1_right_eq : splitChild? row11439Orientation.signs box11439_12_gram0_left 0 0 3 5 (-115628117891555) true = box11439_12_gram1_right := by decide +kernel

theorem box11439_12_gram3_run : box11439_12_gram1_right.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram1_right :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram1_right

def box11439_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram1_right 0 0 0 5 (113718984572452) false).map Grid.toRows)
def box11439_12_gram3_left : Option (Grid 12) := box11439_12_gram3_leftRows.map Grid.ofRows
theorem box11439_12_gram3_left_eq : splitChild? row11439Orientation.signs box11439_12_gram1_right 0 0 0 5 (113718984572452) false = box11439_12_gram3_left := by decide +kernel

def box11439_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram1_right 0 0 0 5 (113718984572452) true).map Grid.toRows)
def box11439_12_gram3_right : Option (Grid 12) := box11439_12_gram3_rightRows.map Grid.ofRows
theorem box11439_12_gram3_right_eq : splitChild? row11439Orientation.signs box11439_12_gram1_right 0 0 0 5 (113718984572452) true = box11439_12_gram3_right := by decide +kernel

theorem box11439_12_gram4_run : box11439_12_gram3_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram3_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram3_left

def box11439_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram3_left 0 0 3 10 (-163089952817595) false).map Grid.toRows)
def box11439_12_gram4_left : Option (Grid 12) := box11439_12_gram4_leftRows.map Grid.ofRows
theorem box11439_12_gram4_left_eq : splitChild? row11439Orientation.signs box11439_12_gram3_left 0 0 3 10 (-163089952817595) false = box11439_12_gram4_left := by decide +kernel

def box11439_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram3_left 0 0 3 10 (-163089952817595) true).map Grid.toRows)
def box11439_12_gram4_right : Option (Grid 12) := box11439_12_gram4_rightRows.map Grid.ofRows
theorem box11439_12_gram4_right_eq : splitChild? row11439Orientation.signs box11439_12_gram3_left 0 0 3 10 (-163089952817595) true = box11439_12_gram4_right := by decide +kernel

theorem box11439_12_gram5_run : box11439_12_gram4_left.bind (run row11439Orientation.signs 0 0x0) = box11439_12_gram4_left :=
  run_from_zero row11439Orientation.signs 0 box11439_12_gram4_left

def box11439_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram4_left 0 0 3 5 (-71108139688007) false).map Grid.toRows)
def box11439_12_gram5_left : Option (Grid 12) := box11439_12_gram5_leftRows.map Grid.ofRows
theorem box11439_12_gram5_left_eq : splitChild? row11439Orientation.signs box11439_12_gram4_left 0 0 3 5 (-71108139688007) false = box11439_12_gram5_left := by decide +kernel

def box11439_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11439Orientation.signs box11439_12_gram4_left 0 0 3 5 (-71108139688007) true).map Grid.toRows)
def box11439_12_gram5_right : Option (Grid 12) := box11439_12_gram5_rightRows.map Grid.ofRows
theorem box11439_12_gram5_right_eq : splitChild? row11439Orientation.signs box11439_12_gram4_left 0 0 3 5 (-71108139688007) true = box11439_12_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
