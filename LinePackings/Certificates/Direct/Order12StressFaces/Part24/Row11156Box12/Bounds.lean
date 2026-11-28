module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11156_12_start : Option (Grid 12) := box11156_12_startRows.map Grid.ofRows
theorem box11156_12_start_eq : (some (angleStart row11156Pattern row11156Cuts (208221114021707, 208590549928640))) = box11156_12_start := by decide +kernel

def box11156_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_start.bind (run row11156Orientation.signs 4 0x84a9a142a0427261))).map Grid.toRows)
def box11156_12_gram0_run0 : Option (Grid 12) := box11156_12_gram0_run0Rows.map Grid.ofRows
theorem box11156_12_gram0_run0_eq : (box11156_12_start.bind (run row11156Orientation.signs 4 0x84a9a142a0427261)) = box11156_12_gram0_run0 := by decide +kernel

theorem box11156_12_gram0_run : box11156_12_start.bind (run row11156Orientation.signs 4 0x84a9a142a0427261) = box11156_12_gram0_run0 :=
  box11156_12_gram0_run0_eq

def box11156_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram0_run0 0 0 3 6 (112729784878013) false).map Grid.toRows)
def box11156_12_gram0_left : Option (Grid 12) := box11156_12_gram0_leftRows.map Grid.ofRows
theorem box11156_12_gram0_left_eq : splitChild? row11156Orientation.signs box11156_12_gram0_run0 0 0 3 6 (112729784878013) false = box11156_12_gram0_left := by decide +kernel

def box11156_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram0_run0 0 0 3 6 (112729784878013) true).map Grid.toRows)
def box11156_12_gram0_right : Option (Grid 12) := box11156_12_gram0_rightRows.map Grid.ofRows
theorem box11156_12_gram0_right_eq : splitChild? row11156Orientation.signs box11156_12_gram0_run0 0 0 3 6 (112729784878013) true = box11156_12_gram0_right := by decide +kernel

theorem box11156_12_gram1_run : box11156_12_gram0_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram0_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram0_left

def box11156_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram0_left 0 0 3 4 (104622441789191) false).map Grid.toRows)
def box11156_12_gram1_left : Option (Grid 12) := box11156_12_gram1_leftRows.map Grid.ofRows
theorem box11156_12_gram1_left_eq : splitChild? row11156Orientation.signs box11156_12_gram0_left 0 0 3 4 (104622441789191) false = box11156_12_gram1_left := by decide +kernel

def box11156_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram0_left 0 0 3 4 (104622441789191) true).map Grid.toRows)
def box11156_12_gram1_right : Option (Grid 12) := box11156_12_gram1_rightRows.map Grid.ofRows
theorem box11156_12_gram1_right_eq : splitChild? row11156Orientation.signs box11156_12_gram0_left 0 0 3 4 (104622441789191) true = box11156_12_gram1_right := by decide +kernel

def box11156_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_12_gram1_left.bind (run row11156Orientation.signs 1 0x3210))).map Grid.toRows)
def box11156_12_gram2_run0 : Option (Grid 12) := box11156_12_gram2_run0Rows.map Grid.ofRows
theorem box11156_12_gram2_run0_eq : (box11156_12_gram1_left.bind (run row11156Orientation.signs 1 0x3210)) = box11156_12_gram2_run0 := by decide +kernel

theorem box11156_12_gram2_run : box11156_12_gram1_left.bind (run row11156Orientation.signs 1 0x3210) = box11156_12_gram2_run0 :=
  box11156_12_gram2_run0_eq

def box11156_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_run0 0 0 3 6 (69658973181235) false).map Grid.toRows)
def box11156_12_gram2_left : Option (Grid 12) := box11156_12_gram2_leftRows.map Grid.ofRows
theorem box11156_12_gram2_left_eq : splitChild? row11156Orientation.signs box11156_12_gram2_run0 0 0 3 6 (69658973181235) false = box11156_12_gram2_left := by decide +kernel

def box11156_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_run0 0 0 3 6 (69658973181235) true).map Grid.toRows)
def box11156_12_gram2_right : Option (Grid 12) := box11156_12_gram2_rightRows.map Grid.ofRows
theorem box11156_12_gram2_right_eq : splitChild? row11156Orientation.signs box11156_12_gram2_run0 0 0 3 6 (69658973181235) true = box11156_12_gram2_right := by decide +kernel

theorem box11156_12_gram20_run : box11156_12_gram2_right.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram2_right :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram2_right

def box11156_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_right 0 0 3 4 (65605301636824) false).map Grid.toRows)
def box11156_12_gram20_left : Option (Grid 12) := box11156_12_gram20_leftRows.map Grid.ofRows
theorem box11156_12_gram20_left_eq : splitChild? row11156Orientation.signs box11156_12_gram2_right 0 0 3 4 (65605301636824) false = box11156_12_gram20_left := by decide +kernel

def box11156_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram2_right 0 0 3 4 (65605301636824) true).map Grid.toRows)
def box11156_12_gram20_right : Option (Grid 12) := box11156_12_gram20_rightRows.map Grid.ofRows
theorem box11156_12_gram20_right_eq : splitChild? row11156Orientation.signs box11156_12_gram2_right 0 0 3 4 (65605301636824) true = box11156_12_gram20_right := by decide +kernel

theorem box11156_12_gram21_run : box11156_12_gram20_left.bind (run row11156Orientation.signs 0 0x0) = box11156_12_gram20_left :=
  run_from_zero row11156Orientation.signs 0 box11156_12_gram20_left

def box11156_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram20_left 0 0 3 6 (91194379029624) false).map Grid.toRows)
def box11156_12_gram21_left : Option (Grid 12) := box11156_12_gram21_leftRows.map Grid.ofRows
theorem box11156_12_gram21_left_eq : splitChild? row11156Orientation.signs box11156_12_gram20_left 0 0 3 6 (91194379029624) false = box11156_12_gram21_left := by decide +kernel

def box11156_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_12_gram20_left 0 0 3 6 (91194379029624) true).map Grid.toRows)
def box11156_12_gram21_right : Option (Grid 12) := box11156_12_gram21_rightRows.map Grid.ofRows
theorem box11156_12_gram21_right_eq : splitChild? row11156Orientation.signs box11156_12_gram20_left 0 0 3 6 (91194379029624) true = box11156_12_gram21_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
