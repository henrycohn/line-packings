module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (204157319045446, 204342036998912)))).map Grid.toRows)
def box12112_2_start : Option (Grid 12) := box12112_2_startRows.map Grid.ofRows
theorem box12112_2_start_eq : (some (angleStart row12112Pattern row12112Cuts (204157319045446, 204342036998912))) = box12112_2_start := by decide +kernel

def box12112_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_start.bind (run row12112Orientation.signs 3 0x3210b3874031))).map Grid.toRows)
def box12112_2_gram0_run0 : Option (Grid 12) := box12112_2_gram0_run0Rows.map Grid.ofRows
theorem box12112_2_gram0_run0_eq : (box12112_2_start.bind (run row12112Orientation.signs 3 0x3210b3874031)) = box12112_2_gram0_run0 := by decide +kernel

theorem box12112_2_gram0_run : box12112_2_start.bind (run row12112Orientation.signs 3 0x3210b3874031) = box12112_2_gram0_run0 :=
  box12112_2_gram0_run0_eq

def box12112_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_run0 0 0 3 6 (10258084792570) false).map Grid.toRows)
def box12112_2_gram0_left : Option (Grid 12) := box12112_2_gram0_leftRows.map Grid.ofRows
theorem box12112_2_gram0_left_eq : splitChild? row12112Orientation.signs box12112_2_gram0_run0 0 0 3 6 (10258084792570) false = box12112_2_gram0_left := by decide +kernel

def box12112_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_run0 0 0 3 6 (10258084792570) true).map Grid.toRows)
def box12112_2_gram0_right : Option (Grid 12) := box12112_2_gram0_rightRows.map Grid.ofRows
theorem box12112_2_gram0_right_eq : splitChild? row12112Orientation.signs box12112_2_gram0_run0 0 0 3 6 (10258084792570) true = box12112_2_gram0_right := by decide +kernel

theorem box12112_2_gram1_run : box12112_2_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram0_left

def box12112_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_left 0 0 3 6 (-86783891310601) false).map Grid.toRows)
def box12112_2_gram1_left : Option (Grid 12) := box12112_2_gram1_leftRows.map Grid.ofRows
theorem box12112_2_gram1_left_eq : splitChild? row12112Orientation.signs box12112_2_gram0_left 0 0 3 6 (-86783891310601) false = box12112_2_gram1_left := by decide +kernel

def box12112_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_left 0 0 3 6 (-86783891310601) true).map Grid.toRows)
def box12112_2_gram1_right : Option (Grid 12) := box12112_2_gram1_rightRows.map Grid.ofRows
theorem box12112_2_gram1_right_eq : splitChild? row12112Orientation.signs box12112_2_gram0_left 0 0 3 6 (-86783891310601) true = box12112_2_gram1_right := by decide +kernel

theorem box12112_2_gram57_run : box12112_2_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram1_right

def box12112_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram1_right 0 0 2 8 (-109511385614276) false).map Grid.toRows)
def box12112_2_gram57_left : Option (Grid 12) := box12112_2_gram57_leftRows.map Grid.ofRows
theorem box12112_2_gram57_left_eq : splitChild? row12112Orientation.signs box12112_2_gram1_right 0 0 2 8 (-109511385614276) false = box12112_2_gram57_left := by decide +kernel

def box12112_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram1_right 0 0 2 8 (-109511385614276) true).map Grid.toRows)
def box12112_2_gram57_right : Option (Grid 12) := box12112_2_gram57_rightRows.map Grid.ofRows
theorem box12112_2_gram57_right_eq : splitChild? row12112Orientation.signs box12112_2_gram1_right 0 0 2 8 (-109511385614276) true = box12112_2_gram57_right := by decide +kernel

def box12112_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram57_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_2_gram58_run0 : Option (Grid 12) := box12112_2_gram58_run0Rows.map Grid.ofRows
theorem box12112_2_gram58_run0_eq : (box12112_2_gram57_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_2_gram58_run0 := by decide +kernel

theorem box12112_2_gram58_run : box12112_2_gram57_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_2_gram58_run0 :=
  box12112_2_gram58_run0_eq

def box12112_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram58_run0 0 0 2 3 (77334155482886) false).map Grid.toRows)
def box12112_2_gram58_left : Option (Grid 12) := box12112_2_gram58_leftRows.map Grid.ofRows
theorem box12112_2_gram58_left_eq : splitChild? row12112Orientation.signs box12112_2_gram58_run0 0 0 2 3 (77334155482886) false = box12112_2_gram58_left := by decide +kernel

def box12112_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram58_run0 0 0 2 3 (77334155482886) true).map Grid.toRows)
def box12112_2_gram58_right : Option (Grid 12) := box12112_2_gram58_rightRows.map Grid.ofRows
theorem box12112_2_gram58_right_eq : splitChild? row12112Orientation.signs box12112_2_gram58_run0 0 0 2 3 (77334155482886) true = box12112_2_gram58_right := by decide +kernel

def box12112_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram58_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_2_gram59_run0 : Option (Grid 12) := box12112_2_gram59_run0Rows.map Grid.ofRows
theorem box12112_2_gram59_run0_eq : (box12112_2_gram58_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_2_gram59_run0 := by decide +kernel

theorem box12112_2_gram59_run : box12112_2_gram58_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_2_gram59_run0 :=
  box12112_2_gram59_run0_eq

def box12112_2_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram59_run0 0 0 3 6 (-38262903259016) false).map Grid.toRows)
def box12112_2_gram59_left : Option (Grid 12) := box12112_2_gram59_leftRows.map Grid.ofRows
theorem box12112_2_gram59_left_eq : splitChild? row12112Orientation.signs box12112_2_gram59_run0 0 0 3 6 (-38262903259016) false = box12112_2_gram59_left := by decide +kernel

def box12112_2_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram59_run0 0 0 3 6 (-38262903259016) true).map Grid.toRows)
def box12112_2_gram59_right : Option (Grid 12) := box12112_2_gram59_rightRows.map Grid.ofRows
theorem box12112_2_gram59_right_eq : splitChild? row12112Orientation.signs box12112_2_gram59_run0 0 0 3 6 (-38262903259016) true = box12112_2_gram59_right := by decide +kernel

def box12112_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram59_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_2_gram103_run0 : Option (Grid 12) := box12112_2_gram103_run0Rows.map Grid.ofRows
theorem box12112_2_gram103_run0_eq : (box12112_2_gram59_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_2_gram103_run0 := by decide +kernel

theorem box12112_2_gram103_run : box12112_2_gram59_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_2_gram103_run0 :=
  box12112_2_gram103_run0_eq

def box12112_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram103_run0 0 0 2 8 (-156926711306594) false).map Grid.toRows)
def box12112_2_gram103_left : Option (Grid 12) := box12112_2_gram103_leftRows.map Grid.ofRows
theorem box12112_2_gram103_left_eq : splitChild? row12112Orientation.signs box12112_2_gram103_run0 0 0 2 8 (-156926711306594) false = box12112_2_gram103_left := by decide +kernel

def box12112_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram103_run0 0 0 2 8 (-156926711306594) true).map Grid.toRows)
def box12112_2_gram103_right : Option (Grid 12) := box12112_2_gram103_rightRows.map Grid.ofRows
theorem box12112_2_gram103_right_eq : splitChild? row12112Orientation.signs box12112_2_gram103_run0 0 0 2 8 (-156926711306594) true = box12112_2_gram103_right := by decide +kernel

theorem box12112_2_gram133_run : box12112_2_gram103_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram103_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram103_right

def box12112_2_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram103_right 0 0 2 3 (46007444856263) false).map Grid.toRows)
def box12112_2_gram133_left : Option (Grid 12) := box12112_2_gram133_leftRows.map Grid.ofRows
theorem box12112_2_gram133_left_eq : splitChild? row12112Orientation.signs box12112_2_gram103_right 0 0 2 3 (46007444856263) false = box12112_2_gram133_left := by decide +kernel

def box12112_2_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram103_right 0 0 2 3 (46007444856263) true).map Grid.toRows)
def box12112_2_gram133_right : Option (Grid 12) := box12112_2_gram133_rightRows.map Grid.ofRows
theorem box12112_2_gram133_right_eq : splitChild? row12112Orientation.signs box12112_2_gram103_right 0 0 2 3 (46007444856263) true = box12112_2_gram133_right := by decide +kernel

theorem box12112_2_gram175_run : box12112_2_gram57_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram57_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram57_right

def box12112_2_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram57_right 0 0 2 3 (81446250295613) false).map Grid.toRows)
def box12112_2_gram175_left : Option (Grid 12) := box12112_2_gram175_leftRows.map Grid.ofRows
theorem box12112_2_gram175_left_eq : splitChild? row12112Orientation.signs box12112_2_gram57_right 0 0 2 3 (81446250295613) false = box12112_2_gram175_left := by decide +kernel

def box12112_2_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram57_right 0 0 2 3 (81446250295613) true).map Grid.toRows)
def box12112_2_gram175_right : Option (Grid 12) := box12112_2_gram175_rightRows.map Grid.ofRows
theorem box12112_2_gram175_right_eq : splitChild? row12112Orientation.signs box12112_2_gram57_right 0 0 2 3 (81446250295613) true = box12112_2_gram175_right := by decide +kernel

theorem box12112_2_gram250_run : box12112_2_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram0_right

def box12112_2_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_right 0 0 3 6 (107300060895741) false).map Grid.toRows)
def box12112_2_gram250_left : Option (Grid 12) := box12112_2_gram250_leftRows.map Grid.ofRows
theorem box12112_2_gram250_left_eq : splitChild? row12112Orientation.signs box12112_2_gram0_right 0 0 3 6 (107300060895741) false = box12112_2_gram250_left := by decide +kernel

def box12112_2_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram0_right 0 0 3 6 (107300060895741) true).map Grid.toRows)
def box12112_2_gram250_right : Option (Grid 12) := box12112_2_gram250_rightRows.map Grid.ofRows
theorem box12112_2_gram250_right_eq : splitChild? row12112Orientation.signs box12112_2_gram0_right 0 0 3 6 (107300060895741) true = box12112_2_gram250_right := by decide +kernel

theorem box12112_2_gram251_run : box12112_2_gram250_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram250_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram250_left

def box12112_2_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram250_left 0 0 2 8 (-109511385614276) false).map Grid.toRows)
def box12112_2_gram251_left : Option (Grid 12) := box12112_2_gram251_leftRows.map Grid.ofRows
theorem box12112_2_gram251_left_eq : splitChild? row12112Orientation.signs box12112_2_gram250_left 0 0 2 8 (-109511385614276) false = box12112_2_gram251_left := by decide +kernel

def box12112_2_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram250_left 0 0 2 8 (-109511385614276) true).map Grid.toRows)
def box12112_2_gram251_right : Option (Grid 12) := box12112_2_gram251_rightRows.map Grid.ofRows
theorem box12112_2_gram251_right_eq : splitChild? row12112Orientation.signs box12112_2_gram250_left 0 0 2 8 (-109511385614276) true = box12112_2_gram251_right := by decide +kernel

theorem box12112_2_gram252_run : box12112_2_gram251_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram251_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram251_left

def box12112_2_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram251_left 0 0 2 3 (77334155482886) false).map Grid.toRows)
def box12112_2_gram252_left : Option (Grid 12) := box12112_2_gram252_leftRows.map Grid.ofRows
theorem box12112_2_gram252_left_eq : splitChild? row12112Orientation.signs box12112_2_gram251_left 0 0 2 3 (77334155482886) false = box12112_2_gram252_left := by decide +kernel

def box12112_2_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram251_left 0 0 2 3 (77334155482886) true).map Grid.toRows)
def box12112_2_gram252_right : Option (Grid 12) := box12112_2_gram252_rightRows.map Grid.ofRows
theorem box12112_2_gram252_right_eq : splitChild? row12112Orientation.signs box12112_2_gram251_left 0 0 2 3 (77334155482886) true = box12112_2_gram252_right := by decide +kernel

theorem box12112_2_gram253_run : box12112_2_gram252_left.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram252_left :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram252_left

def box12112_2_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram252_left 0 0 3 6 (58779072844155) false).map Grid.toRows)
def box12112_2_gram253_left : Option (Grid 12) := box12112_2_gram253_leftRows.map Grid.ofRows
theorem box12112_2_gram253_left_eq : splitChild? row12112Orientation.signs box12112_2_gram252_left 0 0 3 6 (58779072844155) false = box12112_2_gram253_left := by decide +kernel

def box12112_2_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram252_left 0 0 3 6 (58779072844155) true).map Grid.toRows)
def box12112_2_gram253_right : Option (Grid 12) := box12112_2_gram253_rightRows.map Grid.ofRows
theorem box12112_2_gram253_right_eq : splitChild? row12112Orientation.signs box12112_2_gram252_left 0 0 3 6 (58779072844155) true = box12112_2_gram253_right := by decide +kernel

def box12112_2_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram253_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_2_gram254_run0 : Option (Grid 12) := box12112_2_gram254_run0Rows.map Grid.ofRows
theorem box12112_2_gram254_run0_eq : (box12112_2_gram253_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_2_gram254_run0 := by decide +kernel

theorem box12112_2_gram254_run : box12112_2_gram253_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_2_gram254_run0 :=
  box12112_2_gram254_run0_eq

def box12112_2_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram254_run0 0 0 2 8 (-156926711306594) false).map Grid.toRows)
def box12112_2_gram254_left : Option (Grid 12) := box12112_2_gram254_leftRows.map Grid.ofRows
theorem box12112_2_gram254_left_eq : splitChild? row12112Orientation.signs box12112_2_gram254_run0 0 0 2 8 (-156926711306594) false = box12112_2_gram254_left := by decide +kernel

def box12112_2_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram254_run0 0 0 2 8 (-156926711306594) true).map Grid.toRows)
def box12112_2_gram254_right : Option (Grid 12) := box12112_2_gram254_rightRows.map Grid.ofRows
theorem box12112_2_gram254_right_eq : splitChild? row12112Orientation.signs box12112_2_gram254_run0 0 0 2 8 (-156926711306594) true = box12112_2_gram254_right := by decide +kernel

def box12112_2_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram253_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_2_gram301_run0 : Option (Grid 12) := box12112_2_gram301_run0Rows.map Grid.ofRows
theorem box12112_2_gram301_run0_eq : (box12112_2_gram253_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_2_gram301_run0 := by decide +kernel

theorem box12112_2_gram301_run : box12112_2_gram253_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_2_gram301_run0 :=
  box12112_2_gram301_run0_eq

def box12112_2_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram301_run0 0 0 2 8 (-156926711306594) false).map Grid.toRows)
def box12112_2_gram301_left : Option (Grid 12) := box12112_2_gram301_leftRows.map Grid.ofRows
theorem box12112_2_gram301_left_eq : splitChild? row12112Orientation.signs box12112_2_gram301_run0 0 0 2 8 (-156926711306594) false = box12112_2_gram301_left := by decide +kernel

def box12112_2_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram301_run0 0 0 2 8 (-156926711306594) true).map Grid.toRows)
def box12112_2_gram301_right : Option (Grid 12) := box12112_2_gram301_rightRows.map Grid.ofRows
theorem box12112_2_gram301_right_eq : splitChild? row12112Orientation.signs box12112_2_gram301_run0 0 0 2 8 (-156926711306594) true = box12112_2_gram301_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
