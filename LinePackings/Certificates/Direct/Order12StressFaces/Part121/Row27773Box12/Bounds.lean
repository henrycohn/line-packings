module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27773 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27773_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27773Pattern row27773Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27773_12_start : Option (Grid 12) := box27773_12_startRows.map Grid.ofRows
theorem box27773_12_start_eq : (some (angleStart row27773Pattern row27773Cuts (208221114021707, 208590549928640))) = box27773_12_start := by decide +kernel

def box27773_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_start.bind (run row27773Orientation.signs 8 0x21303210a6b4b764b2649264a7812130))).map Grid.toRows)
def box27773_12_gram0_run0 : Option (Grid 12) := box27773_12_gram0_run0Rows.map Grid.ofRows
theorem box27773_12_gram0_run0_eq : (box27773_12_start.bind (run row27773Orientation.signs 8 0x21303210a6b4b764b2649264a7812130)) = box27773_12_gram0_run0 := by decide +kernel

theorem box27773_12_gram0_run : box27773_12_start.bind (run row27773Orientation.signs 8 0x21303210a6b4b764b2649264a7812130) = box27773_12_gram0_run0 :=
  box27773_12_gram0_run0_eq

def box27773_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_run0 0 0 0 5 (119621583717204) false).map Grid.toRows)
def box27773_12_gram0_left : Option (Grid 12) := box27773_12_gram0_leftRows.map Grid.ofRows
theorem box27773_12_gram0_left_eq : splitChild? row27773Orientation.signs box27773_12_gram0_run0 0 0 0 5 (119621583717204) false = box27773_12_gram0_left := by decide +kernel

def box27773_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_run0 0 0 0 5 (119621583717204) true).map Grid.toRows)
def box27773_12_gram0_right : Option (Grid 12) := box27773_12_gram0_rightRows.map Grid.ofRows
theorem box27773_12_gram0_right_eq : splitChild? row27773Orientation.signs box27773_12_gram0_run0 0 0 0 5 (119621583717204) true = box27773_12_gram0_right := by decide +kernel

theorem box27773_12_gram1_run : box27773_12_gram0_left.bind (run row27773Orientation.signs 0 0x0) = box27773_12_gram0_left :=
  run_from_zero row27773Orientation.signs 0 box27773_12_gram0_left

def box27773_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_left 0 0 1 2 (90789704607014) false).map Grid.toRows)
def box27773_12_gram1_left : Option (Grid 12) := box27773_12_gram1_leftRows.map Grid.ofRows
theorem box27773_12_gram1_left_eq : splitChild? row27773Orientation.signs box27773_12_gram0_left 0 0 1 2 (90789704607014) false = box27773_12_gram1_left := by decide +kernel

def box27773_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_left 0 0 1 2 (90789704607014) true).map Grid.toRows)
def box27773_12_gram1_right : Option (Grid 12) := box27773_12_gram1_rightRows.map Grid.ofRows
theorem box27773_12_gram1_right_eq : splitChild? row27773Orientation.signs box27773_12_gram0_left 0 0 1 2 (90789704607014) true = box27773_12_gram1_right := by decide +kernel

def box27773_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_12_gram2_run0 : Option (Grid 12) := box27773_12_gram2_run0Rows.map Grid.ofRows
theorem box27773_12_gram2_run0_eq : (box27773_12_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_12_gram2_run0 := by decide +kernel

theorem box27773_12_gram2_run : box27773_12_gram1_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_12_gram2_run0 :=
  box27773_12_gram2_run0_eq

def box27773_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram2_run0 0 0 0 5 (75137100611486) false).map Grid.toRows)
def box27773_12_gram2_left : Option (Grid 12) := box27773_12_gram2_leftRows.map Grid.ofRows
theorem box27773_12_gram2_left_eq : splitChild? row27773Orientation.signs box27773_12_gram2_run0 0 0 0 5 (75137100611486) false = box27773_12_gram2_left := by decide +kernel

def box27773_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram2_run0 0 0 0 5 (75137100611486) true).map Grid.toRows)
def box27773_12_gram2_right : Option (Grid 12) := box27773_12_gram2_rightRows.map Grid.ofRows
theorem box27773_12_gram2_right_eq : splitChild? row27773Orientation.signs box27773_12_gram2_run0 0 0 0 5 (75137100611486) true = box27773_12_gram2_right := by decide +kernel

theorem box27773_12_gram8_run : box27773_12_gram2_right.bind (run row27773Orientation.signs 0 0x0) = box27773_12_gram2_right :=
  run_from_zero row27773Orientation.signs 0 box27773_12_gram2_right

def box27773_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram2_right 0 0 1 2 (58688933045736) false).map Grid.toRows)
def box27773_12_gram8_left : Option (Grid 12) := box27773_12_gram8_leftRows.map Grid.ofRows
theorem box27773_12_gram8_left_eq : splitChild? row27773Orientation.signs box27773_12_gram2_right 0 0 1 2 (58688933045736) false = box27773_12_gram8_left := by decide +kernel

def box27773_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram2_right 0 0 1 2 (58688933045736) true).map Grid.toRows)
def box27773_12_gram8_right : Option (Grid 12) := box27773_12_gram8_rightRows.map Grid.ofRows
theorem box27773_12_gram8_right_eq : splitChild? row27773Orientation.signs box27773_12_gram2_right 0 0 1 2 (58688933045736) true = box27773_12_gram8_right := by decide +kernel

theorem box27773_12_gram58_run : box27773_12_gram0_right.bind (run row27773Orientation.signs 0 0x0) = box27773_12_gram0_right :=
  run_from_zero row27773Orientation.signs 0 box27773_12_gram0_right

def box27773_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_right 0 0 1 2 (90789704607014) false).map Grid.toRows)
def box27773_12_gram58_left : Option (Grid 12) := box27773_12_gram58_leftRows.map Grid.ofRows
theorem box27773_12_gram58_left_eq : splitChild? row27773Orientation.signs box27773_12_gram0_right 0 0 1 2 (90789704607014) false = box27773_12_gram58_left := by decide +kernel

def box27773_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram0_right 0 0 1 2 (90789704607014) true).map Grid.toRows)
def box27773_12_gram58_right : Option (Grid 12) := box27773_12_gram58_rightRows.map Grid.ofRows
theorem box27773_12_gram58_right_eq : splitChild? row27773Orientation.signs box27773_12_gram0_right 0 0 1 2 (90789704607014) true = box27773_12_gram58_right := by decide +kernel

def box27773_12_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram58_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
def box27773_12_gram59_run0 : Option (Grid 12) := box27773_12_gram59_run0Rows.map Grid.ofRows
theorem box27773_12_gram59_run0_eq : (box27773_12_gram58_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_12_gram59_run0 := by decide +kernel

theorem box27773_12_gram59_run : box27773_12_gram58_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_12_gram59_run0 :=
  box27773_12_gram59_run0_eq

def box27773_12_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram59_run0 0 0 0 5 (164106066822922) false).map Grid.toRows)
def box27773_12_gram59_left : Option (Grid 12) := box27773_12_gram59_leftRows.map Grid.ofRows
theorem box27773_12_gram59_left_eq : splitChild? row27773Orientation.signs box27773_12_gram59_run0 0 0 0 5 (164106066822922) false = box27773_12_gram59_left := by decide +kernel

def box27773_12_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram59_run0 0 0 0 5 (164106066822922) true).map Grid.toRows)
def box27773_12_gram59_right : Option (Grid 12) := box27773_12_gram59_rightRows.map Grid.ofRows
theorem box27773_12_gram59_right_eq : splitChild? row27773Orientation.signs box27773_12_gram59_run0 0 0 0 5 (164106066822922) true = box27773_12_gram59_right := by decide +kernel

def box27773_12_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_12_gram59_left.bind (run row27773Orientation.signs 1 0x4051))).map Grid.toRows)
def box27773_12_gram60_run0 : Option (Grid 12) := box27773_12_gram60_run0Rows.map Grid.ofRows
theorem box27773_12_gram60_run0_eq : (box27773_12_gram59_left.bind (run row27773Orientation.signs 1 0x4051)) = box27773_12_gram60_run0 := by decide +kernel

theorem box27773_12_gram60_run : box27773_12_gram59_left.bind (run row27773Orientation.signs 1 0x4051) = box27773_12_gram60_run0 :=
  box27773_12_gram60_run0_eq

def box27773_12_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram60_run0 0 0 1 2 (58688933045736) false).map Grid.toRows)
def box27773_12_gram60_left : Option (Grid 12) := box27773_12_gram60_leftRows.map Grid.ofRows
theorem box27773_12_gram60_left_eq : splitChild? row27773Orientation.signs box27773_12_gram60_run0 0 0 1 2 (58688933045736) false = box27773_12_gram60_left := by decide +kernel

def box27773_12_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_12_gram60_run0 0 0 1 2 (58688933045736) true).map Grid.toRows)
def box27773_12_gram60_right : Option (Grid 12) := box27773_12_gram60_rightRows.map Grid.ofRows
theorem box27773_12_gram60_right_eq : splitChild? row27773Orientation.signs box27773_12_gram60_run0 0 0 1 2 (58688933045736) true = box27773_12_gram60_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
