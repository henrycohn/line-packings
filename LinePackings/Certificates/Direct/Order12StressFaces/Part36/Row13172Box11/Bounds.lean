module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box13172_11_start : Option (Grid 12) := box13172_11_startRows.map Grid.ofRows
theorem box13172_11_start_eq : (some (angleStart row13172Pattern row13172Cuts (207851678114774, 208221114021707))) = box13172_11_start := by decide +kernel

def box13172_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_11_start.bind (run row13172Orientation.signs 11 0xb08686b984b942a7a9b6b085a574b7a2a3726372a072))).map Grid.toRows)
def box13172_11_gram0_run0 : Option (Grid 12) := box13172_11_gram0_run0Rows.map Grid.ofRows
theorem box13172_11_gram0_run0_eq : (box13172_11_start.bind (run row13172Orientation.signs 11 0xb08686b984b942a7a9b6b085a574b7a2a3726372a072)) = box13172_11_gram0_run0 := by decide +kernel

theorem box13172_11_gram0_run : box13172_11_start.bind (run row13172Orientation.signs 11 0xb08686b984b942a7a9b6b085a574b7a2a3726372a072) = box13172_11_gram0_run0 :=
  box13172_11_gram0_run0_eq

def box13172_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram0_run0 0 0 3 4 (110096251819132) false).map Grid.toRows)
def box13172_11_gram0_left : Option (Grid 12) := box13172_11_gram0_leftRows.map Grid.ofRows
theorem box13172_11_gram0_left_eq : splitChild? row13172Orientation.signs box13172_11_gram0_run0 0 0 3 4 (110096251819132) false = box13172_11_gram0_left := by decide +kernel

def box13172_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram0_run0 0 0 3 4 (110096251819132) true).map Grid.toRows)
def box13172_11_gram0_right : Option (Grid 12) := box13172_11_gram0_rightRows.map Grid.ofRows
theorem box13172_11_gram0_right_eq : splitChild? row13172Orientation.signs box13172_11_gram0_run0 0 0 3 4 (110096251819132) true = box13172_11_gram0_right := by decide +kernel

theorem box13172_11_gram1_run : box13172_11_gram0_left.bind (run row13172Orientation.signs 0 0x0) = box13172_11_gram0_left :=
  run_from_zero row13172Orientation.signs 0 box13172_11_gram0_left

def box13172_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram0_left 0 0 3 10 (-123895734610639) false).map Grid.toRows)
def box13172_11_gram1_left : Option (Grid 12) := box13172_11_gram1_leftRows.map Grid.ofRows
theorem box13172_11_gram1_left_eq : splitChild? row13172Orientation.signs box13172_11_gram0_left 0 0 3 10 (-123895734610639) false = box13172_11_gram1_left := by decide +kernel

def box13172_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram0_left 0 0 3 10 (-123895734610639) true).map Grid.toRows)
def box13172_11_gram1_right : Option (Grid 12) := box13172_11_gram1_rightRows.map Grid.ofRows
theorem box13172_11_gram1_right_eq : splitChild? row13172Orientation.signs box13172_11_gram0_left 0 0 3 10 (-123895734610639) true = box13172_11_gram1_right := by decide +kernel

theorem box13172_11_gram15_run : box13172_11_gram1_right.bind (run row13172Orientation.signs 0 0x0) = box13172_11_gram1_right :=
  run_from_zero row13172Orientation.signs 0 box13172_11_gram1_right

def box13172_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram1_right 0 0 3 4 (67796111112115) false).map Grid.toRows)
def box13172_11_gram15_left : Option (Grid 12) := box13172_11_gram15_leftRows.map Grid.ofRows
theorem box13172_11_gram15_left_eq : splitChild? row13172Orientation.signs box13172_11_gram1_right 0 0 3 4 (67796111112115) false = box13172_11_gram15_left := by decide +kernel

def box13172_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_11_gram1_right 0 0 3 4 (67796111112115) true).map Grid.toRows)
def box13172_11_gram15_right : Option (Grid 12) := box13172_11_gram15_rightRows.map Grid.ofRows
theorem box13172_11_gram15_right_eq : splitChild? row13172Orientation.signs box13172_11_gram1_right 0 0 3 4 (67796111112115) true = box13172_11_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
