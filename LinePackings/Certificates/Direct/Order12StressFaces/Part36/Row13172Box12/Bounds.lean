module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13172Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13172 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box13172_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13172Pattern row13172Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box13172_12_start : Option (Grid 12) := box13172_12_startRows.map Grid.ofRows
theorem box13172_12_start_eq : (some (angleStart row13172Pattern row13172Cuts (208221114021707, 208590549928640))) = box13172_12_start := by decide +kernel

def box13172_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b964b942a7a9b6b085a574b7a2a072))).map Grid.toRows)
def box13172_12_gram0_run0 : Option (Grid 12) := box13172_12_gram0_run0Rows.map Grid.ofRows
theorem box13172_12_gram0_run0_eq : (box13172_12_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b964b942a7a9b6b085a574b7a2a072)) = box13172_12_gram0_run0 := by decide +kernel

theorem box13172_12_gram0_run : box13172_12_start.bind (run row13172Orientation.signs 12 0x9286b086a27686b984b964b942a7a9b6b085a574b7a2a072) = box13172_12_gram0_run0 :=
  box13172_12_gram0_run0_eq

def box13172_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram0_run0 0 0 3 10 (-125259490421124) false).map Grid.toRows)
def box13172_12_gram0_left : Option (Grid 12) := box13172_12_gram0_leftRows.map Grid.ofRows
theorem box13172_12_gram0_left_eq : splitChild? row13172Orientation.signs box13172_12_gram0_run0 0 0 3 10 (-125259490421124) false = box13172_12_gram0_left := by decide +kernel

def box13172_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram0_run0 0 0 3 10 (-125259490421124) true).map Grid.toRows)
def box13172_12_gram0_right : Option (Grid 12) := box13172_12_gram0_rightRows.map Grid.ofRows
theorem box13172_12_gram0_right_eq : splitChild? row13172Orientation.signs box13172_12_gram0_run0 0 0 3 10 (-125259490421124) true = box13172_12_gram0_right := by decide +kernel

theorem box13172_12_gram18_run : box13172_12_gram0_right.bind (run row13172Orientation.signs 0 0x0) = box13172_12_gram0_right :=
  run_from_zero row13172Orientation.signs 0 box13172_12_gram0_right

def box13172_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram0_right 0 0 3 4 (109684606621736) false).map Grid.toRows)
def box13172_12_gram18_left : Option (Grid 12) := box13172_12_gram18_leftRows.map Grid.ofRows
theorem box13172_12_gram18_left_eq : splitChild? row13172Orientation.signs box13172_12_gram0_right 0 0 3 4 (109684606621736) false = box13172_12_gram18_left := by decide +kernel

def box13172_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram0_right 0 0 3 4 (109684606621736) true).map Grid.toRows)
def box13172_12_gram18_right : Option (Grid 12) := box13172_12_gram18_rightRows.map Grid.ofRows
theorem box13172_12_gram18_right_eq : splitChild? row13172Orientation.signs box13172_12_gram0_right 0 0 3 4 (109684606621736) true = box13172_12_gram18_right := by decide +kernel

theorem box13172_12_gram19_run : box13172_12_gram18_left.bind (run row13172Orientation.signs 0 0x0) = box13172_12_gram18_left :=
  run_from_zero row13172Orientation.signs 0 box13172_12_gram18_left

def box13172_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram18_left 0 0 3 10 (-83593960667366) false).map Grid.toRows)
def box13172_12_gram19_left : Option (Grid 12) := box13172_12_gram19_leftRows.map Grid.ofRows
theorem box13172_12_gram19_left_eq : splitChild? row13172Orientation.signs box13172_12_gram18_left 0 0 3 10 (-83593960667366) false = box13172_12_gram19_left := by decide +kernel

def box13172_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram18_left 0 0 3 10 (-83593960667366) true).map Grid.toRows)
def box13172_12_gram19_right : Option (Grid 12) := box13172_12_gram19_rightRows.map Grid.ofRows
theorem box13172_12_gram19_right_eq : splitChild? row13172Orientation.signs box13172_12_gram18_left 0 0 3 10 (-83593960667366) true = box13172_12_gram19_right := by decide +kernel

def box13172_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram19_left.bind (run row13172Orientation.signs 1 0x63a7))).map Grid.toRows)
def box13172_12_gram20_run0 : Option (Grid 12) := box13172_12_gram20_run0Rows.map Grid.ofRows
theorem box13172_12_gram20_run0_eq : (box13172_12_gram19_left.bind (run row13172Orientation.signs 1 0x63a7)) = box13172_12_gram20_run0 := by decide +kernel

theorem box13172_12_gram20_run : box13172_12_gram19_left.bind (run row13172Orientation.signs 1 0x63a7) = box13172_12_gram20_run0 :=
  box13172_12_gram20_run0_eq

def box13172_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram20_run0 0 0 3 4 (68136384053097) false).map Grid.toRows)
def box13172_12_gram20_left : Option (Grid 12) := box13172_12_gram20_leftRows.map Grid.ofRows
theorem box13172_12_gram20_left_eq : splitChild? row13172Orientation.signs box13172_12_gram20_run0 0 0 3 4 (68136384053097) false = box13172_12_gram20_left := by decide +kernel

def box13172_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram20_run0 0 0 3 4 (68136384053097) true).map Grid.toRows)
def box13172_12_gram20_right : Option (Grid 12) := box13172_12_gram20_rightRows.map Grid.ofRows
theorem box13172_12_gram20_right_eq : splitChild? row13172Orientation.signs box13172_12_gram20_run0 0 0 3 4 (68136384053097) true = box13172_12_gram20_right := by decide +kernel

def box13172_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13172_12_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031))).map Grid.toRows)
def box13172_12_gram28_run0 : Option (Grid 12) := box13172_12_gram28_run0Rows.map Grid.ofRows
theorem box13172_12_gram28_run0_eq : (box13172_12_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031)) = box13172_12_gram28_run0 := by decide +kernel

theorem box13172_12_gram28_run : box13172_12_gram20_right.bind (run row13172Orientation.signs 2 0xa0414031) = box13172_12_gram28_run0 :=
  box13172_12_gram28_run0_eq

def box13172_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram28_run0 0 0 3 10 (-104426725544245) false).map Grid.toRows)
def box13172_12_gram28_left : Option (Grid 12) := box13172_12_gram28_leftRows.map Grid.ofRows
theorem box13172_12_gram28_left_eq : splitChild? row13172Orientation.signs box13172_12_gram28_run0 0 0 3 10 (-104426725544245) false = box13172_12_gram28_left := by decide +kernel

def box13172_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13172Orientation.signs box13172_12_gram28_run0 0 0 3 10 (-104426725544245) true).map Grid.toRows)
def box13172_12_gram28_right : Option (Grid 12) := box13172_12_gram28_rightRows.map Grid.ofRows
theorem box13172_12_gram28_right_eq : splitChild? row13172Orientation.signs box13172_12_gram28_run0 0 0 3 10 (-104426725544245) true = box13172_12_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
