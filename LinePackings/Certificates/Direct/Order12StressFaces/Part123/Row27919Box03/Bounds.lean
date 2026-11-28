module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box27919_3_start : Option (Grid 12) := box27919_3_startRows.map Grid.ofRows
theorem box27919_3_start_eq : (some (angleStart row27919Pattern row27919Cuts (204896190859312, 205265626766245))) = box27919_3_start := by decide +kernel

def box27919_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_start.bind (run row27919Orientation.signs 4 0x92b5b152b0525021))).map Grid.toRows)
def box27919_3_gram0_run0 : Option (Grid 12) := box27919_3_gram0_run0Rows.map Grid.ofRows
theorem box27919_3_gram0_run0_eq : (box27919_3_start.bind (run row27919Orientation.signs 4 0x92b5b152b0525021)) = box27919_3_gram0_run0 := by decide +kernel

theorem box27919_3_gram0_run : box27919_3_start.bind (run row27919Orientation.signs 4 0x92b5b152b0525021) = box27919_3_gram0_run0 :=
  box27919_3_gram0_run0_eq

def box27919_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram0_run0 0 0 1 7 (-111046945961444) false).map Grid.toRows)
def box27919_3_gram0_left : Option (Grid 12) := box27919_3_gram0_leftRows.map Grid.ofRows
theorem box27919_3_gram0_left_eq : splitChild? row27919Orientation.signs box27919_3_gram0_run0 0 0 1 7 (-111046945961444) false = box27919_3_gram0_left := by decide +kernel

def box27919_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram0_run0 0 0 1 7 (-111046945961444) true).map Grid.toRows)
def box27919_3_gram0_right : Option (Grid 12) := box27919_3_gram0_rightRows.map Grid.ofRows
theorem box27919_3_gram0_right_eq : splitChild? row27919Orientation.signs box27919_3_gram0_run0 0 0 1 7 (-111046945961444) true = box27919_3_gram0_right := by decide +kernel

theorem box27919_3_gram24_run : box27919_3_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram0_right

def box27919_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram0_right 0 0 3 7 (111046945961443) false).map Grid.toRows)
def box27919_3_gram24_left : Option (Grid 12) := box27919_3_gram24_leftRows.map Grid.ofRows
theorem box27919_3_gram24_left_eq : splitChild? row27919Orientation.signs box27919_3_gram0_right 0 0 3 7 (111046945961443) false = box27919_3_gram24_left := by decide +kernel

def box27919_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram0_right 0 0 3 7 (111046945961443) true).map Grid.toRows)
def box27919_3_gram24_right : Option (Grid 12) := box27919_3_gram24_rightRows.map Grid.ofRows
theorem box27919_3_gram24_right_eq : splitChild? row27919Orientation.signs box27919_3_gram0_right 0 0 3 7 (111046945961443) true = box27919_3_gram24_right := by decide +kernel

theorem box27919_3_gram25_run : box27919_3_gram24_left.bind (run row27919Orientation.signs 0 0x0) = box27919_3_gram24_left :=
  run_from_zero row27919Orientation.signs 0 box27919_3_gram24_left

def box27919_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram24_left 0 0 1 7 (-63937605559043) false).map Grid.toRows)
def box27919_3_gram25_left : Option (Grid 12) := box27919_3_gram25_leftRows.map Grid.ofRows
theorem box27919_3_gram25_left_eq : splitChild? row27919Orientation.signs box27919_3_gram24_left 0 0 1 7 (-63937605559043) false = box27919_3_gram25_left := by decide +kernel

def box27919_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram24_left 0 0 1 7 (-63937605559043) true).map Grid.toRows)
def box27919_3_gram25_right : Option (Grid 12) := box27919_3_gram25_rightRows.map Grid.ofRows
theorem box27919_3_gram25_right_eq : splitChild? row27919Orientation.signs box27919_3_gram24_left 0 0 1 7 (-63937605559043) true = box27919_3_gram25_right := by decide +kernel

def box27919_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_3_gram25_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_3_gram26_run0 : Option (Grid 12) := box27919_3_gram26_run0Rows.map Grid.ofRows
theorem box27919_3_gram26_run0_eq : (box27919_3_gram25_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_3_gram26_run0 := by decide +kernel

theorem box27919_3_gram26_run : box27919_3_gram25_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_3_gram26_run0 :=
  box27919_3_gram26_run0_eq

def box27919_3_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram26_run0 0 0 3 7 (63937605559042) false).map Grid.toRows)
def box27919_3_gram26_left : Option (Grid 12) := box27919_3_gram26_leftRows.map Grid.ofRows
theorem box27919_3_gram26_left_eq : splitChild? row27919Orientation.signs box27919_3_gram26_run0 0 0 3 7 (63937605559042) false = box27919_3_gram26_left := by decide +kernel

def box27919_3_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_3_gram26_run0 0 0 3 7 (63937605559042) true).map Grid.toRows)
def box27919_3_gram26_right : Option (Grid 12) := box27919_3_gram26_rightRows.map Grid.ofRows
theorem box27919_3_gram26_right_eq : splitChild? row27919Orientation.signs box27919_3_gram26_run0 0 0 3 7 (63937605559042) true = box27919_3_gram26_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
