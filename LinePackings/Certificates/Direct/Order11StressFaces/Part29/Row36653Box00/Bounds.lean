module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (194217733930352, 194647598996347)))).map Grid.toRows)
def box36653_0_start : Option (Grid 11) := box36653_0_startRows.map Grid.ofRows
theorem box36653_0_start_eq : (some (angleStart row36653Pattern row36653Cuts (194217733930352, 194647598996347))) = box36653_0_start := by decide +kernel

def box36653_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_start.bind (run row36653Orientation.signs 4 0x3260603254a13260))).map Grid.toRows)
def box36653_0_gram0_run0 : Option (Grid 11) := box36653_0_gram0_run0Rows.map Grid.ofRows
theorem box36653_0_gram0_run0_eq : (box36653_0_start.bind (run row36653Orientation.signs 4 0x3260603254a13260)) = box36653_0_gram0_run0 := by decide +kernel

theorem box36653_0_gram0_run : box36653_0_start.bind (run row36653Orientation.signs 4 0x3260603254a13260) = box36653_0_gram0_run0 :=
  box36653_0_gram0_run0_eq

def box36653_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram0_run0 0 0 0 5 (90596547554787) false).map Grid.toRows)
def box36653_0_gram0_left : Option (Grid 11) := box36653_0_gram0_leftRows.map Grid.ofRows
theorem box36653_0_gram0_left_eq : splitChild? row36653Orientation.signs box36653_0_gram0_run0 0 0 0 5 (90596547554787) false = box36653_0_gram0_left := by decide +kernel

def box36653_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram0_run0 0 0 0 5 (90596547554787) true).map Grid.toRows)
def box36653_0_gram0_right : Option (Grid 11) := box36653_0_gram0_rightRows.map Grid.ofRows
theorem box36653_0_gram0_right_eq : splitChild? row36653Orientation.signs box36653_0_gram0_run0 0 0 0 5 (90596547554787) true = box36653_0_gram0_right := by decide +kernel

def box36653_0_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_0_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_0_gram96_run0 : Option (Grid 11) := box36653_0_gram96_run0Rows.map Grid.ofRows
theorem box36653_0_gram96_run0_eq : (box36653_0_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_0_gram96_run0 := by decide +kernel

theorem box36653_0_gram96_run : box36653_0_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_0_gram96_run0 :=
  box36653_0_gram96_run0_eq

def box36653_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_run0 0 0 0 8 (90596547554787) false).map Grid.toRows)
def box36653_0_gram96_left : Option (Grid 11) := box36653_0_gram96_leftRows.map Grid.ofRows
theorem box36653_0_gram96_left_eq : splitChild? row36653Orientation.signs box36653_0_gram96_run0 0 0 0 8 (90596547554787) false = box36653_0_gram96_left := by decide +kernel

def box36653_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_run0 0 0 0 8 (90596547554787) true).map Grid.toRows)
def box36653_0_gram96_right : Option (Grid 11) := box36653_0_gram96_rightRows.map Grid.ofRows
theorem box36653_0_gram96_right_eq : splitChild? row36653Orientation.signs box36653_0_gram96_run0 0 0 0 8 (90596547554787) true = box36653_0_gram96_right := by decide +kernel

theorem box36653_0_gram97_run : box36653_0_gram96_left.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram96_left :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram96_left

def box36653_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_left 0 0 5 8 (-90596547554788) false).map Grid.toRows)
def box36653_0_gram97_left : Option (Grid 11) := box36653_0_gram97_leftRows.map Grid.ofRows
theorem box36653_0_gram97_left_eq : splitChild? row36653Orientation.signs box36653_0_gram96_left 0 0 5 8 (-90596547554788) false = box36653_0_gram97_left := by decide +kernel

def box36653_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_left 0 0 5 8 (-90596547554788) true).map Grid.toRows)
def box36653_0_gram97_right : Option (Grid 11) := box36653_0_gram97_rightRows.map Grid.ofRows
theorem box36653_0_gram97_right_eq : splitChild? row36653Orientation.signs box36653_0_gram96_left 0 0 5 8 (-90596547554788) true = box36653_0_gram97_right := by decide +kernel

theorem box36653_0_gram198_run : box36653_0_gram96_right.bind (run row36653Orientation.signs 0 0x0) = box36653_0_gram96_right :=
  run_from_zero row36653Orientation.signs 0 box36653_0_gram96_right

def box36653_0_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_right 0 0 5 8 (-90596547554788) false).map Grid.toRows)
def box36653_0_gram198_left : Option (Grid 11) := box36653_0_gram198_leftRows.map Grid.ofRows
theorem box36653_0_gram198_left_eq : splitChild? row36653Orientation.signs box36653_0_gram96_right 0 0 5 8 (-90596547554788) false = box36653_0_gram198_left := by decide +kernel

def box36653_0_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_0_gram96_right 0 0 5 8 (-90596547554788) true).map Grid.toRows)
def box36653_0_gram198_right : Option (Grid 11) := box36653_0_gram198_rightRows.map Grid.ofRows
theorem box36653_0_gram198_right_eq : splitChild? row36653Orientation.signs box36653_0_gram96_right 0 0 5 8 (-90596547554788) true = box36653_0_gram198_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
