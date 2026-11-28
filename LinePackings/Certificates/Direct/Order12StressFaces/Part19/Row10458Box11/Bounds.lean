module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10458Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10458 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10458_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10458Pattern row10458Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box10458_11_start : Option (Grid 12) := box10458_11_startRows.map Grid.ofRows
theorem box10458_11_start_eq : (some (angleStart row10458Pattern row10458Cuts (208590549928640, 208959985835573))) = box10458_11_start := by decide +kernel

def box10458_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10458_11_start.bind (run row10458Orientation.signs 9 0x213086bab4a8429742969276a79293726372))).map Grid.toRows)
def box10458_11_gram0_run0 : Option (Grid 12) := box10458_11_gram0_run0Rows.map Grid.ofRows
theorem box10458_11_gram0_run0_eq : (box10458_11_start.bind (run row10458Orientation.signs 9 0x213086bab4a8429742969276a79293726372)) = box10458_11_gram0_run0 := by decide +kernel

theorem box10458_11_gram0_run : box10458_11_start.bind (run row10458Orientation.signs 9 0x213086bab4a8429742969276a79293726372) = box10458_11_gram0_run0 :=
  box10458_11_gram0_run0_eq

def box10458_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram0_run0 0 0 3 9 (-126654381989656) false).map Grid.toRows)
def box10458_11_gram0_left : Option (Grid 12) := box10458_11_gram0_leftRows.map Grid.ofRows
theorem box10458_11_gram0_left_eq : splitChild? row10458Orientation.signs box10458_11_gram0_run0 0 0 3 9 (-126654381989656) false = box10458_11_gram0_left := by decide +kernel

def box10458_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram0_run0 0 0 3 9 (-126654381989656) true).map Grid.toRows)
def box10458_11_gram0_right : Option (Grid 12) := box10458_11_gram0_rightRows.map Grid.ofRows
theorem box10458_11_gram0_right_eq : splitChild? row10458Orientation.signs box10458_11_gram0_run0 0 0 3 9 (-126654381989656) true = box10458_11_gram0_right := by decide +kernel

theorem box10458_11_gram10_run : box10458_11_gram0_right.bind (run row10458Orientation.signs 0 0x0) = box10458_11_gram0_right :=
  run_from_zero row10458Orientation.signs 0 box10458_11_gram0_right

def box10458_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram0_right 0 0 3 4 (99131398219975) false).map Grid.toRows)
def box10458_11_gram10_left : Option (Grid 12) := box10458_11_gram10_leftRows.map Grid.ofRows
theorem box10458_11_gram10_left_eq : splitChild? row10458Orientation.signs box10458_11_gram0_right 0 0 3 4 (99131398219975) false = box10458_11_gram10_left := by decide +kernel

def box10458_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10458Orientation.signs box10458_11_gram0_right 0 0 3 4 (99131398219975) true).map Grid.toRows)
def box10458_11_gram10_right : Option (Grid 12) := box10458_11_gram10_rightRows.map Grid.ofRows
theorem box10458_11_gram10_right_eq : splitChild? row10458Orientation.signs box10458_11_gram0_right 0 0 3 4 (99131398219975) true = box10458_11_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
