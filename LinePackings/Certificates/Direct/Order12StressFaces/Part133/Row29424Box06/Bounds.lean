module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box29424_6_start : Option (Grid 12) := box29424_6_startRows.map Grid.ofRows
theorem box29424_6_start_eq : (some (angleStart row29424Pattern row29424Cuts (206004498580110, 206373934487043))) = box29424_6_start := by decide +kernel

def box29424_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_start.bind (run row29424Orientation.signs 2 0x71407130))).map Grid.toRows)
def box29424_6_gram0_run0 : Option (Grid 12) := box29424_6_gram0_run0Rows.map Grid.ofRows
theorem box29424_6_gram0_run0_eq : (box29424_6_start.bind (run row29424Orientation.signs 2 0x71407130)) = box29424_6_gram0_run0 := by decide +kernel

theorem box29424_6_gram0_run : box29424_6_start.bind (run row29424Orientation.signs 2 0x71407130) = box29424_6_gram0_run0 :=
  box29424_6_gram0_run0_eq

def box29424_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram0_run0 0 0 0 8 (119440473613190) false).map Grid.toRows)
def box29424_6_gram0_left : Option (Grid 12) := box29424_6_gram0_leftRows.map Grid.ofRows
theorem box29424_6_gram0_left_eq : splitChild? row29424Orientation.signs box29424_6_gram0_run0 0 0 0 8 (119440473613190) false = box29424_6_gram0_left := by decide +kernel

def box29424_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram0_run0 0 0 0 8 (119440473613190) true).map Grid.toRows)
def box29424_6_gram0_right : Option (Grid 12) := box29424_6_gram0_rightRows.map Grid.ofRows
theorem box29424_6_gram0_right_eq : splitChild? row29424Orientation.signs box29424_6_gram0_run0 0 0 0 8 (119440473613190) true = box29424_6_gram0_right := by decide +kernel

theorem box29424_6_gram10_run : box29424_6_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_6_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_6_gram0_right

def box29424_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram0_right 0 0 2 4 (-102085939480377) false).map Grid.toRows)
def box29424_6_gram10_left : Option (Grid 12) := box29424_6_gram10_leftRows.map Grid.ofRows
theorem box29424_6_gram10_left_eq : splitChild? row29424Orientation.signs box29424_6_gram0_right 0 0 2 4 (-102085939480377) false = box29424_6_gram10_left := by decide +kernel

def box29424_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram0_right 0 0 2 4 (-102085939480377) true).map Grid.toRows)
def box29424_6_gram10_right : Option (Grid 12) := box29424_6_gram10_rightRows.map Grid.ofRows
theorem box29424_6_gram10_right_eq : splitChild? row29424Orientation.signs box29424_6_gram0_right 0 0 2 4 (-102085939480377) true = box29424_6_gram10_right := by decide +kernel

def box29424_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram10_left.bind (run row29424Orientation.signs 1 0x3240))).map Grid.toRows)
def box29424_6_gram11_run0 : Option (Grid 12) := box29424_6_gram11_run0Rows.map Grid.ofRows
theorem box29424_6_gram11_run0_eq : (box29424_6_gram10_left.bind (run row29424Orientation.signs 1 0x3240)) = box29424_6_gram11_run0 := by decide +kernel

theorem box29424_6_gram11_run : box29424_6_gram10_left.bind (run row29424Orientation.signs 1 0x3240) = box29424_6_gram11_run0 :=
  box29424_6_gram11_run0_eq

def box29424_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram11_run0 0 0 0 8 (162907204050116) false).map Grid.toRows)
def box29424_6_gram11_left : Option (Grid 12) := box29424_6_gram11_leftRows.map Grid.ofRows
theorem box29424_6_gram11_left_eq : splitChild? row29424Orientation.signs box29424_6_gram11_run0 0 0 0 8 (162907204050116) false = box29424_6_gram11_left := by decide +kernel

def box29424_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram11_run0 0 0 0 8 (162907204050116) true).map Grid.toRows)
def box29424_6_gram11_right : Option (Grid 12) := box29424_6_gram11_rightRows.map Grid.ofRows
theorem box29424_6_gram11_right_eq : splitChild? row29424Orientation.signs box29424_6_gram11_run0 0 0 0 8 (162907204050116) true = box29424_6_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
