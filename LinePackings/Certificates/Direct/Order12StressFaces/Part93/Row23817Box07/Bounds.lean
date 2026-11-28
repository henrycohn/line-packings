module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box23817_7_start : Option (Grid 12) := box23817_7_startRows.map Grid.ofRows
theorem box23817_7_start_eq : (some (angleStart row23817Pattern row23817Cuts (206373934487043, 206743370393976))) = box23817_7_start := by decide +kernel

def box23817_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_start.bind (run row23817Orientation.signs 1 0xb062))).map Grid.toRows)
def box23817_7_gram0_run0 : Option (Grid 12) := box23817_7_gram0_run0Rows.map Grid.ofRows
theorem box23817_7_gram0_run0_eq : (box23817_7_start.bind (run row23817Orientation.signs 1 0xb062)) = box23817_7_gram0_run0 := by decide +kernel

theorem box23817_7_gram0_run : box23817_7_start.bind (run row23817Orientation.signs 1 0xb062) = box23817_7_gram0_run0 :=
  box23817_7_gram0_run0_eq

def box23817_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram0_run0 0 0 0 7 (132530618839231) false).map Grid.toRows)
def box23817_7_gram0_left : Option (Grid 12) := box23817_7_gram0_leftRows.map Grid.ofRows
theorem box23817_7_gram0_left_eq : splitChild? row23817Orientation.signs box23817_7_gram0_run0 0 0 0 7 (132530618839231) false = box23817_7_gram0_left := by decide +kernel

def box23817_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram0_run0 0 0 0 7 (132530618839231) true).map Grid.toRows)
def box23817_7_gram0_right : Option (Grid 12) := box23817_7_gram0_rightRows.map Grid.ofRows
theorem box23817_7_gram0_right_eq : splitChild? row23817Orientation.signs box23817_7_gram0_run0 0 0 0 7 (132530618839231) true = box23817_7_gram0_right := by decide +kernel

def box23817_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram0_right.bind (run row23817Orientation.signs 1 0x2160))).map Grid.toRows)
def box23817_7_gram10_run0 : Option (Grid 12) := box23817_7_gram10_run0Rows.map Grid.ofRows
theorem box23817_7_gram10_run0_eq : (box23817_7_gram0_right.bind (run row23817Orientation.signs 1 0x2160)) = box23817_7_gram10_run0 := by decide +kernel

theorem box23817_7_gram10_run : box23817_7_gram0_right.bind (run row23817Orientation.signs 1 0x2160) = box23817_7_gram10_run0 :=
  box23817_7_gram10_run0_eq

def box23817_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_run0 0 0 0 7 (169636994616603) false).map Grid.toRows)
def box23817_7_gram10_left : Option (Grid 12) := box23817_7_gram10_leftRows.map Grid.ofRows
theorem box23817_7_gram10_left_eq : splitChild? row23817Orientation.signs box23817_7_gram10_run0 0 0 0 7 (169636994616603) false = box23817_7_gram10_left := by decide +kernel

def box23817_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_run0 0 0 0 7 (169636994616603) true).map Grid.toRows)
def box23817_7_gram10_right : Option (Grid 12) := box23817_7_gram10_rightRows.map Grid.ofRows
theorem box23817_7_gram10_right_eq : splitChild? row23817Orientation.signs box23817_7_gram10_run0 0 0 0 7 (169636994616603) true = box23817_7_gram10_right := by decide +kernel

theorem box23817_7_gram38_run : box23817_7_gram10_right.bind (run row23817Orientation.signs 0 0x0) = box23817_7_gram10_right :=
  run_from_zero row23817Orientation.signs 0 box23817_7_gram10_right

def box23817_7_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_right 0 0 1 2 (82969764997616) false).map Grid.toRows)
def box23817_7_gram38_left : Option (Grid 12) := box23817_7_gram38_leftRows.map Grid.ofRows
theorem box23817_7_gram38_left_eq : splitChild? row23817Orientation.signs box23817_7_gram10_right 0 0 1 2 (82969764997616) false = box23817_7_gram38_left := by decide +kernel

def box23817_7_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram10_right 0 0 1 2 (82969764997616) true).map Grid.toRows)
def box23817_7_gram38_right : Option (Grid 12) := box23817_7_gram38_rightRows.map Grid.ofRows
theorem box23817_7_gram38_right_eq : splitChild? row23817Orientation.signs box23817_7_gram10_right 0 0 1 2 (82969764997616) true = box23817_7_gram38_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
