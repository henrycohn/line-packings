module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17606_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box17606_11_start : Option (Grid 12) := box17606_11_startRows.map Grid.ofRows
theorem box17606_11_start_eq : (some (angleStart row17606Pattern row17606Cuts (207851678114774, 208221114021707))) = box17606_11_start := by decide +kernel

def box17606_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_11_start.bind (run row17606Orientation.signs 2 0x21303210))).map Grid.toRows)
def box17606_11_gram0_run0 : Option (Grid 12) := box17606_11_gram0_run0Rows.map Grid.ofRows
theorem box17606_11_gram0_run0_eq : (box17606_11_start.bind (run row17606Orientation.signs 2 0x21303210)) = box17606_11_gram0_run0 := by decide +kernel

theorem box17606_11_gram0_run : box17606_11_start.bind (run row17606Orientation.signs 2 0x21303210) = box17606_11_gram0_run0 :=
  box17606_11_gram0_run0_eq

def box17606_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_run0 0 0 0 5 (118922601472234) false).map Grid.toRows)
def box17606_11_gram0_left : Option (Grid 12) := box17606_11_gram0_leftRows.map Grid.ofRows
theorem box17606_11_gram0_left_eq : splitChild? row17606Orientation.signs box17606_11_gram0_run0 0 0 0 5 (118922601472234) false = box17606_11_gram0_left := by decide +kernel

def box17606_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_run0 0 0 0 5 (118922601472234) true).map Grid.toRows)
def box17606_11_gram0_right : Option (Grid 12) := box17606_11_gram0_rightRows.map Grid.ofRows
theorem box17606_11_gram0_right_eq : splitChild? row17606Orientation.signs box17606_11_gram0_run0 0 0 0 5 (118922601472234) true = box17606_11_gram0_right := by decide +kernel

theorem box17606_11_gram16_run : box17606_11_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_11_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_11_gram0_right

def box17606_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_right 0 0 1 5 (118922601472234) false).map Grid.toRows)
def box17606_11_gram16_left : Option (Grid 12) := box17606_11_gram16_leftRows.map Grid.ofRows
theorem box17606_11_gram16_left_eq : splitChild? row17606Orientation.signs box17606_11_gram0_right 0 0 1 5 (118922601472234) false = box17606_11_gram16_left := by decide +kernel

def box17606_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram0_right 0 0 1 5 (118922601472234) true).map Grid.toRows)
def box17606_11_gram16_right : Option (Grid 12) := box17606_11_gram16_rightRows.map Grid.ofRows
theorem box17606_11_gram16_right_eq : splitChild? row17606Orientation.signs box17606_11_gram0_right 0 0 1 5 (118922601472234) true = box17606_11_gram16_right := by decide +kernel

theorem box17606_11_gram22_run : box17606_11_gram16_right.bind (run row17606Orientation.signs 0 0x0) = box17606_11_gram16_right :=
  run_from_zero row17606Orientation.signs 0 box17606_11_gram16_right

def box17606_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram16_right 0 0 0 5 (163571857746970) false).map Grid.toRows)
def box17606_11_gram22_left : Option (Grid 12) := box17606_11_gram22_leftRows.map Grid.ofRows
theorem box17606_11_gram22_left_eq : splitChild? row17606Orientation.signs box17606_11_gram16_right 0 0 0 5 (163571857746970) false = box17606_11_gram22_left := by decide +kernel

def box17606_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_11_gram16_right 0 0 0 5 (163571857746970) true).map Grid.toRows)
def box17606_11_gram22_right : Option (Grid 12) := box17606_11_gram22_rightRows.map Grid.ofRows
theorem box17606_11_gram22_right_eq : splitChild? row17606Orientation.signs box17606_11_gram16_right 0 0 0 5 (163571857746970) true = box17606_11_gram22_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
