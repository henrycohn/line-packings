module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29424 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box29424_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29424Pattern row29424Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box29424_7_start : Option (Grid 12) := box29424_7_startRows.map Grid.ofRows
theorem box29424_7_start_eq : (some (angleStart row29424Pattern row29424Cuts (206373934487043, 206743370393976))) = box29424_7_start := by decide +kernel

def box29424_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_7_start.bind (run row29424Orientation.signs 3 0x734071407130))).map Grid.toRows)
def box29424_7_gram0_run0 : Option (Grid 12) := box29424_7_gram0_run0Rows.map Grid.ofRows
theorem box29424_7_gram0_run0_eq : (box29424_7_start.bind (run row29424Orientation.signs 3 0x734071407130)) = box29424_7_gram0_run0 := by decide +kernel

theorem box29424_7_gram0_run : box29424_7_start.bind (run row29424Orientation.signs 3 0x734071407130) = box29424_7_gram0_run0 :=
  box29424_7_gram0_run0_eq

def box29424_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram0_run0 0 0 0 8 (121259756025712) false).map Grid.toRows)
def box29424_7_gram0_left : Option (Grid 12) := box29424_7_gram0_leftRows.map Grid.ofRows
theorem box29424_7_gram0_left_eq : splitChild? row29424Orientation.signs box29424_7_gram0_run0 0 0 0 8 (121259756025712) false = box29424_7_gram0_left := by decide +kernel

def box29424_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram0_run0 0 0 0 8 (121259756025712) true).map Grid.toRows)
def box29424_7_gram0_right : Option (Grid 12) := box29424_7_gram0_rightRows.map Grid.ofRows
theorem box29424_7_gram0_right_eq : splitChild? row29424Orientation.signs box29424_7_gram0_run0 0 0 0 8 (121259756025712) true = box29424_7_gram0_right := by decide +kernel

theorem box29424_7_gram12_run : box29424_7_gram0_right.bind (run row29424Orientation.signs 0 0x0) = box29424_7_gram0_right :=
  run_from_zero row29424Orientation.signs 0 box29424_7_gram0_right

def box29424_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram0_right 0 0 2 4 (-102216079321719) false).map Grid.toRows)
def box29424_7_gram12_left : Option (Grid 12) := box29424_7_gram12_leftRows.map Grid.ofRows
theorem box29424_7_gram12_left_eq : splitChild? row29424Orientation.signs box29424_7_gram0_right 0 0 2 4 (-102216079321719) false = box29424_7_gram12_left := by decide +kernel

def box29424_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram0_right 0 0 2 4 (-102216079321719) true).map Grid.toRows)
def box29424_7_gram12_right : Option (Grid 12) := box29424_7_gram12_rightRows.map Grid.ofRows
theorem box29424_7_gram12_right_eq : splitChild? row29424Orientation.signs box29424_7_gram0_right 0 0 2 4 (-102216079321719) true = box29424_7_gram12_right := by decide +kernel

theorem box29424_7_gram13_run : box29424_7_gram12_left.bind (run row29424Orientation.signs 0 0x0) = box29424_7_gram12_left :=
  run_from_zero row29424Orientation.signs 0 box29424_7_gram12_left

def box29424_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram12_left 0 0 0 8 (164001563209844) false).map Grid.toRows)
def box29424_7_gram13_left : Option (Grid 12) := box29424_7_gram13_leftRows.map Grid.ofRows
theorem box29424_7_gram13_left_eq : splitChild? row29424Orientation.signs box29424_7_gram12_left 0 0 0 8 (164001563209844) false = box29424_7_gram13_left := by decide +kernel

def box29424_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_7_gram12_left 0 0 0 8 (164001563209844) true).map Grid.toRows)
def box29424_7_gram13_right : Option (Grid 12) := box29424_7_gram13_rightRows.map Grid.ofRows
theorem box29424_7_gram13_right_eq : splitChild? row29424Orientation.signs box29424_7_gram12_left 0 0 0 8 (164001563209844) true = box29424_7_gram13_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
