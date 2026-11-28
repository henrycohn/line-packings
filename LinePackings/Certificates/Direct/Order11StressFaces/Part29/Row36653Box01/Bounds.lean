module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (194647598996347, 195077464062342)))).map Grid.toRows)
def box36653_1_start : Option (Grid 11) := box36653_1_startRows.map Grid.ofRows
theorem box36653_1_start_eq : (some (angleStart row36653Pattern row36653Cuts (194647598996347, 195077464062342))) = box36653_1_start := by decide +kernel

def box36653_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_start.bind (run row36653Orientation.signs 1 0x54a1))).map Grid.toRows)
def box36653_1_gram0_run0 : Option (Grid 11) := box36653_1_gram0_run0Rows.map Grid.ofRows
theorem box36653_1_gram0_run0_eq : (box36653_1_start.bind (run row36653Orientation.signs 1 0x54a1)) = box36653_1_gram0_run0 := by decide +kernel

theorem box36653_1_gram0_run : box36653_1_start.bind (run row36653Orientation.signs 1 0x54a1) = box36653_1_gram0_run0 :=
  box36653_1_gram0_run0_eq

def box36653_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram0_run0 0 0 0 5 (91405350363414) false).map Grid.toRows)
def box36653_1_gram0_left : Option (Grid 11) := box36653_1_gram0_leftRows.map Grid.ofRows
theorem box36653_1_gram0_left_eq : splitChild? row36653Orientation.signs box36653_1_gram0_run0 0 0 0 5 (91405350363414) false = box36653_1_gram0_left := by decide +kernel

def box36653_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram0_run0 0 0 0 5 (91405350363414) true).map Grid.toRows)
def box36653_1_gram0_right : Option (Grid 11) := box36653_1_gram0_rightRows.map Grid.ofRows
theorem box36653_1_gram0_right_eq : splitChild? row36653Orientation.signs box36653_1_gram0_run0 0 0 0 5 (91405350363414) true = box36653_1_gram0_right := by decide +kernel

def box36653_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_1_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_1_gram100_run0 : Option (Grid 11) := box36653_1_gram100_run0Rows.map Grid.ofRows
theorem box36653_1_gram100_run0_eq : (box36653_1_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_1_gram100_run0 := by decide +kernel

theorem box36653_1_gram100_run : box36653_1_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_1_gram100_run0 :=
  box36653_1_gram100_run0_eq

def box36653_1_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_run0 0 0 0 8 (91405350363414) false).map Grid.toRows)
def box36653_1_gram100_left : Option (Grid 11) := box36653_1_gram100_leftRows.map Grid.ofRows
theorem box36653_1_gram100_left_eq : splitChild? row36653Orientation.signs box36653_1_gram100_run0 0 0 0 8 (91405350363414) false = box36653_1_gram100_left := by decide +kernel

def box36653_1_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_run0 0 0 0 8 (91405350363414) true).map Grid.toRows)
def box36653_1_gram100_right : Option (Grid 11) := box36653_1_gram100_rightRows.map Grid.ofRows
theorem box36653_1_gram100_right_eq : splitChild? row36653Orientation.signs box36653_1_gram100_run0 0 0 0 8 (91405350363414) true = box36653_1_gram100_right := by decide +kernel

theorem box36653_1_gram101_run : box36653_1_gram100_left.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram100_left :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram100_left

def box36653_1_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_left 0 0 5 8 (-91405350363414) false).map Grid.toRows)
def box36653_1_gram101_left : Option (Grid 11) := box36653_1_gram101_leftRows.map Grid.ofRows
theorem box36653_1_gram101_left_eq : splitChild? row36653Orientation.signs box36653_1_gram100_left 0 0 5 8 (-91405350363414) false = box36653_1_gram101_left := by decide +kernel

def box36653_1_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_left 0 0 5 8 (-91405350363414) true).map Grid.toRows)
def box36653_1_gram101_right : Option (Grid 11) := box36653_1_gram101_rightRows.map Grid.ofRows
theorem box36653_1_gram101_right_eq : splitChild? row36653Orientation.signs box36653_1_gram100_left 0 0 5 8 (-91405350363414) true = box36653_1_gram101_right := by decide +kernel

theorem box36653_1_gram212_run : box36653_1_gram100_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram100_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram100_right

def box36653_1_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_right 0 0 5 8 (-91405350363414) false).map Grid.toRows)
def box36653_1_gram212_left : Option (Grid 11) := box36653_1_gram212_leftRows.map Grid.ofRows
theorem box36653_1_gram212_left_eq : splitChild? row36653Orientation.signs box36653_1_gram100_right 0 0 5 8 (-91405350363414) false = box36653_1_gram212_left := by decide +kernel

def box36653_1_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram100_right 0 0 5 8 (-91405350363414) true).map Grid.toRows)
def box36653_1_gram212_right : Option (Grid 11) := box36653_1_gram212_rightRows.map Grid.ofRows
theorem box36653_1_gram212_right_eq : splitChild? row36653Orientation.signs box36653_1_gram100_right 0 0 5 8 (-91405350363414) true = box36653_1_gram212_right := by decide +kernel

theorem box36653_1_gram258_run : box36653_1_gram212_right.bind (run row36653Orientation.signs 0 0x0) = box36653_1_gram212_right :=
  run_from_zero row36653Orientation.signs 0 box36653_1_gram212_right

def box36653_1_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram212_right 0 0 0 5 (143241407212878) false).map Grid.toRows)
def box36653_1_gram258_left : Option (Grid 11) := box36653_1_gram258_leftRows.map Grid.ofRows
theorem box36653_1_gram258_left_eq : splitChild? row36653Orientation.signs box36653_1_gram212_right 0 0 0 5 (143241407212878) false = box36653_1_gram258_left := by decide +kernel

def box36653_1_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_1_gram212_right 0 0 0 5 (143241407212878) true).map Grid.toRows)
def box36653_1_gram258_right : Option (Grid 11) := box36653_1_gram258_rightRows.map Grid.ofRows
theorem box36653_1_gram258_right_eq : splitChild? row36653Orientation.signs box36653_1_gram212_right 0 0 0 5 (143241407212878) true = box36653_1_gram258_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
