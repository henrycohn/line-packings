module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
def box36653_5_start : Option (Grid 11) := box36653_5_startRows.map Grid.ofRows
theorem box36653_5_start_eq : (some (angleStart row36653Pattern row36653Cuts (196367059260328, 196796924326324))) = box36653_5_start := by decide +kernel

def box36653_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_start.bind (run row36653Orientation.signs 5 0x326074a9603254a13260))).map Grid.toRows)
def box36653_5_gram0_run0 : Option (Grid 11) := box36653_5_gram0_run0Rows.map Grid.ofRows
theorem box36653_5_gram0_run0_eq : (box36653_5_start.bind (run row36653Orientation.signs 5 0x326074a9603254a13260)) = box36653_5_gram0_run0 := by decide +kernel

theorem box36653_5_gram0_run : box36653_5_start.bind (run row36653Orientation.signs 5 0x326074a9603254a13260) = box36653_5_gram0_run0 :=
  box36653_5_gram0_run0_eq

def box36653_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram0_run0 0 0 0 5 (94653691289030) false).map Grid.toRows)
def box36653_5_gram0_left : Option (Grid 11) := box36653_5_gram0_leftRows.map Grid.ofRows
theorem box36653_5_gram0_left_eq : splitChild? row36653Orientation.signs box36653_5_gram0_run0 0 0 0 5 (94653691289030) false = box36653_5_gram0_left := by decide +kernel

def box36653_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram0_run0 0 0 0 5 (94653691289030) true).map Grid.toRows)
def box36653_5_gram0_right : Option (Grid 11) := box36653_5_gram0_rightRows.map Grid.ofRows
theorem box36653_5_gram0_right_eq : splitChild? row36653Orientation.signs box36653_5_gram0_run0 0 0 0 5 (94653691289030) true = box36653_5_gram0_right := by decide +kernel

theorem box36653_5_gram1_run : box36653_5_gram0_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram0_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram0_left

def box36653_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram0_left 0 0 0 8 (94653691289030) false).map Grid.toRows)
def box36653_5_gram1_left : Option (Grid 11) := box36653_5_gram1_leftRows.map Grid.ofRows
theorem box36653_5_gram1_left_eq : splitChild? row36653Orientation.signs box36653_5_gram0_left 0 0 0 8 (94653691289030) false = box36653_5_gram1_left := by decide +kernel

def box36653_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram0_left 0 0 0 8 (94653691289030) true).map Grid.toRows)
def box36653_5_gram1_right : Option (Grid 11) := box36653_5_gram1_rightRows.map Grid.ofRows
theorem box36653_5_gram1_right_eq : splitChild? row36653Orientation.signs box36653_5_gram0_left 0 0 0 8 (94653691289030) true = box36653_5_gram1_right := by decide +kernel

def box36653_5_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_5_gram126_run0 : Option (Grid 11) := box36653_5_gram126_run0Rows.map Grid.ofRows
theorem box36653_5_gram126_run0_eq : (box36653_5_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_5_gram126_run0 := by decide +kernel

theorem box36653_5_gram126_run : box36653_5_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_5_gram126_run0 :=
  box36653_5_gram126_run0_eq

def box36653_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_run0 0 0 0 8 (94653691289030) false).map Grid.toRows)
def box36653_5_gram126_left : Option (Grid 11) := box36653_5_gram126_leftRows.map Grid.ofRows
theorem box36653_5_gram126_left_eq : splitChild? row36653Orientation.signs box36653_5_gram126_run0 0 0 0 8 (94653691289030) false = box36653_5_gram126_left := by decide +kernel

def box36653_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_run0 0 0 0 8 (94653691289030) true).map Grid.toRows)
def box36653_5_gram126_right : Option (Grid 11) := box36653_5_gram126_rightRows.map Grid.ofRows
theorem box36653_5_gram126_right_eq : splitChild? row36653Orientation.signs box36653_5_gram126_run0 0 0 0 8 (94653691289030) true = box36653_5_gram126_right := by decide +kernel

theorem box36653_5_gram127_run : box36653_5_gram126_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram126_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram126_left

def box36653_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_left 0 0 5 8 (-94653691289030) false).map Grid.toRows)
def box36653_5_gram127_left : Option (Grid 11) := box36653_5_gram127_leftRows.map Grid.ofRows
theorem box36653_5_gram127_left_eq : splitChild? row36653Orientation.signs box36653_5_gram126_left 0 0 5 8 (-94653691289030) false = box36653_5_gram127_left := by decide +kernel

def box36653_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_left 0 0 5 8 (-94653691289030) true).map Grid.toRows)
def box36653_5_gram127_right : Option (Grid 11) := box36653_5_gram127_rightRows.map Grid.ofRows
theorem box36653_5_gram127_right_eq : splitChild? row36653Orientation.signs box36653_5_gram126_left 0 0 5 8 (-94653691289030) true = box36653_5_gram127_right := by decide +kernel

theorem box36653_5_gram128_run : box36653_5_gram127_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram127_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram127_left

def box36653_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram127_left 0 0 0 5 (145725307807677) false).map Grid.toRows)
def box36653_5_gram128_left : Option (Grid 11) := box36653_5_gram128_leftRows.map Grid.ofRows
theorem box36653_5_gram128_left_eq : splitChild? row36653Orientation.signs box36653_5_gram127_left 0 0 0 5 (145725307807677) false = box36653_5_gram128_left := by decide +kernel

def box36653_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram127_left 0 0 0 5 (145725307807677) true).map Grid.toRows)
def box36653_5_gram128_right : Option (Grid 11) := box36653_5_gram128_rightRows.map Grid.ofRows
theorem box36653_5_gram128_right_eq : splitChild? row36653Orientation.signs box36653_5_gram127_left 0 0 0 5 (145725307807677) true = box36653_5_gram128_right := by decide +kernel

theorem box36653_5_gram219_run : box36653_5_gram127_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram127_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram127_right

def box36653_5_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram127_right 0 0 0 5 (145725307807677) false).map Grid.toRows)
def box36653_5_gram219_left : Option (Grid 11) := box36653_5_gram219_leftRows.map Grid.ofRows
theorem box36653_5_gram219_left_eq : splitChild? row36653Orientation.signs box36653_5_gram127_right 0 0 0 5 (145725307807677) false = box36653_5_gram219_left := by decide +kernel

def box36653_5_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram127_right 0 0 0 5 (145725307807677) true).map Grid.toRows)
def box36653_5_gram219_right : Option (Grid 11) := box36653_5_gram219_rightRows.map Grid.ofRows
theorem box36653_5_gram219_right_eq : splitChild? row36653Orientation.signs box36653_5_gram127_right 0 0 0 5 (145725307807677) true = box36653_5_gram219_right := by decide +kernel

theorem box36653_5_gram284_run : box36653_5_gram126_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram126_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram126_right

def box36653_5_gram284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_right 0 0 5 8 (-94653691289030) false).map Grid.toRows)
def box36653_5_gram284_left : Option (Grid 11) := box36653_5_gram284_leftRows.map Grid.ofRows
theorem box36653_5_gram284_left_eq : splitChild? row36653Orientation.signs box36653_5_gram126_right 0 0 5 8 (-94653691289030) false = box36653_5_gram284_left := by decide +kernel

def box36653_5_gram284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram126_right 0 0 5 8 (-94653691289030) true).map Grid.toRows)
def box36653_5_gram284_right : Option (Grid 11) := box36653_5_gram284_rightRows.map Grid.ofRows
theorem box36653_5_gram284_right_eq : splitChild? row36653Orientation.signs box36653_5_gram126_right 0 0 5 8 (-94653691289030) true = box36653_5_gram284_right := by decide +kernel

theorem box36653_5_gram342_run : box36653_5_gram284_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram284_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram284_right

def box36653_5_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram284_right 0 0 0 5 (145725307807677) false).map Grid.toRows)
def box36653_5_gram342_left : Option (Grid 11) := box36653_5_gram342_leftRows.map Grid.ofRows
theorem box36653_5_gram342_left_eq : splitChild? row36653Orientation.signs box36653_5_gram284_right 0 0 0 5 (145725307807677) false = box36653_5_gram342_left := by decide +kernel

def box36653_5_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram284_right 0 0 0 5 (145725307807677) true).map Grid.toRows)
def box36653_5_gram342_right : Option (Grid 11) := box36653_5_gram342_rightRows.map Grid.ofRows
theorem box36653_5_gram342_right_eq : splitChild? row36653Orientation.signs box36653_5_gram284_right 0 0 0 5 (145725307807677) true = box36653_5_gram342_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
