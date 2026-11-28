module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30300_12_start : Option (Grid 12) := box30300_12_startRows.map Grid.ofRows
theorem box30300_12_start_eq : (some (angleStart row30300Pattern row30300Cuts (208221114021707, 208590549928640))) = box30300_12_start := by decide +kernel

def box30300_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263))).map Grid.toRows)
def box30300_12_gram0_run0 : Option (Grid 12) := box30300_12_gram0_run0Rows.map Grid.ofRows
theorem box30300_12_gram0_run0_eq : (box30300_12_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263)) = box30300_12_gram0_run0 := by decide +kernel

theorem box30300_12_gram0_run : box30300_12_start.bind (run row30300Orientation.signs 5 0x53206032326096b87263) = box30300_12_gram0_run0 :=
  box30300_12_gram0_run0_eq

def box30300_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram0_run0 0 0 4 5 (113409012149654) false).map Grid.toRows)
def box30300_12_gram0_left : Option (Grid 12) := box30300_12_gram0_leftRows.map Grid.ofRows
theorem box30300_12_gram0_left_eq : splitChild? row30300Orientation.signs box30300_12_gram0_run0 0 0 4 5 (113409012149654) false = box30300_12_gram0_left := by decide +kernel

def box30300_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram0_run0 0 0 4 5 (113409012149654) true).map Grid.toRows)
def box30300_12_gram0_right : Option (Grid 12) := box30300_12_gram0_rightRows.map Grid.ofRows
theorem box30300_12_gram0_right_eq : splitChild? row30300Orientation.signs box30300_12_gram0_run0 0 0 4 5 (113409012149654) true = box30300_12_gram0_right := by decide +kernel

theorem box30300_12_gram1_run : box30300_12_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram0_left

def box30300_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram0_left 0 0 5 6 (106754226827830) false).map Grid.toRows)
def box30300_12_gram1_left : Option (Grid 12) := box30300_12_gram1_leftRows.map Grid.ofRows
theorem box30300_12_gram1_left_eq : splitChild? row30300Orientation.signs box30300_12_gram0_left 0 0 5 6 (106754226827830) false = box30300_12_gram1_left := by decide +kernel

def box30300_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram0_left 0 0 5 6 (106754226827830) true).map Grid.toRows)
def box30300_12_gram1_right : Option (Grid 12) := box30300_12_gram1_rightRows.map Grid.ofRows
theorem box30300_12_gram1_right_eq : splitChild? row30300Orientation.signs box30300_12_gram0_left 0 0 5 6 (106754226827830) true = box30300_12_gram1_right := by decide +kernel

theorem box30300_12_gram2_run : box30300_12_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram1_left

def box30300_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram1_left 0 0 4 5 (69998586817056) false).map Grid.toRows)
def box30300_12_gram2_left : Option (Grid 12) := box30300_12_gram2_leftRows.map Grid.ofRows
theorem box30300_12_gram2_left_eq : splitChild? row30300Orientation.signs box30300_12_gram1_left 0 0 4 5 (69998586817056) false = box30300_12_gram2_left := by decide +kernel

def box30300_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram1_left 0 0 4 5 (69998586817056) true).map Grid.toRows)
def box30300_12_gram2_right : Option (Grid 12) := box30300_12_gram2_rightRows.map Grid.ofRows
theorem box30300_12_gram2_right_eq : splitChild? row30300Orientation.signs box30300_12_gram1_left 0 0 4 5 (69998586817056) true = box30300_12_gram2_right := by decide +kernel

def box30300_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154))).map Grid.toRows)
def box30300_12_gram4_run0 : Option (Grid 12) := box30300_12_gram4_run0Rows.map Grid.ofRows
theorem box30300_12_gram4_run0_eq : (box30300_12_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154)) = box30300_12_gram4_run0 := by decide +kernel

theorem box30300_12_gram4_run : box30300_12_gram2_right.bind (run row30300Orientation.signs 3 0xb194b4659154) = box30300_12_gram4_run0 :=
  box30300_12_gram4_run0_eq

def box30300_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram4_run0 0 0 5 6 (66671194156144) false).map Grid.toRows)
def box30300_12_gram4_left : Option (Grid 12) := box30300_12_gram4_leftRows.map Grid.ofRows
theorem box30300_12_gram4_left_eq : splitChild? row30300Orientation.signs box30300_12_gram4_run0 0 0 5 6 (66671194156144) false = box30300_12_gram4_left := by decide +kernel

def box30300_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram4_run0 0 0 5 6 (66671194156144) true).map Grid.toRows)
def box30300_12_gram4_right : Option (Grid 12) := box30300_12_gram4_rightRows.map Grid.ofRows
theorem box30300_12_gram4_right_eq : splitChild? row30300Orientation.signs box30300_12_gram4_run0 0 0 5 6 (66671194156144) true = box30300_12_gram4_right := by decide +kernel

def box30300_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram4_left.bind (run row30300Orientation.signs 1 0x5362))).map Grid.toRows)
def box30300_12_gram5_run0 : Option (Grid 12) := box30300_12_gram5_run0Rows.map Grid.ofRows
theorem box30300_12_gram5_run0_eq : (box30300_12_gram4_left.bind (run row30300Orientation.signs 1 0x5362)) = box30300_12_gram5_run0 := by decide +kernel

theorem box30300_12_gram5_run : box30300_12_gram4_left.bind (run row30300Orientation.signs 1 0x5362) = box30300_12_gram5_run0 :=
  box30300_12_gram5_run0_eq

def box30300_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram5_run0 0 0 4 5 (91703799483355) false).map Grid.toRows)
def box30300_12_gram5_left : Option (Grid 12) := box30300_12_gram5_leftRows.map Grid.ofRows
theorem box30300_12_gram5_left_eq : splitChild? row30300Orientation.signs box30300_12_gram5_run0 0 0 4 5 (91703799483355) false = box30300_12_gram5_left := by decide +kernel

def box30300_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram5_run0 0 0 4 5 (91703799483355) true).map Grid.toRows)
def box30300_12_gram5_right : Option (Grid 12) := box30300_12_gram5_rightRows.map Grid.ofRows
theorem box30300_12_gram5_right_eq : splitChild? row30300Orientation.signs box30300_12_gram5_run0 0 0 4 5 (91703799483355) true = box30300_12_gram5_right := by decide +kernel

theorem box30300_12_gram28_run : box30300_12_gram4_right.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram4_right :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram4_right

def box30300_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram4_right 0 0 4 5 (91703799483355) false).map Grid.toRows)
def box30300_12_gram28_left : Option (Grid 12) := box30300_12_gram28_leftRows.map Grid.ofRows
theorem box30300_12_gram28_left_eq : splitChild? row30300Orientation.signs box30300_12_gram4_right 0 0 4 5 (91703799483355) false = box30300_12_gram28_left := by decide +kernel

def box30300_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram4_right 0 0 4 5 (91703799483355) true).map Grid.toRows)
def box30300_12_gram28_right : Option (Grid 12) := box30300_12_gram28_rightRows.map Grid.ofRows
theorem box30300_12_gram28_right_eq : splitChild? row30300Orientation.signs box30300_12_gram4_right 0 0 4 5 (91703799483355) true = box30300_12_gram28_right := by decide +kernel

def box30300_12_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram28_right.bind (run row30300Orientation.signs 1 0xa254))).map Grid.toRows)
def box30300_12_gram58_run0 : Option (Grid 12) := box30300_12_gram58_run0Rows.map Grid.ofRows
theorem box30300_12_gram58_run0_eq : (box30300_12_gram28_right.bind (run row30300Orientation.signs 1 0xa254)) = box30300_12_gram58_run0 := by decide +kernel

theorem box30300_12_gram58_run : box30300_12_gram28_right.bind (run row30300Orientation.signs 1 0xa254) = box30300_12_gram58_run0 :=
  box30300_12_gram58_run0_eq

def box30300_12_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram58_run0 0 0 5 6 (86712710491987) false).map Grid.toRows)
def box30300_12_gram58_left : Option (Grid 12) := box30300_12_gram58_leftRows.map Grid.ofRows
theorem box30300_12_gram58_left_eq : splitChild? row30300Orientation.signs box30300_12_gram58_run0 0 0 5 6 (86712710491987) false = box30300_12_gram58_left := by decide +kernel

def box30300_12_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram58_run0 0 0 5 6 (86712710491987) true).map Grid.toRows)
def box30300_12_gram58_right : Option (Grid 12) := box30300_12_gram58_rightRows.map Grid.ofRows
theorem box30300_12_gram58_right_eq : splitChild? row30300Orientation.signs box30300_12_gram58_run0 0 0 5 6 (86712710491987) true = box30300_12_gram58_right := by decide +kernel

def box30300_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486b465a254504265415041))).map Grid.toRows)
def box30300_12_gram108_run0 : Option (Grid 12) := box30300_12_gram108_run0Rows.map Grid.ofRows
theorem box30300_12_gram108_run0_eq : (box30300_12_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486b465a254504265415041)) = box30300_12_gram108_run0 := by decide +kernel

theorem box30300_12_gram108_run : box30300_12_gram0_right.bind (run row30300Orientation.signs 9 0x3140405153205486b465a254504265415041) = box30300_12_gram108_run0 :=
  box30300_12_gram108_run0_eq

def box30300_12_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram108_run0 0 0 5 6 (80108993346130) false).map Grid.toRows)
def box30300_12_gram108_left : Option (Grid 12) := box30300_12_gram108_leftRows.map Grid.ofRows
theorem box30300_12_gram108_left_eq : splitChild? row30300Orientation.signs box30300_12_gram108_run0 0 0 5 6 (80108993346130) false = box30300_12_gram108_left := by decide +kernel

def box30300_12_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram108_run0 0 0 5 6 (80108993346130) true).map Grid.toRows)
def box30300_12_gram108_right : Option (Grid 12) := box30300_12_gram108_rightRows.map Grid.ofRows
theorem box30300_12_gram108_right_eq : splitChild? row30300Orientation.signs box30300_12_gram108_run0 0 0 5 6 (80108993346130) true = box30300_12_gram108_right := by decide +kernel

theorem box30300_12_gram109_run : box30300_12_gram108_left.bind (run row30300Orientation.signs 0 0x0) = box30300_12_gram108_left :=
  run_from_zero row30300Orientation.signs 0 box30300_12_gram108_left

def box30300_12_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram108_left 0 0 5 6 (53348577415294) false).map Grid.toRows)
def box30300_12_gram109_left : Option (Grid 12) := box30300_12_gram109_leftRows.map Grid.ofRows
theorem box30300_12_gram109_left_eq : splitChild? row30300Orientation.signs box30300_12_gram108_left 0 0 5 6 (53348577415294) false = box30300_12_gram109_left := by decide +kernel

def box30300_12_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram108_left 0 0 5 6 (53348577415294) true).map Grid.toRows)
def box30300_12_gram109_right : Option (Grid 12) := box30300_12_gram109_rightRows.map Grid.ofRows
theorem box30300_12_gram109_right_eq : splitChild? row30300Orientation.signs box30300_12_gram108_left 0 0 5 6 (53348577415294) true = box30300_12_gram109_right := by decide +kernel

def box30300_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_12_gram109_left.bind (run row30300Orientation.signs 15 0x6032326531655062603253613165b5943260531054863165536250626052))).map Grid.toRows)
def box30300_12_gram110_run0 : Option (Grid 12) := box30300_12_gram110_run0Rows.map Grid.ofRows
theorem box30300_12_gram110_run0_eq : (box30300_12_gram109_left.bind (run row30300Orientation.signs 15 0x6032326531655062603253613165b5943260531054863165536250626052)) = box30300_12_gram110_run0 := by decide +kernel

theorem box30300_12_gram110_run : box30300_12_gram109_left.bind (run row30300Orientation.signs 15 0x6032326531655062603253613165b5943260531054863165536250626052) = box30300_12_gram110_run0 :=
  box30300_12_gram110_run0_eq

def box30300_12_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram110_run0 0 0 4 5 (135540179104667) false).map Grid.toRows)
def box30300_12_gram110_left : Option (Grid 12) := box30300_12_gram110_leftRows.map Grid.ofRows
theorem box30300_12_gram110_left_eq : splitChild? row30300Orientation.signs box30300_12_gram110_run0 0 0 4 5 (135540179104667) false = box30300_12_gram110_left := by decide +kernel

def box30300_12_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_12_gram110_run0 0 0 4 5 (135540179104667) true).map Grid.toRows)
def box30300_12_gram110_right : Option (Grid 12) := box30300_12_gram110_rightRows.map Grid.ofRows
theorem box30300_12_gram110_right_eq : splitChild? row30300Orientation.signs box30300_12_gram110_run0 0 0 4 5 (135540179104667) true = box30300_12_gram110_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
