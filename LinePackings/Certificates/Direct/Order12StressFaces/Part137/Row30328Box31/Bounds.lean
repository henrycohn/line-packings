module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_31_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (209514139695972, 209698857649439)))).map Grid.toRows)
def box30328_31_start : Option (Grid 12) := box30328_31_startRows.map Grid.ofRows
theorem box30328_31_start_eq : (some (angleStart row30328Pattern row30328Cuts (209514139695972, 209698857649439))) = box30328_31_start := by decide +kernel

def box30328_31_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_start.bind (run row30328Orientation.signs 3 0x65a263a254b1))).map Grid.toRows)
def box30328_31_gram0_run0 : Option (Grid 12) := box30328_31_gram0_run0Rows.map Grid.ofRows
theorem box30328_31_gram0_run0_eq : (box30328_31_start.bind (run row30328Orientation.signs 3 0x65a263a254b1)) = box30328_31_gram0_run0 := by decide +kernel

theorem box30328_31_gram0_run : box30328_31_start.bind (run row30328Orientation.signs 3 0x65a263a254b1) = box30328_31_gram0_run0 :=
  box30328_31_gram0_run0_eq

def box30328_31_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram0_run0 0 0 0 5 (120062480888714) false).map Grid.toRows)
def box30328_31_gram0_left : Option (Grid 12) := box30328_31_gram0_leftRows.map Grid.ofRows
theorem box30328_31_gram0_left_eq : splitChild? row30328Orientation.signs box30328_31_gram0_run0 0 0 0 5 (120062480888714) false = box30328_31_gram0_left := by decide +kernel

def box30328_31_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram0_run0 0 0 0 5 (120062480888714) true).map Grid.toRows)
def box30328_31_gram0_right : Option (Grid 12) := box30328_31_gram0_rightRows.map Grid.ofRows
theorem box30328_31_gram0_right_eq : splitChild? row30328Orientation.signs box30328_31_gram0_run0 0 0 0 5 (120062480888714) true = box30328_31_gram0_right := by decide +kernel

theorem box30328_31_gram1_run : box30328_31_gram0_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram0_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram0_left

def box30328_31_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram0_left 0 0 0 7 (120062480888714) false).map Grid.toRows)
def box30328_31_gram1_left : Option (Grid 12) := box30328_31_gram1_leftRows.map Grid.ofRows
theorem box30328_31_gram1_left_eq : splitChild? row30328Orientation.signs box30328_31_gram0_left 0 0 0 7 (120062480888714) false = box30328_31_gram1_left := by decide +kernel

def box30328_31_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram0_left 0 0 0 7 (120062480888714) true).map Grid.toRows)
def box30328_31_gram1_right : Option (Grid 12) := box30328_31_gram1_rightRows.map Grid.ofRows
theorem box30328_31_gram1_right_eq : splitChild? row30328Orientation.signs box30328_31_gram0_left 0 0 0 7 (120062480888714) true = box30328_31_gram1_right := by decide +kernel

theorem box30328_31_gram2_run : box30328_31_gram1_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram1_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram1_left

def box30328_31_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram1_left 0 0 5 7 (-130936594571338) false).map Grid.toRows)
def box30328_31_gram2_left : Option (Grid 12) := box30328_31_gram2_leftRows.map Grid.ofRows
theorem box30328_31_gram2_left_eq : splitChild? row30328Orientation.signs box30328_31_gram1_left 0 0 5 7 (-130936594571338) false = box30328_31_gram2_left := by decide +kernel

def box30328_31_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram1_left 0 0 5 7 (-130936594571338) true).map Grid.toRows)
def box30328_31_gram2_right : Option (Grid 12) := box30328_31_gram2_rightRows.map Grid.ofRows
theorem box30328_31_gram2_right_eq : splitChild? row30328Orientation.signs box30328_31_gram1_left 0 0 5 7 (-130936594571338) true = box30328_31_gram2_right := by decide +kernel

theorem box30328_31_gram3_run : box30328_31_gram2_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram2_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram2_left

def box30328_31_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram2_left 0 0 0 5 (75244292508352) false).map Grid.toRows)
def box30328_31_gram3_left : Option (Grid 12) := box30328_31_gram3_leftRows.map Grid.ofRows
theorem box30328_31_gram3_left_eq : splitChild? row30328Orientation.signs box30328_31_gram2_left 0 0 0 5 (75244292508352) false = box30328_31_gram3_left := by decide +kernel

def box30328_31_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram2_left 0 0 0 5 (75244292508352) true).map Grid.toRows)
def box30328_31_gram3_right : Option (Grid 12) := box30328_31_gram3_rightRows.map Grid.ofRows
theorem box30328_31_gram3_right_eq : splitChild? row30328Orientation.signs box30328_31_gram2_left 0 0 0 5 (75244292508352) true = box30328_31_gram3_right := by decide +kernel

theorem box30328_31_gram5_run : box30328_31_gram3_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram3_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram3_right

def box30328_31_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram3_right 0 0 0 7 (75244292508352) false).map Grid.toRows)
def box30328_31_gram5_left : Option (Grid 12) := box30328_31_gram5_leftRows.map Grid.ofRows
theorem box30328_31_gram5_left_eq : splitChild? row30328Orientation.signs box30328_31_gram3_right 0 0 0 7 (75244292508352) false = box30328_31_gram5_left := by decide +kernel

def box30328_31_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram3_right 0 0 0 7 (75244292508352) true).map Grid.toRows)
def box30328_31_gram5_right : Option (Grid 12) := box30328_31_gram5_rightRows.map Grid.ofRows
theorem box30328_31_gram5_right_eq : splitChild? row30328Orientation.signs box30328_31_gram3_right 0 0 0 7 (75244292508352) true = box30328_31_gram5_right := by decide +kernel

def box30328_31_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram5_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230))).map Grid.toRows)
def box30328_31_gram27_run0 : Option (Grid 12) := box30328_31_gram27_run0Rows.map Grid.ofRows
theorem box30328_31_gram27_run0_eq : (box30328_31_gram5_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230)) = box30328_31_gram27_run0 := by decide +kernel

theorem box30328_31_gram27_run : box30328_31_gram5_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230) = box30328_31_gram27_run0 :=
  box30328_31_gram27_run0_eq

def box30328_31_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram27_run0 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram27_left : Option (Grid 12) := box30328_31_gram27_leftRows.map Grid.ofRows
theorem box30328_31_gram27_left_eq : splitChild? row30328Orientation.signs box30328_31_gram27_run0 0 0 5 7 (-170317726110389) false = box30328_31_gram27_left := by decide +kernel

def box30328_31_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram27_run0 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram27_right : Option (Grid 12) := box30328_31_gram27_rightRows.map Grid.ofRows
theorem box30328_31_gram27_right_eq : splitChild? row30328Orientation.signs box30328_31_gram27_run0 0 0 5 7 (-170317726110389) true = box30328_31_gram27_right := by decide +kernel

theorem box30328_31_gram28_run : box30328_31_gram27_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram27_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram27_left

def box30328_31_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram27_left 0 0 0 5 (97653386698533) false).map Grid.toRows)
def box30328_31_gram28_left : Option (Grid 12) := box30328_31_gram28_leftRows.map Grid.ofRows
theorem box30328_31_gram28_left_eq : splitChild? row30328Orientation.signs box30328_31_gram27_left 0 0 0 5 (97653386698533) false = box30328_31_gram28_left := by decide +kernel

def box30328_31_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram27_left 0 0 0 5 (97653386698533) true).map Grid.toRows)
def box30328_31_gram28_right : Option (Grid 12) := box30328_31_gram28_rightRows.map Grid.ofRows
theorem box30328_31_gram28_right_eq : splitChild? row30328Orientation.signs box30328_31_gram27_left 0 0 0 5 (97653386698533) true = box30328_31_gram28_right := by decide +kernel

def box30328_31_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram28_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_31_gram29_run0 : Option (Grid 12) := box30328_31_gram29_run0Rows.map Grid.ofRows
theorem box30328_31_gram29_run0_eq : (box30328_31_gram28_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram29_run0 := by decide +kernel

theorem box30328_31_gram29_run : box30328_31_gram28_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram29_run0 :=
  box30328_31_gram29_run0_eq

def box30328_31_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram29_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram29_left : Option (Grid 12) := box30328_31_gram29_leftRows.map Grid.ofRows
theorem box30328_31_gram29_left_eq : splitChild? row30328Orientation.signs box30328_31_gram29_run0 0 0 0 7 (97653386698533) false = box30328_31_gram29_left := by decide +kernel

def box30328_31_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram29_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram29_right : Option (Grid 12) := box30328_31_gram29_rightRows.map Grid.ofRows
theorem box30328_31_gram29_right_eq : splitChild? row30328Orientation.signs box30328_31_gram29_run0 0 0 0 7 (97653386698533) true = box30328_31_gram29_right := by decide +kernel

def box30328_31_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram29_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_31_gram47_run0 : Option (Grid 12) := box30328_31_gram47_run0Rows.map Grid.ofRows
theorem box30328_31_gram47_run0_eq : (box30328_31_gram29_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_31_gram47_run0 := by decide +kernel

theorem box30328_31_gram47_run : box30328_31_gram29_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_31_gram47_run0 :=
  box30328_31_gram47_run0_eq

def box30328_31_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram47_run0 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram47_left : Option (Grid 12) := box30328_31_gram47_leftRows.map Grid.ofRows
theorem box30328_31_gram47_left_eq : splitChild? row30328Orientation.signs box30328_31_gram47_run0 0 0 5 7 (-190008291879914) false = box30328_31_gram47_left := by decide +kernel

def box30328_31_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram47_run0 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram47_right : Option (Grid 12) := box30328_31_gram47_rightRows.map Grid.ofRows
theorem box30328_31_gram47_right_eq : splitChild? row30328Orientation.signs box30328_31_gram47_run0 0 0 5 7 (-190008291879914) true = box30328_31_gram47_right := by decide +kernel

def box30328_31_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram47_left.bind (run row30328Orientation.signs 7 0x72b5a1b5b2a5ba75637232707250))).map Grid.toRows)
def box30328_31_gram48_run0 : Option (Grid 12) := box30328_31_gram48_run0Rows.map Grid.ofRows
theorem box30328_31_gram48_run0_eq : (box30328_31_gram47_left.bind (run row30328Orientation.signs 7 0x72b5a1b5b2a5ba75637232707250)) = box30328_31_gram48_run0 := by decide +kernel

theorem box30328_31_gram48_run : box30328_31_gram47_left.bind (run row30328Orientation.signs 7 0x72b5a1b5b2a5ba75637232707250) = box30328_31_gram48_run0 :=
  box30328_31_gram48_run0_eq

def box30328_31_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram48_run0 0 0 0 5 (86448839603442) false).map Grid.toRows)
def box30328_31_gram48_left : Option (Grid 12) := box30328_31_gram48_leftRows.map Grid.ofRows
theorem box30328_31_gram48_left_eq : splitChild? row30328Orientation.signs box30328_31_gram48_run0 0 0 0 5 (86448839603442) false = box30328_31_gram48_left := by decide +kernel

def box30328_31_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram48_run0 0 0 0 5 (86448839603442) true).map Grid.toRows)
def box30328_31_gram48_right : Option (Grid 12) := box30328_31_gram48_rightRows.map Grid.ofRows
theorem box30328_31_gram48_right_eq : splitChild? row30328Orientation.signs box30328_31_gram48_run0 0 0 0 5 (86448839603442) true = box30328_31_gram48_right := by decide +kernel

def box30328_31_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram28_right.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_31_gram70_run0 : Option (Grid 12) := box30328_31_gram70_run0Rows.map Grid.ofRows
theorem box30328_31_gram70_run0_eq : (box30328_31_gram28_right.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_31_gram70_run0 := by decide +kernel

theorem box30328_31_gram70_run : box30328_31_gram28_right.bind (run row30328Orientation.signs 2 0x31202150) = box30328_31_gram70_run0 :=
  box30328_31_gram70_run0_eq

def box30328_31_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram70_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram70_left : Option (Grid 12) := box30328_31_gram70_leftRows.map Grid.ofRows
theorem box30328_31_gram70_left_eq : splitChild? row30328Orientation.signs box30328_31_gram70_run0 0 0 0 7 (97653386698533) false = box30328_31_gram70_left := by decide +kernel

def box30328_31_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram70_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram70_right : Option (Grid 12) := box30328_31_gram70_rightRows.map Grid.ofRows
theorem box30328_31_gram70_right_eq : splitChild? row30328Orientation.signs box30328_31_gram70_run0 0 0 0 7 (97653386698533) true = box30328_31_gram70_right := by decide +kernel

theorem box30328_31_gram71_run : box30328_31_gram70_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram70_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram70_left

def box30328_31_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram70_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram71_left : Option (Grid 12) := box30328_31_gram71_leftRows.map Grid.ofRows
theorem box30328_31_gram71_left_eq : splitChild? row30328Orientation.signs box30328_31_gram70_left 0 0 5 7 (-190008291879914) false = box30328_31_gram71_left := by decide +kernel

def box30328_31_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram70_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram71_right : Option (Grid 12) := box30328_31_gram71_rightRows.map Grid.ofRows
theorem box30328_31_gram71_right_eq : splitChild? row30328Orientation.signs box30328_31_gram70_left 0 0 5 7 (-190008291879914) true = box30328_31_gram71_right := by decide +kernel

def box30328_31_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram71_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270))).map Grid.toRows)
def box30328_31_gram72_run0 : Option (Grid 12) := box30328_31_gram72_run0Rows.map Grid.ofRows
theorem box30328_31_gram72_run0_eq : (box30328_31_gram71_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270)) = box30328_31_gram72_run0 := by decide +kernel

theorem box30328_31_gram72_run : box30328_31_gram71_left.bind (run row30328Orientation.signs 6 0x71a572b5a1b5b2a5ba753270) = box30328_31_gram72_run0 :=
  box30328_31_gram72_run0_eq

def box30328_31_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram72_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
def box30328_31_gram72_left : Option (Grid 12) := box30328_31_gram72_leftRows.map Grid.ofRows
theorem box30328_31_gram72_left_eq : splitChild? row30328Orientation.signs box30328_31_gram72_run0 0 0 0 5 (108857933793623) false = box30328_31_gram72_left := by decide +kernel

def box30328_31_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram72_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
def box30328_31_gram72_right : Option (Grid 12) := box30328_31_gram72_rightRows.map Grid.ofRows
theorem box30328_31_gram72_right_eq : splitChild? row30328Orientation.signs box30328_31_gram72_run0 0 0 0 5 (108857933793623) true = box30328_31_gram72_right := by decide +kernel

def box30328_31_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram72_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150))).map Grid.toRows)
def box30328_31_gram88_run0 : Option (Grid 12) := box30328_31_gram88_run0Rows.map Grid.ofRows
theorem box30328_31_gram88_run0_eq : (box30328_31_gram72_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150)) = box30328_31_gram88_run0 := by decide +kernel

theorem box30328_31_gram88_run : box30328_31_gram72_right.bind (run row30328Orientation.signs 5 0x3120b0a54251a0512150) = box30328_31_gram88_run0 :=
  box30328_31_gram88_run0_eq

def box30328_31_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram88_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
def box30328_31_gram88_left : Option (Grid 12) := box30328_31_gram88_leftRows.map Grid.ofRows
theorem box30328_31_gram88_left_eq : splitChild? row30328Orientation.signs box30328_31_gram88_run0 0 0 0 7 (86448839603442) false = box30328_31_gram88_left := by decide +kernel

def box30328_31_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram88_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
def box30328_31_gram88_right : Option (Grid 12) := box30328_31_gram88_rightRows.map Grid.ofRows
theorem box30328_31_gram88_right_eq : splitChild? row30328Orientation.signs box30328_31_gram88_run0 0 0 0 7 (86448839603442) true = box30328_31_gram88_right := by decide +kernel

def box30328_31_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram70_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_31_gram112_run0 : Option (Grid 12) := box30328_31_gram112_run0Rows.map Grid.ofRows
theorem box30328_31_gram112_run0_eq : (box30328_31_gram70_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_31_gram112_run0 := by decide +kernel

theorem box30328_31_gram112_run : box30328_31_gram70_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_31_gram112_run0 :=
  box30328_31_gram112_run0_eq

def box30328_31_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram112_run0 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram112_left : Option (Grid 12) := box30328_31_gram112_leftRows.map Grid.ofRows
theorem box30328_31_gram112_left_eq : splitChild? row30328Orientation.signs box30328_31_gram112_run0 0 0 5 7 (-190008291879914) false = box30328_31_gram112_left := by decide +kernel

def box30328_31_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram112_run0 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram112_right : Option (Grid 12) := box30328_31_gram112_rightRows.map Grid.ofRows
theorem box30328_31_gram112_right_eq : splitChild? row30328Orientation.signs box30328_31_gram112_run0 0 0 5 7 (-190008291879914) true = box30328_31_gram112_right := by decide +kernel

def box30328_31_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram112_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_31_gram113_run0 : Option (Grid 12) := box30328_31_gram113_run0Rows.map Grid.ofRows
theorem box30328_31_gram113_run0_eq : (box30328_31_gram112_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75)) = box30328_31_gram113_run0 := by decide +kernel

theorem box30328_31_gram113_run : box30328_31_gram112_left.bind (run row30328Orientation.signs 6 0x6372327072b5a1b5b2a5ba75) = box30328_31_gram113_run0 :=
  box30328_31_gram113_run0_eq

def box30328_31_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram113_run0 0 0 0 5 (108857933793623) false).map Grid.toRows)
def box30328_31_gram113_left : Option (Grid 12) := box30328_31_gram113_leftRows.map Grid.ofRows
theorem box30328_31_gram113_left_eq : splitChild? row30328Orientation.signs box30328_31_gram113_run0 0 0 0 5 (108857933793623) false = box30328_31_gram113_left := by decide +kernel

def box30328_31_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram113_run0 0 0 0 5 (108857933793623) true).map Grid.toRows)
def box30328_31_gram113_right : Option (Grid 12) := box30328_31_gram113_rightRows.map Grid.ofRows
theorem box30328_31_gram113_right_eq : splitChild? row30328Orientation.signs box30328_31_gram113_run0 0 0 0 5 (108857933793623) true = box30328_31_gram113_right := by decide +kernel

def box30328_31_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_31_gram195_run0 : Option (Grid 12) := box30328_31_gram195_run0Rows.map Grid.ofRows
theorem box30328_31_gram195_run0_eq : (box30328_31_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230)) = box30328_31_gram195_run0 := by decide +kernel

theorem box30328_31_gram195_run : box30328_31_gram1_right.bind (run row30328Orientation.signs 11 0x72a6a67272a6a67272a6a67272a6a67272a6a0737230) = box30328_31_gram195_run0 :=
  box30328_31_gram195_run0_eq

def box30328_31_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram195_run0 0 0 5 7 (-130936594571338) false).map Grid.toRows)
def box30328_31_gram195_left : Option (Grid 12) := box30328_31_gram195_leftRows.map Grid.ofRows
theorem box30328_31_gram195_left_eq : splitChild? row30328Orientation.signs box30328_31_gram195_run0 0 0 5 7 (-130936594571338) false = box30328_31_gram195_left := by decide +kernel

def box30328_31_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram195_run0 0 0 5 7 (-130936594571338) true).map Grid.toRows)
def box30328_31_gram195_right : Option (Grid 12) := box30328_31_gram195_rightRows.map Grid.ofRows
theorem box30328_31_gram195_right_eq : splitChild? row30328Orientation.signs box30328_31_gram195_run0 0 0 5 7 (-130936594571338) true = box30328_31_gram195_right := by decide +kernel

theorem box30328_31_gram196_run : box30328_31_gram195_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram195_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram195_left

def box30328_31_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram195_left 0 0 0 7 (164880669269076) false).map Grid.toRows)
def box30328_31_gram196_left : Option (Grid 12) := box30328_31_gram196_leftRows.map Grid.ofRows
theorem box30328_31_gram196_left_eq : splitChild? row30328Orientation.signs box30328_31_gram195_left 0 0 0 7 (164880669269076) false = box30328_31_gram196_left := by decide +kernel

def box30328_31_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram195_left 0 0 0 7 (164880669269076) true).map Grid.toRows)
def box30328_31_gram196_right : Option (Grid 12) := box30328_31_gram196_rightRows.map Grid.ofRows
theorem box30328_31_gram196_right_eq : splitChild? row30328Orientation.signs box30328_31_gram195_left 0 0 0 7 (164880669269076) true = box30328_31_gram196_right := by decide +kernel

def box30328_31_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram196_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_31_gram197_run0 : Option (Grid 12) := box30328_31_gram197_run0Rows.map Grid.ofRows
theorem box30328_31_gram197_run0_eq : (box30328_31_gram196_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_31_gram197_run0 := by decide +kernel

theorem box30328_31_gram197_run : box30328_31_gram196_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_31_gram197_run0 :=
  box30328_31_gram197_run0_eq

def box30328_31_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram197_run0 0 0 0 5 (75244292508352) false).map Grid.toRows)
def box30328_31_gram197_left : Option (Grid 12) := box30328_31_gram197_leftRows.map Grid.ofRows
theorem box30328_31_gram197_left_eq : splitChild? row30328Orientation.signs box30328_31_gram197_run0 0 0 0 5 (75244292508352) false = box30328_31_gram197_left := by decide +kernel

def box30328_31_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram197_run0 0 0 0 5 (75244292508352) true).map Grid.toRows)
def box30328_31_gram197_right : Option (Grid 12) := box30328_31_gram197_rightRows.map Grid.ofRows
theorem box30328_31_gram197_right_eq : splitChild? row30328Orientation.signs box30328_31_gram197_run0 0 0 0 5 (75244292508352) true = box30328_31_gram197_right := by decide +kernel

theorem box30328_31_gram199_run : box30328_31_gram197_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram197_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram197_right

def box30328_31_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram197_right 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram199_left : Option (Grid 12) := box30328_31_gram199_leftRows.map Grid.ofRows
theorem box30328_31_gram199_left_eq : splitChild? row30328Orientation.signs box30328_31_gram197_right 0 0 5 7 (-170317726110389) false = box30328_31_gram199_left := by decide +kernel

def box30328_31_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram197_right 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram199_right : Option (Grid 12) := box30328_31_gram199_rightRows.map Grid.ofRows
theorem box30328_31_gram199_right_eq : splitChild? row30328Orientation.signs box30328_31_gram197_right 0 0 5 7 (-170317726110389) true = box30328_31_gram199_right := by decide +kernel

def box30328_31_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram0_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_31_gram268_run0 : Option (Grid 12) := box30328_31_gram268_run0Rows.map Grid.ofRows
theorem box30328_31_gram268_run0_eq : (box30328_31_gram0_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_31_gram268_run0 := by decide +kernel

theorem box30328_31_gram268_run : box30328_31_gram0_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_31_gram268_run0 :=
  box30328_31_gram268_run0_eq

def box30328_31_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram268_run0 0 0 0 7 (120062480888714) false).map Grid.toRows)
def box30328_31_gram268_left : Option (Grid 12) := box30328_31_gram268_leftRows.map Grid.ofRows
theorem box30328_31_gram268_left_eq : splitChild? row30328Orientation.signs box30328_31_gram268_run0 0 0 0 7 (120062480888714) false = box30328_31_gram268_left := by decide +kernel

def box30328_31_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram268_run0 0 0 0 7 (120062480888714) true).map Grid.toRows)
def box30328_31_gram268_right : Option (Grid 12) := box30328_31_gram268_rightRows.map Grid.ofRows
theorem box30328_31_gram268_right_eq : splitChild? row30328Orientation.signs box30328_31_gram268_run0 0 0 0 7 (120062480888714) true = box30328_31_gram268_right := by decide +kernel

theorem box30328_31_gram269_run : box30328_31_gram268_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram268_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram268_left

def box30328_31_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram268_left 0 0 5 7 (-130936594571338) false).map Grid.toRows)
def box30328_31_gram269_left : Option (Grid 12) := box30328_31_gram269_leftRows.map Grid.ofRows
theorem box30328_31_gram269_left_eq : splitChild? row30328Orientation.signs box30328_31_gram268_left 0 0 5 7 (-130936594571338) false = box30328_31_gram269_left := by decide +kernel

def box30328_31_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram268_left 0 0 5 7 (-130936594571338) true).map Grid.toRows)
def box30328_31_gram269_right : Option (Grid 12) := box30328_31_gram269_rightRows.map Grid.ofRows
theorem box30328_31_gram269_right_eq : splitChild? row30328Orientation.signs box30328_31_gram268_left 0 0 5 7 (-130936594571338) true = box30328_31_gram269_right := by decide +kernel

theorem box30328_31_gram270_run : box30328_31_gram269_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram269_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram269_left

def box30328_31_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram269_left 0 0 0 5 (164880669269076) false).map Grid.toRows)
def box30328_31_gram270_left : Option (Grid 12) := box30328_31_gram270_leftRows.map Grid.ofRows
theorem box30328_31_gram270_left_eq : splitChild? row30328Orientation.signs box30328_31_gram269_left 0 0 0 5 (164880669269076) false = box30328_31_gram270_left := by decide +kernel

def box30328_31_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram269_left 0 0 0 5 (164880669269076) true).map Grid.toRows)
def box30328_31_gram270_right : Option (Grid 12) := box30328_31_gram270_rightRows.map Grid.ofRows
theorem box30328_31_gram270_right_eq : splitChild? row30328Orientation.signs box30328_31_gram269_left 0 0 0 5 (164880669269076) true = box30328_31_gram270_right := by decide +kernel

theorem box30328_31_gram271_run : box30328_31_gram270_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram270_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram270_left

def box30328_31_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram270_left 0 0 0 7 (75244292508352) false).map Grid.toRows)
def box30328_31_gram271_left : Option (Grid 12) := box30328_31_gram271_leftRows.map Grid.ofRows
theorem box30328_31_gram271_left_eq : splitChild? row30328Orientation.signs box30328_31_gram270_left 0 0 0 7 (75244292508352) false = box30328_31_gram271_left := by decide +kernel

def box30328_31_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram270_left 0 0 0 7 (75244292508352) true).map Grid.toRows)
def box30328_31_gram271_right : Option (Grid 12) := box30328_31_gram271_rightRows.map Grid.ofRows
theorem box30328_31_gram271_right_eq : splitChild? row30328Orientation.signs box30328_31_gram270_left 0 0 0 7 (75244292508352) true = box30328_31_gram271_right := by decide +kernel

theorem box30328_31_gram272_run : box30328_31_gram271_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram271_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram271_left

def box30328_31_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram271_left 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram272_left : Option (Grid 12) := box30328_31_gram272_leftRows.map Grid.ofRows
theorem box30328_31_gram272_left_eq : splitChild? row30328Orientation.signs box30328_31_gram271_left 0 0 5 7 (-170317726110389) false = box30328_31_gram272_left := by decide +kernel

def box30328_31_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram271_left 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram272_right : Option (Grid 12) := box30328_31_gram272_rightRows.map Grid.ofRows
theorem box30328_31_gram272_right_eq : splitChild? row30328Orientation.signs box30328_31_gram271_left 0 0 5 7 (-170317726110389) true = box30328_31_gram272_right := by decide +kernel

def box30328_31_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram272_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_31_gram273_run0 : Option (Grid 12) := box30328_31_gram273_run0Rows.map Grid.ofRows
theorem box30328_31_gram273_run0_eq : (box30328_31_gram272_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram273_run0 := by decide +kernel

theorem box30328_31_gram273_run : box30328_31_gram272_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram273_run0 :=
  box30328_31_gram273_run0_eq

def box30328_31_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram273_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
def box30328_31_gram273_left : Option (Grid 12) := box30328_31_gram273_leftRows.map Grid.ofRows
theorem box30328_31_gram273_left_eq : splitChild? row30328Orientation.signs box30328_31_gram273_run0 0 0 0 5 (142471575078895) false = box30328_31_gram273_left := by decide +kernel

def box30328_31_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram273_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
def box30328_31_gram273_right : Option (Grid 12) := box30328_31_gram273_rightRows.map Grid.ofRows
theorem box30328_31_gram273_right_eq : splitChild? row30328Orientation.signs box30328_31_gram273_run0 0 0 0 5 (142471575078895) true = box30328_31_gram273_right := by decide +kernel

def box30328_31_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram273_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150))).map Grid.toRows)
def box30328_31_gram293_run0 : Option (Grid 12) := box30328_31_gram293_run0Rows.map Grid.ofRows
theorem box30328_31_gram293_run0_eq : (box30328_31_gram273_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150)) = box30328_31_gram293_run0 := by decide +kernel

theorem box30328_31_gram293_run : box30328_31_gram273_right.bind (run row30328Orientation.signs 6 0xa0b56152b052a05140512150) = box30328_31_gram293_run0 :=
  box30328_31_gram293_run0_eq

def box30328_31_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram293_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
def box30328_31_gram293_left : Option (Grid 12) := box30328_31_gram293_leftRows.map Grid.ofRows
theorem box30328_31_gram293_left_eq : splitChild? row30328Orientation.signs box30328_31_gram293_run0 0 0 0 7 (52835198318171) false = box30328_31_gram293_left := by decide +kernel

def box30328_31_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram293_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
def box30328_31_gram293_right : Option (Grid 12) := box30328_31_gram293_rightRows.map Grid.ofRows
theorem box30328_31_gram293_right_eq : splitChild? row30328Orientation.signs box30328_31_gram293_run0 0 0 0 7 (52835198318171) true = box30328_31_gram293_right := by decide +kernel

theorem box30328_31_gram295_run : box30328_31_gram293_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram293_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram293_right

def box30328_31_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram293_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram295_left : Option (Grid 12) := box30328_31_gram295_leftRows.map Grid.ofRows
theorem box30328_31_gram295_left_eq : splitChild? row30328Orientation.signs box30328_31_gram293_right 0 0 5 7 (-190008291879914) false = box30328_31_gram295_left := by decide +kernel

def box30328_31_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram293_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram295_right : Option (Grid 12) := box30328_31_gram295_rightRows.map Grid.ofRows
theorem box30328_31_gram295_right_eq : splitChild? row30328Orientation.signs box30328_31_gram293_right 0 0 5 7 (-190008291879914) true = box30328_31_gram295_right := by decide +kernel

def box30328_31_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram271_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230))).map Grid.toRows)
def box30328_31_gram327_run0 : Option (Grid 12) := box30328_31_gram327_run0Rows.map Grid.ofRows
theorem box30328_31_gram327_run0_eq : (box30328_31_gram271_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230)) = box30328_31_gram327_run0 := by decide +kernel

theorem box30328_31_gram327_run : box30328_31_gram271_right.bind (run row30328Orientation.signs 7 0xa67272a6a67272a6a67272a67230) = box30328_31_gram327_run0 :=
  box30328_31_gram327_run0_eq

def box30328_31_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram327_run0 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram327_left : Option (Grid 12) := box30328_31_gram327_leftRows.map Grid.ofRows
theorem box30328_31_gram327_left_eq : splitChild? row30328Orientation.signs box30328_31_gram327_run0 0 0 5 7 (-170317726110389) false = box30328_31_gram327_left := by decide +kernel

def box30328_31_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram327_run0 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram327_right : Option (Grid 12) := box30328_31_gram327_rightRows.map Grid.ofRows
theorem box30328_31_gram327_right_eq : splitChild? row30328Orientation.signs box30328_31_gram327_run0 0 0 5 7 (-170317726110389) true = box30328_31_gram327_right := by decide +kernel

theorem box30328_31_gram328_run : box30328_31_gram327_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram327_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram327_left

def box30328_31_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram327_left 0 0 0 5 (142471575078895) false).map Grid.toRows)
def box30328_31_gram328_left : Option (Grid 12) := box30328_31_gram328_leftRows.map Grid.ofRows
theorem box30328_31_gram328_left_eq : splitChild? row30328Orientation.signs box30328_31_gram327_left 0 0 0 5 (142471575078895) false = box30328_31_gram328_left := by decide +kernel

def box30328_31_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram327_left 0 0 0 5 (142471575078895) true).map Grid.toRows)
def box30328_31_gram328_right : Option (Grid 12) := box30328_31_gram328_rightRows.map Grid.ofRows
theorem box30328_31_gram328_right_eq : splitChild? row30328Orientation.signs box30328_31_gram327_left 0 0 0 5 (142471575078895) true = box30328_31_gram328_right := by decide +kernel

theorem box30328_31_gram329_run : box30328_31_gram328_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram328_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram328_left

def box30328_31_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram328_left 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram329_left : Option (Grid 12) := box30328_31_gram329_leftRows.map Grid.ofRows
theorem box30328_31_gram329_left_eq : splitChild? row30328Orientation.signs box30328_31_gram328_left 0 0 0 7 (97653386698533) false = box30328_31_gram329_left := by decide +kernel

def box30328_31_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram328_left 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram329_right : Option (Grid 12) := box30328_31_gram329_rightRows.map Grid.ofRows
theorem box30328_31_gram329_right_eq : splitChild? row30328Orientation.signs box30328_31_gram328_left 0 0 0 7 (97653386698533) true = box30328_31_gram329_right := by decide +kernel

theorem box30328_31_gram330_run : box30328_31_gram329_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram329_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram329_left

def box30328_31_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram329_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram330_left : Option (Grid 12) := box30328_31_gram330_leftRows.map Grid.ofRows
theorem box30328_31_gram330_left_eq : splitChild? row30328Orientation.signs box30328_31_gram329_left 0 0 5 7 (-190008291879914) false = box30328_31_gram330_left := by decide +kernel

def box30328_31_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram329_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram330_right : Option (Grid 12) := box30328_31_gram330_rightRows.map Grid.ofRows
theorem box30328_31_gram330_right_eq : splitChild? row30328Orientation.signs box30328_31_gram329_left 0 0 5 7 (-190008291879914) true = box30328_31_gram330_right := by decide +kernel

def box30328_31_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram330_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
def box30328_31_gram331_run0 : Option (Grid 12) := box30328_31_gram331_run0Rows.map Grid.ofRows
theorem box30328_31_gram331_run0_eq : (box30328_31_gram330_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_31_gram331_run0 := by decide +kernel

theorem box30328_31_gram331_run : box30328_31_gram330_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_31_gram331_run0 :=
  box30328_31_gram331_run0_eq

def box30328_31_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram331_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
def box30328_31_gram331_left : Option (Grid 12) := box30328_31_gram331_leftRows.map Grid.ofRows
theorem box30328_31_gram331_left_eq : splitChild? row30328Orientation.signs box30328_31_gram331_run0 0 0 0 5 (131267027983804) false = box30328_31_gram331_left := by decide +kernel

def box30328_31_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram331_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
def box30328_31_gram331_right : Option (Grid 12) := box30328_31_gram331_rightRows.map Grid.ofRows
theorem box30328_31_gram331_right_eq : splitChild? row30328Orientation.signs box30328_31_gram331_run0 0 0 0 5 (131267027983804) true = box30328_31_gram331_right := by decide +kernel

def box30328_31_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram331_left.bind (run row30328Orientation.signs 5 0x4210a0b5b052a0512150))).map Grid.toRows)
def box30328_31_gram332_run0 : Option (Grid 12) := box30328_31_gram332_run0Rows.map Grid.ofRows
theorem box30328_31_gram332_run0_eq : (box30328_31_gram331_left.bind (run row30328Orientation.signs 5 0x4210a0b5b052a0512150)) = box30328_31_gram332_run0 := by decide +kernel

theorem box30328_31_gram332_run : box30328_31_gram331_left.bind (run row30328Orientation.signs 5 0x4210a0b5b052a0512150) = box30328_31_gram332_run0 :=
  box30328_31_gram332_run0_eq

def box30328_31_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram332_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
def box30328_31_gram332_left : Option (Grid 12) := box30328_31_gram332_leftRows.map Grid.ofRows
theorem box30328_31_gram332_left_eq : splitChild? row30328Orientation.signs box30328_31_gram332_run0 0 0 0 7 (86448839603442) false = box30328_31_gram332_left := by decide +kernel

def box30328_31_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram332_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
def box30328_31_gram332_right : Option (Grid 12) := box30328_31_gram332_rightRows.map Grid.ofRows
theorem box30328_31_gram332_right_eq : splitChild? row30328Orientation.signs box30328_31_gram332_run0 0 0 0 7 (86448839603442) true = box30328_31_gram332_right := by decide +kernel

def box30328_31_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram329_right.bind (run row30328Orientation.signs 1 0x7230))).map Grid.toRows)
def box30328_31_gram389_run0 : Option (Grid 12) := box30328_31_gram389_run0Rows.map Grid.ofRows
theorem box30328_31_gram389_run0_eq : (box30328_31_gram329_right.bind (run row30328Orientation.signs 1 0x7230)) = box30328_31_gram389_run0 := by decide +kernel

theorem box30328_31_gram389_run : box30328_31_gram329_right.bind (run row30328Orientation.signs 1 0x7230) = box30328_31_gram389_run0 :=
  box30328_31_gram389_run0_eq

def box30328_31_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram389_run0 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram389_left : Option (Grid 12) := box30328_31_gram389_leftRows.map Grid.ofRows
theorem box30328_31_gram389_left_eq : splitChild? row30328Orientation.signs box30328_31_gram389_run0 0 0 5 7 (-190008291879914) false = box30328_31_gram389_left := by decide +kernel

def box30328_31_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram389_run0 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram389_right : Option (Grid 12) := box30328_31_gram389_rightRows.map Grid.ofRows
theorem box30328_31_gram389_right_eq : splitChild? row30328Orientation.signs box30328_31_gram389_run0 0 0 5 7 (-190008291879914) true = box30328_31_gram389_right := by decide +kernel

def box30328_31_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram389_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_31_gram403_run0 : Option (Grid 12) := box30328_31_gram403_run0Rows.map Grid.ofRows
theorem box30328_31_gram403_run0_eq : (box30328_31_gram389_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_31_gram403_run0 := by decide +kernel

theorem box30328_31_gram403_run : box30328_31_gram389_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_31_gram403_run0 :=
  box30328_31_gram403_run0_eq

def box30328_31_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram403_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
def box30328_31_gram403_left : Option (Grid 12) := box30328_31_gram403_leftRows.map Grid.ofRows
theorem box30328_31_gram403_left_eq : splitChild? row30328Orientation.signs box30328_31_gram403_run0 0 0 0 5 (131267027983804) false = box30328_31_gram403_left := by decide +kernel

def box30328_31_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram403_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
def box30328_31_gram403_right : Option (Grid 12) := box30328_31_gram403_rightRows.map Grid.ofRows
theorem box30328_31_gram403_right_eq : splitChild? row30328Orientation.signs box30328_31_gram403_run0 0 0 0 5 (131267027983804) true = box30328_31_gram403_right := by decide +kernel

def box30328_31_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram328_right.bind (run row30328Orientation.signs 1 0x4051))).map Grid.toRows)
def box30328_31_gram432_run0 : Option (Grid 12) := box30328_31_gram432_run0Rows.map Grid.ofRows
theorem box30328_31_gram432_run0_eq : (box30328_31_gram328_right.bind (run row30328Orientation.signs 1 0x4051)) = box30328_31_gram432_run0 := by decide +kernel

theorem box30328_31_gram432_run : box30328_31_gram328_right.bind (run row30328Orientation.signs 1 0x4051) = box30328_31_gram432_run0 :=
  box30328_31_gram432_run0_eq

def box30328_31_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram432_left : Option (Grid 12) := box30328_31_gram432_leftRows.map Grid.ofRows
theorem box30328_31_gram432_left_eq : splitChild? row30328Orientation.signs box30328_31_gram432_run0 0 0 0 7 (97653386698533) false = box30328_31_gram432_left := by decide +kernel

def box30328_31_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram432_right : Option (Grid 12) := box30328_31_gram432_rightRows.map Grid.ofRows
theorem box30328_31_gram432_right_eq : splitChild? row30328Orientation.signs box30328_31_gram432_run0 0 0 0 7 (97653386698533) true = box30328_31_gram432_right := by decide +kernel

theorem box30328_31_gram433_run : box30328_31_gram432_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram432_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram432_left

def box30328_31_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_left 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram433_left : Option (Grid 12) := box30328_31_gram433_leftRows.map Grid.ofRows
theorem box30328_31_gram433_left_eq : splitChild? row30328Orientation.signs box30328_31_gram432_left 0 0 5 7 (-190008291879914) false = box30328_31_gram433_left := by decide +kernel

def box30328_31_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram432_left 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram433_right : Option (Grid 12) := box30328_31_gram433_rightRows.map Grid.ofRows
theorem box30328_31_gram433_right_eq : splitChild? row30328Orientation.signs box30328_31_gram432_left 0 0 5 7 (-190008291879914) true = box30328_31_gram433_right := by decide +kernel

def box30328_31_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram327_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
def box30328_31_gram467_run0 : Option (Grid 12) := box30328_31_gram467_run0Rows.map Grid.ofRows
theorem box30328_31_gram467_run0_eq : (box30328_31_gram327_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_31_gram467_run0 := by decide +kernel

theorem box30328_31_gram467_run : box30328_31_gram327_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_31_gram467_run0 :=
  box30328_31_gram467_run0_eq

def box30328_31_gram467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram467_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
def box30328_31_gram467_left : Option (Grid 12) := box30328_31_gram467_leftRows.map Grid.ofRows
theorem box30328_31_gram467_left_eq : splitChild? row30328Orientation.signs box30328_31_gram467_run0 0 0 0 5 (142471575078895) false = box30328_31_gram467_left := by decide +kernel

def box30328_31_gram467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram467_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
def box30328_31_gram467_right : Option (Grid 12) := box30328_31_gram467_rightRows.map Grid.ofRows
theorem box30328_31_gram467_right_eq : splitChild? row30328Orientation.signs box30328_31_gram467_run0 0 0 0 5 (142471575078895) true = box30328_31_gram467_right := by decide +kernel

def box30328_31_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram467_left.bind (run row30328Orientation.signs 2 0x31202150))).map Grid.toRows)
def box30328_31_gram468_run0 : Option (Grid 12) := box30328_31_gram468_run0Rows.map Grid.ofRows
theorem box30328_31_gram468_run0_eq : (box30328_31_gram467_left.bind (run row30328Orientation.signs 2 0x31202150)) = box30328_31_gram468_run0 := by decide +kernel

theorem box30328_31_gram468_run : box30328_31_gram467_left.bind (run row30328Orientation.signs 2 0x31202150) = box30328_31_gram468_run0 :=
  box30328_31_gram468_run0_eq

def box30328_31_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram468_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram468_left : Option (Grid 12) := box30328_31_gram468_leftRows.map Grid.ofRows
theorem box30328_31_gram468_left_eq : splitChild? row30328Orientation.signs box30328_31_gram468_run0 0 0 0 7 (97653386698533) false = box30328_31_gram468_left := by decide +kernel

def box30328_31_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram468_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram468_right : Option (Grid 12) := box30328_31_gram468_rightRows.map Grid.ofRows
theorem box30328_31_gram468_right_eq : splitChild? row30328Orientation.signs box30328_31_gram468_run0 0 0 0 7 (97653386698533) true = box30328_31_gram468_right := by decide +kernel

def box30328_31_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram468_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_31_gram474_run0 : Option (Grid 12) := box30328_31_gram474_run0Rows.map Grid.ofRows
theorem box30328_31_gram474_run0_eq : (box30328_31_gram468_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_31_gram474_run0 := by decide +kernel

theorem box30328_31_gram474_run : box30328_31_gram468_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_31_gram474_run0 :=
  box30328_31_gram474_run0_eq

def box30328_31_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram474_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram474_left : Option (Grid 12) := box30328_31_gram474_leftRows.map Grid.ofRows
theorem box30328_31_gram474_left_eq : splitChild? row30328Orientation.signs box30328_31_gram474_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram474_left := by decide +kernel

def box30328_31_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram474_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram474_right : Option (Grid 12) := box30328_31_gram474_rightRows.map Grid.ofRows
theorem box30328_31_gram474_right_eq : splitChild? row30328Orientation.signs box30328_31_gram474_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram474_right := by decide +kernel

def box30328_31_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram467_right.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_31_gram497_run0 : Option (Grid 12) := box30328_31_gram497_run0Rows.map Grid.ofRows
theorem box30328_31_gram497_run0_eq : (box30328_31_gram467_right.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram497_run0 := by decide +kernel

theorem box30328_31_gram497_run : box30328_31_gram467_right.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram497_run0 :=
  box30328_31_gram497_run0_eq

def box30328_31_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram497_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram497_left : Option (Grid 12) := box30328_31_gram497_leftRows.map Grid.ofRows
theorem box30328_31_gram497_left_eq : splitChild? row30328Orientation.signs box30328_31_gram497_run0 0 0 0 7 (97653386698533) false = box30328_31_gram497_left := by decide +kernel

def box30328_31_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram497_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram497_right : Option (Grid 12) := box30328_31_gram497_rightRows.map Grid.ofRows
theorem box30328_31_gram497_right_eq : splitChild? row30328Orientation.signs box30328_31_gram497_run0 0 0 0 7 (97653386698533) true = box30328_31_gram497_right := by decide +kernel

def box30328_31_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram497_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_31_gram507_run0 : Option (Grid 12) := box30328_31_gram507_run0Rows.map Grid.ofRows
theorem box30328_31_gram507_run0_eq : (box30328_31_gram497_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram507_run0 := by decide +kernel

theorem box30328_31_gram507_run : box30328_31_gram497_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram507_run0 :=
  box30328_31_gram507_run0_eq

def box30328_31_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram507_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram507_left : Option (Grid 12) := box30328_31_gram507_leftRows.map Grid.ofRows
theorem box30328_31_gram507_left_eq : splitChild? row30328Orientation.signs box30328_31_gram507_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram507_left := by decide +kernel

def box30328_31_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram507_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram507_right : Option (Grid 12) := box30328_31_gram507_rightRows.map Grid.ofRows
theorem box30328_31_gram507_right_eq : splitChild? row30328Orientation.signs box30328_31_gram507_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram507_right := by decide +kernel

theorem box30328_31_gram536_run : box30328_31_gram270_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram270_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram270_right

def box30328_31_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram270_right 0 0 0 7 (75244292508352) false).map Grid.toRows)
def box30328_31_gram536_left : Option (Grid 12) := box30328_31_gram536_leftRows.map Grid.ofRows
theorem box30328_31_gram536_left_eq : splitChild? row30328Orientation.signs box30328_31_gram270_right 0 0 0 7 (75244292508352) false = box30328_31_gram536_left := by decide +kernel

def box30328_31_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram270_right 0 0 0 7 (75244292508352) true).map Grid.toRows)
def box30328_31_gram536_right : Option (Grid 12) := box30328_31_gram536_rightRows.map Grid.ofRows
theorem box30328_31_gram536_right_eq : splitChild? row30328Orientation.signs box30328_31_gram270_right 0 0 0 7 (75244292508352) true = box30328_31_gram536_right := by decide +kernel

theorem box30328_31_gram537_run : box30328_31_gram536_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram536_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram536_left

def box30328_31_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram536_left 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram537_left : Option (Grid 12) := box30328_31_gram537_leftRows.map Grid.ofRows
theorem box30328_31_gram537_left_eq : splitChild? row30328Orientation.signs box30328_31_gram536_left 0 0 5 7 (-170317726110389) false = box30328_31_gram537_left := by decide +kernel

def box30328_31_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram536_left 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram537_right : Option (Grid 12) := box30328_31_gram537_rightRows.map Grid.ofRows
theorem box30328_31_gram537_right_eq : splitChild? row30328Orientation.signs box30328_31_gram536_left 0 0 5 7 (-170317726110389) true = box30328_31_gram537_right := by decide +kernel

def box30328_31_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram537_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
def box30328_31_gram538_run0 : Option (Grid 12) := box30328_31_gram538_run0Rows.map Grid.ofRows
theorem box30328_31_gram538_run0_eq : (box30328_31_gram537_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_31_gram538_run0 := by decide +kernel

theorem box30328_31_gram538_run : box30328_31_gram537_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_31_gram538_run0 :=
  box30328_31_gram538_run0_eq

def box30328_31_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram538_run0 0 0 0 5 (187289763459257) false).map Grid.toRows)
def box30328_31_gram538_left : Option (Grid 12) := box30328_31_gram538_leftRows.map Grid.ofRows
theorem box30328_31_gram538_left_eq : splitChild? row30328Orientation.signs box30328_31_gram538_run0 0 0 0 5 (187289763459257) false = box30328_31_gram538_left := by decide +kernel

def box30328_31_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram538_run0 0 0 0 5 (187289763459257) true).map Grid.toRows)
def box30328_31_gram538_right : Option (Grid 12) := box30328_31_gram538_rightRows.map Grid.ofRows
theorem box30328_31_gram538_right_eq : splitChild? row30328Orientation.signs box30328_31_gram538_run0 0 0 0 5 (187289763459257) true = box30328_31_gram538_right := by decide +kernel

def box30328_31_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram538_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150))).map Grid.toRows)
def box30328_31_gram539_run0 : Option (Grid 12) := box30328_31_gram539_run0Rows.map Grid.ofRows
theorem box30328_31_gram539_run0_eq : (box30328_31_gram538_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150)) = box30328_31_gram539_run0 := by decide +kernel

theorem box30328_31_gram539_run : box30328_31_gram538_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150) = box30328_31_gram539_run0 :=
  box30328_31_gram539_run0_eq

def box30328_31_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram539_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
def box30328_31_gram539_left : Option (Grid 12) := box30328_31_gram539_leftRows.map Grid.ofRows
theorem box30328_31_gram539_left_eq : splitChild? row30328Orientation.signs box30328_31_gram539_run0 0 0 0 7 (52835198318171) false = box30328_31_gram539_left := by decide +kernel

def box30328_31_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram539_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
def box30328_31_gram539_right : Option (Grid 12) := box30328_31_gram539_rightRows.map Grid.ofRows
theorem box30328_31_gram539_right_eq : splitChild? row30328Orientation.signs box30328_31_gram539_run0 0 0 0 7 (52835198318171) true = box30328_31_gram539_right := by decide +kernel

theorem box30328_31_gram549_run : box30328_31_gram539_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram539_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram539_right

def box30328_31_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram539_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
def box30328_31_gram549_left : Option (Grid 12) := box30328_31_gram549_leftRows.map Grid.ofRows
theorem box30328_31_gram549_left_eq : splitChild? row30328Orientation.signs box30328_31_gram539_right 0 0 5 7 (-190008291879914) false = box30328_31_gram549_left := by decide +kernel

def box30328_31_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram539_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
def box30328_31_gram549_right : Option (Grid 12) := box30328_31_gram549_rightRows.map Grid.ofRows
theorem box30328_31_gram549_right_eq : splitChild? row30328Orientation.signs box30328_31_gram539_right 0 0 5 7 (-190008291879914) true = box30328_31_gram549_right := by decide +kernel

def box30328_31_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram549_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
def box30328_31_gram557_run0 : Option (Grid 12) := box30328_31_gram557_run0Rows.map Grid.ofRows
theorem box30328_31_gram557_run0_eq : (box30328_31_gram549_right.bind (run row30328Orientation.signs 32 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_31_gram557_run0 := by decide +kernel

def box30328_31_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram557_run0.bind (run row30328Orientation.signs 17 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0))).map Grid.toRows)
def box30328_31_gram557_run32 : Option (Grid 12) := box30328_31_gram557_run32Rows.map Grid.ofRows
theorem box30328_31_gram557_run32_eq : (box30328_31_gram557_run0.bind (run row30328Orientation.signs 17 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0)) = box30328_31_gram557_run32 := by decide +kernel

theorem box30328_31_gram557_run : box30328_31_gram549_right.bind (run row30328Orientation.signs 49 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_31_gram557_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x72b571a5a1b0b2a0b0a5a072b052a051a1b0b2a072a072b5a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 box30328_31_gram557_run0_eq (box30328_31_gram557_run32_eq)

def box30328_31_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram557_run32 0 0 0 5 (176085216364166) false).map Grid.toRows)
def box30328_31_gram557_left : Option (Grid 12) := box30328_31_gram557_leftRows.map Grid.ofRows
theorem box30328_31_gram557_left_eq : splitChild? row30328Orientation.signs box30328_31_gram557_run32 0 0 0 5 (176085216364166) false = box30328_31_gram557_left := by decide +kernel

def box30328_31_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram557_run32 0 0 0 5 (176085216364166) true).map Grid.toRows)
def box30328_31_gram557_right : Option (Grid 12) := box30328_31_gram557_rightRows.map Grid.ofRows
theorem box30328_31_gram557_right_eq : splitChild? row30328Orientation.signs box30328_31_gram557_run32 0 0 0 5 (176085216364166) true = box30328_31_gram557_right := by decide +kernel

theorem box30328_31_gram593_run : box30328_31_gram537_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram537_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram537_right

def box30328_31_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram537_right 0 0 0 5 (187289763459257) false).map Grid.toRows)
def box30328_31_gram593_left : Option (Grid 12) := box30328_31_gram593_leftRows.map Grid.ofRows
theorem box30328_31_gram593_left_eq : splitChild? row30328Orientation.signs box30328_31_gram537_right 0 0 0 5 (187289763459257) false = box30328_31_gram593_left := by decide +kernel

def box30328_31_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram537_right 0 0 0 5 (187289763459257) true).map Grid.toRows)
def box30328_31_gram593_right : Option (Grid 12) := box30328_31_gram593_rightRows.map Grid.ofRows
theorem box30328_31_gram593_right_eq : splitChild? row30328Orientation.signs box30328_31_gram537_right 0 0 0 5 (187289763459257) true = box30328_31_gram593_right := by decide +kernel

def box30328_31_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram593_right.bind (run row30328Orientation.signs 2 0xa1522150))).map Grid.toRows)
def box30328_31_gram607_run0 : Option (Grid 12) := box30328_31_gram607_run0Rows.map Grid.ofRows
theorem box30328_31_gram607_run0_eq : (box30328_31_gram593_right.bind (run row30328Orientation.signs 2 0xa1522150)) = box30328_31_gram607_run0 := by decide +kernel

theorem box30328_31_gram607_run : box30328_31_gram593_right.bind (run row30328Orientation.signs 2 0xa1522150) = box30328_31_gram607_run0 :=
  box30328_31_gram607_run0_eq

def box30328_31_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram607_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
def box30328_31_gram607_left : Option (Grid 12) := box30328_31_gram607_leftRows.map Grid.ofRows
theorem box30328_31_gram607_left_eq : splitChild? row30328Orientation.signs box30328_31_gram607_run0 0 0 0 7 (52835198318171) false = box30328_31_gram607_left := by decide +kernel

def box30328_31_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram607_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
def box30328_31_gram607_right : Option (Grid 12) := box30328_31_gram607_rightRows.map Grid.ofRows
theorem box30328_31_gram607_right_eq : splitChild? row30328Orientation.signs box30328_31_gram607_run0 0 0 0 7 (52835198318171) true = box30328_31_gram607_right := by decide +kernel

def box30328_31_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram607_left.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
def box30328_31_gram608_run0 : Option (Grid 12) := box30328_31_gram608_run0Rows.map Grid.ofRows
theorem box30328_31_gram608_run0_eq : (box30328_31_gram607_left.bind (run row30328Orientation.signs 1 0x6120)) = box30328_31_gram608_run0 := by decide +kernel

theorem box30328_31_gram608_run : box30328_31_gram607_left.bind (run row30328Orientation.signs 1 0x6120) = box30328_31_gram608_run0 :=
  box30328_31_gram608_run0_eq

def box30328_31_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram608_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram608_left : Option (Grid 12) := box30328_31_gram608_leftRows.map Grid.ofRows
theorem box30328_31_gram608_left_eq : splitChild? row30328Orientation.signs box30328_31_gram608_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram608_left := by decide +kernel

def box30328_31_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram608_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram608_right : Option (Grid 12) := box30328_31_gram608_rightRows.map Grid.ofRows
theorem box30328_31_gram608_right_eq : splitChild? row30328Orientation.signs box30328_31_gram608_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram608_right := by decide +kernel

theorem box30328_31_gram621_run : box30328_31_gram607_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram607_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram607_right

def box30328_31_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram607_right 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram621_left : Option (Grid 12) := box30328_31_gram621_leftRows.map Grid.ofRows
theorem box30328_31_gram621_left_eq : splitChild? row30328Orientation.signs box30328_31_gram607_right 0 0 5 7 (-150627160340864) false = box30328_31_gram621_left := by decide +kernel

def box30328_31_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram607_right 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram621_right : Option (Grid 12) := box30328_31_gram621_rightRows.map Grid.ofRows
theorem box30328_31_gram621_right_eq : splitChild? row30328Orientation.signs box30328_31_gram607_right 0 0 5 7 (-150627160340864) true = box30328_31_gram621_right := by decide +kernel

def box30328_31_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram621_left.bind (run row30328Orientation.signs 2 0x6120ba75))).map Grid.toRows)
def box30328_31_gram622_run0 : Option (Grid 12) := box30328_31_gram622_run0Rows.map Grid.ofRows
theorem box30328_31_gram622_run0_eq : (box30328_31_gram621_left.bind (run row30328Orientation.signs 2 0x6120ba75)) = box30328_31_gram622_run0 := by decide +kernel

theorem box30328_31_gram622_run : box30328_31_gram621_left.bind (run row30328Orientation.signs 2 0x6120ba75) = box30328_31_gram622_run0 :=
  box30328_31_gram622_run0_eq

def box30328_31_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram622_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
def box30328_31_gram622_left : Option (Grid 12) := box30328_31_gram622_leftRows.map Grid.ofRows
theorem box30328_31_gram622_left_eq : splitChild? row30328Orientation.signs box30328_31_gram622_run0 0 0 0 5 (198494310554348) false = box30328_31_gram622_left := by decide +kernel

def box30328_31_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram622_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
def box30328_31_gram622_right : Option (Grid 12) := box30328_31_gram622_rightRows.map Grid.ofRows
theorem box30328_31_gram622_right_eq : splitChild? row30328Orientation.signs box30328_31_gram622_run0 0 0 0 5 (198494310554348) true = box30328_31_gram622_right := by decide +kernel

def box30328_31_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram621_right.bind (run row30328Orientation.signs 9 0xb2a6a67272a6a67272a672b5b2a6a6b7ba75))).map Grid.toRows)
def box30328_31_gram639_run0 : Option (Grid 12) := box30328_31_gram639_run0Rows.map Grid.ofRows
theorem box30328_31_gram639_run0_eq : (box30328_31_gram621_right.bind (run row30328Orientation.signs 9 0xb2a6a67272a6a67272a672b5b2a6a6b7ba75)) = box30328_31_gram639_run0 := by decide +kernel

theorem box30328_31_gram639_run : box30328_31_gram621_right.bind (run row30328Orientation.signs 9 0xb2a6a67272a6a67272a672b5b2a6a6b7ba75) = box30328_31_gram639_run0 :=
  box30328_31_gram639_run0_eq

def box30328_31_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram639_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
def box30328_31_gram639_left : Option (Grid 12) := box30328_31_gram639_leftRows.map Grid.ofRows
theorem box30328_31_gram639_left_eq : splitChild? row30328Orientation.signs box30328_31_gram639_run0 0 0 0 5 (198494310554348) false = box30328_31_gram639_left := by decide +kernel

def box30328_31_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram639_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
def box30328_31_gram639_right : Option (Grid 12) := box30328_31_gram639_rightRows.map Grid.ofRows
theorem box30328_31_gram639_right_eq : splitChild? row30328Orientation.signs box30328_31_gram639_run0 0 0 0 5 (198494310554348) true = box30328_31_gram639_right := by decide +kernel

def box30328_31_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram536_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_31_gram658_run0 : Option (Grid 12) := box30328_31_gram658_run0Rows.map Grid.ofRows
theorem box30328_31_gram658_run0_eq : (box30328_31_gram536_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram658_run0 := by decide +kernel

theorem box30328_31_gram658_run : box30328_31_gram536_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram658_run0 :=
  box30328_31_gram658_run0_eq

def box30328_31_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_run0 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram658_left : Option (Grid 12) := box30328_31_gram658_leftRows.map Grid.ofRows
theorem box30328_31_gram658_left_eq : splitChild? row30328Orientation.signs box30328_31_gram658_run0 0 0 5 7 (-170317726110389) false = box30328_31_gram658_left := by decide +kernel

def box30328_31_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_run0 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram658_right : Option (Grid 12) := box30328_31_gram658_rightRows.map Grid.ofRows
theorem box30328_31_gram658_right_eq : splitChild? row30328Orientation.signs box30328_31_gram658_run0 0 0 5 7 (-170317726110389) true = box30328_31_gram658_right := by decide +kernel

theorem box30328_31_gram672_run : box30328_31_gram658_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram658_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram658_right

def box30328_31_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_right 0 0 0 5 (187289763459257) false).map Grid.toRows)
def box30328_31_gram672_left : Option (Grid 12) := box30328_31_gram672_leftRows.map Grid.ofRows
theorem box30328_31_gram672_left_eq : splitChild? row30328Orientation.signs box30328_31_gram658_right 0 0 0 5 (187289763459257) false = box30328_31_gram672_left := by decide +kernel

def box30328_31_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram658_right 0 0 0 5 (187289763459257) true).map Grid.toRows)
def box30328_31_gram672_right : Option (Grid 12) := box30328_31_gram672_rightRows.map Grid.ofRows
theorem box30328_31_gram672_right_eq : splitChild? row30328Orientation.signs box30328_31_gram658_right 0 0 0 5 (187289763459257) true = box30328_31_gram672_right := by decide +kernel

theorem box30328_31_gram673_run : box30328_31_gram672_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram672_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram672_left

def box30328_31_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram672_left 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram673_left : Option (Grid 12) := box30328_31_gram673_leftRows.map Grid.ofRows
theorem box30328_31_gram673_left_eq : splitChild? row30328Orientation.signs box30328_31_gram672_left 0 0 0 7 (97653386698533) false = box30328_31_gram673_left := by decide +kernel

def box30328_31_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram672_left 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram673_right : Option (Grid 12) := box30328_31_gram673_rightRows.map Grid.ofRows
theorem box30328_31_gram673_right_eq : splitChild? row30328Orientation.signs box30328_31_gram672_left 0 0 0 7 (97653386698533) true = box30328_31_gram673_right := by decide +kernel

theorem box30328_31_gram674_run : box30328_31_gram673_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram673_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram673_left

def box30328_31_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram673_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram674_left : Option (Grid 12) := box30328_31_gram674_leftRows.map Grid.ofRows
theorem box30328_31_gram674_left_eq : splitChild? row30328Orientation.signs box30328_31_gram673_left 0 0 5 7 (-150627160340864) false = box30328_31_gram674_left := by decide +kernel

def box30328_31_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram673_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram674_right : Option (Grid 12) := box30328_31_gram674_rightRows.map Grid.ofRows
theorem box30328_31_gram674_right_eq : splitChild? row30328Orientation.signs box30328_31_gram673_left 0 0 5 7 (-150627160340864) true = box30328_31_gram674_right := by decide +kernel

def box30328_31_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram674_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_31_gram675_run0 : Option (Grid 12) := box30328_31_gram675_run0Rows.map Grid.ofRows
theorem box30328_31_gram675_run0_eq : (box30328_31_gram674_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_31_gram675_run0 := by decide +kernel

theorem box30328_31_gram675_run : box30328_31_gram674_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_31_gram675_run0 :=
  box30328_31_gram675_run0_eq

def box30328_31_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram675_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
def box30328_31_gram675_left : Option (Grid 12) := box30328_31_gram675_leftRows.map Grid.ofRows
theorem box30328_31_gram675_left_eq : splitChild? row30328Orientation.signs box30328_31_gram675_run0 0 0 0 5 (176085216364166) false = box30328_31_gram675_left := by decide +kernel

def box30328_31_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram675_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
def box30328_31_gram675_right : Option (Grid 12) := box30328_31_gram675_rightRows.map Grid.ofRows
theorem box30328_31_gram675_right_eq : splitChild? row30328Orientation.signs box30328_31_gram675_run0 0 0 0 5 (176085216364166) true = box30328_31_gram675_right := by decide +kernel

def box30328_31_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram674_right.bind (run row30328Orientation.signs 4 0x61206052a6b7ba75))).map Grid.toRows)
def box30328_31_gram688_run0 : Option (Grid 12) := box30328_31_gram688_run0Rows.map Grid.ofRows
theorem box30328_31_gram688_run0_eq : (box30328_31_gram674_right.bind (run row30328Orientation.signs 4 0x61206052a6b7ba75)) = box30328_31_gram688_run0 := by decide +kernel

theorem box30328_31_gram688_run : box30328_31_gram674_right.bind (run row30328Orientation.signs 4 0x61206052a6b7ba75) = box30328_31_gram688_run0 :=
  box30328_31_gram688_run0_eq

def box30328_31_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram688_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
def box30328_31_gram688_left : Option (Grid 12) := box30328_31_gram688_leftRows.map Grid.ofRows
theorem box30328_31_gram688_left_eq : splitChild? row30328Orientation.signs box30328_31_gram688_run0 0 0 0 5 (176085216364166) false = box30328_31_gram688_left := by decide +kernel

def box30328_31_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram688_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
def box30328_31_gram688_right : Option (Grid 12) := box30328_31_gram688_rightRows.map Grid.ofRows
theorem box30328_31_gram688_right_eq : splitChild? row30328Orientation.signs box30328_31_gram688_run0 0 0 0 5 (176085216364166) true = box30328_31_gram688_right := by decide +kernel

theorem box30328_31_gram726_run : box30328_31_gram672_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram672_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram672_right

def box30328_31_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram672_right 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram726_left : Option (Grid 12) := box30328_31_gram726_leftRows.map Grid.ofRows
theorem box30328_31_gram726_left_eq : splitChild? row30328Orientation.signs box30328_31_gram672_right 0 0 0 7 (97653386698533) false = box30328_31_gram726_left := by decide +kernel

def box30328_31_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram672_right 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram726_right : Option (Grid 12) := box30328_31_gram726_rightRows.map Grid.ofRows
theorem box30328_31_gram726_right_eq : splitChild? row30328Orientation.signs box30328_31_gram672_right 0 0 0 7 (97653386698533) true = box30328_31_gram726_right := by decide +kernel

theorem box30328_31_gram727_run : box30328_31_gram726_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram726_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram726_left

def box30328_31_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram726_left 0 0 5 7 (-150627160340864) false).map Grid.toRows)
def box30328_31_gram727_left : Option (Grid 12) := box30328_31_gram727_leftRows.map Grid.ofRows
theorem box30328_31_gram727_left_eq : splitChild? row30328Orientation.signs box30328_31_gram726_left 0 0 5 7 (-150627160340864) false = box30328_31_gram727_left := by decide +kernel

def box30328_31_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram726_left 0 0 5 7 (-150627160340864) true).map Grid.toRows)
def box30328_31_gram727_right : Option (Grid 12) := box30328_31_gram727_rightRows.map Grid.ofRows
theorem box30328_31_gram727_right_eq : splitChild? row30328Orientation.signs box30328_31_gram726_left 0 0 5 7 (-150627160340864) true = box30328_31_gram727_right := by decide +kernel

def box30328_31_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram727_right.bind (run row30328Orientation.signs 5 0x61206052a6b765a7ba75))).map Grid.toRows)
def box30328_31_gram733_run0 : Option (Grid 12) := box30328_31_gram733_run0Rows.map Grid.ofRows
theorem box30328_31_gram733_run0_eq : (box30328_31_gram727_right.bind (run row30328Orientation.signs 5 0x61206052a6b765a7ba75)) = box30328_31_gram733_run0 := by decide +kernel

theorem box30328_31_gram733_run : box30328_31_gram727_right.bind (run row30328Orientation.signs 5 0x61206052a6b765a7ba75) = box30328_31_gram733_run0 :=
  box30328_31_gram733_run0_eq

def box30328_31_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram733_run0 0 0 0 5 (198494310554348) false).map Grid.toRows)
def box30328_31_gram733_left : Option (Grid 12) := box30328_31_gram733_leftRows.map Grid.ofRows
theorem box30328_31_gram733_left_eq : splitChild? row30328Orientation.signs box30328_31_gram733_run0 0 0 0 5 (198494310554348) false = box30328_31_gram733_left := by decide +kernel

def box30328_31_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram733_run0 0 0 0 5 (198494310554348) true).map Grid.toRows)
def box30328_31_gram733_right : Option (Grid 12) := box30328_31_gram733_rightRows.map Grid.ofRows
theorem box30328_31_gram733_right_eq : splitChild? row30328Orientation.signs box30328_31_gram733_run0 0 0 0 5 (198494310554348) true = box30328_31_gram733_right := by decide +kernel

def box30328_31_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram269_right.bind (run row30328Orientation.signs 3 0x65b775a665a7))).map Grid.toRows)
def box30328_31_gram757_run0 : Option (Grid 12) := box30328_31_gram757_run0Rows.map Grid.ofRows
theorem box30328_31_gram757_run0_eq : (box30328_31_gram269_right.bind (run row30328Orientation.signs 3 0x65b775a665a7)) = box30328_31_gram757_run0 := by decide +kernel

theorem box30328_31_gram757_run : box30328_31_gram269_right.bind (run row30328Orientation.signs 3 0x65b775a665a7) = box30328_31_gram757_run0 :=
  box30328_31_gram757_run0_eq

def box30328_31_gram757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram757_run0 0 0 0 5 (164880669269076) false).map Grid.toRows)
def box30328_31_gram757_left : Option (Grid 12) := box30328_31_gram757_leftRows.map Grid.ofRows
theorem box30328_31_gram757_left_eq : splitChild? row30328Orientation.signs box30328_31_gram757_run0 0 0 0 5 (164880669269076) false = box30328_31_gram757_left := by decide +kernel

def box30328_31_gram757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram757_run0 0 0 0 5 (164880669269076) true).map Grid.toRows)
def box30328_31_gram757_right : Option (Grid 12) := box30328_31_gram757_rightRows.map Grid.ofRows
theorem box30328_31_gram757_right_eq : splitChild? row30328Orientation.signs box30328_31_gram757_run0 0 0 0 5 (164880669269076) true = box30328_31_gram757_right := by decide +kernel

theorem box30328_31_gram769_run : box30328_31_gram757_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram757_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram757_right

def box30328_31_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram757_right 0 0 0 7 (75244292508352) false).map Grid.toRows)
def box30328_31_gram769_left : Option (Grid 12) := box30328_31_gram769_leftRows.map Grid.ofRows
theorem box30328_31_gram769_left_eq : splitChild? row30328Orientation.signs box30328_31_gram757_right 0 0 0 7 (75244292508352) false = box30328_31_gram769_left := by decide +kernel

def box30328_31_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram757_right 0 0 0 7 (75244292508352) true).map Grid.toRows)
def box30328_31_gram769_right : Option (Grid 12) := box30328_31_gram769_rightRows.map Grid.ofRows
theorem box30328_31_gram769_right_eq : splitChild? row30328Orientation.signs box30328_31_gram757_right 0 0 0 7 (75244292508352) true = box30328_31_gram769_right := by decide +kernel

def box30328_31_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram769_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_31_gram789_run0 : Option (Grid 12) := box30328_31_gram789_run0Rows.map Grid.ofRows
theorem box30328_31_gram789_run0_eq : (box30328_31_gram769_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram789_run0 := by decide +kernel

theorem box30328_31_gram789_run : box30328_31_gram769_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram789_run0 :=
  box30328_31_gram789_run0_eq

def box30328_31_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram789_run0 0 0 5 7 (-94207914851440) false).map Grid.toRows)
def box30328_31_gram789_left : Option (Grid 12) := box30328_31_gram789_leftRows.map Grid.ofRows
theorem box30328_31_gram789_left_eq : splitChild? row30328Orientation.signs box30328_31_gram789_run0 0 0 5 7 (-94207914851440) false = box30328_31_gram789_left := by decide +kernel

def box30328_31_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram789_run0 0 0 5 7 (-94207914851440) true).map Grid.toRows)
def box30328_31_gram789_right : Option (Grid 12) := box30328_31_gram789_rightRows.map Grid.ofRows
theorem box30328_31_gram789_right_eq : splitChild? row30328Orientation.signs box30328_31_gram789_run0 0 0 5 7 (-94207914851440) true = box30328_31_gram789_right := by decide +kernel

def box30328_31_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram789_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75))).map Grid.toRows)
def box30328_31_gram790_run0 : Option (Grid 12) := box30328_31_gram790_run0Rows.map Grid.ofRows
theorem box30328_31_gram790_run0_eq : (box30328_31_gram789_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75)) = box30328_31_gram790_run0 := by decide +kernel

theorem box30328_31_gram790_run : box30328_31_gram789_left.bind (run row30328Orientation.signs 4 0xb2a6a6b765b7ba75) = box30328_31_gram790_run0 :=
  box30328_31_gram790_run0_eq

def box30328_31_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram790_run0 0 0 0 5 (187289763459257) false).map Grid.toRows)
def box30328_31_gram790_left : Option (Grid 12) := box30328_31_gram790_leftRows.map Grid.ofRows
theorem box30328_31_gram790_left_eq : splitChild? row30328Orientation.signs box30328_31_gram790_run0 0 0 0 5 (187289763459257) false = box30328_31_gram790_left := by decide +kernel

def box30328_31_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram790_run0 0 0 0 5 (187289763459257) true).map Grid.toRows)
def box30328_31_gram790_right : Option (Grid 12) := box30328_31_gram790_rightRows.map Grid.ofRows
theorem box30328_31_gram790_right_eq : splitChild? row30328Orientation.signs box30328_31_gram790_run0 0 0 0 5 (187289763459257) true = box30328_31_gram790_right := by decide +kernel

def box30328_31_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram790_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
def box30328_31_gram802_run0 : Option (Grid 12) := box30328_31_gram802_run0Rows.map Grid.ofRows
theorem box30328_31_gram802_run0_eq : (box30328_31_gram790_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_31_gram802_run0 := by decide +kernel

theorem box30328_31_gram802_run : box30328_31_gram790_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_31_gram802_run0 :=
  box30328_31_gram802_run0_eq

def box30328_31_gram802_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram802_run0 0 0 0 7 (97653386698533) false).map Grid.toRows)
def box30328_31_gram802_left : Option (Grid 12) := box30328_31_gram802_leftRows.map Grid.ofRows
theorem box30328_31_gram802_left_eq : splitChild? row30328Orientation.signs box30328_31_gram802_run0 0 0 0 7 (97653386698533) false = box30328_31_gram802_left := by decide +kernel

def box30328_31_gram802_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram802_run0 0 0 0 7 (97653386698533) true).map Grid.toRows)
def box30328_31_gram802_right : Option (Grid 12) := box30328_31_gram802_rightRows.map Grid.ofRows
theorem box30328_31_gram802_right_eq : splitChild? row30328Orientation.signs box30328_31_gram802_run0 0 0 0 7 (97653386698533) true = box30328_31_gram802_right := by decide +kernel

def box30328_31_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram268_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230))).map Grid.toRows)
def box30328_31_gram826_run0 : Option (Grid 12) := box30328_31_gram826_run0Rows.map Grid.ofRows
theorem box30328_31_gram826_run0_eq : (box30328_31_gram268_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230)) = box30328_31_gram826_run0 := by decide +kernel

theorem box30328_31_gram826_run : box30328_31_gram268_right.bind (run row30328Orientation.signs 9 0x72a6a67272a6a67272a6a67272a6a0737230) = box30328_31_gram826_run0 :=
  box30328_31_gram826_run0_eq

def box30328_31_gram826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram826_run0 0 0 5 7 (-130936594571338) false).map Grid.toRows)
def box30328_31_gram826_left : Option (Grid 12) := box30328_31_gram826_leftRows.map Grid.ofRows
theorem box30328_31_gram826_left_eq : splitChild? row30328Orientation.signs box30328_31_gram826_run0 0 0 5 7 (-130936594571338) false = box30328_31_gram826_left := by decide +kernel

def box30328_31_gram826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram826_run0 0 0 5 7 (-130936594571338) true).map Grid.toRows)
def box30328_31_gram826_right : Option (Grid 12) := box30328_31_gram826_rightRows.map Grid.ofRows
theorem box30328_31_gram826_right_eq : splitChild? row30328Orientation.signs box30328_31_gram826_run0 0 0 5 7 (-130936594571338) true = box30328_31_gram826_right := by decide +kernel

def box30328_31_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram826_left.bind (run row30328Orientation.signs 1 0x6572))).map Grid.toRows)
def box30328_31_gram827_run0 : Option (Grid 12) := box30328_31_gram827_run0Rows.map Grid.ofRows
theorem box30328_31_gram827_run0_eq : (box30328_31_gram826_left.bind (run row30328Orientation.signs 1 0x6572)) = box30328_31_gram827_run0 := by decide +kernel

theorem box30328_31_gram827_run : box30328_31_gram826_left.bind (run row30328Orientation.signs 1 0x6572) = box30328_31_gram827_run0 :=
  box30328_31_gram827_run0_eq

def box30328_31_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_run0 0 0 0 5 (164880669269076) false).map Grid.toRows)
def box30328_31_gram827_left : Option (Grid 12) := box30328_31_gram827_leftRows.map Grid.ofRows
theorem box30328_31_gram827_left_eq : splitChild? row30328Orientation.signs box30328_31_gram827_run0 0 0 0 5 (164880669269076) false = box30328_31_gram827_left := by decide +kernel

def box30328_31_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_run0 0 0 0 5 (164880669269076) true).map Grid.toRows)
def box30328_31_gram827_right : Option (Grid 12) := box30328_31_gram827_rightRows.map Grid.ofRows
theorem box30328_31_gram827_right_eq : splitChild? row30328Orientation.signs box30328_31_gram827_run0 0 0 0 5 (164880669269076) true = box30328_31_gram827_right := by decide +kernel

theorem box30328_31_gram828_run : box30328_31_gram827_left.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram827_left :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram827_left

def box30328_31_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_left 0 0 0 7 (164880669269076) false).map Grid.toRows)
def box30328_31_gram828_left : Option (Grid 12) := box30328_31_gram828_leftRows.map Grid.ofRows
theorem box30328_31_gram828_left_eq : splitChild? row30328Orientation.signs box30328_31_gram827_left 0 0 0 7 (164880669269076) false = box30328_31_gram828_left := by decide +kernel

def box30328_31_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram827_left 0 0 0 7 (164880669269076) true).map Grid.toRows)
def box30328_31_gram828_right : Option (Grid 12) := box30328_31_gram828_rightRows.map Grid.ofRows
theorem box30328_31_gram828_right_eq : splitChild? row30328Orientation.signs box30328_31_gram827_left 0 0 0 7 (164880669269076) true = box30328_31_gram828_right := by decide +kernel

def box30328_31_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram828_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_31_gram829_run0 : Option (Grid 12) := box30328_31_gram829_run0Rows.map Grid.ofRows
theorem box30328_31_gram829_run0_eq : (box30328_31_gram828_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_31_gram829_run0 := by decide +kernel

theorem box30328_31_gram829_run : box30328_31_gram828_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_31_gram829_run0 :=
  box30328_31_gram829_run0_eq

def box30328_31_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram829_run0 0 0 5 7 (-170317726110389) false).map Grid.toRows)
def box30328_31_gram829_left : Option (Grid 12) := box30328_31_gram829_leftRows.map Grid.ofRows
theorem box30328_31_gram829_left_eq : splitChild? row30328Orientation.signs box30328_31_gram829_run0 0 0 5 7 (-170317726110389) false = box30328_31_gram829_left := by decide +kernel

def box30328_31_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram829_run0 0 0 5 7 (-170317726110389) true).map Grid.toRows)
def box30328_31_gram829_right : Option (Grid 12) := box30328_31_gram829_rightRows.map Grid.ofRows
theorem box30328_31_gram829_right_eq : splitChild? row30328Orientation.signs box30328_31_gram829_run0 0 0 5 7 (-170317726110389) true = box30328_31_gram829_right := by decide +kernel

def box30328_31_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram829_right.bind (run row30328Orientation.signs 2 0x65a7ba75))).map Grid.toRows)
def box30328_31_gram841_run0 : Option (Grid 12) := box30328_31_gram841_run0Rows.map Grid.ofRows
theorem box30328_31_gram841_run0_eq : (box30328_31_gram829_right.bind (run row30328Orientation.signs 2 0x65a7ba75)) = box30328_31_gram841_run0 := by decide +kernel

theorem box30328_31_gram841_run : box30328_31_gram829_right.bind (run row30328Orientation.signs 2 0x65a7ba75) = box30328_31_gram841_run0 :=
  box30328_31_gram841_run0_eq

def box30328_31_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram841_run0 0 0 0 5 (142471575078895) false).map Grid.toRows)
def box30328_31_gram841_left : Option (Grid 12) := box30328_31_gram841_leftRows.map Grid.ofRows
theorem box30328_31_gram841_left_eq : splitChild? row30328Orientation.signs box30328_31_gram841_run0 0 0 0 5 (142471575078895) false = box30328_31_gram841_left := by decide +kernel

def box30328_31_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram841_run0 0 0 0 5 (142471575078895) true).map Grid.toRows)
def box30328_31_gram841_right : Option (Grid 12) := box30328_31_gram841_rightRows.map Grid.ofRows
theorem box30328_31_gram841_right_eq : splitChild? row30328Orientation.signs box30328_31_gram841_run0 0 0 0 5 (142471575078895) true = box30328_31_gram841_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
