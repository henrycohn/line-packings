module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30485_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box30485_12_start : Option (Grid 12) := box30485_12_startRows.map Grid.ofRows
theorem box30485_12_start_eq : (some (angleStart row30485Pattern row30485Cuts (208221114021707, 208590549928640))) = box30485_12_start := by decide +kernel

def box30485_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_start.bind (run row30485Orientation.signs 3 0xb4a954976082))).map Grid.toRows)
def box30485_12_gram0_run0 : Option (Grid 12) := box30485_12_gram0_run0Rows.map Grid.ofRows
theorem box30485_12_gram0_run0_eq : (box30485_12_start.bind (run row30485Orientation.signs 3 0xb4a954976082)) = box30485_12_gram0_run0 := by decide +kernel

theorem box30485_12_gram0_run : box30485_12_start.bind (run row30485Orientation.signs 3 0xb4a954976082) = box30485_12_gram0_run0 :=
  box30485_12_gram0_run0_eq

def box30485_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram0_run0 0 0 5 6 (112350287899639) false).map Grid.toRows)
def box30485_12_gram0_left : Option (Grid 12) := box30485_12_gram0_leftRows.map Grid.ofRows
theorem box30485_12_gram0_left_eq : splitChild? row30485Orientation.signs box30485_12_gram0_run0 0 0 5 6 (112350287899639) false = box30485_12_gram0_left := by decide +kernel

def box30485_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram0_run0 0 0 5 6 (112350287899639) true).map Grid.toRows)
def box30485_12_gram0_right : Option (Grid 12) := box30485_12_gram0_rightRows.map Grid.ofRows
theorem box30485_12_gram0_right_eq : splitChild? row30485Orientation.signs box30485_12_gram0_run0 0 0 5 6 (112350287899639) true = box30485_12_gram0_right := by decide +kernel

def box30485_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062))).map Grid.toRows)
def box30485_12_gram1_run0 : Option (Grid 12) := box30485_12_gram1_run0Rows.map Grid.ofRows
theorem box30485_12_gram1_run0_eq : (box30485_12_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062)) = box30485_12_gram1_run0 := by decide +kernel

theorem box30485_12_gram1_run : box30485_12_gram0_left.bind (run row30485Orientation.signs 3 0x407270655062) = box30485_12_gram1_run0 :=
  box30485_12_gram1_run0_eq

def box30485_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram1_run0 0 0 4 5 (97053141706336) false).map Grid.toRows)
def box30485_12_gram1_left : Option (Grid 12) := box30485_12_gram1_leftRows.map Grid.ofRows
theorem box30485_12_gram1_left_eq : splitChild? row30485Orientation.signs box30485_12_gram1_run0 0 0 4 5 (97053141706336) false = box30485_12_gram1_left := by decide +kernel

def box30485_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram1_run0 0 0 4 5 (97053141706336) true).map Grid.toRows)
def box30485_12_gram1_right : Option (Grid 12) := box30485_12_gram1_rightRows.map Grid.ofRows
theorem box30485_12_gram1_right_eq : splitChild? row30485Orientation.signs box30485_12_gram1_run0 0 0 4 5 (97053141706336) true = box30485_12_gram1_right := by decide +kernel

theorem box30485_12_gram2_run : box30485_12_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_12_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_12_gram1_left

def box30485_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram1_left 0 0 5 6 (71501452702703) false).map Grid.toRows)
def box30485_12_gram2_left : Option (Grid 12) := box30485_12_gram2_leftRows.map Grid.ofRows
theorem box30485_12_gram2_left_eq : splitChild? row30485Orientation.signs box30485_12_gram1_left 0 0 5 6 (71501452702703) false = box30485_12_gram2_left := by decide +kernel

def box30485_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram1_left 0 0 5 6 (71501452702703) true).map Grid.toRows)
def box30485_12_gram2_right : Option (Grid 12) := box30485_12_gram2_rightRows.map Grid.ofRows
theorem box30485_12_gram2_right_eq : splitChild? row30485Orientation.signs box30485_12_gram1_left 0 0 5 6 (71501452702703) true = box30485_12_gram2_right := by decide +kernel

def box30485_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram2_right.bind (run row30485Orientation.signs 1 0xb265))).map Grid.toRows)
def box30485_12_gram4_run0 : Option (Grid 12) := box30485_12_gram4_run0Rows.map Grid.ofRows
theorem box30485_12_gram4_run0_eq : (box30485_12_gram2_right.bind (run row30485Orientation.signs 1 0xb265)) = box30485_12_gram4_run0 := by decide +kernel

theorem box30485_12_gram4_run : box30485_12_gram2_right.bind (run row30485Orientation.signs 1 0xb265) = box30485_12_gram4_run0 :=
  box30485_12_gram4_run0_eq

def box30485_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram4_run0 0 0 4 5 (61820651595397) false).map Grid.toRows)
def box30485_12_gram4_left : Option (Grid 12) := box30485_12_gram4_leftRows.map Grid.ofRows
theorem box30485_12_gram4_left_eq : splitChild? row30485Orientation.signs box30485_12_gram4_run0 0 0 4 5 (61820651595397) false = box30485_12_gram4_left := by decide +kernel

def box30485_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram4_run0 0 0 4 5 (61820651595397) true).map Grid.toRows)
def box30485_12_gram4_right : Option (Grid 12) := box30485_12_gram4_rightRows.map Grid.ofRows
theorem box30485_12_gram4_right_eq : splitChild? row30485Orientation.signs box30485_12_gram4_run0 0 0 4 5 (61820651595397) true = box30485_12_gram4_right := by decide +kernel

def box30485_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_12_gram4_left.bind (run row30485Orientation.signs 5 0xb497b475b7a9b7627654))).map Grid.toRows)
def box30485_12_gram5_run0 : Option (Grid 12) := box30485_12_gram5_run0Rows.map Grid.ofRows
theorem box30485_12_gram5_run0_eq : (box30485_12_gram4_left.bind (run row30485Orientation.signs 5 0xb497b475b7a9b7627654)) = box30485_12_gram5_run0 := by decide +kernel

theorem box30485_12_gram5_run : box30485_12_gram4_left.bind (run row30485Orientation.signs 5 0xb497b475b7a9b7627654) = box30485_12_gram5_run0 :=
  box30485_12_gram5_run0_eq

def box30485_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram5_run0 0 0 5 6 (91925870301171) false).map Grid.toRows)
def box30485_12_gram5_left : Option (Grid 12) := box30485_12_gram5_leftRows.map Grid.ofRows
theorem box30485_12_gram5_left_eq : splitChild? row30485Orientation.signs box30485_12_gram5_run0 0 0 5 6 (91925870301171) false = box30485_12_gram5_left := by decide +kernel

def box30485_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_12_gram5_run0 0 0 5 6 (91925870301171) true).map Grid.toRows)
def box30485_12_gram5_right : Option (Grid 12) := box30485_12_gram5_rightRows.map Grid.ofRows
theorem box30485_12_gram5_right_eq : splitChild? row30485Orientation.signs box30485_12_gram5_run0 0 0 5 6 (91925870301171) true = box30485_12_gram5_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
