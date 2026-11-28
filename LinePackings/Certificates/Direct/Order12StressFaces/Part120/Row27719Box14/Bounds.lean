module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27719_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27719_14_start : Option (Grid 12) := box27719_14_startRows.map Grid.ofRows
theorem box27719_14_start_eq : (some (angleStart row27719Pattern row27719Cuts (208959985835573, 209329421742506))) = box27719_14_start := by decide +kernel

def box27719_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041))).map Grid.toRows)
def box27719_14_gram0_run0 : Option (Grid 12) := box27719_14_gram0_run0Rows.map Grid.ofRows
theorem box27719_14_gram0_run0_eq : (box27719_14_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041)) = box27719_14_gram0_run0 := by decide +kernel

theorem box27719_14_gram0_run : box27719_14_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041) = box27719_14_gram0_run0 :=
  box27719_14_gram0_run0_eq

def box27719_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_run0 0 0 0 6 (119053892000608) false).map Grid.toRows)
def box27719_14_gram0_left : Option (Grid 12) := box27719_14_gram0_leftRows.map Grid.ofRows
theorem box27719_14_gram0_left_eq : splitChild? row27719Orientation.signs box27719_14_gram0_run0 0 0 0 6 (119053892000608) false = box27719_14_gram0_left := by decide +kernel

def box27719_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_run0 0 0 0 6 (119053892000608) true).map Grid.toRows)
def box27719_14_gram0_right : Option (Grid 12) := box27719_14_gram0_rightRows.map Grid.ofRows
theorem box27719_14_gram0_right_eq : splitChild? row27719Orientation.signs box27719_14_gram0_run0 0 0 0 6 (119053892000608) true = box27719_14_gram0_right := by decide +kernel

theorem box27719_14_gram8_run : box27719_14_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram0_right

def box27719_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_right 0 0 1 6 (121023470286590) false).map Grid.toRows)
def box27719_14_gram8_left : Option (Grid 12) := box27719_14_gram8_leftRows.map Grid.ofRows
theorem box27719_14_gram8_left_eq : splitChild? row27719Orientation.signs box27719_14_gram0_right 0 0 1 6 (121023470286590) false = box27719_14_gram8_left := by decide +kernel

def box27719_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram0_right 0 0 1 6 (121023470286590) true).map Grid.toRows)
def box27719_14_gram8_right : Option (Grid 12) := box27719_14_gram8_rightRows.map Grid.ofRows
theorem box27719_14_gram8_right_eq : splitChild? row27719Orientation.signs box27719_14_gram0_right 0 0 1 6 (121023470286590) true = box27719_14_gram8_right := by decide +kernel

def box27719_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram8_left.bind (run row27719Orientation.signs 1 0xa186))).map Grid.toRows)
def box27719_14_gram9_run0 : Option (Grid 12) := box27719_14_gram9_run0Rows.map Grid.ofRows
theorem box27719_14_gram9_run0_eq : (box27719_14_gram8_left.bind (run row27719Orientation.signs 1 0xa186)) = box27719_14_gram9_run0 := by decide +kernel

theorem box27719_14_gram9_run : box27719_14_gram8_left.bind (run row27719Orientation.signs 1 0xa186) = box27719_14_gram9_run0 :=
  box27719_14_gram9_run0_eq

def box27719_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram9_run0 0 0 0 6 (164191656871557) false).map Grid.toRows)
def box27719_14_gram9_left : Option (Grid 12) := box27719_14_gram9_leftRows.map Grid.ofRows
theorem box27719_14_gram9_left_eq : splitChild? row27719Orientation.signs box27719_14_gram9_run0 0 0 0 6 (164191656871557) false = box27719_14_gram9_left := by decide +kernel

def box27719_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram9_run0 0 0 0 6 (164191656871557) true).map Grid.toRows)
def box27719_14_gram9_right : Option (Grid 12) := box27719_14_gram9_rightRows.map Grid.ofRows
theorem box27719_14_gram9_right_eq : splitChild? row27719Orientation.signs box27719_14_gram9_run0 0 0 0 6 (164191656871557) true = box27719_14_gram9_right := by decide +kernel

def box27719_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_14_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
def box27719_14_gram33_run0 : Option (Grid 12) := box27719_14_gram33_run0Rows.map Grid.ofRows
theorem box27719_14_gram33_run0_eq : (box27719_14_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_14_gram33_run0 := by decide +kernel

theorem box27719_14_gram33_run : box27719_14_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_14_gram33_run0 :=
  box27719_14_gram33_run0_eq

def box27719_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram33_run0 0 0 1 6 (77357216077247) false).map Grid.toRows)
def box27719_14_gram33_left : Option (Grid 12) := box27719_14_gram33_leftRows.map Grid.ofRows
theorem box27719_14_gram33_left_eq : splitChild? row27719Orientation.signs box27719_14_gram33_run0 0 0 1 6 (77357216077247) false = box27719_14_gram33_left := by decide +kernel

def box27719_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram33_run0 0 0 1 6 (77357216077247) true).map Grid.toRows)
def box27719_14_gram33_right : Option (Grid 12) := box27719_14_gram33_rightRows.map Grid.ofRows
theorem box27719_14_gram33_right_eq : splitChild? row27719Orientation.signs box27719_14_gram33_run0 0 0 1 6 (77357216077247) true = box27719_14_gram33_right := by decide +kernel

theorem box27719_14_gram74_run : box27719_14_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram8_right

def box27719_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram8_right 0 0 0 6 (164191656871557) false).map Grid.toRows)
def box27719_14_gram74_left : Option (Grid 12) := box27719_14_gram74_leftRows.map Grid.ofRows
theorem box27719_14_gram74_left_eq : splitChild? row27719Orientation.signs box27719_14_gram8_right 0 0 0 6 (164191656871557) false = box27719_14_gram74_left := by decide +kernel

def box27719_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram8_right 0 0 0 6 (164191656871557) true).map Grid.toRows)
def box27719_14_gram74_right : Option (Grid 12) := box27719_14_gram74_rightRows.map Grid.ofRows
theorem box27719_14_gram74_right_eq : splitChild? row27719Orientation.signs box27719_14_gram8_right 0 0 0 6 (164191656871557) true = box27719_14_gram74_right := by decide +kernel

theorem box27719_14_gram88_run : box27719_14_gram74_right.bind (run row27719Orientation.signs 0 0x0) = box27719_14_gram74_right :=
  run_from_zero row27719Orientation.signs 0 box27719_14_gram74_right

def box27719_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram74_right 0 0 1 6 (165176446014548) false).map Grid.toRows)
def box27719_14_gram88_left : Option (Grid 12) := box27719_14_gram88_leftRows.map Grid.ofRows
theorem box27719_14_gram88_left_eq : splitChild? row27719Orientation.signs box27719_14_gram74_right 0 0 1 6 (165176446014548) false = box27719_14_gram88_left := by decide +kernel

def box27719_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_14_gram74_right 0 0 1 6 (165176446014548) true).map Grid.toRows)
def box27719_14_gram88_right : Option (Grid 12) := box27719_14_gram88_rightRows.map Grid.ofRows
theorem box27719_14_gram88_right_eq : splitChild? row27719Orientation.signs box27719_14_gram74_right 0 0 1 6 (165176446014548) true = box27719_14_gram88_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
