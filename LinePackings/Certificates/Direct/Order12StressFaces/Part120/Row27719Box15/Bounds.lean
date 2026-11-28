module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27719Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27719 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27719_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27719Pattern row27719Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27719_15_start : Option (Grid 12) := box27719_15_startRows.map Grid.ofRows
theorem box27719_15_start_eq : (some (angleStart row27719Pattern row27719Cuts (209329421742506, 209698857649439))) = box27719_15_start := by decide +kernel

def box27719_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041))).map Grid.toRows)
def box27719_15_gram0_run0 : Option (Grid 12) := box27719_15_gram0_run0Rows.map Grid.ofRows
theorem box27719_15_gram0_run0_eq : (box27719_15_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041)) = box27719_15_gram0_run0 := by decide +kernel

theorem box27719_15_gram0_run : box27719_15_start.bind (run row27719Orientation.signs 4 0x63a5a95398b1b041) = box27719_15_gram0_run0 :=
  box27719_15_gram0_run0_eq

def box27719_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram0_run0 0 0 0 6 (119787614801520) false).map Grid.toRows)
def box27719_15_gram0_left : Option (Grid 12) := box27719_15_gram0_leftRows.map Grid.ofRows
theorem box27719_15_gram0_left_eq : splitChild? row27719Orientation.signs box27719_15_gram0_run0 0 0 0 6 (119787614801520) false = box27719_15_gram0_left := by decide +kernel

def box27719_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram0_run0 0 0 0 6 (119787614801520) true).map Grid.toRows)
def box27719_15_gram0_right : Option (Grid 12) := box27719_15_gram0_rightRows.map Grid.ofRows
theorem box27719_15_gram0_right_eq : splitChild? row27719Orientation.signs box27719_15_gram0_run0 0 0 0 6 (119787614801520) true = box27719_15_gram0_right := by decide +kernel

theorem box27719_15_gram8_run : box27719_15_gram0_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram0_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram0_right

def box27719_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram0_right 0 0 1 6 (121726370613165) false).map Grid.toRows)
def box27719_15_gram8_left : Option (Grid 12) := box27719_15_gram8_leftRows.map Grid.ofRows
theorem box27719_15_gram8_left_eq : splitChild? row27719Orientation.signs box27719_15_gram0_right 0 0 1 6 (121726370613165) false = box27719_15_gram8_left := by decide +kernel

def box27719_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram0_right 0 0 1 6 (121726370613165) true).map Grid.toRows)
def box27719_15_gram8_right : Option (Grid 12) := box27719_15_gram8_rightRows.map Grid.ofRows
theorem box27719_15_gram8_right_eq : splitChild? row27719Orientation.signs box27719_15_gram0_right 0 0 1 6 (121726370613165) true = box27719_15_gram8_right := by decide +kernel

def box27719_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram8_left.bind (run row27719Orientation.signs 1 0xa186))).map Grid.toRows)
def box27719_15_gram9_run0 : Option (Grid 12) := box27719_15_gram9_run0Rows.map Grid.ofRows
theorem box27719_15_gram9_run0_eq : (box27719_15_gram8_left.bind (run row27719Orientation.signs 1 0xa186)) = box27719_15_gram9_run0 := by decide +kernel

theorem box27719_15_gram9_run : box27719_15_gram8_left.bind (run row27719Orientation.signs 1 0xa186) = box27719_15_gram9_run0 :=
  box27719_15_gram9_run0_eq

def box27719_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram9_run0 0 0 0 6 (164743236225479) false).map Grid.toRows)
def box27719_15_gram9_left : Option (Grid 12) := box27719_15_gram9_leftRows.map Grid.ofRows
theorem box27719_15_gram9_left_eq : splitChild? row27719Orientation.signs box27719_15_gram9_run0 0 0 0 6 (164743236225479) false = box27719_15_gram9_left := by decide +kernel

def box27719_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram9_run0 0 0 0 6 (164743236225479) true).map Grid.toRows)
def box27719_15_gram9_right : Option (Grid 12) := box27719_15_gram9_rightRows.map Grid.ofRows
theorem box27719_15_gram9_right_eq : splitChild? row27719Orientation.signs box27719_15_gram9_run0 0 0 0 6 (164743236225479) true = box27719_15_gram9_right := by decide +kernel

def box27719_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27719_15_gram9_right.bind (run row27719Orientation.signs 1 0x6120))).map Grid.toRows)
def box27719_15_gram35_run0 : Option (Grid 12) := box27719_15_gram35_run0Rows.map Grid.ofRows
theorem box27719_15_gram35_run0_eq : (box27719_15_gram9_right.bind (run row27719Orientation.signs 1 0x6120)) = box27719_15_gram35_run0 := by decide +kernel

theorem box27719_15_gram35_run : box27719_15_gram9_right.bind (run row27719Orientation.signs 1 0x6120) = box27719_15_gram35_run0 :=
  box27719_15_gram35_run0_eq

def box27719_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram35_run0 0 0 1 6 (78148425213168) false).map Grid.toRows)
def box27719_15_gram35_left : Option (Grid 12) := box27719_15_gram35_leftRows.map Grid.ofRows
theorem box27719_15_gram35_left_eq : splitChild? row27719Orientation.signs box27719_15_gram35_run0 0 0 1 6 (78148425213168) false = box27719_15_gram35_left := by decide +kernel

def box27719_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram35_run0 0 0 1 6 (78148425213168) true).map Grid.toRows)
def box27719_15_gram35_right : Option (Grid 12) := box27719_15_gram35_rightRows.map Grid.ofRows
theorem box27719_15_gram35_right_eq : splitChild? row27719Orientation.signs box27719_15_gram35_run0 0 0 1 6 (78148425213168) true = box27719_15_gram35_right := by decide +kernel

theorem box27719_15_gram80_run : box27719_15_gram8_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram8_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram8_right

def box27719_15_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram8_right 0 0 0 6 (164743236225479) false).map Grid.toRows)
def box27719_15_gram80_left : Option (Grid 12) := box27719_15_gram80_leftRows.map Grid.ofRows
theorem box27719_15_gram80_left_eq : splitChild? row27719Orientation.signs box27719_15_gram8_right 0 0 0 6 (164743236225479) false = box27719_15_gram80_left := by decide +kernel

def box27719_15_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram8_right 0 0 0 6 (164743236225479) true).map Grid.toRows)
def box27719_15_gram80_right : Option (Grid 12) := box27719_15_gram80_rightRows.map Grid.ofRows
theorem box27719_15_gram80_right_eq : splitChild? row27719Orientation.signs box27719_15_gram8_right 0 0 0 6 (164743236225479) true = box27719_15_gram80_right := by decide +kernel

theorem box27719_15_gram102_run : box27719_15_gram80_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram80_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram80_right

def box27719_15_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram80_right 0 0 1 6 (165712614131302) false).map Grid.toRows)
def box27719_15_gram102_left : Option (Grid 12) := box27719_15_gram102_leftRows.map Grid.ofRows
theorem box27719_15_gram102_left_eq : splitChild? row27719Orientation.signs box27719_15_gram80_right 0 0 1 6 (165712614131302) false = box27719_15_gram102_left := by decide +kernel

def box27719_15_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram80_right 0 0 1 6 (165712614131302) true).map Grid.toRows)
def box27719_15_gram102_right : Option (Grid 12) := box27719_15_gram102_rightRows.map Grid.ofRows
theorem box27719_15_gram102_right_eq : splitChild? row27719Orientation.signs box27719_15_gram80_right 0 0 1 6 (165712614131302) true = box27719_15_gram102_right := by decide +kernel

theorem box27719_15_gram128_run : box27719_15_gram102_right.bind (run row27719Orientation.signs 0 0x0) = box27719_15_gram102_right :=
  run_from_zero row27719Orientation.signs 0 box27719_15_gram102_right

def box27719_15_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram102_right 0 0 0 6 (187221046937459) false).map Grid.toRows)
def box27719_15_gram128_left : Option (Grid 12) := box27719_15_gram128_leftRows.map Grid.ofRows
theorem box27719_15_gram128_left_eq : splitChild? row27719Orientation.signs box27719_15_gram102_right 0 0 0 6 (187221046937459) false = box27719_15_gram128_left := by decide +kernel

def box27719_15_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27719Orientation.signs box27719_15_gram102_right 0 0 0 6 (187221046937459) true).map Grid.toRows)
def box27719_15_gram128_right : Option (Grid 12) := box27719_15_gram128_rightRows.map Grid.ofRows
theorem box27719_15_gram128_right_eq : splitChild? row27719Orientation.signs box27719_15_gram102_right 0 0 0 6 (187221046937459) true = box27719_15_gram128_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
