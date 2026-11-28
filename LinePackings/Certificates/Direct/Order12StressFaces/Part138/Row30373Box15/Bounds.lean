module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30373_15_start : Option (Grid 12) := box30373_15_startRows.map Grid.ofRows
theorem box30373_15_start_eq : (some (angleStart row30373Pattern row30373Cuts (209329421742506, 209698857649439))) = box30373_15_start := by decide +kernel

def box30373_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_start.bind (run row30373Orientation.signs 2 0x9573a072))).map Grid.toRows)
def box30373_15_gram0_run0 : Option (Grid 12) := box30373_15_gram0_run0Rows.map Grid.ofRows
theorem box30373_15_gram0_run0_eq : (box30373_15_start.bind (run row30373Orientation.signs 2 0x9573a072)) = box30373_15_gram0_run0 := by decide +kernel

theorem box30373_15_gram0_run : box30373_15_start.bind (run row30373Orientation.signs 2 0x9573a072) = box30373_15_gram0_run0 :=
  box30373_15_gram0_run0_eq

def box30373_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram0_run0 0 0 0 9 (130610461977037) false).map Grid.toRows)
def box30373_15_gram0_left : Option (Grid 12) := box30373_15_gram0_leftRows.map Grid.ofRows
theorem box30373_15_gram0_left_eq : splitChild? row30373Orientation.signs box30373_15_gram0_run0 0 0 0 9 (130610461977037) false = box30373_15_gram0_left := by decide +kernel

def box30373_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram0_run0 0 0 0 9 (130610461977037) true).map Grid.toRows)
def box30373_15_gram0_right : Option (Grid 12) := box30373_15_gram0_rightRows.map Grid.ofRows
theorem box30373_15_gram0_right_eq : splitChild? row30373Orientation.signs box30373_15_gram0_run0 0 0 0 9 (130610461977037) true = box30373_15_gram0_right := by decide +kernel

def box30373_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram0_left.bind (run row30373Orientation.signs 1 0x7093))).map Grid.toRows)
def box30373_15_gram1_run0 : Option (Grid 12) := box30373_15_gram1_run0Rows.map Grid.ofRows
theorem box30373_15_gram1_run0_eq : (box30373_15_gram0_left.bind (run row30373Orientation.signs 1 0x7093)) = box30373_15_gram1_run0 := by decide +kernel

theorem box30373_15_gram1_run : box30373_15_gram0_left.bind (run row30373Orientation.signs 1 0x7093) = box30373_15_gram1_run0 :=
  box30373_15_gram1_run0_eq

def box30373_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram1_run0 0 0 0 5 (73665967330684) false).map Grid.toRows)
def box30373_15_gram1_left : Option (Grid 12) := box30373_15_gram1_leftRows.map Grid.ofRows
theorem box30373_15_gram1_left_eq : splitChild? row30373Orientation.signs box30373_15_gram1_run0 0 0 0 5 (73665967330684) false = box30373_15_gram1_left := by decide +kernel

def box30373_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram1_run0 0 0 0 5 (73665967330684) true).map Grid.toRows)
def box30373_15_gram1_right : Option (Grid 12) := box30373_15_gram1_rightRows.map Grid.ofRows
theorem box30373_15_gram1_right_eq : splitChild? row30373Orientation.signs box30373_15_gram1_run0 0 0 0 5 (73665967330684) true = box30373_15_gram1_right := by decide +kernel

def box30373_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram1_right.bind (run row30373Orientation.signs 6 0x509395839870807390537053))).map Grid.toRows)
def box30373_15_gram3_run0 : Option (Grid 12) := box30373_15_gram3_run0Rows.map Grid.ofRows
theorem box30373_15_gram3_run0_eq : (box30373_15_gram1_right.bind (run row30373Orientation.signs 6 0x509395839870807390537053)) = box30373_15_gram3_run0 := by decide +kernel

theorem box30373_15_gram3_run : box30373_15_gram1_right.bind (run row30373Orientation.signs 6 0x509395839870807390537053) = box30373_15_gram3_run0 :=
  box30373_15_gram3_run0_eq

def box30373_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram3_run0 0 0 0 9 (104281052264265) false).map Grid.toRows)
def box30373_15_gram3_left : Option (Grid 12) := box30373_15_gram3_leftRows.map Grid.ofRows
theorem box30373_15_gram3_left_eq : splitChild? row30373Orientation.signs box30373_15_gram3_run0 0 0 0 9 (104281052264265) false = box30373_15_gram3_left := by decide +kernel

def box30373_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram3_run0 0 0 0 9 (104281052264265) true).map Grid.toRows)
def box30373_15_gram3_right : Option (Grid 12) := box30373_15_gram3_rightRows.map Grid.ofRows
theorem box30373_15_gram3_right_eq : splitChild? row30373Orientation.signs box30373_15_gram3_run0 0 0 0 9 (104281052264265) true = box30373_15_gram3_right := by decide +kernel

theorem box30373_15_gram20_run : box30373_15_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram0_right

def box30373_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram0_right 0 0 0 5 (102442533839450) false).map Grid.toRows)
def box30373_15_gram20_left : Option (Grid 12) := box30373_15_gram20_leftRows.map Grid.ofRows
theorem box30373_15_gram20_left_eq : splitChild? row30373Orientation.signs box30373_15_gram0_right 0 0 0 5 (102442533839450) false = box30373_15_gram20_left := by decide +kernel

def box30373_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram0_right 0 0 0 5 (102442533839450) true).map Grid.toRows)
def box30373_15_gram20_right : Option (Grid 12) := box30373_15_gram20_rightRows.map Grid.ofRows
theorem box30373_15_gram20_right_eq : splitChild? row30373Orientation.signs box30373_15_gram0_right 0 0 0 5 (102442533839450) true = box30373_15_gram20_right := by decide +kernel

theorem box30373_15_gram21_run : box30373_15_gram20_left.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram20_left :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram20_left

def box30373_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram20_left 0 0 0 9 (170154659813238) false).map Grid.toRows)
def box30373_15_gram21_left : Option (Grid 12) := box30373_15_gram21_leftRows.map Grid.ofRows
theorem box30373_15_gram21_left_eq : splitChild? row30373Orientation.signs box30373_15_gram20_left 0 0 0 9 (170154659813238) false = box30373_15_gram21_left := by decide +kernel

def box30373_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram20_left 0 0 0 9 (170154659813238) true).map Grid.toRows)
def box30373_15_gram21_right : Option (Grid 12) := box30373_15_gram21_rightRows.map Grid.ofRows
theorem box30373_15_gram21_right_eq : splitChild? row30373Orientation.signs box30373_15_gram20_left 0 0 0 9 (170154659813238) true = box30373_15_gram21_right := by decide +kernel

def box30373_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram20_right.bind (run row30373Orientation.signs 1 0x7053))).map Grid.toRows)
def box30373_15_gram54_run0 : Option (Grid 12) := box30373_15_gram54_run0Rows.map Grid.ofRows
theorem box30373_15_gram54_run0_eq : (box30373_15_gram20_right.bind (run row30373Orientation.signs 1 0x7053)) = box30373_15_gram54_run0 := by decide +kernel

theorem box30373_15_gram54_run : box30373_15_gram20_right.bind (run row30373Orientation.signs 1 0x7053) = box30373_15_gram54_run0 :=
  box30373_15_gram54_run0_eq

def box30373_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram54_run0 0 0 0 9 (170154659813238) false).map Grid.toRows)
def box30373_15_gram54_left : Option (Grid 12) := box30373_15_gram54_leftRows.map Grid.ofRows
theorem box30373_15_gram54_left_eq : splitChild? row30373Orientation.signs box30373_15_gram54_run0 0 0 0 9 (170154659813238) false = box30373_15_gram54_left := by decide +kernel

def box30373_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram54_run0 0 0 0 9 (170154659813238) true).map Grid.toRows)
def box30373_15_gram54_right : Option (Grid 12) := box30373_15_gram54_rightRows.map Grid.ofRows
theorem box30373_15_gram54_right_eq : splitChild? row30373Orientation.signs box30373_15_gram54_run0 0 0 0 9 (170154659813238) true = box30373_15_gram54_right := by decide +kernel

def box30373_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram54_left.bind (run row30373Orientation.signs 8 0x50932150953050939530509395839870))).map Grid.toRows)
def box30373_15_gram55_run0 : Option (Grid 12) := box30373_15_gram55_run0Rows.map Grid.ofRows
theorem box30373_15_gram55_run0_eq : (box30373_15_gram54_left.bind (run row30373Orientation.signs 8 0x50932150953050939530509395839870)) = box30373_15_gram55_run0 := by decide +kernel

theorem box30373_15_gram55_run : box30373_15_gram54_left.bind (run row30373Orientation.signs 8 0x50932150953050939530509395839870) = box30373_15_gram55_run0 :=
  box30373_15_gram55_run0_eq

def box30373_15_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram55_run0 0 0 0 9 (150382560895137) false).map Grid.toRows)
def box30373_15_gram55_left : Option (Grid 12) := box30373_15_gram55_leftRows.map Grid.ofRows
theorem box30373_15_gram55_left_eq : splitChild? row30373Orientation.signs box30373_15_gram55_run0 0 0 0 9 (150382560895137) false = box30373_15_gram55_left := by decide +kernel

def box30373_15_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram55_run0 0 0 0 9 (150382560895137) true).map Grid.toRows)
def box30373_15_gram55_right : Option (Grid 12) := box30373_15_gram55_rightRows.map Grid.ofRows
theorem box30373_15_gram55_right_eq : splitChild? row30373Orientation.signs box30373_15_gram55_run0 0 0 0 9 (150382560895137) true = box30373_15_gram55_right := by decide +kernel

theorem box30373_15_gram70_run : box30373_15_gram54_right.bind (run row30373Orientation.signs 0 0x0) = box30373_15_gram54_right :=
  run_from_zero row30373Orientation.signs 0 box30373_15_gram54_right

def box30373_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram54_right 0 0 0 5 (132812140036813) false).map Grid.toRows)
def box30373_15_gram70_left : Option (Grid 12) := box30373_15_gram70_leftRows.map Grid.ofRows
theorem box30373_15_gram70_left_eq : splitChild? row30373Orientation.signs box30373_15_gram54_right 0 0 0 5 (132812140036813) false = box30373_15_gram70_left := by decide +kernel

def box30373_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram54_right 0 0 0 5 (132812140036813) true).map Grid.toRows)
def box30373_15_gram70_right : Option (Grid 12) := box30373_15_gram70_rightRows.map Grid.ofRows
theorem box30373_15_gram70_right_eq : splitChild? row30373Orientation.signs box30373_15_gram54_right 0 0 0 5 (132812140036813) true = box30373_15_gram70_right := by decide +kernel

def box30373_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram70_left.bind (run row30373Orientation.signs 1 0x2150))).map Grid.toRows)
def box30373_15_gram71_run0 : Option (Grid 12) := box30373_15_gram71_run0Rows.map Grid.ofRows
theorem box30373_15_gram71_run0_eq : (box30373_15_gram70_left.bind (run row30373Orientation.signs 1 0x2150)) = box30373_15_gram71_run0 := by decide +kernel

theorem box30373_15_gram71_run : box30373_15_gram70_left.bind (run row30373Orientation.signs 1 0x2150) = box30373_15_gram71_run0 :=
  box30373_15_gram71_run0_eq

def box30373_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram71_run0 0 0 0 9 (189926758731338) false).map Grid.toRows)
def box30373_15_gram71_left : Option (Grid 12) := box30373_15_gram71_leftRows.map Grid.ofRows
theorem box30373_15_gram71_left_eq : splitChild? row30373Orientation.signs box30373_15_gram71_run0 0 0 0 9 (189926758731338) false = box30373_15_gram71_left := by decide +kernel

def box30373_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram71_run0 0 0 0 9 (189926758731338) true).map Grid.toRows)
def box30373_15_gram71_right : Option (Grid 12) := box30373_15_gram71_rightRows.map Grid.ofRows
theorem box30373_15_gram71_right_eq : splitChild? row30373Orientation.signs box30373_15_gram71_run0 0 0 0 9 (189926758731338) true = box30373_15_gram71_right := by decide +kernel

def box30373_15_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram71_right.bind (run row30373Orientation.signs 1 0x9130))).map Grid.toRows)
def box30373_15_gram85_run0 : Option (Grid 12) := box30373_15_gram85_run0Rows.map Grid.ofRows
theorem box30373_15_gram85_run0_eq : (box30373_15_gram71_right.bind (run row30373Orientation.signs 1 0x9130)) = box30373_15_gram85_run0 := by decide +kernel

theorem box30373_15_gram85_run : box30373_15_gram71_right.bind (run row30373Orientation.signs 1 0x9130) = box30373_15_gram85_run0 :=
  box30373_15_gram85_run0_eq

def box30373_15_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram85_run0 0 0 0 5 (117627336938131) false).map Grid.toRows)
def box30373_15_gram85_left : Option (Grid 12) := box30373_15_gram85_leftRows.map Grid.ofRows
theorem box30373_15_gram85_left_eq : splitChild? row30373Orientation.signs box30373_15_gram85_run0 0 0 0 5 (117627336938131) false = box30373_15_gram85_left := by decide +kernel

def box30373_15_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram85_run0 0 0 0 5 (117627336938131) true).map Grid.toRows)
def box30373_15_gram85_right : Option (Grid 12) := box30373_15_gram85_rightRows.map Grid.ofRows
theorem box30373_15_gram85_right_eq : splitChild? row30373Orientation.signs box30373_15_gram85_run0 0 0 0 5 (117627336938131) true = box30373_15_gram85_right := by decide +kernel

def box30373_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_15_gram85_right.bind (run row30373Orientation.signs 7 0x9583987071208053705340512150))).map Grid.toRows)
def box30373_15_gram103_run0 : Option (Grid 12) := box30373_15_gram103_run0Rows.map Grid.ofRows
theorem box30373_15_gram103_run0_eq : (box30373_15_gram85_right.bind (run row30373Orientation.signs 7 0x9583987071208053705340512150)) = box30373_15_gram103_run0 := by decide +kernel

theorem box30373_15_gram103_run : box30373_15_gram85_right.bind (run row30373Orientation.signs 7 0x9583987071208053705340512150) = box30373_15_gram103_run0 :=
  box30373_15_gram103_run0_eq

def box30373_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram103_run0 0 0 0 9 (199812808190388) false).map Grid.toRows)
def box30373_15_gram103_left : Option (Grid 12) := box30373_15_gram103_leftRows.map Grid.ofRows
theorem box30373_15_gram103_left_eq : splitChild? row30373Orientation.signs box30373_15_gram103_run0 0 0 0 9 (199812808190388) false = box30373_15_gram103_left := by decide +kernel

def box30373_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_15_gram103_run0 0 0 0 9 (199812808190388) true).map Grid.toRows)
def box30373_15_gram103_right : Option (Grid 12) := box30373_15_gram103_rightRows.map Grid.ofRows
theorem box30373_15_gram103_right_eq : splitChild? row30373Orientation.signs box30373_15_gram103_run0 0 0 0 9 (199812808190388) true = box30373_15_gram103_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
