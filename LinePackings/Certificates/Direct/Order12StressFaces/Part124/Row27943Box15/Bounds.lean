module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27943_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27943_15_start : Option (Grid 12) := box27943_15_startRows.map Grid.ofRows
theorem box27943_15_start_eq : (some (angleStart row27943Pattern row27943Cuts (209329421742506, 209698857649439))) = box27943_15_start := by decide +kernel

def box27943_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_start.bind (run row27943Orientation.signs 5 0x2130321021303210ba95))).map Grid.toRows)
def box27943_15_gram0_run0 : Option (Grid 12) := box27943_15_gram0_run0Rows.map Grid.ofRows
theorem box27943_15_gram0_run0_eq : (box27943_15_start.bind (run row27943Orientation.signs 5 0x2130321021303210ba95)) = box27943_15_gram0_run0 := by decide +kernel

theorem box27943_15_gram0_run : box27943_15_start.bind (run row27943Orientation.signs 5 0x2130321021303210ba95) = box27943_15_gram0_run0 :=
  box27943_15_gram0_run0_eq

def box27943_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram0_run0 0 0 3 11 (-119787614801521) false).map Grid.toRows)
def box27943_15_gram0_left : Option (Grid 12) := box27943_15_gram0_leftRows.map Grid.ofRows
theorem box27943_15_gram0_left_eq : splitChild? row27943Orientation.signs box27943_15_gram0_run0 0 0 3 11 (-119787614801521) false = box27943_15_gram0_left := by decide +kernel

def box27943_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram0_run0 0 0 3 11 (-119787614801521) true).map Grid.toRows)
def box27943_15_gram0_right : Option (Grid 12) := box27943_15_gram0_rightRows.map Grid.ofRows
theorem box27943_15_gram0_right_eq : splitChild? row27943Orientation.signs box27943_15_gram0_run0 0 0 3 11 (-119787614801521) true = box27943_15_gram0_right := by decide +kernel

def box27943_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram0_left.bind (run row27943Orientation.signs 6 0xa15363a9a395a3b961b5b183))).map Grid.toRows)
def box27943_15_gram1_run0 : Option (Grid 12) := box27943_15_gram1_run0Rows.map Grid.ofRows
theorem box27943_15_gram1_run0_eq : (box27943_15_gram0_left.bind (run row27943Orientation.signs 6 0xa15363a9a395a3b961b5b183)) = box27943_15_gram1_run0 := by decide +kernel

theorem box27943_15_gram1_run : box27943_15_gram0_left.bind (run row27943Orientation.signs 6 0xa15363a9a395a3b961b5b183) = box27943_15_gram1_run0 :=
  box27943_15_gram1_run0_eq

def box27943_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram1_run0 0 0 1 11 (80381435670207) false).map Grid.toRows)
def box27943_15_gram1_left : Option (Grid 12) := box27943_15_gram1_leftRows.map Grid.ofRows
theorem box27943_15_gram1_left_eq : splitChild? row27943Orientation.signs box27943_15_gram1_run0 0 0 1 11 (80381435670207) false = box27943_15_gram1_left := by decide +kernel

def box27943_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram1_run0 0 0 1 11 (80381435670207) true).map Grid.toRows)
def box27943_15_gram1_right : Option (Grid 12) := box27943_15_gram1_rightRows.map Grid.ofRows
theorem box27943_15_gram1_right_eq : splitChild? row27943Orientation.signs box27943_15_gram1_run0 0 0 1 11 (80381435670207) true = box27943_15_gram1_right := by decide +kernel

def box27943_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram1_left.bind (run row27943Orientation.signs 1 0x85b1))).map Grid.toRows)
def box27943_15_gram2_run0 : Option (Grid 12) := box27943_15_gram2_run0Rows.map Grid.ofRows
theorem box27943_15_gram2_run0_eq : (box27943_15_gram1_left.bind (run row27943Orientation.signs 1 0x85b1)) = box27943_15_gram2_run0 := by decide +kernel

theorem box27943_15_gram2_run : box27943_15_gram1_left.bind (run row27943Orientation.signs 1 0x85b1) = box27943_15_gram2_run0 :=
  box27943_15_gram2_run0_eq

def box27943_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram2_run0 0 0 3 11 (-164743236225480) false).map Grid.toRows)
def box27943_15_gram2_left : Option (Grid 12) := box27943_15_gram2_leftRows.map Grid.ofRows
theorem box27943_15_gram2_left_eq : splitChild? row27943Orientation.signs box27943_15_gram2_run0 0 0 3 11 (-164743236225480) false = box27943_15_gram2_left := by decide +kernel

def box27943_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram2_run0 0 0 3 11 (-164743236225480) true).map Grid.toRows)
def box27943_15_gram2_right : Option (Grid 12) := box27943_15_gram2_rightRows.map Grid.ofRows
theorem box27943_15_gram2_right_eq : splitChild? row27943Orientation.signs box27943_15_gram2_run0 0 0 3 11 (-164743236225480) true = box27943_15_gram2_right := by decide +kernel

def box27943_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3))).map Grid.toRows)
def box27943_15_gram4_run0 : Option (Grid 12) := box27943_15_gram4_run0Rows.map Grid.ofRows
theorem box27943_15_gram4_run0_eq : (box27943_15_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3)) = box27943_15_gram4_run0 := by decide +kernel

theorem box27943_15_gram4_run : box27943_15_gram2_right.bind (run row27943Orientation.signs 2 0xa89398b3) = box27943_15_gram4_run0 :=
  box27943_15_gram4_run0_eq

def box27943_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram4_run0 0 0 1 11 (55128903811904) false).map Grid.toRows)
def box27943_15_gram4_left : Option (Grid 12) := box27943_15_gram4_leftRows.map Grid.ofRows
theorem box27943_15_gram4_left_eq : splitChild? row27943Orientation.signs box27943_15_gram4_run0 0 0 1 11 (55128903811904) false = box27943_15_gram4_left := by decide +kernel

def box27943_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram4_run0 0 0 1 11 (55128903811904) true).map Grid.toRows)
def box27943_15_gram4_right : Option (Grid 12) := box27943_15_gram4_rightRows.map Grid.ofRows
theorem box27943_15_gram4_right_eq : splitChild? row27943Orientation.signs box27943_15_gram4_run0 0 0 1 11 (55128903811904) true = box27943_15_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
