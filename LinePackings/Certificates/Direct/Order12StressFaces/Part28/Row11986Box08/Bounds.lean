module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11986 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11986_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11986Pattern row11986Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11986_8_start : Option (Grid 12) := box11986_8_startRows.map Grid.ofRows
theorem box11986_8_start_eq : (some (angleStart row11986Pattern row11986Cuts (206743370393976, 207112806300908))) = box11986_8_start := by decide +kernel

def box11986_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_start.bind (run row11986Orientation.signs 7 0x2130a053b5a8a38551735073b072))).map Grid.toRows)
def box11986_8_gram0_run0 : Option (Grid 12) := box11986_8_gram0_run0Rows.map Grid.ofRows
theorem box11986_8_gram0_run0_eq : (box11986_8_start.bind (run row11986Orientation.signs 7 0x2130a053b5a8a38551735073b072)) = box11986_8_gram0_run0 := by decide +kernel

theorem box11986_8_gram0_run : box11986_8_start.bind (run row11986Orientation.signs 7 0x2130a053b5a8a38551735073b072) = box11986_8_gram0_run0 :=
  box11986_8_gram0_run0_eq

def box11986_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_run0 0 0 0 10 (60442192824264) false).map Grid.toRows)
def box11986_8_gram0_left : Option (Grid 12) := box11986_8_gram0_leftRows.map Grid.ofRows
theorem box11986_8_gram0_left_eq : splitChild? row11986Orientation.signs box11986_8_gram0_run0 0 0 0 10 (60442192824264) false = box11986_8_gram0_left := by decide +kernel

def box11986_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_run0 0 0 0 10 (60442192824264) true).map Grid.toRows)
def box11986_8_gram0_right : Option (Grid 12) := box11986_8_gram0_rightRows.map Grid.ofRows
theorem box11986_8_gram0_right_eq : splitChild? row11986Orientation.signs box11986_8_gram0_run0 0 0 0 10 (60442192824264) true = box11986_8_gram0_right := by decide +kernel

theorem box11986_8_gram8_run : box11986_8_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_8_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_8_gram0_right

def box11986_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_right 0 0 0 5 (103801037745386) false).map Grid.toRows)
def box11986_8_gram8_left : Option (Grid 12) := box11986_8_gram8_leftRows.map Grid.ofRows
theorem box11986_8_gram8_left_eq : splitChild? row11986Orientation.signs box11986_8_gram0_right 0 0 0 5 (103801037745386) false = box11986_8_gram8_left := by decide +kernel

def box11986_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram0_right 0 0 0 5 (103801037745386) true).map Grid.toRows)
def box11986_8_gram8_right : Option (Grid 12) := box11986_8_gram8_rightRows.map Grid.ofRows
theorem box11986_8_gram8_right_eq : splitChild? row11986Orientation.signs box11986_8_gram0_right 0 0 0 5 (103801037745386) true = box11986_8_gram8_right := by decide +kernel

def box11986_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_8_gram8_right.bind (run row11986Orientation.signs 3 0x817050877053))).map Grid.toRows)
def box11986_8_gram18_run0 : Option (Grid 12) := box11986_8_gram18_run0Rows.map Grid.ofRows
theorem box11986_8_gram18_run0_eq : (box11986_8_gram8_right.bind (run row11986Orientation.signs 3 0x817050877053)) = box11986_8_gram18_run0 := by decide +kernel

theorem box11986_8_gram18_run : box11986_8_gram8_right.bind (run row11986Orientation.signs 3 0x817050877053) = box11986_8_gram18_run0 :=
  box11986_8_gram18_run0_eq

def box11986_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_run0 0 0 0 10 (133777499562586) false).map Grid.toRows)
def box11986_8_gram18_left : Option (Grid 12) := box11986_8_gram18_leftRows.map Grid.ofRows
theorem box11986_8_gram18_left_eq : splitChild? row11986Orientation.signs box11986_8_gram18_run0 0 0 0 10 (133777499562586) false = box11986_8_gram18_left := by decide +kernel

def box11986_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_8_gram18_run0 0 0 0 10 (133777499562586) true).map Grid.toRows)
def box11986_8_gram18_right : Option (Grid 12) := box11986_8_gram18_rightRows.map Grid.ofRows
theorem box11986_8_gram18_right_eq : splitChild? row11986Orientation.signs box11986_8_gram18_run0 0 0 0 10 (133777499562586) true = box11986_8_gram18_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
