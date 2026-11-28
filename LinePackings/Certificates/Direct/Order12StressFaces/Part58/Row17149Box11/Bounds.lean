module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17149_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box17149_11_start : Option (Grid 12) := box17149_11_startRows.map Grid.ofRows
theorem box17149_11_start_eq : (some (angleStart row17149Pattern row17149Cuts (207851678114774, 208221114021707))) = box17149_11_start := by decide +kernel

def box17149_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_start.bind (run row17149Orientation.signs 2 0x84b27642))).map Grid.toRows)
def box17149_11_gram0_run0 : Option (Grid 12) := box17149_11_gram0_run0Rows.map Grid.ofRows
theorem box17149_11_gram0_run0_eq : (box17149_11_start.bind (run row17149Orientation.signs 2 0x84b27642)) = box17149_11_gram0_run0 := by decide +kernel

theorem box17149_11_gram0_run : box17149_11_start.bind (run row17149Orientation.signs 2 0x84b27642) = box17149_11_gram0_run0 :=
  box17149_11_gram0_run0_eq

def box17149_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram0_run0 0 0 4 5 (116858542213402) false).map Grid.toRows)
def box17149_11_gram0_left : Option (Grid 12) := box17149_11_gram0_leftRows.map Grid.ofRows
theorem box17149_11_gram0_left_eq : splitChild? row17149Orientation.signs box17149_11_gram0_run0 0 0 4 5 (116858542213402) false = box17149_11_gram0_left := by decide +kernel

def box17149_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram0_run0 0 0 4 5 (116858542213402) true).map Grid.toRows)
def box17149_11_gram0_right : Option (Grid 12) := box17149_11_gram0_rightRows.map Grid.ofRows
theorem box17149_11_gram0_right_eq : splitChild? row17149Orientation.signs box17149_11_gram0_run0 0 0 4 5 (116858542213402) true = box17149_11_gram0_right := by decide +kernel

def box17149_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_11_gram0_left.bind (run row17149Orientation.signs 7 0x74a676a474a676a474a676a474a6))).map Grid.toRows)
def box17149_11_gram1_run0 : Option (Grid 12) := box17149_11_gram1_run0Rows.map Grid.ofRows
theorem box17149_11_gram1_run0_eq : (box17149_11_gram0_left.bind (run row17149Orientation.signs 7 0x74a676a474a676a474a676a474a6)) = box17149_11_gram1_run0 := by decide +kernel

theorem box17149_11_gram1_run : box17149_11_gram0_left.bind (run row17149Orientation.signs 7 0x74a676a474a676a474a676a474a6) = box17149_11_gram1_run0 :=
  box17149_11_gram1_run0_eq

def box17149_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram1_run0 0 0 5 6 (123237692823272) false).map Grid.toRows)
def box17149_11_gram1_left : Option (Grid 12) := box17149_11_gram1_leftRows.map Grid.ofRows
theorem box17149_11_gram1_left_eq : splitChild? row17149Orientation.signs box17149_11_gram1_run0 0 0 5 6 (123237692823272) false = box17149_11_gram1_left := by decide +kernel

def box17149_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram1_run0 0 0 5 6 (123237692823272) true).map Grid.toRows)
def box17149_11_gram1_right : Option (Grid 12) := box17149_11_gram1_rightRows.map Grid.ofRows
theorem box17149_11_gram1_right_eq : splitChild? row17149Orientation.signs box17149_11_gram1_run0 0 0 5 6 (123237692823272) true = box17149_11_gram1_right := by decide +kernel

theorem box17149_11_gram3_run : box17149_11_gram1_right.bind (run row17149Orientation.signs 0 0x0) = box17149_11_gram1_right :=
  run_from_zero row17149Orientation.signs 0 box17149_11_gram1_right

def box17149_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram1_right 0 0 4 5 (71177256309250) false).map Grid.toRows)
def box17149_11_gram3_left : Option (Grid 12) := box17149_11_gram3_leftRows.map Grid.ofRows
theorem box17149_11_gram3_left_eq : splitChild? row17149Orientation.signs box17149_11_gram1_right 0 0 4 5 (71177256309250) false = box17149_11_gram3_left := by decide +kernel

def box17149_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_11_gram1_right 0 0 4 5 (71177256309250) true).map Grid.toRows)
def box17149_11_gram3_right : Option (Grid 12) := box17149_11_gram3_rightRows.map Grid.ofRows
theorem box17149_11_gram3_right_eq : splitChild? row17149Orientation.signs box17149_11_gram1_right 0 0 4 5 (71177256309250) true = box17149_11_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
