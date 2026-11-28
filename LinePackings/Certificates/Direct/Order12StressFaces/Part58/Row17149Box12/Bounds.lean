module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17149 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17149_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17149Pattern row17149Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box17149_12_start : Option (Grid 12) := box17149_12_startRows.map Grid.ofRows
theorem box17149_12_start_eq : (some (angleStart row17149Pattern row17149Cuts (208221114021707, 208590549928640))) = box17149_12_start := by decide +kernel

def box17149_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_start.bind (run row17149Orientation.signs 2 0x84b27642))).map Grid.toRows)
def box17149_12_gram0_run0 : Option (Grid 12) := box17149_12_gram0_run0Rows.map Grid.ofRows
theorem box17149_12_gram0_run0_eq : (box17149_12_start.bind (run row17149Orientation.signs 2 0x84b27642)) = box17149_12_gram0_run0 := by decide +kernel

theorem box17149_12_gram0_run : box17149_12_start.bind (run row17149Orientation.signs 2 0x84b27642) = box17149_12_gram0_run0 :=
  box17149_12_gram0_run0_eq

def box17149_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram0_run0 0 0 4 5 (117589355706549) false).map Grid.toRows)
def box17149_12_gram0_left : Option (Grid 12) := box17149_12_gram0_leftRows.map Grid.ofRows
theorem box17149_12_gram0_left_eq : splitChild? row17149Orientation.signs box17149_12_gram0_run0 0 0 4 5 (117589355706549) false = box17149_12_gram0_left := by decide +kernel

def box17149_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram0_run0 0 0 4 5 (117589355706549) true).map Grid.toRows)
def box17149_12_gram0_right : Option (Grid 12) := box17149_12_gram0_rightRows.map Grid.ofRows
theorem box17149_12_gram0_right_eq : splitChild? row17149Orientation.signs box17149_12_gram0_run0 0 0 4 5 (117589355706549) true = box17149_12_gram0_right := by decide +kernel

def box17149_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_12_gram0_left.bind (run row17149Orientation.signs 13 0x74a676a474a676a474a676a474a676a474a676a474a676a474a6))).map Grid.toRows)
def box17149_12_gram1_run0 : Option (Grid 12) := box17149_12_gram1_run0Rows.map Grid.ofRows
theorem box17149_12_gram1_run0_eq : (box17149_12_gram0_left.bind (run row17149Orientation.signs 13 0x74a676a474a676a474a676a474a676a474a676a474a676a474a6)) = box17149_12_gram1_run0 := by decide +kernel

theorem box17149_12_gram1_run : box17149_12_gram0_left.bind (run row17149Orientation.signs 13 0x74a676a474a676a474a676a474a676a474a676a474a676a474a6) = box17149_12_gram1_run0 :=
  box17149_12_gram1_run0_eq

def box17149_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram1_run0 0 0 5 6 (124223900358785) false).map Grid.toRows)
def box17149_12_gram1_left : Option (Grid 12) := box17149_12_gram1_leftRows.map Grid.ofRows
theorem box17149_12_gram1_left_eq : splitChild? row17149Orientation.signs box17149_12_gram1_run0 0 0 5 6 (124223900358785) false = box17149_12_gram1_left := by decide +kernel

def box17149_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_12_gram1_run0 0 0 5 6 (124223900358785) true).map Grid.toRows)
def box17149_12_gram1_right : Option (Grid 12) := box17149_12_gram1_rightRows.map Grid.ofRows
theorem box17149_12_gram1_right_eq : splitChild? row17149Orientation.signs box17149_12_gram1_run0 0 0 5 6 (124223900358785) true = box17149_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
