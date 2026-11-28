module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12109_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12109Pattern row12109Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12109_12_start : Option (Grid 12) := box12109_12_startRows.map Grid.ofRows
theorem box12109_12_start_eq : (some (angleStart row12109Pattern row12109Cuts (208221114021707, 208590549928640))) = box12109_12_start := by decide +kernel

def box12109_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371))).map Grid.toRows)
def box12109_12_gram0_run0 : Option (Grid 12) := box12109_12_gram0_run0Rows.map Grid.ofRows
theorem box12109_12_gram0_run0_eq : (box12109_12_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371)) = box12109_12_gram0_run0 := by decide +kernel

theorem box12109_12_gram0_run : box12109_12_start.bind (run row12109Orientation.signs 7 0x403175b8a8976497a8b591744371) = box12109_12_gram0_run0 :=
  box12109_12_gram0_run0_eq

def box12109_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram0_run0 0 0 2 8 (-117589355706549) false).map Grid.toRows)
def box12109_12_gram0_left : Option (Grid 12) := box12109_12_gram0_leftRows.map Grid.ofRows
theorem box12109_12_gram0_left_eq : splitChild? row12109Orientation.signs box12109_12_gram0_run0 0 0 2 8 (-117589355706549) false = box12109_12_gram0_left := by decide +kernel

def box12109_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram0_run0 0 0 2 8 (-117589355706549) true).map Grid.toRows)
def box12109_12_gram0_right : Option (Grid 12) := box12109_12_gram0_rightRows.map Grid.ofRows
theorem box12109_12_gram0_right_eq : splitChild? row12109Orientation.signs box12109_12_gram0_run0 0 0 2 8 (-117589355706549) true = box12109_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
