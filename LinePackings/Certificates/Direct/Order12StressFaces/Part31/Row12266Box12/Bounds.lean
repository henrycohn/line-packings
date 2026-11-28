module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12266Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12266 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12266_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12266Pattern row12266Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12266_12_start : Option (Grid 12) := box12266_12_startRows.map Grid.ofRows
theorem box12266_12_start_eq : (some (angleStart row12266Pattern row12266Cuts (208221114021707, 208590549928640))) = box12266_12_start := by decide +kernel

def box12266_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12266_12_start.bind (run row12266Orientation.signs 11 0x213032102130321021303210213032106397a7b22130))).map Grid.toRows)
def box12266_12_gram0_run0 : Option (Grid 12) := box12266_12_gram0_run0Rows.map Grid.ofRows
theorem box12266_12_gram0_run0_eq : (box12266_12_start.bind (run row12266Orientation.signs 11 0x213032102130321021303210213032106397a7b22130)) = box12266_12_gram0_run0 := by decide +kernel

theorem box12266_12_gram0_run : box12266_12_start.bind (run row12266Orientation.signs 11 0x213032102130321021303210213032106397a7b22130) = box12266_12_gram0_run0 :=
  box12266_12_gram0_run0_eq

def box12266_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram0_run0 0 0 3 4 (117589355706549) false).map Grid.toRows)
def box12266_12_gram0_left : Option (Grid 12) := box12266_12_gram0_leftRows.map Grid.ofRows
theorem box12266_12_gram0_left_eq : splitChild? row12266Orientation.signs box12266_12_gram0_run0 0 0 3 4 (117589355706549) false = box12266_12_gram0_left := by decide +kernel

def box12266_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram0_run0 0 0 3 4 (117589355706549) true).map Grid.toRows)
def box12266_12_gram0_right : Option (Grid 12) := box12266_12_gram0_rightRows.map Grid.ofRows
theorem box12266_12_gram0_right_eq : splitChild? row12266Orientation.signs box12266_12_gram0_run0 0 0 3 4 (117589355706549) true = box12266_12_gram0_right := by decide +kernel

theorem box12266_12_gram1_run : box12266_12_gram0_left.bind (run row12266Orientation.signs 0 0x0) = box12266_12_gram0_left :=
  run_from_zero row12266Orientation.signs 0 box12266_12_gram0_left

def box12266_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram0_left 0 0 4 6 (-117589355706549) false).map Grid.toRows)
def box12266_12_gram1_left : Option (Grid 12) := box12266_12_gram1_leftRows.map Grid.ofRows
theorem box12266_12_gram1_left_eq : splitChild? row12266Orientation.signs box12266_12_gram0_left 0 0 4 6 (-117589355706549) false = box12266_12_gram1_left := by decide +kernel

def box12266_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12266Orientation.signs box12266_12_gram0_left 0 0 4 6 (-117589355706549) true).map Grid.toRows)
def box12266_12_gram1_right : Option (Grid 12) := box12266_12_gram1_rightRows.map Grid.ofRows
theorem box12266_12_gram1_right_eq : splitChild? row12266Orientation.signs box12266_12_gram0_left 0 0 4 6 (-117589355706549) true = box12266_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
