module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12263Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12263 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12263_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12263Pattern row12263Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box12263_12_start : Option (Grid 12) := box12263_12_startRows.map Grid.ofRows
theorem box12263_12_start_eq : (some (angleStart row12263Pattern row12263Cuts (208221114021707, 208590549928640))) = box12263_12_start := by decide +kernel

def box12263_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12263_12_start.bind (run row12263Orientation.signs 12 0x92712130321093712130321072b6b976a974917421303210))).map Grid.toRows)
def box12263_12_gram0_run0 : Option (Grid 12) := box12263_12_gram0_run0Rows.map Grid.ofRows
theorem box12263_12_gram0_run0_eq : (box12263_12_start.bind (run row12263Orientation.signs 12 0x92712130321093712130321072b6b976a974917421303210)) = box12263_12_gram0_run0 := by decide +kernel

theorem box12263_12_gram0_run : box12263_12_start.bind (run row12263Orientation.signs 12 0x92712130321093712130321072b6b976a974917421303210) = box12263_12_gram0_run0 :=
  box12263_12_gram0_run0_eq

def box12263_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram0_run0 0 0 6 8 (-117589355706549) false).map Grid.toRows)
def box12263_12_gram0_left : Option (Grid 12) := box12263_12_gram0_leftRows.map Grid.ofRows
theorem box12263_12_gram0_left_eq : splitChild? row12263Orientation.signs box12263_12_gram0_run0 0 0 6 8 (-117589355706549) false = box12263_12_gram0_left := by decide +kernel

def box12263_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12263Orientation.signs box12263_12_gram0_run0 0 0 6 8 (-117589355706549) true).map Grid.toRows)
def box12263_12_gram0_right : Option (Grid 12) := box12263_12_gram0_rightRows.map Grid.ofRows
theorem box12263_12_gram0_right_eq : splitChild? row12263Orientation.signs box12263_12_gram0_run0 0 0 6 8 (-117589355706549) true = box12263_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
