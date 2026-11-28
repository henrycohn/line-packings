module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11133_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box11133_12_start : Option (Grid 12) := box11133_12_startRows.map Grid.ofRows
theorem box11133_12_start_eq : (some (angleStart row11133Pattern row11133Cuts (208221114021707, 208590549928640))) = box11133_12_start := by decide +kernel

def box11133_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_12_start.bind (run row11133Orientation.signs 13 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b574a995a7b2a5b0427261))).map Grid.toRows)
def box11133_12_gram0_run0 : Option (Grid 12) := box11133_12_gram0_run0Rows.map Grid.ofRows
theorem box11133_12_gram0_run0_eq : (box11133_12_start.bind (run row11133Orientation.signs 13 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b574a995a7b2a5b0427261)) = box11133_12_gram0_run0 := by decide +kernel

theorem box11133_12_gram0_run : box11133_12_start.bind (run row11133Orientation.signs 13 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b574a995a7b2a5b0427261) = box11133_12_gram0_run0 :=
  box11133_12_gram0_run0_eq

def box11133_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram0_run0 0 0 3 6 (112729784878013) false).map Grid.toRows)
def box11133_12_gram0_left : Option (Grid 12) := box11133_12_gram0_leftRows.map Grid.ofRows
theorem box11133_12_gram0_left_eq : splitChild? row11133Orientation.signs box11133_12_gram0_run0 0 0 3 6 (112729784878013) false = box11133_12_gram0_left := by decide +kernel

def box11133_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_12_gram0_run0 0 0 3 6 (112729784878013) true).map Grid.toRows)
def box11133_12_gram0_right : Option (Grid 12) := box11133_12_gram0_rightRows.map Grid.ofRows
theorem box11133_12_gram0_right_eq : splitChild? row11133Orientation.signs box11133_12_gram0_run0 0 0 3 6 (112729784878013) true = box11133_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
