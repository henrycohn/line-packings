module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11133_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11133_13_start : Option (Grid 12) := box11133_13_startRows.map Grid.ofRows
theorem box11133_13_start_eq : (some (angleStart row11133Pattern row11133Cuts (208590549928640, 208959985835573))) = box11133_13_start := by decide +kernel

def box11133_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a995a774a27261))).map Grid.toRows)
def box11133_13_gram0_run0 : Option (Grid 12) := box11133_13_gram0_run0Rows.map Grid.ofRows
theorem box11133_13_gram0_run0_eq : (box11133_13_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a995a774a27261)) = box11133_13_gram0_run0 := by decide +kernel

theorem box11133_13_gram0_run : box11133_13_start.bind (run row11133Orientation.signs 12 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b584a995a774a27261) = box11133_13_gram0_run0 :=
  box11133_13_gram0_run0_eq

def box11133_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram0_run0 0 0 3 6 (112439500217778) false).map Grid.toRows)
def box11133_13_gram0_left : Option (Grid 12) := box11133_13_gram0_leftRows.map Grid.ofRows
theorem box11133_13_gram0_left_eq : splitChild? row11133Orientation.signs box11133_13_gram0_run0 0 0 3 6 (112439500217778) false = box11133_13_gram0_left := by decide +kernel

def box11133_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram0_run0 0 0 3 6 (112439500217778) true).map Grid.toRows)
def box11133_13_gram0_right : Option (Grid 12) := box11133_13_gram0_rightRows.map Grid.ofRows
theorem box11133_13_gram0_right_eq : splitChild? row11133Orientation.signs box11133_13_gram0_run0 0 0 3 6 (112439500217778) true = box11133_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
