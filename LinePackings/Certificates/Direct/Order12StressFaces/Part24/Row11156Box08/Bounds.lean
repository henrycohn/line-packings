module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11156 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11156_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11156Pattern row11156Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11156_8_start : Option (Grid 12) := box11156_8_startRows.map Grid.ofRows
theorem box11156_8_start_eq : (some (angleStart row11156Pattern row11156Cuts (206743370393976, 207112806300908))) = box11156_8_start := by decide +kernel

def box11156_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_8_start.bind (run row11156Orientation.signs 2 0xa0427261))).map Grid.toRows)
def box11156_8_gram0_run0 : Option (Grid 12) := box11156_8_gram0_run0Rows.map Grid.ofRows
theorem box11156_8_gram0_run0_eq : (box11156_8_start.bind (run row11156Orientation.signs 2 0xa0427261)) = box11156_8_gram0_run0 := by decide +kernel

theorem box11156_8_gram0_run : box11156_8_start.bind (run row11156Orientation.signs 2 0xa0427261) = box11156_8_gram0_run0 :=
  box11156_8_gram0_run0_eq

def box11156_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram0_run0 0 0 3 6 (113835126252791) false).map Grid.toRows)
def box11156_8_gram0_left : Option (Grid 12) := box11156_8_gram0_leftRows.map Grid.ofRows
theorem box11156_8_gram0_left_eq : splitChild? row11156Orientation.signs box11156_8_gram0_run0 0 0 3 6 (113835126252791) false = box11156_8_gram0_left := by decide +kernel

def box11156_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_8_gram0_run0 0 0 3 6 (113835126252791) true).map Grid.toRows)
def box11156_8_gram0_right : Option (Grid 12) := box11156_8_gram0_rightRows.map Grid.ofRows
theorem box11156_8_gram0_right_eq : splitChild? row11156Orientation.signs box11156_8_gram0_run0 0 0 3 6 (113835126252791) true = box11156_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
