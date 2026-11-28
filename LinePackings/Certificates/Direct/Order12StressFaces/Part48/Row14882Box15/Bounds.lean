module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box14882_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box14882_15_start : Option (Grid 12) := box14882_15_startRows.map Grid.ofRows
theorem box14882_15_start_eq : (some (angleStart row14882Pattern row14882Cuts (209329421742506, 209698857649439))) = box14882_15_start := by decide +kernel

def box14882_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_15_start.bind (run row14882Orientation.signs 3 0x92865183b973))).map Grid.toRows)
def box14882_15_gram0_run0 : Option (Grid 12) := box14882_15_gram0_run0Rows.map Grid.ofRows
theorem box14882_15_gram0_run0_eq : (box14882_15_start.bind (run row14882Orientation.signs 3 0x92865183b973)) = box14882_15_gram0_run0 := by decide +kernel

theorem box14882_15_gram0_run : box14882_15_start.bind (run row14882Orientation.signs 3 0x92865183b973) = box14882_15_gram0_run0 :=
  box14882_15_gram0_run0_eq

def box14882_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram0_run0 0 0 2 7 (115344141586572) false).map Grid.toRows)
def box14882_15_gram0_left : Option (Grid 12) := box14882_15_gram0_leftRows.map Grid.ofRows
theorem box14882_15_gram0_left_eq : splitChild? row14882Orientation.signs box14882_15_gram0_run0 0 0 2 7 (115344141586572) false = box14882_15_gram0_left := by decide +kernel

def box14882_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_15_gram0_run0 0 0 2 7 (115344141586572) true).map Grid.toRows)
def box14882_15_gram0_right : Option (Grid 12) := box14882_15_gram0_rightRows.map Grid.ofRows
theorem box14882_15_gram0_right_eq : splitChild? row14882Orientation.signs box14882_15_gram0_run0 0 0 2 7 (115344141586572) true = box14882_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
