module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11394Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11394 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11394_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11394Pattern row11394Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box11394_13_start : Option (Grid 12) := box11394_13_startRows.map Grid.ofRows
theorem box11394_13_start_eq : (some (angleStart row11394Pattern row11394Cuts (208590549928640, 208959985835573))) = box11394_13_start := by decide +kernel

def box11394_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11394_13_start.bind (run row11394Orientation.signs 16 0x40313270b4a9a2b6b27681434381a4b9b4a9b384a384a1848143b372a372b072))).map Grid.toRows)
def box11394_13_gram0_run0 : Option (Grid 12) := box11394_13_gram0_run0Rows.map Grid.ofRows
theorem box11394_13_gram0_run0_eq : (box11394_13_start.bind (run row11394Orientation.signs 16 0x40313270b4a9a2b6b27681434381a4b9b4a9b384a384a1848143b372a372b072)) = box11394_13_gram0_run0 := by decide +kernel

theorem box11394_13_gram0_run : box11394_13_start.bind (run row11394Orientation.signs 16 0x40313270b4a9a2b6b27681434381a4b9b4a9b384a384a1848143b372a372b072) = box11394_13_gram0_run0 :=
  box11394_13_gram0_run0_eq

def box11394_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram0_run0 0 0 5 11 (-98294842694564) false).map Grid.toRows)
def box11394_13_gram0_left : Option (Grid 12) := box11394_13_gram0_leftRows.map Grid.ofRows
theorem box11394_13_gram0_left_eq : splitChild? row11394Orientation.signs box11394_13_gram0_run0 0 0 5 11 (-98294842694564) false = box11394_13_gram0_left := by decide +kernel

def box11394_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11394Orientation.signs box11394_13_gram0_run0 0 0 5 11 (-98294842694564) true).map Grid.toRows)
def box11394_13_gram0_right : Option (Grid 12) := box11394_13_gram0_rightRows.map Grid.ofRows
theorem box11394_13_gram0_right_eq : splitChild? row11394Orientation.signs box11394_13_gram0_run0 0 0 5 11 (-98294842694564) true = box11394_13_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
