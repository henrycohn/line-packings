module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30378_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30378_7_start : Option (Grid 12) := box30378_7_startRows.map Grid.ofRows
theorem box30378_7_start_eq : (some (angleStart row30378Pattern row30378Cuts (206373934487043, 206743370393976))) = box30378_7_start := by decide +kernel

def box30378_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_start.bind (run row30378Orientation.signs 11 0x96b76130b7a9a9b7b7a9a9b775b6b796b28660823180))).map Grid.toRows)
def box30378_7_gram0_run0 : Option (Grid 12) := box30378_7_gram0_run0Rows.map Grid.ofRows
theorem box30378_7_gram0_run0_eq : (box30378_7_start.bind (run row30378Orientation.signs 11 0x96b76130b7a9a9b7b7a9a9b775b6b796b28660823180)) = box30378_7_gram0_run0 := by decide +kernel

theorem box30378_7_gram0_run : box30378_7_start.bind (run row30378Orientation.signs 11 0x96b76130b7a9a9b7b7a9a9b775b6b796b28660823180) = box30378_7_gram0_run0 :=
  box30378_7_gram0_run0_eq

def box30378_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram0_run0 0 0 7 8 (123459103953564) false).map Grid.toRows)
def box30378_7_gram0_left : Option (Grid 12) := box30378_7_gram0_leftRows.map Grid.ofRows
theorem box30378_7_gram0_left_eq : splitChild? row30378Orientation.signs box30378_7_gram0_run0 0 0 7 8 (123459103953564) false = box30378_7_gram0_left := by decide +kernel

def box30378_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram0_run0 0 0 7 8 (123459103953564) true).map Grid.toRows)
def box30378_7_gram0_right : Option (Grid 12) := box30378_7_gram0_rightRows.map Grid.ofRows
theorem box30378_7_gram0_right_eq : splitChild? row30378Orientation.signs box30378_7_gram0_run0 0 0 7 8 (123459103953564) true = box30378_7_gram0_right := by decide +kernel

def box30378_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram0_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
def box30378_7_gram10_run0 : Option (Grid 12) := box30378_7_gram10_run0Rows.map Grid.ofRows
theorem box30378_7_gram10_run0_eq : (box30378_7_gram0_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_7_gram10_run0 := by decide +kernel

theorem box30378_7_gram10_run : box30378_7_gram0_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_7_gram10_run0 :=
  box30378_7_gram10_run0_eq

def box30378_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram10_run0 0 0 7 8 (165101237173770) false).map Grid.toRows)
def box30378_7_gram10_left : Option (Grid 12) := box30378_7_gram10_leftRows.map Grid.ofRows
theorem box30378_7_gram10_left_eq : splitChild? row30378Orientation.signs box30378_7_gram10_run0 0 0 7 8 (165101237173770) false = box30378_7_gram10_left := by decide +kernel

def box30378_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram10_run0 0 0 7 8 (165101237173770) true).map Grid.toRows)
def box30378_7_gram10_right : Option (Grid 12) := box30378_7_gram10_rightRows.map Grid.ofRows
theorem box30378_7_gram10_right_eq : splitChild? row30378Orientation.signs box30378_7_gram10_run0 0 0 7 8 (165101237173770) true = box30378_7_gram10_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
