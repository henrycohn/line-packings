module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12268 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12268_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12268Pattern row12268Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box12268_3_start : Option (Grid 12) := box12268_3_startRows.map Grid.ofRows
theorem box12268_3_start_eq : (some (angleStart row12268Pattern row12268Cuts (204896190859312, 205265626766245))) = box12268_3_start := by decide +kernel

def box12268_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_3_start.bind (run row12268Orientation.signs 12 0x3210213032102130321021303210213074b982b5b2a58753))).map Grid.toRows)
def box12268_3_gram0_run0 : Option (Grid 12) := box12268_3_gram0_run0Rows.map Grid.ofRows
theorem box12268_3_gram0_run0_eq : (box12268_3_start.bind (run row12268Orientation.signs 12 0x3210213032102130321021303210213074b982b5b2a58753)) = box12268_3_gram0_run0 := by decide +kernel

theorem box12268_3_gram0_run : box12268_3_start.bind (run row12268Orientation.signs 12 0x3210213032102130321021303210213074b982b5b2a58753) = box12268_3_gram0_run0 :=
  box12268_3_gram0_run0_eq

def box12268_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram0_run0 0 0 6 8 (-111046945961444) false).map Grid.toRows)
def box12268_3_gram0_left : Option (Grid 12) := box12268_3_gram0_leftRows.map Grid.ofRows
theorem box12268_3_gram0_left_eq : splitChild? row12268Orientation.signs box12268_3_gram0_run0 0 0 6 8 (-111046945961444) false = box12268_3_gram0_left := by decide +kernel

def box12268_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_3_gram0_run0 0 0 6 8 (-111046945961444) true).map Grid.toRows)
def box12268_3_gram0_right : Option (Grid 12) := box12268_3_gram0_rightRows.map Grid.ofRows
theorem box12268_3_gram0_right_eq : splitChild? row12268Orientation.signs box12268_3_gram0_run0 0 0 6 8 (-111046945961444) true = box12268_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
