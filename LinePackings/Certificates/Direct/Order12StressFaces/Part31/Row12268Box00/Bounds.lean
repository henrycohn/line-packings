module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12268 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12268_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12268Pattern row12268Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box12268_0_start : Option (Grid 12) := box12268_0_startRows.map Grid.ofRows
theorem box12268_0_start_eq : (some (angleStart row12268Pattern row12268Cuts (203787883138514, 204157319045446))) = box12268_0_start := by decide +kernel

def box12268_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_0_start.bind (run row12268Orientation.signs 13 0x321021303210213032102130321074b982b5b2a5b37587534031))).map Grid.toRows)
def box12268_0_gram0_run0 : Option (Grid 12) := box12268_0_gram0_run0Rows.map Grid.ofRows
theorem box12268_0_gram0_run0_eq : (box12268_0_start.bind (run row12268Orientation.signs 13 0x321021303210213032102130321074b982b5b2a5b37587534031)) = box12268_0_gram0_run0 := by decide +kernel

theorem box12268_0_gram0_run : box12268_0_start.bind (run row12268Orientation.signs 13 0x321021303210213032102130321074b982b5b2a5b37587534031) = box12268_0_gram0_run0 :=
  box12268_0_gram0_run0_eq

def box12268_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram0_run0 0 0 6 8 (-108883598559678) false).map Grid.toRows)
def box12268_0_gram0_left : Option (Grid 12) := box12268_0_gram0_leftRows.map Grid.ofRows
theorem box12268_0_gram0_left_eq : splitChild? row12268Orientation.signs box12268_0_gram0_run0 0 0 6 8 (-108883598559678) false = box12268_0_gram0_left := by decide +kernel

def box12268_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_0_gram0_run0 0 0 6 8 (-108883598559678) true).map Grid.toRows)
def box12268_0_gram0_right : Option (Grid 12) := box12268_0_gram0_rightRows.map Grid.ofRows
theorem box12268_0_gram0_right_eq : splitChild? row12268Orientation.signs box12268_0_gram0_run0 0 0 6 8 (-108883598559678) true = box12268_0_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
