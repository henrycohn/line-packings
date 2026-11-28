module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10541_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box10541_9_start : Option (Grid 12) := box10541_9_startRows.map Grid.ofRows
theorem box10541_9_start_eq : (some (angleStart row10541Pattern row10541Cuts (207112806300908, 207482242207841))) = box10541_9_start := by decide +kernel

def box10541_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_9_start.bind (run row10541Orientation.signs 13 0x3210708321303210a38787a32130321098baa38787a321303210))).map Grid.toRows)
def box10541_9_gram0_run0 : Option (Grid 12) := box10541_9_gram0_run0Rows.map Grid.ofRows
theorem box10541_9_gram0_run0_eq : (box10541_9_start.bind (run row10541Orientation.signs 13 0x3210708321303210a38787a32130321098baa38787a321303210)) = box10541_9_gram0_run0 := by decide +kernel

theorem box10541_9_gram0_run : box10541_9_start.bind (run row10541Orientation.signs 13 0x3210708321303210a38787a32130321098baa38787a321303210) = box10541_9_gram0_run0 :=
  box10541_9_gram0_run0_eq

def box10541_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram0_run0 0 0 3 6 (115399824534877) false).map Grid.toRows)
def box10541_9_gram0_left : Option (Grid 12) := box10541_9_gram0_leftRows.map Grid.ofRows
theorem box10541_9_gram0_left_eq : splitChild? row10541Orientation.signs box10541_9_gram0_run0 0 0 3 6 (115399824534877) false = box10541_9_gram0_left := by decide +kernel

def box10541_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_9_gram0_run0 0 0 3 6 (115399824534877) true).map Grid.toRows)
def box10541_9_gram0_right : Option (Grid 12) := box10541_9_gram0_rightRows.map Grid.ofRows
theorem box10541_9_gram0_right_eq : splitChild? row10541Orientation.signs box10541_9_gram0_run0 0 0 3 6 (115399824534877) true = box10541_9_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
