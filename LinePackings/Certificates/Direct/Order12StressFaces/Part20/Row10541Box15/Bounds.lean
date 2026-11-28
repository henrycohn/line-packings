module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10541_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box10541_15_start : Option (Grid 12) := box10541_15_startRows.map Grid.ofRows
theorem box10541_15_start_eq : (some (angleStart row10541Pattern row10541Cuts (209329421742506, 209698857649439))) = box10541_15_start := by decide +kernel

def box10541_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_15_start.bind (run row10541Orientation.signs 14 0x7083321087a321303210a38787a32130321098baa387a08321303210))).map Grid.toRows)
def box10541_15_gram0_run0 : Option (Grid 12) := box10541_15_gram0_run0Rows.map Grid.ofRows
theorem box10541_15_gram0_run0_eq : (box10541_15_start.bind (run row10541Orientation.signs 14 0x7083321087a321303210a38787a32130321098baa387a08321303210)) = box10541_15_gram0_run0 := by decide +kernel

theorem box10541_15_gram0_run : box10541_15_start.bind (run row10541Orientation.signs 14 0x7083321087a321303210a38787a32130321098baa387a08321303210) = box10541_15_gram0_run0 :=
  box10541_15_gram0_run0_eq

def box10541_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram0_run0 0 0 3 6 (119787614801520) false).map Grid.toRows)
def box10541_15_gram0_left : Option (Grid 12) := box10541_15_gram0_leftRows.map Grid.ofRows
theorem box10541_15_gram0_left_eq : splitChild? row10541Orientation.signs box10541_15_gram0_run0 0 0 3 6 (119787614801520) false = box10541_15_gram0_left := by decide +kernel

def box10541_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_15_gram0_run0 0 0 3 6 (119787614801520) true).map Grid.toRows)
def box10541_15_gram0_right : Option (Grid 12) := box10541_15_gram0_rightRows.map Grid.ofRows
theorem box10541_15_gram0_right_eq : splitChild? row10541Orientation.signs box10541_15_gram0_run0 0 0 3 6 (119787614801520) true = box10541_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
