module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10541Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10541 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10541_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10541Pattern row10541Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box10541_7_start : Option (Grid 12) := box10541_7_startRows.map Grid.ofRows
theorem box10541_7_start_eq : (some (angleStart row10541Pattern row10541Cuts (206373934487043, 206743370393976))) = box10541_7_start := by decide +kernel

def box10541_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10541_7_start.bind (run row10541Orientation.signs 16 0x3210708321303210a3872130321087a32130321098baa38787a3a08321303210))).map Grid.toRows)
def box10541_7_gram0_run0 : Option (Grid 12) := box10541_7_gram0_run0Rows.map Grid.ofRows
theorem box10541_7_gram0_run0_eq : (box10541_7_start.bind (run row10541Orientation.signs 16 0x3210708321303210a3872130321087a32130321098baa38787a3a08321303210)) = box10541_7_gram0_run0 := by decide +kernel

theorem box10541_7_gram0_run : box10541_7_start.bind (run row10541Orientation.signs 16 0x3210708321303210a3872130321087a32130321098baa38787a3a08321303210) = box10541_7_gram0_run0 :=
  box10541_7_gram0_run0_eq

def box10541_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram0_run0 0 0 3 6 (113944985933378) false).map Grid.toRows)
def box10541_7_gram0_left : Option (Grid 12) := box10541_7_gram0_leftRows.map Grid.ofRows
theorem box10541_7_gram0_left_eq : splitChild? row10541Orientation.signs box10541_7_gram0_run0 0 0 3 6 (113944985933378) false = box10541_7_gram0_left := by decide +kernel

def box10541_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10541Orientation.signs box10541_7_gram0_run0 0 0 3 6 (113944985933378) true).map Grid.toRows)
def box10541_7_gram0_right : Option (Grid 12) := box10541_7_gram0_rightRows.map Grid.ofRows
theorem box10541_7_gram0_right_eq : splitChild? row10541Orientation.signs box10541_7_gram0_run0 0 0 3 6 (113944985933378) true = box10541_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
