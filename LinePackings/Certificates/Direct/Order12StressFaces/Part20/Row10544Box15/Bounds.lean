module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10544Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10544 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10544_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10544Pattern row10544Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box10544_15_start : Option (Grid 12) := box10544_15_startRows.map Grid.ofRows
theorem box10544_15_start_eq : (some (angleStart row10544Pattern row10544Cuts (209329421742506, 209698857649439))) = box10544_15_start := by decide +kernel

def box10544_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10544_15_start.bind (run row10544Orientation.signs 19 0x403121304310321021303210403121304310321040312130321085b682b6a083908343912130))).map Grid.toRows)
def box10544_15_gram0_run0 : Option (Grid 12) := box10544_15_gram0_run0Rows.map Grid.ofRows
theorem box10544_15_gram0_run0_eq : (box10544_15_start.bind (run row10544Orientation.signs 19 0x403121304310321021303210403121304310321040312130321085b682b6a083908343912130)) = box10544_15_gram0_run0 := by decide +kernel

theorem box10544_15_gram0_run : box10544_15_start.bind (run row10544Orientation.signs 19 0x403121304310321021303210403121304310321040312130321085b682b6a083908343912130) = box10544_15_gram0_run0 :=
  box10544_15_gram0_run0_eq

def box10544_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram0_run0 0 0 7 8 (113461056557218) false).map Grid.toRows)
def box10544_15_gram0_left : Option (Grid 12) := box10544_15_gram0_leftRows.map Grid.ofRows
theorem box10544_15_gram0_left_eq : splitChild? row10544Orientation.signs box10544_15_gram0_run0 0 0 7 8 (113461056557218) false = box10544_15_gram0_left := by decide +kernel

def box10544_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10544Orientation.signs box10544_15_gram0_run0 0 0 7 8 (113461056557218) true).map Grid.toRows)
def box10544_15_gram0_right : Option (Grid 12) := box10544_15_gram0_rightRows.map Grid.ofRows
theorem box10544_15_gram0_right_eq : splitChild? row10544Orientation.signs box10544_15_gram0_run0 0 0 7 8 (113461056557218) true = box10544_15_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
