module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part16.Row9611Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9611 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box9611_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9611Pattern row9611Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box9611_11_start : Option (Grid 12) := box9611_11_startRows.map Grid.ofRows
theorem box9611_11_start_eq : (some (angleStart row9611Pattern row9611Cuts (209329421742506, 209698857649439))) = box9611_11_start := by decide +kernel

def box9611_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9611_11_start.bind (run row9611Orientation.signs 3 0x326096b84361))).map Grid.toRows)
def box9611_11_gram0_run0 : Option (Grid 12) := box9611_11_gram0_run0Rows.map Grid.ofRows
theorem box9611_11_gram0_run0_eq : (box9611_11_start.bind (run row9611Orientation.signs 3 0x326096b84361)) = box9611_11_gram0_run0 := by decide +kernel

theorem box9611_11_gram0_run : box9611_11_start.bind (run row9611Orientation.signs 3 0x326096b84361) = box9611_11_gram0_run0 :=
  box9611_11_gram0_run0_eq

def box9611_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram0_run0 0 0 1 9 (121726370613165) false).map Grid.toRows)
def box9611_11_gram0_left : Option (Grid 12) := box9611_11_gram0_leftRows.map Grid.ofRows
theorem box9611_11_gram0_left_eq : splitChild? row9611Orientation.signs box9611_11_gram0_run0 0 0 1 9 (121726370613165) false = box9611_11_gram0_left := by decide +kernel

def box9611_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9611Orientation.signs box9611_11_gram0_run0 0 0 1 9 (121726370613165) true).map Grid.toRows)
def box9611_11_gram0_right : Option (Grid 12) := box9611_11_gram0_rightRows.map Grid.ofRows
theorem box9611_11_gram0_right_eq : splitChild? row9611Orientation.signs box9611_11_gram0_run0 0 0 1 9 (121726370613165) true = box9611_11_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
