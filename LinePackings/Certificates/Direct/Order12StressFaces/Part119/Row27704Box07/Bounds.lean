module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27704 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27704_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27704Pattern row27704Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27704_7_start : Option (Grid 12) := box27704_7_startRows.map Grid.ofRows
theorem box27704_7_start_eq : (some (angleStart row27704Pattern row27704Cuts (206373934487043, 206743370393976))) = box27704_7_start := by decide +kernel

def box27704_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_7_start.bind (run row27704Orientation.signs 7 0x321021303210a6b586b365b3b963))).map Grid.toRows)
def box27704_7_gram0_run0 : Option (Grid 12) := box27704_7_gram0_run0Rows.map Grid.ofRows
theorem box27704_7_gram0_run0_eq : (box27704_7_start.bind (run row27704Orientation.signs 7 0x321021303210a6b586b365b3b963)) = box27704_7_gram0_run0 := by decide +kernel

theorem box27704_7_gram0_run : box27704_7_start.bind (run row27704Orientation.signs 7 0x321021303210a6b586b365b3b963) = box27704_7_gram0_run0 :=
  box27704_7_gram0_run0_eq

def box27704_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_run0 0 0 0 8 (116139792878994) false).map Grid.toRows)
def box27704_7_gram0_left : Option (Grid 12) := box27704_7_gram0_leftRows.map Grid.ofRows
theorem box27704_7_gram0_left_eq : splitChild? row27704Orientation.signs box27704_7_gram0_run0 0 0 0 8 (116139792878994) false = box27704_7_gram0_left := by decide +kernel

def box27704_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_7_gram0_run0 0 0 0 8 (116139792878994) true).map Grid.toRows)
def box27704_7_gram0_right : Option (Grid 12) := box27704_7_gram0_rightRows.map Grid.ofRows
theorem box27704_7_gram0_right_eq : splitChild? row27704Orientation.signs box27704_7_gram0_run0 0 0 0 8 (116139792878994) true = box27704_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
