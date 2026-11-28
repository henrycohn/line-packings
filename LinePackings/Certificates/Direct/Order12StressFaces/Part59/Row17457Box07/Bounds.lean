module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17457Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17457 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17457_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17457Pattern row17457Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box17457_7_start : Option (Grid 12) := box17457_7_startRows.map Grid.ofRows
theorem box17457_7_start_eq : (some (angleStart row17457Pattern row17457Cuts (206373934487043, 206743370393976))) = box17457_7_start := by decide +kernel

def box17457_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17457_7_start.bind (run row17457Orientation.signs 4 0x2130b28791433280))).map Grid.toRows)
def box17457_7_gram0_run0 : Option (Grid 12) := box17457_7_gram0_run0Rows.map Grid.ofRows
theorem box17457_7_gram0_run0_eq : (box17457_7_start.bind (run row17457Orientation.signs 4 0x2130b28791433280)) = box17457_7_gram0_run0 := by decide +kernel

theorem box17457_7_gram0_run : box17457_7_start.bind (run row17457Orientation.signs 4 0x2130b28791433280) = box17457_7_gram0_run0 :=
  box17457_7_gram0_run0_eq

def box17457_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram0_run0 0 0 3 5 (-113944985933378) false).map Grid.toRows)
def box17457_7_gram0_left : Option (Grid 12) := box17457_7_gram0_leftRows.map Grid.ofRows
theorem box17457_7_gram0_left_eq : splitChild? row17457Orientation.signs box17457_7_gram0_run0 0 0 3 5 (-113944985933378) false = box17457_7_gram0_left := by decide +kernel

def box17457_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17457Orientation.signs box17457_7_gram0_run0 0 0 3 5 (-113944985933378) true).map Grid.toRows)
def box17457_7_gram0_right : Option (Grid 12) := box17457_7_gram0_rightRows.map Grid.ofRows
theorem box17457_7_gram0_right_eq : splitChild? row17457Orientation.signs box17457_7_gram0_run0 0 0 3 5 (-113944985933378) true = box17457_7_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
