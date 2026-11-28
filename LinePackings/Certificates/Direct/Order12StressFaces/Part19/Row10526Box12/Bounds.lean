module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10526Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10526 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box10526_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10526Pattern row10526Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box10526_12_start : Option (Grid 12) := box10526_12_startRows.map Grid.ofRows
theorem box10526_12_start_eq : (some (angleStart row10526Pattern row10526Cuts (208221114021707, 208590549928640))) = box10526_12_start := by decide +kernel

def box10526_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10526_12_start.bind (run row10526Orientation.signs 4 0x2130a08372633260))).map Grid.toRows)
def box10526_12_gram0_run0 : Option (Grid 12) := box10526_12_gram0_run0Rows.map Grid.ofRows
theorem box10526_12_gram0_run0_eq : (box10526_12_start.bind (run row10526Orientation.signs 4 0x2130a08372633260)) = box10526_12_gram0_run0 := by decide +kernel

theorem box10526_12_gram0_run : box10526_12_start.bind (run row10526Orientation.signs 4 0x2130a08372633260) = box10526_12_gram0_run0 :=
  box10526_12_gram0_run0_eq

def box10526_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_12_gram0_run0 0 0 4 7 (-115134239152676) false).map Grid.toRows)
def box10526_12_gram0_left : Option (Grid 12) := box10526_12_gram0_leftRows.map Grid.ofRows
theorem box10526_12_gram0_left_eq : splitChild? row10526Orientation.signs box10526_12_gram0_run0 0 0 4 7 (-115134239152676) false = box10526_12_gram0_left := by decide +kernel

def box10526_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10526Orientation.signs box10526_12_gram0_run0 0 0 4 7 (-115134239152676) true).map Grid.toRows)
def box10526_12_gram0_right : Option (Grid 12) := box10526_12_gram0_rightRows.map Grid.ofRows
theorem box10526_12_gram0_right_eq : splitChild? row10526Orientation.signs box10526_12_gram0_run0 0 0 4 7 (-115134239152676) true = box10526_12_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
