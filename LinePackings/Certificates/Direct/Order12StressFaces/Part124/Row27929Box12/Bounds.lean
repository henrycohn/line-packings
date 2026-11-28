module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27929_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27929Pattern row27929Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box27929_12_start : Option (Grid 12) := box27929_12_startRows.map Grid.ofRows
theorem box27929_12_start_eq : (some (angleStart row27929Pattern row27929Cuts (208590549928640, 208959985835573))) = box27929_12_start := by decide +kernel

def box27929_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481))).map Grid.toRows)
def box27929_12_gram0_run0 : Option (Grid 12) := box27929_12_gram0_run0Rows.map Grid.ofRows
theorem box27929_12_gram0_run0_eq : (box27929_12_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481)) = box27929_12_gram0_run0 := by decide +kernel

theorem box27929_12_gram0_run : box27929_12_start.bind (run row27929Orientation.signs 5 0xa784a184756370926481) = box27929_12_gram0_run0 :=
  box27929_12_gram0_run0_eq

def box27929_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram0_run0 0 0 3 7 (120321873988820) false).map Grid.toRows)
def box27929_12_gram0_left : Option (Grid 12) := box27929_12_gram0_leftRows.map Grid.ofRows
theorem box27929_12_gram0_left_eq : splitChild? row27929Orientation.signs box27929_12_gram0_run0 0 0 3 7 (120321873988820) false = box27929_12_gram0_left := by decide +kernel

def box27929_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram0_run0 0 0 3 7 (120321873988820) true).map Grid.toRows)
def box27929_12_gram0_right : Option (Grid 12) := box27929_12_gram0_rightRows.map Grid.ofRows
theorem box27929_12_gram0_right_eq : splitChild? row27929Orientation.signs box27929_12_gram0_run0 0 0 3 7 (120321873988820) true = box27929_12_gram0_right := by decide +kernel

theorem box27929_12_gram1_run : box27929_12_gram0_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram0_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram0_left

def box27929_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram0_left 0 0 0 7 (97621829660532) false).map Grid.toRows)
def box27929_12_gram1_left : Option (Grid 12) := box27929_12_gram1_leftRows.map Grid.ofRows
theorem box27929_12_gram1_left_eq : splitChild? row27929Orientation.signs box27929_12_gram0_left 0 0 0 7 (97621829660532) false = box27929_12_gram1_left := by decide +kernel

def box27929_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram0_left 0 0 0 7 (97621829660532) true).map Grid.toRows)
def box27929_12_gram1_right : Option (Grid 12) := box27929_12_gram1_rightRows.map Grid.ofRows
theorem box27929_12_gram1_right_eq : splitChild? row27929Orientation.signs box27929_12_gram0_left 0 0 0 7 (97621829660532) true = box27929_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
