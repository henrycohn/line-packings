module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30373_10_start : Option (Grid 12) := box30373_10_startRows.map Grid.ofRows
theorem box30373_10_start_eq : (some (angleStart row30373Pattern row30373Cuts (207482242207841, 207851678114774))) = box30373_10_start := by decide +kernel

def box30373_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_start.bind (run row30373Orientation.signs 4 0x95739273a372a072))).map Grid.toRows)
def box30373_10_gram0_run0 : Option (Grid 12) := box30373_10_gram0_run0Rows.map Grid.ofRows
theorem box30373_10_gram0_run0_eq : (box30373_10_start.bind (run row30373Orientation.signs 4 0x95739273a372a072)) = box30373_10_gram0_run0 := by decide +kernel

theorem box30373_10_gram0_run : box30373_10_start.bind (run row30373Orientation.signs 4 0x95739273a372a072) = box30373_10_gram0_run0 :=
  box30373_10_gram0_run0_eq

def box30373_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram0_run0 0 0 0 9 (125033311641218) false).map Grid.toRows)
def box30373_10_gram0_left : Option (Grid 12) := box30373_10_gram0_leftRows.map Grid.ofRows
theorem box30373_10_gram0_left_eq : splitChild? row30373Orientation.signs box30373_10_gram0_run0 0 0 0 9 (125033311641218) false = box30373_10_gram0_left := by decide +kernel

def box30373_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram0_run0 0 0 0 9 (125033311641218) true).map Grid.toRows)
def box30373_10_gram0_right : Option (Grid 12) := box30373_10_gram0_rightRows.map Grid.ofRows
theorem box30373_10_gram0_right_eq : splitChild? row30373Orientation.signs box30373_10_gram0_run0 0 0 0 9 (125033311641218) true = box30373_10_gram0_right := by decide +kernel

theorem box30373_10_gram10_run : box30373_10_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_10_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_10_gram0_right

def box30373_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram0_right 0 0 0 5 (103428245073392) false).map Grid.toRows)
def box30373_10_gram10_left : Option (Grid 12) := box30373_10_gram10_leftRows.map Grid.ofRows
theorem box30373_10_gram10_left_eq : splitChild? row30373Orientation.signs box30373_10_gram0_right 0 0 0 5 (103428245073392) false = box30373_10_gram10_left := by decide +kernel

def box30373_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram0_right 0 0 0 5 (103428245073392) true).map Grid.toRows)
def box30373_10_gram10_right : Option (Grid 12) := box30373_10_gram10_rightRows.map Grid.ofRows
theorem box30373_10_gram10_right_eq : splitChild? row30373Orientation.signs box30373_10_gram0_right 0 0 0 5 (103428245073392) true = box30373_10_gram10_right := by decide +kernel

def box30373_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_10_gram10_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
def box30373_10_gram28_run0 : Option (Grid 12) := box30373_10_gram28_run0Rows.map Grid.ofRows
theorem box30373_10_gram28_run0_eq : (box30373_10_gram10_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_10_gram28_run0 := by decide +kernel

theorem box30373_10_gram28_run : box30373_10_gram10_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_10_gram28_run0 :=
  box30373_10_gram28_run0_eq

def box30373_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram28_run0 0 0 0 9 (166442494877996) false).map Grid.toRows)
def box30373_10_gram28_left : Option (Grid 12) := box30373_10_gram28_leftRows.map Grid.ofRows
theorem box30373_10_gram28_left_eq : splitChild? row30373Orientation.signs box30373_10_gram28_run0 0 0 0 9 (166442494877996) false = box30373_10_gram28_left := by decide +kernel

def box30373_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_10_gram28_run0 0 0 0 9 (166442494877996) true).map Grid.toRows)
def box30373_10_gram28_right : Option (Grid 12) := box30373_10_gram28_rightRows.map Grid.ofRows
theorem box30373_10_gram28_right_eq : splitChild? row30373Orientation.signs box30373_10_gram28_run0 0 0 0 9 (166442494877996) true = box30373_10_gram28_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
