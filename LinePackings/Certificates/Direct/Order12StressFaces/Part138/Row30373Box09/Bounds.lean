module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30373Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30373 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30373_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30373Pattern row30373Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30373_9_start : Option (Grid 12) := box30373_9_startRows.map Grid.ofRows
theorem box30373_9_start_eq : (some (angleStart row30373Pattern row30373Cuts (207112806300908, 207482242207841))) = box30373_9_start := by decide +kernel

def box30373_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_start.bind (run row30373Orientation.signs 3 0x95739273a072))).map Grid.toRows)
def box30373_9_gram0_run0 : Option (Grid 12) := box30373_9_gram0_run0Rows.map Grid.ofRows
theorem box30373_9_gram0_run0_eq : (box30373_9_start.bind (run row30373Orientation.signs 3 0x95739273a072)) = box30373_9_gram0_run0 := by decide +kernel

theorem box30373_9_gram0_run : box30373_9_start.bind (run row30373Orientation.signs 3 0x95739273a072) = box30373_9_gram0_run0 :=
  box30373_9_gram0_run0_eq

def box30373_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram0_run0 0 0 0 9 (123955124046834) false).map Grid.toRows)
def box30373_9_gram0_left : Option (Grid 12) := box30373_9_gram0_leftRows.map Grid.ofRows
theorem box30373_9_gram0_left_eq : splitChild? row30373Orientation.signs box30373_9_gram0_run0 0 0 0 9 (123955124046834) false = box30373_9_gram0_left := by decide +kernel

def box30373_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram0_run0 0 0 0 9 (123955124046834) true).map Grid.toRows)
def box30373_9_gram0_right : Option (Grid 12) := box30373_9_gram0_rightRows.map Grid.ofRows
theorem box30373_9_gram0_right_eq : splitChild? row30373Orientation.signs box30373_9_gram0_run0 0 0 0 9 (123955124046834) true = box30373_9_gram0_right := by decide +kernel

theorem box30373_9_gram8_run : box30373_9_gram0_right.bind (run row30373Orientation.signs 0 0x0) = box30373_9_gram0_right :=
  run_from_zero row30373Orientation.signs 0 box30373_9_gram0_right

def box30373_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram0_right 0 0 0 5 (103616174794937) false).map Grid.toRows)
def box30373_9_gram8_left : Option (Grid 12) := box30373_9_gram8_leftRows.map Grid.ofRows
theorem box30373_9_gram8_left_eq : splitChild? row30373Orientation.signs box30373_9_gram0_right 0 0 0 5 (103616174794937) false = box30373_9_gram8_left := by decide +kernel

def box30373_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram0_right 0 0 0 5 (103616174794937) true).map Grid.toRows)
def box30373_9_gram8_right : Option (Grid 12) := box30373_9_gram8_rightRows.map Grid.ofRows
theorem box30373_9_gram8_right_eq : splitChild? row30373Orientation.signs box30373_9_gram0_right 0 0 0 5 (103616174794937) true = box30373_9_gram8_right := by decide +kernel

def box30373_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30373_9_gram8_right.bind (run row30373Orientation.signs 2 0x32707053))).map Grid.toRows)
def box30373_9_gram24_run0 : Option (Grid 12) := box30373_9_gram24_run0Rows.map Grid.ofRows
theorem box30373_9_gram24_run0_eq : (box30373_9_gram8_right.bind (run row30373Orientation.signs 2 0x32707053)) = box30373_9_gram24_run0 := by decide +kernel

theorem box30373_9_gram24_run : box30373_9_gram8_right.bind (run row30373Orientation.signs 2 0x32707053) = box30373_9_gram24_run0 :=
  box30373_9_gram24_run0_eq

def box30373_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram24_run0 0 0 0 9 (165718683127337) false).map Grid.toRows)
def box30373_9_gram24_left : Option (Grid 12) := box30373_9_gram24_leftRows.map Grid.ofRows
theorem box30373_9_gram24_left_eq : splitChild? row30373Orientation.signs box30373_9_gram24_run0 0 0 0 9 (165718683127337) false = box30373_9_gram24_left := by decide +kernel

def box30373_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30373Orientation.signs box30373_9_gram24_run0 0 0 0 9 (165718683127337) true).map Grid.toRows)
def box30373_9_gram24_right : Option (Grid 12) := box30373_9_gram24_rightRows.map Grid.ofRows
theorem box30373_9_gram24_right_eq : splitChild? row30373Orientation.signs box30373_9_gram24_run0 0 0 0 9 (165718683127337) true = box30373_9_gram24_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
