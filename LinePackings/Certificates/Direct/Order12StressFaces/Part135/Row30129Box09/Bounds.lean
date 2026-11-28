module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30129 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30129_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30129Pattern row30129Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box30129_9_start : Option (Grid 12) := box30129_9_startRows.map Grid.ofRows
theorem box30129_9_start_eq : (some (angleStart row30129Pattern row30129Cuts (207112806300908, 207482242207841))) = box30129_9_start := by decide +kernel

def box30129_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_start.bind (run row30129Orientation.signs 3 0x85ba65b282b5))).map Grid.toRows)
def box30129_9_gram0_run0 : Option (Grid 12) := box30129_9_gram0_run0Rows.map Grid.ofRows
theorem box30129_9_gram0_run0_eq : (box30129_9_start.bind (run row30129Orientation.signs 3 0x85ba65b282b5)) = box30129_9_gram0_run0 := by decide +kernel

theorem box30129_9_gram0_run : box30129_9_start.bind (run row30129Orientation.signs 3 0x85ba65b282b5) = box30129_9_gram0_run0 :=
  box30129_9_gram0_run0_eq

def box30129_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_run0 0 0 2 8 (-63055486524495) false).map Grid.toRows)
def box30129_9_gram0_left : Option (Grid 12) := box30129_9_gram0_leftRows.map Grid.ofRows
theorem box30129_9_gram0_left_eq : splitChild? row30129Orientation.signs box30129_9_gram0_run0 0 0 2 8 (-63055486524495) false = box30129_9_gram0_left := by decide +kernel

def box30129_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_run0 0 0 2 8 (-63055486524495) true).map Grid.toRows)
def box30129_9_gram0_right : Option (Grid 12) := box30129_9_gram0_rightRows.map Grid.ofRows
theorem box30129_9_gram0_right_eq : splitChild? row30129Orientation.signs box30129_9_gram0_run0 0 0 2 8 (-63055486524495) true = box30129_9_gram0_right := by decide +kernel

theorem box30129_9_gram1_run : box30129_9_gram0_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram0_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram0_left

def box30129_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_left 0 0 4 5 (117001101917044) false).map Grid.toRows)
def box30129_9_gram1_left : Option (Grid 12) := box30129_9_gram1_leftRows.map Grid.ofRows
theorem box30129_9_gram1_left_eq : splitChild? row30129Orientation.signs box30129_9_gram0_left 0 0 4 5 (117001101917044) false = box30129_9_gram1_left := by decide +kernel

def box30129_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram0_left 0 0 4 5 (117001101917044) true).map Grid.toRows)
def box30129_9_gram1_right : Option (Grid 12) := box30129_9_gram1_rightRows.map Grid.ofRows
theorem box30129_9_gram1_right_eq : splitChild? row30129Orientation.signs box30129_9_gram0_left 0 0 4 5 (117001101917044) true = box30129_9_gram1_right := by decide +kernel

def box30129_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram1_left.bind (run row30129Orientation.signs 1 0x4295))).map Grid.toRows)
def box30129_9_gram2_run0 : Option (Grid 12) := box30129_9_gram2_run0Rows.map Grid.ofRows
theorem box30129_9_gram2_run0_eq : (box30129_9_gram1_left.bind (run row30129Orientation.signs 1 0x4295)) = box30129_9_gram2_run0 := by decide +kernel

theorem box30129_9_gram2_run : box30129_9_gram1_left.bind (run row30129Orientation.signs 1 0x4295) = box30129_9_gram2_run0 :=
  box30129_9_gram2_run0_eq

def box30129_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_run0 0 0 2 8 (-135268864366168) false).map Grid.toRows)
def box30129_9_gram2_left : Option (Grid 12) := box30129_9_gram2_leftRows.map Grid.ofRows
theorem box30129_9_gram2_left_eq : splitChild? row30129Orientation.signs box30129_9_gram2_run0 0 0 2 8 (-135268864366168) false = box30129_9_gram2_left := by decide +kernel

def box30129_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_run0 0 0 2 8 (-135268864366168) true).map Grid.toRows)
def box30129_9_gram2_right : Option (Grid 12) := box30129_9_gram2_rightRows.map Grid.ofRows
theorem box30129_9_gram2_right_eq : splitChild? row30129Orientation.signs box30129_9_gram2_run0 0 0 2 8 (-135268864366168) true = box30129_9_gram2_right := by decide +kernel

theorem box30129_9_gram3_run : box30129_9_gram2_left.bind (run row30129Orientation.signs 0 0x0) = box30129_9_gram2_left :=
  run_from_zero row30129Orientation.signs 0 box30129_9_gram2_left

def box30129_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_left 0 0 5 8 (-84206047216767) false).map Grid.toRows)
def box30129_9_gram3_left : Option (Grid 12) := box30129_9_gram3_leftRows.map Grid.ofRows
theorem box30129_9_gram3_left_eq : splitChild? row30129Orientation.signs box30129_9_gram2_left 0 0 5 8 (-84206047216767) false = box30129_9_gram3_left := by decide +kernel

def box30129_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram2_left 0 0 5 8 (-84206047216767) true).map Grid.toRows)
def box30129_9_gram3_right : Option (Grid 12) := box30129_9_gram3_rightRows.map Grid.ofRows
theorem box30129_9_gram3_right_eq : splitChild? row30129Orientation.signs box30129_9_gram2_left 0 0 5 8 (-84206047216767) true = box30129_9_gram3_right := by decide +kernel

def box30129_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_9_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85))).map Grid.toRows)
def box30129_9_gram4_run0 : Option (Grid 12) := box30129_9_gram4_run0Rows.map Grid.ofRows
theorem box30129_9_gram4_run0_eq : (box30129_9_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85)) = box30129_9_gram4_run0 := by decide +kernel

theorem box30129_9_gram4_run : box30129_9_gram3_left.bind (run row30129Orientation.signs 4 0x85baba8585baba85) = box30129_9_gram4_run0 :=
  box30129_9_gram4_run0_eq

def box30129_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram4_run0 0 0 4 5 (72287998934570) false).map Grid.toRows)
def box30129_9_gram4_left : Option (Grid 12) := box30129_9_gram4_leftRows.map Grid.ofRows
theorem box30129_9_gram4_left_eq : splitChild? row30129Orientation.signs box30129_9_gram4_run0 0 0 4 5 (72287998934570) false = box30129_9_gram4_left := by decide +kernel

def box30129_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_9_gram4_run0 0 0 4 5 (72287998934570) true).map Grid.toRows)
def box30129_9_gram4_right : Option (Grid 12) := box30129_9_gram4_rightRows.map Grid.ofRows
theorem box30129_9_gram4_right_eq : splitChild? row30129Orientation.signs box30129_9_gram4_run0 0 0 4 5 (72287998934570) true = box30129_9_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
