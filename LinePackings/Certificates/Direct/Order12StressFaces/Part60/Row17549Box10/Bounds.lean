module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box17549_10_start : Option (Grid 12) := box17549_10_startRows.map Grid.ofRows
theorem box17549_10_start_eq : (some (angleStart row17549Pattern row17549Cuts (207482242207841, 207851678114774))) = box17549_10_start := by decide +kernel

theorem box17549_10_gram0_run : box17549_10_start.bind (run row17549Orientation.signs 0 0x0) = box17549_10_start :=
  run_from_zero row17549Orientation.signs 0 box17549_10_start

def box17549_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_start 0 0 1 5 (118224929257558) false).map Grid.toRows)
def box17549_10_gram0_left : Option (Grid 12) := box17549_10_gram0_leftRows.map Grid.ofRows
theorem box17549_10_gram0_left_eq : splitChild? row17549Orientation.signs box17549_10_start 0 0 1 5 (118224929257558) false = box17549_10_gram0_left := by decide +kernel

def box17549_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_start 0 0 1 5 (118224929257558) true).map Grid.toRows)
def box17549_10_gram0_right : Option (Grid 12) := box17549_10_gram0_rightRows.map Grid.ofRows
theorem box17549_10_gram0_right_eq : splitChild? row17549Orientation.signs box17549_10_start 0 0 1 5 (118224929257558) true = box17549_10_gram0_right := by decide +kernel

theorem box17549_10_gram4_run : box17549_10_gram0_right.bind (run row17549Orientation.signs 0 0x0) = box17549_10_gram0_right :=
  run_from_zero row17549Orientation.signs 0 box17549_10_gram0_right

def box17549_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram0_right 0 0 1 2 (89150402626726) false).map Grid.toRows)
def box17549_10_gram4_left : Option (Grid 12) := box17549_10_gram4_leftRows.map Grid.ofRows
theorem box17549_10_gram4_left_eq : splitChild? row17549Orientation.signs box17549_10_gram0_right 0 0 1 2 (89150402626726) false = box17549_10_gram4_left := by decide +kernel

def box17549_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_10_gram0_right 0 0 1 2 (89150402626726) true).map Grid.toRows)
def box17549_10_gram4_right : Option (Grid 12) := box17549_10_gram4_rightRows.map Grid.ofRows
theorem box17549_10_gram4_right_eq : splitChild? row17549Orientation.signs box17549_10_gram0_right 0 0 1 2 (89150402626726) true = box17549_10_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
