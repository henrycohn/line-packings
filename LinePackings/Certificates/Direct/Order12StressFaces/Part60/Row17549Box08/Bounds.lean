module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17549_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box17549_8_start : Option (Grid 12) := box17549_8_startRows.map Grid.ofRows
theorem box17549_8_start_eq : (some (angleStart row17549Pattern row17549Cuts (206743370393976, 207112806300908))) = box17549_8_start := by decide +kernel

theorem box17549_8_gram0_run : box17549_8_start.bind (run row17549Orientation.signs 0 0x0) = box17549_8_start :=
  run_from_zero row17549Orientation.signs 0 box17549_8_start

def box17549_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_8_start 0 0 1 5 (116833522949415) false).map Grid.toRows)
def box17549_8_gram0_left : Option (Grid 12) := box17549_8_gram0_leftRows.map Grid.ofRows
theorem box17549_8_gram0_left_eq : splitChild? row17549Orientation.signs box17549_8_start 0 0 1 5 (116833522949415) false = box17549_8_gram0_left := by decide +kernel

def box17549_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_8_start 0 0 1 5 (116833522949415) true).map Grid.toRows)
def box17549_8_gram0_right : Option (Grid 12) := box17549_8_gram0_rightRows.map Grid.ofRows
theorem box17549_8_gram0_right_eq : splitChild? row17549Orientation.signs box17549_8_start 0 0 1 5 (116833522949415) true = box17549_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
