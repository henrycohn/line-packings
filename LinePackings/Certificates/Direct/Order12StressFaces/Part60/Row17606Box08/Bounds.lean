module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17606 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17606_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17606Pattern row17606Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box17606_8_start : Option (Grid 12) := box17606_8_startRows.map Grid.ofRows
theorem box17606_8_start_eq : (some (angleStart row17606Pattern row17606Cuts (206743370393976, 207112806300908))) = box17606_8_start := by decide +kernel

def box17606_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_8_start.bind (run row17606Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
def box17606_8_gram0_run0 : Option (Grid 12) := box17606_8_gram0_run0Rows.map Grid.ofRows
theorem box17606_8_gram0_run0_eq : (box17606_8_start.bind (run row17606Orientation.signs 4 0x2130321021303210)) = box17606_8_gram0_run0 := by decide +kernel

theorem box17606_8_gram0_run : box17606_8_start.bind (run row17606Orientation.signs 4 0x2130321021303210) = box17606_8_gram0_run0 :=
  box17606_8_gram0_run0_eq

def box17606_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram0_run0 0 0 0 5 (116833522949415) false).map Grid.toRows)
def box17606_8_gram0_left : Option (Grid 12) := box17606_8_gram0_leftRows.map Grid.ofRows
theorem box17606_8_gram0_left_eq : splitChild? row17606Orientation.signs box17606_8_gram0_run0 0 0 0 5 (116833522949415) false = box17606_8_gram0_left := by decide +kernel

def box17606_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_8_gram0_run0 0 0 0 5 (116833522949415) true).map Grid.toRows)
def box17606_8_gram0_right : Option (Grid 12) := box17606_8_gram0_rightRows.map Grid.ofRows
theorem box17606_8_gram0_right_eq : splitChild? row17606Orientation.signs box17606_8_gram0_run0 0 0 0 5 (116833522949415) true = box17606_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
