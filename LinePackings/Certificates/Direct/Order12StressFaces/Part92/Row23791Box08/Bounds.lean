module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box23791_8_start : Option (Grid 12) := box23791_8_startRows.map Grid.ofRows
theorem box23791_8_start_eq : (some (angleStart row23791Pattern row23791Cuts (206743370393976, 207112806300908))) = box23791_8_start := by decide +kernel

def box23791_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_8_start.bind (run row23791Orientation.signs 2 0x73822160))).map Grid.toRows)
def box23791_8_gram0_run0 : Option (Grid 12) := box23791_8_gram0_run0Rows.map Grid.ofRows
theorem box23791_8_gram0_run0_eq : (box23791_8_start.bind (run row23791Orientation.signs 2 0x73822160)) = box23791_8_gram0_run0 := by decide +kernel

theorem box23791_8_gram0_run : box23791_8_start.bind (run row23791Orientation.signs 2 0x73822160) = box23791_8_gram0_run0 :=
  box23791_8_gram0_run0_eq

def box23791_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram0_run0 0 0 0 7 (121448180767880) false).map Grid.toRows)
def box23791_8_gram0_left : Option (Grid 12) := box23791_8_gram0_leftRows.map Grid.ofRows
theorem box23791_8_gram0_left_eq : splitChild? row23791Orientation.signs box23791_8_gram0_run0 0 0 0 7 (121448180767880) false = box23791_8_gram0_left := by decide +kernel

def box23791_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_8_gram0_run0 0 0 0 7 (121448180767880) true).map Grid.toRows)
def box23791_8_gram0_right : Option (Grid 12) := box23791_8_gram0_rightRows.map Grid.ofRows
theorem box23791_8_gram0_right_eq : splitChild? row23791Orientation.signs box23791_8_gram0_run0 0 0 0 7 (121448180767880) true = box23791_8_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
