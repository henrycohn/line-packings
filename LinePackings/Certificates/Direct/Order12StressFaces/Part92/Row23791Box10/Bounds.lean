module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23791 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23791_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23791Pattern row23791Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box23791_10_start : Option (Grid 12) := box23791_10_startRows.map Grid.ofRows
theorem box23791_10_start_eq : (some (angleStart row23791Pattern row23791Cuts (207482242207841, 207851678114774))) = box23791_10_start := by decide +kernel

def box23791_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_start.bind (run row23791Orientation.signs 1 0x7382))).map Grid.toRows)
def box23791_10_gram0_run0 : Option (Grid 12) := box23791_10_gram0_run0Rows.map Grid.ofRows
theorem box23791_10_gram0_run0_eq : (box23791_10_start.bind (run row23791Orientation.signs 1 0x7382)) = box23791_10_gram0_run0 := by decide +kernel

theorem box23791_10_gram0_run : box23791_10_start.bind (run row23791Orientation.signs 1 0x7382) = box23791_10_gram0_run0 :=
  box23791_10_gram0_run0_eq

def box23791_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram0_run0 0 0 0 7 (123287682577972) false).map Grid.toRows)
def box23791_10_gram0_left : Option (Grid 12) := box23791_10_gram0_leftRows.map Grid.ofRows
theorem box23791_10_gram0_left_eq : splitChild? row23791Orientation.signs box23791_10_gram0_run0 0 0 0 7 (123287682577972) false = box23791_10_gram0_left := by decide +kernel

def box23791_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram0_run0 0 0 0 7 (123287682577972) true).map Grid.toRows)
def box23791_10_gram0_right : Option (Grid 12) := box23791_10_gram0_rightRows.map Grid.ofRows
theorem box23791_10_gram0_right_eq : splitChild? row23791Orientation.signs box23791_10_gram0_run0 0 0 0 7 (123287682577972) true = box23791_10_gram0_right := by decide +kernel

def box23791_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram0_left.bind (run row23791Orientation.signs 5 0x70823210213032102160))).map Grid.toRows)
def box23791_10_gram1_run0 : Option (Grid 12) := box23791_10_gram1_run0Rows.map Grid.ofRows
theorem box23791_10_gram1_run0_eq : (box23791_10_gram0_left.bind (run row23791Orientation.signs 5 0x70823210213032102160)) = box23791_10_gram1_run0 := by decide +kernel

theorem box23791_10_gram1_run : box23791_10_gram0_left.bind (run row23791Orientation.signs 5 0x70823210213032102160) = box23791_10_gram1_run0 :=
  box23791_10_gram1_run0_eq

def box23791_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram1_run0 0 0 0 7 (81005721098236) false).map Grid.toRows)
def box23791_10_gram1_left : Option (Grid 12) := box23791_10_gram1_leftRows.map Grid.ofRows
theorem box23791_10_gram1_left_eq : splitChild? row23791Orientation.signs box23791_10_gram1_run0 0 0 0 7 (81005721098236) false = box23791_10_gram1_left := by decide +kernel

def box23791_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram1_run0 0 0 0 7 (81005721098236) true).map Grid.toRows)
def box23791_10_gram1_right : Option (Grid 12) := box23791_10_gram1_rightRows.map Grid.ofRows
theorem box23791_10_gram1_right_eq : splitChild? row23791Orientation.signs box23791_10_gram1_run0 0 0 0 7 (81005721098236) true = box23791_10_gram1_right := by decide +kernel

theorem box23791_10_gram32_run : box23791_10_gram0_right.bind (run row23791Orientation.signs 0 0x0) = box23791_10_gram0_right :=
  run_from_zero row23791Orientation.signs 0 box23791_10_gram0_right

def box23791_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram0_right 0 0 0 7 (165569680346373) false).map Grid.toRows)
def box23791_10_gram32_left : Option (Grid 12) := box23791_10_gram32_leftRows.map Grid.ofRows
theorem box23791_10_gram32_left_eq : splitChild? row23791Orientation.signs box23791_10_gram0_right 0 0 0 7 (165569680346373) false = box23791_10_gram32_left := by decide +kernel

def box23791_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram0_right 0 0 0 7 (165569680346373) true).map Grid.toRows)
def box23791_10_gram32_right : Option (Grid 12) := box23791_10_gram32_rightRows.map Grid.ofRows
theorem box23791_10_gram32_right_eq : splitChild? row23791Orientation.signs box23791_10_gram0_right 0 0 0 7 (165569680346373) true = box23791_10_gram32_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
