module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12898_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box12898_10_start : Option (Grid 12) := box12898_10_startRows.map Grid.ofRows
theorem box12898_10_start_eq : (some (angleStart row12898Pattern row12898Cuts (207482242207841, 207851678114774))) = box12898_10_start := by decide +kernel

def box12898_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_10_start.bind (run row12898Orientation.signs 9 0x21303260603232606032a942b295a2637263))).map Grid.toRows)
def box12898_10_gram0_run0 : Option (Grid 12) := box12898_10_gram0_run0Rows.map Grid.ofRows
theorem box12898_10_gram0_run0_eq : (box12898_10_start.bind (run row12898Orientation.signs 9 0x21303260603232606032a942b295a2637263)) = box12898_10_gram0_run0 := by decide +kernel

theorem box12898_10_gram0_run : box12898_10_start.bind (run row12898Orientation.signs 9 0x21303260603232606032a942b295a2637263) = box12898_10_gram0_run0 :=
  box12898_10_gram0_run0_eq

def box12898_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram0_run0 0 0 6 7 (116128698489512) false).map Grid.toRows)
def box12898_10_gram0_left : Option (Grid 12) := box12898_10_gram0_leftRows.map Grid.ofRows
theorem box12898_10_gram0_left_eq : splitChild? row12898Orientation.signs box12898_10_gram0_run0 0 0 6 7 (116128698489512) false = box12898_10_gram0_left := by decide +kernel

def box12898_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram0_run0 0 0 6 7 (116128698489512) true).map Grid.toRows)
def box12898_10_gram0_right : Option (Grid 12) := box12898_10_gram0_rightRows.map Grid.ofRows
theorem box12898_10_gram0_right_eq : splitChild? row12898Orientation.signs box12898_10_gram0_run0 0 0 6 7 (116128698489512) true = box12898_10_gram0_right := by decide +kernel

theorem box12898_10_gram1_run : box12898_10_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_10_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_10_gram0_left

def box12898_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram0_left 0 0 7 8 (117061413710058) false).map Grid.toRows)
def box12898_10_gram1_left : Option (Grid 12) := box12898_10_gram1_leftRows.map Grid.ofRows
theorem box12898_10_gram1_left_eq : splitChild? row12898Orientation.signs box12898_10_gram0_left 0 0 7 8 (117061413710058) false = box12898_10_gram1_left := by decide +kernel

def box12898_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_10_gram0_left 0 0 7 8 (117061413710058) true).map Grid.toRows)
def box12898_10_gram1_right : Option (Grid 12) := box12898_10_gram1_rightRows.map Grid.ofRows
theorem box12898_10_gram1_right_eq : splitChild? row12898Orientation.signs box12898_10_gram0_left 0 0 7 8 (117061413710058) true = box12898_10_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
