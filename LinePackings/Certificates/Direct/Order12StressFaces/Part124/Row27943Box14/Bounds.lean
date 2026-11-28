module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27943_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27943_14_start : Option (Grid 12) := box27943_14_startRows.map Grid.ofRows
theorem box27943_14_start_eq : (some (angleStart row27943Pattern row27943Cuts (208959985835573, 209329421742506))) = box27943_14_start := by decide +kernel

def box27943_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_start.bind (run row27943Orientation.signs 11 0x21303210213032102130321021303210ba9521303210))).map Grid.toRows)
def box27943_14_gram0_run0 : Option (Grid 12) := box27943_14_gram0_run0Rows.map Grid.ofRows
theorem box27943_14_gram0_run0_eq : (box27943_14_start.bind (run row27943Orientation.signs 11 0x21303210213032102130321021303210ba9521303210)) = box27943_14_gram0_run0 := by decide +kernel

theorem box27943_14_gram0_run : box27943_14_start.bind (run row27943Orientation.signs 11 0x21303210213032102130321021303210ba9521303210) = box27943_14_gram0_run0 :=
  box27943_14_gram0_run0_eq

def box27943_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram0_run0 0 0 3 11 (-119053892000608) false).map Grid.toRows)
def box27943_14_gram0_left : Option (Grid 12) := box27943_14_gram0_leftRows.map Grid.ofRows
theorem box27943_14_gram0_left_eq : splitChild? row27943Orientation.signs box27943_14_gram0_run0 0 0 3 11 (-119053892000608) false = box27943_14_gram0_left := by decide +kernel

def box27943_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram0_run0 0 0 3 11 (-119053892000608) true).map Grid.toRows)
def box27943_14_gram0_right : Option (Grid 12) := box27943_14_gram0_rightRows.map Grid.ofRows
theorem box27943_14_gram0_right_eq : splitChild? row27943Orientation.signs box27943_14_gram0_run0 0 0 3 11 (-119053892000608) true = box27943_14_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
