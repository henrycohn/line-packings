module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30396_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box30396_12_start : Option (Grid 12) := box30396_12_startRows.map Grid.ofRows
theorem box30396_12_start_eq : (some (angleStart row30396Pattern row30396Cuts (208959985835573, 209329421742506))) = box30396_12_start := by decide +kernel

def box30396_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_start.bind (run row30396Orientation.signs 11 0x6032326060328295b693a2637263a0637063b392a081))).map Grid.toRows)
def box30396_12_gram0_run0 : Option (Grid 12) := box30396_12_gram0_run0Rows.map Grid.ofRows
theorem box30396_12_gram0_run0_eq : (box30396_12_start.bind (run row30396Orientation.signs 11 0x6032326060328295b693a2637263a0637063b392a081)) = box30396_12_gram0_run0 := by decide +kernel

theorem box30396_12_gram0_run : box30396_12_start.bind (run row30396Orientation.signs 11 0x6032326060328295b693a2637263a0637063b392a081) = box30396_12_gram0_run0 :=
  box30396_12_gram0_run0_eq

def box30396_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram0_run0 0 0 0 6 (70628218400458) false).map Grid.toRows)
def box30396_12_gram0_left : Option (Grid 12) := box30396_12_gram0_leftRows.map Grid.ofRows
theorem box30396_12_gram0_left_eq : splitChild? row30396Orientation.signs box30396_12_gram0_run0 0 0 0 6 (70628218400458) false = box30396_12_gram0_left := by decide +kernel

def box30396_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram0_run0 0 0 0 6 (70628218400458) true).map Grid.toRows)
def box30396_12_gram0_right : Option (Grid 12) := box30396_12_gram0_rightRows.map Grid.ofRows
theorem box30396_12_gram0_right_eq : splitChild? row30396Orientation.signs box30396_12_gram0_run0 0 0 0 6 (70628218400458) true = box30396_12_gram0_right := by decide +kernel

def box30396_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_12_gram0_left.bind (run row30396Orientation.signs 2 0x90866120))).map Grid.toRows)
def box30396_12_gram1_run0 : Option (Grid 12) := box30396_12_gram1_run0Rows.map Grid.ofRows
theorem box30396_12_gram1_run0_eq : (box30396_12_gram0_left.bind (run row30396Orientation.signs 2 0x90866120)) = box30396_12_gram1_run0 := by decide +kernel

theorem box30396_12_gram1_run : box30396_12_gram0_left.bind (run row30396Orientation.signs 2 0x90866120) = box30396_12_gram1_run0 :=
  box30396_12_gram1_run0_eq

def box30396_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram1_run0 0 0 0 6 (49703290329584) false).map Grid.toRows)
def box30396_12_gram1_left : Option (Grid 12) := box30396_12_gram1_leftRows.map Grid.ofRows
theorem box30396_12_gram1_left_eq : splitChild? row30396Orientation.signs box30396_12_gram1_run0 0 0 0 6 (49703290329584) false = box30396_12_gram1_left := by decide +kernel

def box30396_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_12_gram1_run0 0 0 0 6 (49703290329584) true).map Grid.toRows)
def box30396_12_gram1_right : Option (Grid 12) := box30396_12_gram1_rightRows.map Grid.ofRows
theorem box30396_12_gram1_right_eq : splitChild? row30396Orientation.signs box30396_12_gram1_run0 0 0 0 6 (49703290329584) true = box30396_12_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
