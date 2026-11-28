module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27928_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27928_10_start : Option (Grid 12) := box27928_10_startRows.map Grid.ofRows
theorem box27928_10_start_eq : (some (angleStart row27928Pattern row27928Cuts (207482242207841, 207851678114774))) = box27928_10_start := by decide +kernel

def box27928_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_start.bind (run row27928Orientation.signs 6 0x21303210213032105263b653))).map Grid.toRows)
def box27928_10_gram0_run0 : Option (Grid 12) := box27928_10_gram0_run0Rows.map Grid.ofRows
theorem box27928_10_gram0_run0_eq : (box27928_10_start.bind (run row27928Orientation.signs 6 0x21303210213032105263b653)) = box27928_10_gram0_run0 := by decide +kernel

theorem box27928_10_gram0_run : box27928_10_start.bind (run row27928Orientation.signs 6 0x21303210213032105263b653) = box27928_10_gram0_run0 :=
  box27928_10_gram0_run0_eq

def box27928_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram0_run0 0 0 1 9 (115619683091268) false).map Grid.toRows)
def box27928_10_gram0_left : Option (Grid 12) := box27928_10_gram0_leftRows.map Grid.ofRows
theorem box27928_10_gram0_left_eq : splitChild? row27928Orientation.signs box27928_10_gram0_run0 0 0 1 9 (115619683091268) false = box27928_10_gram0_left := by decide +kernel

def box27928_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram0_run0 0 0 1 9 (115619683091268) true).map Grid.toRows)
def box27928_10_gram0_right : Option (Grid 12) := box27928_10_gram0_rightRows.map Grid.ofRows
theorem box27928_10_gram0_right_eq : splitChild? row27928Orientation.signs box27928_10_gram0_run0 0 0 1 9 (115619683091268) true = box27928_10_gram0_right := by decide +kernel

def box27928_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_10_gram0_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
def box27928_10_gram1_run0 : Option (Grid 12) := box27928_10_gram1_run0Rows.map Grid.ofRows
theorem box27928_10_gram1_run0_eq : (box27928_10_gram0_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_10_gram1_run0 := by decide +kernel

theorem box27928_10_gram1_run : box27928_10_gram0_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_10_gram1_run0 :=
  box27928_10_gram1_run0_eq

def box27928_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram1_run0 0 0 1 6 (94011107858343) false).map Grid.toRows)
def box27928_10_gram1_left : Option (Grid 12) := box27928_10_gram1_leftRows.map Grid.ofRows
theorem box27928_10_gram1_left_eq : splitChild? row27928Orientation.signs box27928_10_gram1_run0 0 0 1 6 (94011107858343) false = box27928_10_gram1_left := by decide +kernel

def box27928_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram1_run0 0 0 1 6 (94011107858343) true).map Grid.toRows)
def box27928_10_gram1_right : Option (Grid 12) := box27928_10_gram1_rightRows.map Grid.ofRows
theorem box27928_10_gram1_right_eq : splitChild? row27928Orientation.signs box27928_10_gram1_run0 0 0 1 6 (94011107858343) true = box27928_10_gram1_right := by decide +kernel

theorem box27928_10_gram2_run : box27928_10_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_10_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_10_gram1_left

def box27928_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram1_left 0 0 1 9 (72108931745805) false).map Grid.toRows)
def box27928_10_gram2_left : Option (Grid 12) := box27928_10_gram2_leftRows.map Grid.ofRows
theorem box27928_10_gram2_left_eq : splitChild? row27928Orientation.signs box27928_10_gram1_left 0 0 1 9 (72108931745805) false = box27928_10_gram2_left := by decide +kernel

def box27928_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_10_gram1_left 0 0 1 9 (72108931745805) true).map Grid.toRows)
def box27928_10_gram2_right : Option (Grid 12) := box27928_10_gram2_rightRows.map Grid.ofRows
theorem box27928_10_gram2_right_eq : splitChild? row27928Orientation.signs box27928_10_gram1_left 0 0 1 9 (72108931745805) true = box27928_10_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
