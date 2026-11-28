module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27928_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
def box27928_4_start : Option (Grid 12) := box27928_4_startRows.map Grid.ofRows
theorem box27928_4_start_eq : (some (angleStart row27928Pattern row27928Cuts (205265626766245, 205635062673177))) = box27928_4_start := by decide +kernel

def box27928_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_start.bind (run row27928Orientation.signs 8 0x213032102130321021303210b398b653))).map Grid.toRows)
def box27928_4_gram0_run0 : Option (Grid 12) := box27928_4_gram0_run0Rows.map Grid.ofRows
theorem box27928_4_gram0_run0_eq : (box27928_4_start.bind (run row27928Orientation.signs 8 0x213032102130321021303210b398b653)) = box27928_4_gram0_run0 := by decide +kernel

theorem box27928_4_gram0_run : box27928_4_start.bind (run row27928Orientation.signs 8 0x213032102130321021303210b398b653) = box27928_4_gram0_run0 :=
  box27928_4_gram0_run0_eq

def box27928_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram0_run0 0 0 1 9 (114066519206825) false).map Grid.toRows)
def box27928_4_gram0_left : Option (Grid 12) := box27928_4_gram0_leftRows.map Grid.ofRows
theorem box27928_4_gram0_left_eq : splitChild? row27928Orientation.signs box27928_4_gram0_run0 0 0 1 9 (114066519206825) false = box27928_4_gram0_left := by decide +kernel

def box27928_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram0_run0 0 0 1 9 (114066519206825) true).map Grid.toRows)
def box27928_4_gram0_right : Option (Grid 12) := box27928_4_gram0_rightRows.map Grid.ofRows
theorem box27928_4_gram0_right_eq : splitChild? row27928Orientation.signs box27928_4_gram0_run0 0 0 1 9 (114066519206825) true = box27928_4_gram0_right := by decide +kernel

def box27928_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_4_gram0_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
def box27928_4_gram1_run0 : Option (Grid 12) := box27928_4_gram1_run0Rows.map Grid.ofRows
theorem box27928_4_gram1_run0_eq : (box27928_4_gram0_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_4_gram1_run0 := by decide +kernel

theorem box27928_4_gram1_run : box27928_4_gram0_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_4_gram1_run0 :=
  box27928_4_gram1_run0_eq

def box27928_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram1_run0 0 0 1 6 (88296095518898) false).map Grid.toRows)
def box27928_4_gram1_left : Option (Grid 12) := box27928_4_gram1_leftRows.map Grid.ofRows
theorem box27928_4_gram1_left_eq : splitChild? row27928Orientation.signs box27928_4_gram1_run0 0 0 1 6 (88296095518898) false = box27928_4_gram1_left := by decide +kernel

def box27928_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_4_gram1_run0 0 0 1 6 (88296095518898) true).map Grid.toRows)
def box27928_4_gram1_right : Option (Grid 12) := box27928_4_gram1_rightRows.map Grid.ofRows
theorem box27928_4_gram1_right_eq : splitChild? row27928Orientation.signs box27928_4_gram1_run0 0 0 1 6 (88296095518898) true = box27928_4_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
