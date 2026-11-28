module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27928_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box27928_8_start : Option (Grid 12) := box27928_8_startRows.map Grid.ofRows
theorem box27928_8_start_eq : (some (angleStart row27928Pattern row27928Cuts (206743370393976, 207112806300908))) = box27928_8_start := by decide +kernel

def box27928_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_start.bind (run row27928Orientation.signs 6 0x21303210b3985263b6532130))).map Grid.toRows)
def box27928_8_gram0_run0 : Option (Grid 12) := box27928_8_gram0_run0Rows.map Grid.ofRows
theorem box27928_8_gram0_run0_eq : (box27928_8_start.bind (run row27928Orientation.signs 6 0x21303210b3985263b6532130)) = box27928_8_gram0_run0 := by decide +kernel

theorem box27928_8_gram0_run : box27928_8_start.bind (run row27928Orientation.signs 6 0x21303210b3985263b6532130) = box27928_8_gram0_run0 :=
  box27928_8_gram0_run0_eq

def box27928_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram0_run0 0 0 1 9 (115467011413866) false).map Grid.toRows)
def box27928_8_gram0_left : Option (Grid 12) := box27928_8_gram0_leftRows.map Grid.ofRows
theorem box27928_8_gram0_left_eq : splitChild? row27928Orientation.signs box27928_8_gram0_run0 0 0 1 9 (115467011413866) false = box27928_8_gram0_left := by decide +kernel

def box27928_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram0_run0 0 0 1 9 (115467011413866) true).map Grid.toRows)
def box27928_8_gram0_right : Option (Grid 12) := box27928_8_gram0_rightRows.map Grid.ofRows
theorem box27928_8_gram0_right_eq : splitChild? row27928Orientation.signs box27928_8_gram0_run0 0 0 1 9 (115467011413866) true = box27928_8_gram0_right := by decide +kernel

def box27928_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_8_gram0_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
def box27928_8_gram1_run0 : Option (Grid 12) := box27928_8_gram1_run0Rows.map Grid.ofRows
theorem box27928_8_gram1_run0_eq : (box27928_8_gram0_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_8_gram1_run0 := by decide +kernel

theorem box27928_8_gram1_run : box27928_8_gram0_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_8_gram1_run0 :=
  box27928_8_gram1_run0_eq

def box27928_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram1_run0 0 0 1 6 (92111543833280) false).map Grid.toRows)
def box27928_8_gram1_left : Option (Grid 12) := box27928_8_gram1_leftRows.map Grid.ofRows
theorem box27928_8_gram1_left_eq : splitChild? row27928Orientation.signs box27928_8_gram1_run0 0 0 1 6 (92111543833280) false = box27928_8_gram1_left := by decide +kernel

def box27928_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram1_run0 0 0 1 6 (92111543833280) true).map Grid.toRows)
def box27928_8_gram1_right : Option (Grid 12) := box27928_8_gram1_rightRows.map Grid.ofRows
theorem box27928_8_gram1_right_eq : splitChild? row27928Orientation.signs box27928_8_gram1_run0 0 0 1 6 (92111543833280) true = box27928_8_gram1_right := by decide +kernel

theorem box27928_8_gram2_run : box27928_8_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_8_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_8_gram1_left

def box27928_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram1_left 0 0 1 9 (71010625505894) false).map Grid.toRows)
def box27928_8_gram2_left : Option (Grid 12) := box27928_8_gram2_leftRows.map Grid.ofRows
theorem box27928_8_gram2_left_eq : splitChild? row27928Orientation.signs box27928_8_gram1_left 0 0 1 9 (71010625505894) false = box27928_8_gram2_left := by decide +kernel

def box27928_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_8_gram1_left 0 0 1 9 (71010625505894) true).map Grid.toRows)
def box27928_8_gram2_right : Option (Grid 12) := box27928_8_gram2_rightRows.map Grid.ofRows
theorem box27928_8_gram2_right_eq : splitChild? row27928Orientation.signs box27928_8_gram1_left 0 0 1 9 (71010625505894) true = box27928_8_gram2_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
