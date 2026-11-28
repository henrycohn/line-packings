module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27928_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27928_15_start : Option (Grid 12) := box27928_15_startRows.map Grid.ofRows
theorem box27928_15_start_eq : (some (angleStart row27928Pattern row27928Cuts (209329421742506, 209698857649439))) = box27928_15_start := by decide +kernel

def box27928_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_start.bind (run row27928Orientation.signs 4 0x5263b65321303210))).map Grid.toRows)
def box27928_15_gram0_run0 : Option (Grid 12) := box27928_15_gram0_run0Rows.map Grid.ofRows
theorem box27928_15_gram0_run0_eq : (box27928_15_start.bind (run row27928Orientation.signs 4 0x5263b65321303210)) = box27928_15_gram0_run0 := by decide +kernel

theorem box27928_15_gram0_run : box27928_15_start.bind (run row27928Orientation.signs 4 0x5263b65321303210) = box27928_15_gram0_run0 :=
  box27928_15_gram0_run0_eq

def box27928_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram0_run0 0 0 1 9 (115906242516301) false).map Grid.toRows)
def box27928_15_gram0_left : Option (Grid 12) := box27928_15_gram0_leftRows.map Grid.ofRows
theorem box27928_15_gram0_left_eq : splitChild? row27928Orientation.signs box27928_15_gram0_run0 0 0 1 9 (115906242516301) false = box27928_15_gram0_left := by decide +kernel

def box27928_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram0_run0 0 0 1 9 (115906242516301) true).map Grid.toRows)
def box27928_15_gram0_right : Option (Grid 12) := box27928_15_gram0_rightRows.map Grid.ofRows
theorem box27928_15_gram0_right_eq : splitChild? row27928Orientation.signs box27928_15_gram0_run0 0 0 1 9 (115906242516301) true = box27928_15_gram0_right := by decide +kernel

def box27928_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram0_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
def box27928_15_gram1_run0 : Option (Grid 12) := box27928_15_gram1_run0Rows.map Grid.ofRows
theorem box27928_15_gram1_run0_eq : (box27928_15_gram0_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_15_gram1_run0 := by decide +kernel

theorem box27928_15_gram1_run : box27928_15_gram0_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_15_gram1_run0 :=
  box27928_15_gram1_run0_eq

def box27928_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram1_run0 0 0 1 6 (98979618026880) false).map Grid.toRows)
def box27928_15_gram1_left : Option (Grid 12) := box27928_15_gram1_leftRows.map Grid.ofRows
theorem box27928_15_gram1_left_eq : splitChild? row27928Orientation.signs box27928_15_gram1_run0 0 0 1 6 (98979618026880) false = box27928_15_gram1_left := by decide +kernel

def box27928_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram1_run0 0 0 1 6 (98979618026880) true).map Grid.toRows)
def box27928_15_gram1_right : Option (Grid 12) := box27928_15_gram1_rightRows.map Grid.ofRows
theorem box27928_15_gram1_right_eq : splitChild? row27928Orientation.signs box27928_15_gram1_run0 0 0 1 6 (98979618026880) true = box27928_15_gram1_right := by decide +kernel

theorem box27928_15_gram2_run : box27928_15_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_15_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_15_gram1_left

def box27928_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram1_left 0 0 1 9 (74830063046596) false).map Grid.toRows)
def box27928_15_gram2_left : Option (Grid 12) := box27928_15_gram2_leftRows.map Grid.ofRows
theorem box27928_15_gram2_left_eq : splitChild? row27928Orientation.signs box27928_15_gram1_left 0 0 1 9 (74830063046596) false = box27928_15_gram2_left := by decide +kernel

def box27928_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram1_left 0 0 1 9 (74830063046596) true).map Grid.toRows)
def box27928_15_gram2_right : Option (Grid 12) := box27928_15_gram2_rightRows.map Grid.ofRows
theorem box27928_15_gram2_right_eq : splitChild? row27928Orientation.signs box27928_15_gram1_left 0 0 1 9 (74830063046596) true = box27928_15_gram2_right := by decide +kernel

def box27928_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190))).map Grid.toRows)
def box27928_15_gram3_run0 : Option (Grid 12) := box27928_15_gram3_run0Rows.map Grid.ofRows
theorem box27928_15_gram3_run0_eq : (box27928_15_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190)) = box27928_15_gram3_run0 := by decide +kernel

theorem box27928_15_gram3_run : box27928_15_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190) = box27928_15_gram3_run0 :=
  box27928_15_gram3_run0_eq

def box27928_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_run0 0 0 1 6 (64427994990241) false).map Grid.toRows)
def box27928_15_gram3_left : Option (Grid 12) := box27928_15_gram3_leftRows.map Grid.ofRows
theorem box27928_15_gram3_left_eq : splitChild? row27928Orientation.signs box27928_15_gram3_run0 0 0 1 6 (64427994990241) false = box27928_15_gram3_left := by decide +kernel

def box27928_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_run0 0 0 1 6 (64427994990241) true).map Grid.toRows)
def box27928_15_gram3_right : Option (Grid 12) := box27928_15_gram3_rightRows.map Grid.ofRows
theorem box27928_15_gram3_right_eq : splitChild? row27928Orientation.signs box27928_15_gram3_run0 0 0 1 6 (64427994990241) true = box27928_15_gram3_right := by decide +kernel

theorem box27928_15_gram11_run : box27928_15_gram3_right.bind (run row27928Orientation.signs 0 0x0) = box27928_15_gram3_right :=
  run_from_zero row27928Orientation.signs 0 box27928_15_gram3_right

def box27928_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_right 0 0 1 9 (54291973311744) false).map Grid.toRows)
def box27928_15_gram11_left : Option (Grid 12) := box27928_15_gram11_leftRows.map Grid.ofRows
theorem box27928_15_gram11_left_eq : splitChild? row27928Orientation.signs box27928_15_gram3_right 0 0 1 9 (54291973311744) false = box27928_15_gram11_left := by decide +kernel

def box27928_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram3_right 0 0 1 9 (54291973311744) true).map Grid.toRows)
def box27928_15_gram11_right : Option (Grid 12) := box27928_15_gram11_rightRows.map Grid.ofRows
theorem box27928_15_gram11_right_eq : splitChild? row27928Orientation.signs box27928_15_gram3_right 0 0 1 9 (54291973311744) true = box27928_15_gram11_right := by decide +kernel

def box27928_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_15_gram2_right.bind (run row27928Orientation.signs 2 0x81939031))).map Grid.toRows)
def box27928_15_gram32_run0 : Option (Grid 12) := box27928_15_gram32_run0Rows.map Grid.ofRows
theorem box27928_15_gram32_run0_eq : (box27928_15_gram2_right.bind (run row27928Orientation.signs 2 0x81939031)) = box27928_15_gram32_run0 := by decide +kernel

theorem box27928_15_gram32_run : box27928_15_gram2_right.bind (run row27928Orientation.signs 2 0x81939031) = box27928_15_gram32_run0 :=
  box27928_15_gram32_run0_eq

def box27928_15_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram32_run0 0 0 1 6 (64427994990241) false).map Grid.toRows)
def box27928_15_gram32_left : Option (Grid 12) := box27928_15_gram32_leftRows.map Grid.ofRows
theorem box27928_15_gram32_left_eq : splitChild? row27928Orientation.signs box27928_15_gram32_run0 0 0 1 6 (64427994990241) false = box27928_15_gram32_left := by decide +kernel

def box27928_15_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_15_gram32_run0 0 0 1 6 (64427994990241) true).map Grid.toRows)
def box27928_15_gram32_right : Option (Grid 12) := box27928_15_gram32_rightRows.map Grid.ofRows
theorem box27928_15_gram32_right_eq : splitChild? row27928Orientation.signs box27928_15_gram32_run0 0 0 1 6 (64427994990241) true = box27928_15_gram32_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
