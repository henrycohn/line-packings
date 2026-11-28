module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27928_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27928Pattern row27928Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27928_14_start : Option (Grid 12) := box27928_14_startRows.map Grid.ofRows
theorem box27928_14_start_eq : (some (angleStart row27928Pattern row27928Cuts (208959985835573, 209329421742506))) = box27928_14_start := by decide +kernel

def box27928_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_start.bind (run row27928Orientation.signs 3 0x21305263b653))).map Grid.toRows)
def box27928_14_gram0_run0 : Option (Grid 12) := box27928_14_gram0_run0Rows.map Grid.ofRows
theorem box27928_14_gram0_run0_eq : (box27928_14_start.bind (run row27928Orientation.signs 3 0x21305263b653)) = box27928_14_gram0_run0 := by decide +kernel

theorem box27928_14_gram0_run : box27928_14_start.bind (run row27928Orientation.signs 3 0x21305263b653) = box27928_14_gram0_run0 :=
  box27928_14_gram0_run0_eq

def box27928_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram0_run0 0 0 1 9 (115860414218537) false).map Grid.toRows)
def box27928_14_gram0_left : Option (Grid 12) := box27928_14_gram0_leftRows.map Grid.ofRows
theorem box27928_14_gram0_left_eq : splitChild? row27928Orientation.signs box27928_14_gram0_run0 0 0 1 9 (115860414218537) false = box27928_14_gram0_left := by decide +kernel

def box27928_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram0_run0 0 0 1 9 (115860414218537) true).map Grid.toRows)
def box27928_14_gram0_right : Option (Grid 12) := box27928_14_gram0_rightRows.map Grid.ofRows
theorem box27928_14_gram0_right_eq : splitChild? row27928Orientation.signs box27928_14_gram0_run0 0 0 1 9 (115860414218537) true = box27928_14_gram0_right := by decide +kernel

def box27928_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram0_left.bind (run row27928Orientation.signs 2 0x82308091))).map Grid.toRows)
def box27928_14_gram1_run0 : Option (Grid 12) := box27928_14_gram1_run0Rows.map Grid.ofRows
theorem box27928_14_gram1_run0_eq : (box27928_14_gram0_left.bind (run row27928Orientation.signs 2 0x82308091)) = box27928_14_gram1_run0 := by decide +kernel

theorem box27928_14_gram1_run : box27928_14_gram0_left.bind (run row27928Orientation.signs 2 0x82308091) = box27928_14_gram1_run0 :=
  box27928_14_gram1_run0_eq

def box27928_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_run0 0 0 1 6 (97956408461367) false).map Grid.toRows)
def box27928_14_gram1_left : Option (Grid 12) := box27928_14_gram1_leftRows.map Grid.ofRows
theorem box27928_14_gram1_left_eq : splitChild? row27928Orientation.signs box27928_14_gram1_run0 0 0 1 6 (97956408461367) false = box27928_14_gram1_left := by decide +kernel

def box27928_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_run0 0 0 1 6 (97956408461367) true).map Grid.toRows)
def box27928_14_gram1_right : Option (Grid 12) := box27928_14_gram1_rightRows.map Grid.ofRows
theorem box27928_14_gram1_right_eq : splitChild? row27928Orientation.signs box27928_14_gram1_run0 0 0 1 6 (97956408461367) true = box27928_14_gram1_right := by decide +kernel

theorem box27928_14_gram2_run : box27928_14_gram1_left.bind (run row27928Orientation.signs 0 0x0) = box27928_14_gram1_left :=
  run_from_zero row27928Orientation.signs 0 box27928_14_gram1_left

def box27928_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_left 0 0 1 9 (74288966524605) false).map Grid.toRows)
def box27928_14_gram2_left : Option (Grid 12) := box27928_14_gram2_leftRows.map Grid.ofRows
theorem box27928_14_gram2_left_eq : splitChild? row27928Orientation.signs box27928_14_gram1_left 0 0 1 9 (74288966524605) false = box27928_14_gram2_left := by decide +kernel

def box27928_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_left 0 0 1 9 (74288966524605) true).map Grid.toRows)
def box27928_14_gram2_right : Option (Grid 12) := box27928_14_gram2_rightRows.map Grid.ofRows
theorem box27928_14_gram2_right_eq : splitChild? row27928Orientation.signs box27928_14_gram1_left 0 0 1 9 (74288966524605) true = box27928_14_gram2_right := by decide +kernel

def box27928_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190))).map Grid.toRows)
def box27928_14_gram3_run0 : Option (Grid 12) := box27928_14_gram3_run0Rows.map Grid.ofRows
theorem box27928_14_gram3_run0_eq : (box27928_14_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190)) = box27928_14_gram3_run0 := by decide +kernel

theorem box27928_14_gram3_run : box27928_14_gram2_left.bind (run row27928Orientation.signs 3 0x862182912190) = box27928_14_gram3_run0 :=
  box27928_14_gram3_run0_eq

def box27928_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_run0 0 0 1 6 (63367385360038) false).map Grid.toRows)
def box27928_14_gram3_left : Option (Grid 12) := box27928_14_gram3_leftRows.map Grid.ofRows
theorem box27928_14_gram3_left_eq : splitChild? row27928Orientation.signs box27928_14_gram3_run0 0 0 1 6 (63367385360038) false = box27928_14_gram3_left := by decide +kernel

def box27928_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram3_run0 0 0 1 6 (63367385360038) true).map Grid.toRows)
def box27928_14_gram3_right : Option (Grid 12) := box27928_14_gram3_rightRows.map Grid.ofRows
theorem box27928_14_gram3_right_eq : splitChild? row27928Orientation.signs box27928_14_gram3_run0 0 0 1 6 (63367385360038) true = box27928_14_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
