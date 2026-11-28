module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27923_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27923Pattern row27923Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27923_15_start : Option (Grid 12) := box27923_15_startRows.map Grid.ofRows
theorem box27923_15_start_eq : (some (angleStart row27923Pattern row27923Cuts (209329421742506, 209698857649439))) = box27923_15_start := by decide +kernel

def box27923_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_start.bind (run row27923Orientation.signs 3 0x3210b1522150))).map Grid.toRows)
def box27923_15_gram0_run0 : Option (Grid 12) := box27923_15_gram0_run0Rows.map Grid.ofRows
theorem box27923_15_gram0_run0_eq : (box27923_15_start.bind (run row27923Orientation.signs 3 0x3210b1522150)) = box27923_15_gram0_run0 := by decide +kernel

theorem box27923_15_gram0_run : box27923_15_start.bind (run row27923Orientation.signs 3 0x3210b1522150) = box27923_15_gram0_run0 :=
  box27923_15_gram0_run0_eq

def box27923_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram0_run0 0 0 3 7 (119811137748307) false).map Grid.toRows)
def box27923_15_gram0_left : Option (Grid 12) := box27923_15_gram0_leftRows.map Grid.ofRows
theorem box27923_15_gram0_left_eq : splitChild? row27923Orientation.signs box27923_15_gram0_run0 0 0 3 7 (119811137748307) false = box27923_15_gram0_left := by decide +kernel

def box27923_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram0_run0 0 0 3 7 (119811137748307) true).map Grid.toRows)
def box27923_15_gram0_right : Option (Grid 12) := box27923_15_gram0_rightRows.map Grid.ofRows
theorem box27923_15_gram0_right_eq : splitChild? row27923Orientation.signs box27923_15_gram0_run0 0 0 3 7 (119811137748307) true = box27923_15_gram0_right := by decide +kernel

theorem box27923_15_gram1_run : box27923_15_gram0_left.bind (run row27923Orientation.signs 0 0x0) = box27923_15_gram0_left :=
  run_from_zero row27923Orientation.signs 0 box27923_15_gram0_left

def box27923_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram0_left 0 0 1 7 (-112333550606370) false).map Grid.toRows)
def box27923_15_gram1_left : Option (Grid 12) := box27923_15_gram1_leftRows.map Grid.ofRows
theorem box27923_15_gram1_left_eq : splitChild? row27923Orientation.signs box27923_15_gram0_left 0 0 1 7 (-112333550606370) false = box27923_15_gram1_left := by decide +kernel

def box27923_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram0_left 0 0 1 7 (-112333550606370) true).map Grid.toRows)
def box27923_15_gram1_right : Option (Grid 12) := box27923_15_gram1_rightRows.map Grid.ofRows
theorem box27923_15_gram1_right_eq : splitChild? row27923Orientation.signs box27923_15_gram0_left 0 0 1 7 (-112333550606370) true = box27923_15_gram1_right := by decide +kernel

theorem box27923_15_gram3_run : box27923_15_gram1_right.bind (run row27923Orientation.signs 0 0x0) = box27923_15_gram1_right :=
  run_from_zero row27923Orientation.signs 0 box27923_15_gram1_right

def box27923_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram1_right 0 0 3 7 (76782510662599) false).map Grid.toRows)
def box27923_15_gram3_left : Option (Grid 12) := box27923_15_gram3_leftRows.map Grid.ofRows
theorem box27923_15_gram3_left_eq : splitChild? row27923Orientation.signs box27923_15_gram1_right 0 0 3 7 (76782510662599) false = box27923_15_gram3_left := by decide +kernel

def box27923_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram1_right 0 0 3 7 (76782510662599) true).map Grid.toRows)
def box27923_15_gram3_right : Option (Grid 12) := box27923_15_gram3_rightRows.map Grid.ofRows
theorem box27923_15_gram3_right_eq : splitChild? row27923Orientation.signs box27923_15_gram1_right 0 0 3 7 (76782510662599) true = box27923_15_gram3_right := by decide +kernel

theorem box27923_15_gram9_run : box27923_15_gram3_right.bind (run row27923Orientation.signs 0 0x0) = box27923_15_gram3_right :=
  run_from_zero row27923Orientation.signs 0 box27923_15_gram3_right

def box27923_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram3_right 0 0 1 7 (-71104961279986) false).map Grid.toRows)
def box27923_15_gram9_left : Option (Grid 12) := box27923_15_gram9_leftRows.map Grid.ofRows
theorem box27923_15_gram9_left_eq : splitChild? row27923Orientation.signs box27923_15_gram3_right 0 0 1 7 (-71104961279986) false = box27923_15_gram9_left := by decide +kernel

def box27923_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram3_right 0 0 1 7 (-71104961279986) true).map Grid.toRows)
def box27923_15_gram9_right : Option (Grid 12) := box27923_15_gram9_rightRows.map Grid.ofRows
theorem box27923_15_gram9_right_eq : splitChild? row27923Orientation.signs box27923_15_gram3_right 0 0 1 7 (-71104961279986) true = box27923_15_gram9_right := by decide +kernel

def box27923_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram9_left.bind (run row27923Orientation.signs 6 0x502121309283827382713271))).map Grid.toRows)
def box27923_15_gram10_run0 : Option (Grid 12) := box27923_15_gram10_run0Rows.map Grid.ofRows
theorem box27923_15_gram10_run0_eq : (box27923_15_gram9_left.bind (run row27923Orientation.signs 6 0x502121309283827382713271)) = box27923_15_gram10_run0 := by decide +kernel

theorem box27923_15_gram10_run : box27923_15_gram9_left.bind (run row27923Orientation.signs 6 0x502121309283827382713271) = box27923_15_gram10_run0 :=
  box27923_15_gram10_run0_eq

def box27923_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram10_run0 0 0 3 7 (98296824205453) false).map Grid.toRows)
def box27923_15_gram10_left : Option (Grid 12) := box27923_15_gram10_leftRows.map Grid.ofRows
theorem box27923_15_gram10_left_eq : splitChild? row27923Orientation.signs box27923_15_gram10_run0 0 0 3 7 (98296824205453) false = box27923_15_gram10_left := by decide +kernel

def box27923_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram10_run0 0 0 3 7 (98296824205453) true).map Grid.toRows)
def box27923_15_gram10_right : Option (Grid 12) := box27923_15_gram10_rightRows.map Grid.ofRows
theorem box27923_15_gram10_right_eq : splitChild? row27923Orientation.signs box27923_15_gram10_run0 0 0 3 7 (98296824205453) true = box27923_15_gram10_right := by decide +kernel

def box27923_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram10_left.bind (run row27923Orientation.signs 3 0xb7839783b973))).map Grid.toRows)
def box27923_15_gram11_run0 : Option (Grid 12) := box27923_15_gram11_run0Rows.map Grid.ofRows
theorem box27923_15_gram11_run0_eq : (box27923_15_gram10_left.bind (run row27923Orientation.signs 3 0xb7839783b973)) = box27923_15_gram11_run0 := by decide +kernel

theorem box27923_15_gram11_run : box27923_15_gram10_left.bind (run row27923Orientation.signs 3 0xb7839783b973) = box27923_15_gram11_run0 :=
  box27923_15_gram11_run0_eq

def box27923_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram11_run0 0 0 1 7 (-91719255943178) false).map Grid.toRows)
def box27923_15_gram11_left : Option (Grid 12) := box27923_15_gram11_leftRows.map Grid.ofRows
theorem box27923_15_gram11_left_eq : splitChild? row27923Orientation.signs box27923_15_gram11_run0 0 0 1 7 (-91719255943178) false = box27923_15_gram11_left := by decide +kernel

def box27923_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram11_run0 0 0 1 7 (-91719255943178) true).map Grid.toRows)
def box27923_15_gram11_right : Option (Grid 12) := box27923_15_gram11_rightRows.map Grid.ofRows
theorem box27923_15_gram11_right_eq : splitChild? row27923Orientation.signs box27923_15_gram11_run0 0 0 1 7 (-91719255943178) true = box27923_15_gram11_right := by decide +kernel

def box27923_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram11_right.bind (run row27923Orientation.signs 10 0x8541954181939173913094b8b475907354717031))).map Grid.toRows)
def box27923_15_gram15_run0 : Option (Grid 12) := box27923_15_gram15_run0Rows.map Grid.ofRows
theorem box27923_15_gram15_run0_eq : (box27923_15_gram11_right.bind (run row27923Orientation.signs 10 0x8541954181939173913094b8b475907354717031)) = box27923_15_gram15_run0 := by decide +kernel

theorem box27923_15_gram15_run : box27923_15_gram11_right.bind (run row27923Orientation.signs 10 0x8541954181939173913094b8b475907354717031) = box27923_15_gram15_run0 :=
  box27923_15_gram15_run0_eq

def box27923_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram15_run0 0 0 3 7 (87539667434026) false).map Grid.toRows)
def box27923_15_gram15_left : Option (Grid 12) := box27923_15_gram15_leftRows.map Grid.ofRows
theorem box27923_15_gram15_left_eq : splitChild? row27923Orientation.signs box27923_15_gram15_run0 0 0 3 7 (87539667434026) false = box27923_15_gram15_left := by decide +kernel

def box27923_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram15_run0 0 0 3 7 (87539667434026) true).map Grid.toRows)
def box27923_15_gram15_right : Option (Grid 12) := box27923_15_gram15_rightRows.map Grid.ofRows
theorem box27923_15_gram15_right_eq : splitChild? row27923Orientation.signs box27923_15_gram15_run0 0 0 3 7 (87539667434026) true = box27923_15_gram15_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
