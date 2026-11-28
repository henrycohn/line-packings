module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box30493_7_start : Option (Grid 12) := box30493_7_startRows.map Grid.ofRows
theorem box30493_7_start_eq : (some (angleStart row30493Pattern row30493Cuts (206373934487043, 206743370393976))) = box30493_7_start := by decide +kernel

def box30493_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_7_gram0_run0 : Option (Grid 12) := box30493_7_gram0_run0Rows.map Grid.ofRows
theorem box30493_7_gram0_run0_eq : (box30493_7_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_7_gram0_run0 := by decide +kernel

theorem box30493_7_gram0_run : box30493_7_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_7_gram0_run0 :=
  box30493_7_gram0_run0_eq

def box30493_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram0_run0 0 0 2 3 (113944985933378) false).map Grid.toRows)
def box30493_7_gram0_left : Option (Grid 12) := box30493_7_gram0_leftRows.map Grid.ofRows
theorem box30493_7_gram0_left_eq : splitChild? row30493Orientation.signs box30493_7_gram0_run0 0 0 2 3 (113944985933378) false = box30493_7_gram0_left := by decide +kernel

def box30493_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram0_run0 0 0 2 3 (113944985933378) true).map Grid.toRows)
def box30493_7_gram0_right : Option (Grid 12) := box30493_7_gram0_rightRows.map Grid.ofRows
theorem box30493_7_gram0_right_eq : splitChild? row30493Orientation.signs box30493_7_gram0_run0 0 0 2 3 (113944985933378) true = box30493_7_gram0_right := by decide +kernel

theorem box30493_7_gram1_run : box30493_7_gram0_left.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram0_left :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram0_left

def box30493_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram0_left 0 0 3 5 (-113944985933378) false).map Grid.toRows)
def box30493_7_gram1_left : Option (Grid 12) := box30493_7_gram1_leftRows.map Grid.ofRows
theorem box30493_7_gram1_left_eq : splitChild? row30493Orientation.signs box30493_7_gram0_left 0 0 3 5 (-113944985933378) false = box30493_7_gram1_left := by decide +kernel

def box30493_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram0_left 0 0 3 5 (-113944985933378) true).map Grid.toRows)
def box30493_7_gram1_right : Option (Grid 12) := box30493_7_gram1_rightRows.map Grid.ofRows
theorem box30493_7_gram1_right_eq : splitChild? row30493Orientation.signs box30493_7_gram0_left 0 0 3 5 (-113944985933378) true = box30493_7_gram1_right := by decide +kernel

theorem box30493_7_gram19_run : box30493_7_gram1_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram1_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram1_right

def box30493_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram1_right 0 0 2 3 (67545793703079) false).map Grid.toRows)
def box30493_7_gram19_left : Option (Grid 12) := box30493_7_gram19_leftRows.map Grid.ofRows
theorem box30493_7_gram19_left_eq : splitChild? row30493Orientation.signs box30493_7_gram1_right 0 0 2 3 (67545793703079) false = box30493_7_gram19_left := by decide +kernel

def box30493_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram1_right 0 0 2 3 (67545793703079) true).map Grid.toRows)
def box30493_7_gram19_right : Option (Grid 12) := box30493_7_gram19_rightRows.map Grid.ofRows
theorem box30493_7_gram19_right_eq : splitChild? row30493Orientation.signs box30493_7_gram1_right 0 0 2 3 (67545793703079) true = box30493_7_gram19_right := by decide +kernel

theorem box30493_7_gram29_run : box30493_7_gram19_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram19_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram19_right

def box30493_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram19_right 0 0 3 5 (-67545793703079) false).map Grid.toRows)
def box30493_7_gram29_left : Option (Grid 12) := box30493_7_gram29_leftRows.map Grid.ofRows
theorem box30493_7_gram29_left_eq : splitChild? row30493Orientation.signs box30493_7_gram19_right 0 0 3 5 (-67545793703079) false = box30493_7_gram29_left := by decide +kernel

def box30493_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram19_right 0 0 3 5 (-67545793703079) true).map Grid.toRows)
def box30493_7_gram29_right : Option (Grid 12) := box30493_7_gram29_rightRows.map Grid.ofRows
theorem box30493_7_gram29_right_eq : splitChild? row30493Orientation.signs box30493_7_gram19_right 0 0 3 5 (-67545793703079) true = box30493_7_gram29_right := by decide +kernel

def box30493_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram29_left.bind (run row30493Orientation.signs 1 0x2153))).map Grid.toRows)
def box30493_7_gram30_run0 : Option (Grid 12) := box30493_7_gram30_run0Rows.map Grid.ofRows
theorem box30493_7_gram30_run0_eq : (box30493_7_gram29_left.bind (run row30493Orientation.signs 1 0x2153)) = box30493_7_gram30_run0 := by decide +kernel

theorem box30493_7_gram30_run : box30493_7_gram29_left.bind (run row30493Orientation.signs 1 0x2153) = box30493_7_gram30_run0 :=
  box30493_7_gram30_run0_eq

def box30493_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram30_run0 0 0 2 3 (90745389818228) false).map Grid.toRows)
def box30493_7_gram30_left : Option (Grid 12) := box30493_7_gram30_leftRows.map Grid.ofRows
theorem box30493_7_gram30_left_eq : splitChild? row30493Orientation.signs box30493_7_gram30_run0 0 0 2 3 (90745389818228) false = box30493_7_gram30_left := by decide +kernel

def box30493_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram30_run0 0 0 2 3 (90745389818228) true).map Grid.toRows)
def box30493_7_gram30_right : Option (Grid 12) := box30493_7_gram30_rightRows.map Grid.ofRows
theorem box30493_7_gram30_right_eq : splitChild? row30493Orientation.signs box30493_7_gram30_run0 0 0 2 3 (90745389818228) true = box30493_7_gram30_right := by decide +kernel

def box30493_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram30_left.bind (run row30493Orientation.signs 4 0xb361b17571207032))).map Grid.toRows)
def box30493_7_gram31_run0 : Option (Grid 12) := box30493_7_gram31_run0Rows.map Grid.ofRows
theorem box30493_7_gram31_run0_eq : (box30493_7_gram30_left.bind (run row30493Orientation.signs 4 0xb361b17571207032)) = box30493_7_gram31_run0 := by decide +kernel

theorem box30493_7_gram31_run : box30493_7_gram30_left.bind (run row30493Orientation.signs 4 0xb361b17571207032) = box30493_7_gram31_run0 :=
  box30493_7_gram31_run0_eq

def box30493_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram31_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
def box30493_7_gram31_left : Option (Grid 12) := box30493_7_gram31_leftRows.map Grid.ofRows
theorem box30493_7_gram31_left_eq : splitChild? row30493Orientation.signs box30493_7_gram31_run0 0 0 3 5 (-90745389818229) false = box30493_7_gram31_left := by decide +kernel

def box30493_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram31_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
def box30493_7_gram31_right : Option (Grid 12) := box30493_7_gram31_rightRows.map Grid.ofRows
theorem box30493_7_gram31_right_eq : splitChild? row30493Orientation.signs box30493_7_gram31_run0 0 0 3 5 (-90745389818229) true = box30493_7_gram31_right := by decide +kernel

def box30493_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram30_right.bind (run row30493Orientation.signs 4 0x71207032b3613120))).map Grid.toRows)
def box30493_7_gram74_run0 : Option (Grid 12) := box30493_7_gram74_run0Rows.map Grid.ofRows
theorem box30493_7_gram74_run0_eq : (box30493_7_gram30_right.bind (run row30493Orientation.signs 4 0x71207032b3613120)) = box30493_7_gram74_run0 := by decide +kernel

theorem box30493_7_gram74_run : box30493_7_gram30_right.bind (run row30493Orientation.signs 4 0x71207032b3613120) = box30493_7_gram74_run0 :=
  box30493_7_gram74_run0_eq

def box30493_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram74_run0 0 0 3 5 (-90745389818229) false).map Grid.toRows)
def box30493_7_gram74_left : Option (Grid 12) := box30493_7_gram74_leftRows.map Grid.ofRows
theorem box30493_7_gram74_left_eq : splitChild? row30493Orientation.signs box30493_7_gram74_run0 0 0 3 5 (-90745389818229) false = box30493_7_gram74_left := by decide +kernel

def box30493_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram74_run0 0 0 3 5 (-90745389818229) true).map Grid.toRows)
def box30493_7_gram74_right : Option (Grid 12) := box30493_7_gram74_rightRows.map Grid.ofRows
theorem box30493_7_gram74_right_eq : splitChild? row30493Orientation.signs box30493_7_gram74_run0 0 0 3 5 (-90745389818229) true = box30493_7_gram74_right := by decide +kernel

theorem box30493_7_gram99_run : box30493_7_gram29_right.bind (run row30493Orientation.signs 0 0x0) = box30493_7_gram29_right :=
  run_from_zero row30493Orientation.signs 0 box30493_7_gram29_right

def box30493_7_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram29_right 0 0 2 3 (90745389818228) false).map Grid.toRows)
def box30493_7_gram99_left : Option (Grid 12) := box30493_7_gram99_leftRows.map Grid.ofRows
theorem box30493_7_gram99_left_eq : splitChild? row30493Orientation.signs box30493_7_gram29_right 0 0 2 3 (90745389818228) false = box30493_7_gram99_left := by decide +kernel

def box30493_7_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram29_right 0 0 2 3 (90745389818228) true).map Grid.toRows)
def box30493_7_gram99_right : Option (Grid 12) := box30493_7_gram99_rightRows.map Grid.ofRows
theorem box30493_7_gram99_right_eq : splitChild? row30493Orientation.signs box30493_7_gram29_right 0 0 2 3 (90745389818228) true = box30493_7_gram99_right := by decide +kernel

def box30493_7_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram99_left.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_7_gram100_run0 : Option (Grid 12) := box30493_7_gram100_run0Rows.map Grid.ofRows
theorem box30493_7_gram100_run0_eq : (box30493_7_gram99_left.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_7_gram100_run0 := by decide +kernel

theorem box30493_7_gram100_run : box30493_7_gram99_left.bind (run row30493Orientation.signs 2 0x50737032) = box30493_7_gram100_run0 :=
  box30493_7_gram100_run0_eq

def box30493_7_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram100_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
def box30493_7_gram100_left : Option (Grid 12) := box30493_7_gram100_leftRows.map Grid.ofRows
theorem box30493_7_gram100_left_eq : splitChild? row30493Orientation.signs box30493_7_gram100_run0 0 0 3 5 (-44346197587930) false = box30493_7_gram100_left := by decide +kernel

def box30493_7_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram100_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
def box30493_7_gram100_right : Option (Grid 12) := box30493_7_gram100_rightRows.map Grid.ofRows
theorem box30493_7_gram100_right_eq : splitChild? row30493Orientation.signs box30493_7_gram100_run0 0 0 3 5 (-44346197587930) true = box30493_7_gram100_right := by decide +kernel

def box30493_7_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_7_gram99_right.bind (run row30493Orientation.signs 2 0x50737032))).map Grid.toRows)
def box30493_7_gram117_run0 : Option (Grid 12) := box30493_7_gram117_run0Rows.map Grid.ofRows
theorem box30493_7_gram117_run0_eq : (box30493_7_gram99_right.bind (run row30493Orientation.signs 2 0x50737032)) = box30493_7_gram117_run0 := by decide +kernel

theorem box30493_7_gram117_run : box30493_7_gram99_right.bind (run row30493Orientation.signs 2 0x50737032) = box30493_7_gram117_run0 :=
  box30493_7_gram117_run0_eq

def box30493_7_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram117_run0 0 0 3 5 (-44346197587930) false).map Grid.toRows)
def box30493_7_gram117_left : Option (Grid 12) := box30493_7_gram117_leftRows.map Grid.ofRows
theorem box30493_7_gram117_left_eq : splitChild? row30493Orientation.signs box30493_7_gram117_run0 0 0 3 5 (-44346197587930) false = box30493_7_gram117_left := by decide +kernel

def box30493_7_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_7_gram117_run0 0 0 3 5 (-44346197587930) true).map Grid.toRows)
def box30493_7_gram117_right : Option (Grid 12) := box30493_7_gram117_rightRows.map Grid.ofRows
theorem box30493_7_gram117_right_eq : splitChild? row30493Orientation.signs box30493_7_gram117_run0 0 0 3 5 (-44346197587930) true = box30493_7_gram117_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
