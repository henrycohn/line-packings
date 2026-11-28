module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30502 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30502_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30502Pattern row30502Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box30502_13_start : Option (Grid 12) := box30502_13_startRows.map Grid.ofRows
theorem box30502_13_start_eq : (some (angleStart row30502Pattern row30502Cuts (208590549928640, 208959985835573))) = box30502_13_start := by decide +kernel

def box30502_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_start.bind (run row30502Orientation.signs 4 0xa9747692b6825061))).map Grid.toRows)
def box30502_13_gram0_run0 : Option (Grid 12) := box30502_13_gram0_run0Rows.map Grid.ofRows
theorem box30502_13_gram0_run0_eq : (box30502_13_start.bind (run row30502Orientation.signs 4 0xa9747692b6825061)) = box30502_13_gram0_run0 := by decide +kernel

theorem box30502_13_gram0_run : box30502_13_start.bind (run row30502Orientation.signs 4 0xa9747692b6825061) = box30502_13_gram0_run0 :=
  box30502_13_gram0_run0_eq

def box30502_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram0_run0 0 0 2 3 (113807947509048) false).map Grid.toRows)
def box30502_13_gram0_left : Option (Grid 12) := box30502_13_gram0_leftRows.map Grid.ofRows
theorem box30502_13_gram0_left_eq : splitChild? row30502Orientation.signs box30502_13_gram0_run0 0 0 2 3 (113807947509048) false = box30502_13_gram0_left := by decide +kernel

def box30502_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram0_run0 0 0 2 3 (113807947509048) true).map Grid.toRows)
def box30502_13_gram0_right : Option (Grid 12) := box30502_13_gram0_rightRows.map Grid.ofRows
theorem box30502_13_gram0_right_eq : splitChild? row30502Orientation.signs box30502_13_gram0_run0 0 0 2 3 (113807947509048) true = box30502_13_gram0_right := by decide +kernel

theorem box30502_13_gram1_run : box30502_13_gram0_left.bind (run row30502Orientation.signs 0 0x0) = box30502_13_gram0_left :=
  run_from_zero row30502Orientation.signs 0 box30502_13_gram0_left

def box30502_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram0_left 0 0 0 5 (132560542895746) false).map Grid.toRows)
def box30502_13_gram1_left : Option (Grid 12) := box30502_13_gram1_leftRows.map Grid.ofRows
theorem box30502_13_gram1_left_eq : splitChild? row30502Orientation.signs box30502_13_gram0_left 0 0 0 5 (132560542895746) false = box30502_13_gram1_left := by decide +kernel

def box30502_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram0_left 0 0 0 5 (132560542895746) true).map Grid.toRows)
def box30502_13_gram1_right : Option (Grid 12) := box30502_13_gram1_rightRows.map Grid.ofRows
theorem box30502_13_gram1_right_eq : splitChild? row30502Orientation.signs box30502_13_gram0_left 0 0 0 5 (132560542895746) true = box30502_13_gram1_right := by decide +kernel

def box30502_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram1_right.bind (run row30502Orientation.signs 1 0x8520))).map Grid.toRows)
def box30502_13_gram7_run0 : Option (Grid 12) := box30502_13_gram7_run0Rows.map Grid.ofRows
theorem box30502_13_gram7_run0_eq : (box30502_13_gram1_right.bind (run row30502Orientation.signs 1 0x8520)) = box30502_13_gram7_run0 := by decide +kernel

theorem box30502_13_gram7_run : box30502_13_gram1_right.bind (run row30502Orientation.signs 1 0x8520) = box30502_13_gram7_run0 :=
  box30502_13_gram7_run0_eq

def box30502_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram7_run0 0 0 2 3 (70745119805688) false).map Grid.toRows)
def box30502_13_gram7_left : Option (Grid 12) := box30502_13_gram7_leftRows.map Grid.ofRows
theorem box30502_13_gram7_left_eq : splitChild? row30502Orientation.signs box30502_13_gram7_run0 0 0 2 3 (70745119805688) false = box30502_13_gram7_left := by decide +kernel

def box30502_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram7_run0 0 0 2 3 (70745119805688) true).map Grid.toRows)
def box30502_13_gram7_right : Option (Grid 12) := box30502_13_gram7_rightRows.map Grid.ofRows
theorem box30502_13_gram7_right_eq : splitChild? row30502Orientation.signs box30502_13_gram7_run0 0 0 2 3 (70745119805688) true = box30502_13_gram7_right := by decide +kernel

def box30502_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram7_right.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
def box30502_13_gram9_run0 : Option (Grid 12) := box30502_13_gram9_run0Rows.map Grid.ofRows
theorem box30502_13_gram9_run0_eq : (box30502_13_gram7_right.bind (run row30502Orientation.signs 1 0x7032)) = box30502_13_gram9_run0 := by decide +kernel

theorem box30502_13_gram9_run : box30502_13_gram7_right.bind (run row30502Orientation.signs 1 0x7032) = box30502_13_gram9_run0 :=
  box30502_13_gram9_run0_eq

def box30502_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram9_run0 0 0 0 5 (170760264365659) false).map Grid.toRows)
def box30502_13_gram9_left : Option (Grid 12) := box30502_13_gram9_leftRows.map Grid.ofRows
theorem box30502_13_gram9_left_eq : splitChild? row30502Orientation.signs box30502_13_gram9_run0 0 0 0 5 (170760264365659) false = box30502_13_gram9_left := by decide +kernel

def box30502_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram9_run0 0 0 0 5 (170760264365659) true).map Grid.toRows)
def box30502_13_gram9_right : Option (Grid 12) := box30502_13_gram9_rightRows.map Grid.ofRows
theorem box30502_13_gram9_right_eq : splitChild? row30502Orientation.signs box30502_13_gram9_run0 0 0 0 5 (170760264365659) true = box30502_13_gram9_right := by decide +kernel

def box30502_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150))).map Grid.toRows)
def box30502_13_gram25_run0 : Option (Grid 12) := box30502_13_gram25_run0Rows.map Grid.ofRows
theorem box30502_13_gram25_run0_eq : (box30502_13_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150)) = box30502_13_gram25_run0 := by decide +kernel

theorem box30502_13_gram25_run : box30502_13_gram9_right.bind (run row30502Orientation.signs 6 0x917571602160712060522150) = box30502_13_gram25_run0 :=
  box30502_13_gram25_run0_eq

def box30502_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram25_run0 0 0 2 3 (92276533657368) false).map Grid.toRows)
def box30502_13_gram25_left : Option (Grid 12) := box30502_13_gram25_leftRows.map Grid.ofRows
theorem box30502_13_gram25_left_eq : splitChild? row30502Orientation.signs box30502_13_gram25_run0 0 0 2 3 (92276533657368) false = box30502_13_gram25_left := by decide +kernel

def box30502_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram25_run0 0 0 2 3 (92276533657368) true).map Grid.toRows)
def box30502_13_gram25_right : Option (Grid 12) := box30502_13_gram25_rightRows.map Grid.ofRows
theorem box30502_13_gram25_right_eq : splitChild? row30502Orientation.signs box30502_13_gram25_run0 0 0 2 3 (92276533657368) true = box30502_13_gram25_right := by decide +kernel

def box30502_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram25_left.bind (run row30502Orientation.signs 5 0x91757160762070323120))).map Grid.toRows)
def box30502_13_gram26_run0 : Option (Grid 12) := box30502_13_gram26_run0Rows.map Grid.ofRows
theorem box30502_13_gram26_run0_eq : (box30502_13_gram25_left.bind (run row30502Orientation.signs 5 0x91757160762070323120)) = box30502_13_gram26_run0 := by decide +kernel

theorem box30502_13_gram26_run : box30502_13_gram25_left.bind (run row30502Orientation.signs 5 0x91757160762070323120) = box30502_13_gram26_run0 :=
  box30502_13_gram26_run0_eq

def box30502_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram26_run0 0 0 0 5 (189860125100616) false).map Grid.toRows)
def box30502_13_gram26_left : Option (Grid 12) := box30502_13_gram26_leftRows.map Grid.ofRows
theorem box30502_13_gram26_left_eq : splitChild? row30502Orientation.signs box30502_13_gram26_run0 0 0 0 5 (189860125100616) false = box30502_13_gram26_left := by decide +kernel

def box30502_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram26_run0 0 0 0 5 (189860125100616) true).map Grid.toRows)
def box30502_13_gram26_right : Option (Grid 12) := box30502_13_gram26_rightRows.map Grid.ofRows
theorem box30502_13_gram26_right_eq : splitChild? row30502Orientation.signs box30502_13_gram26_run0 0 0 0 5 (189860125100616) true = box30502_13_gram26_right := by decide +kernel

def box30502_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130))).map Grid.toRows)
def box30502_13_gram54_run0 : Option (Grid 12) := box30502_13_gram54_run0Rows.map Grid.ofRows
theorem box30502_13_gram54_run0_eq : (box30502_13_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130)) = box30502_13_gram54_run0 := by decide +kernel

theorem box30502_13_gram54_run : box30502_13_gram0_right.bind (run row30502Orientation.signs 3 0xb98698322130) = box30502_13_gram54_run0 :=
  box30502_13_gram54_run0_eq

def box30502_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram54_run0 0 0 0 5 (132560542895746) false).map Grid.toRows)
def box30502_13_gram54_left : Option (Grid 12) := box30502_13_gram54_leftRows.map Grid.ofRows
theorem box30502_13_gram54_left_eq : splitChild? row30502Orientation.signs box30502_13_gram54_run0 0 0 0 5 (132560542895746) false = box30502_13_gram54_left := by decide +kernel

def box30502_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram54_run0 0 0 0 5 (132560542895746) true).map Grid.toRows)
def box30502_13_gram54_right : Option (Grid 12) := box30502_13_gram54_rightRows.map Grid.ofRows
theorem box30502_13_gram54_right_eq : splitChild? row30502Orientation.signs box30502_13_gram54_run0 0 0 0 5 (132560542895746) true = box30502_13_gram54_right := by decide +kernel

def box30502_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram54_right.bind (run row30502Orientation.signs 1 0x2160))).map Grid.toRows)
def box30502_13_gram56_run0 : Option (Grid 12) := box30502_13_gram56_run0Rows.map Grid.ofRows
theorem box30502_13_gram56_run0_eq : (box30502_13_gram54_right.bind (run row30502Orientation.signs 1 0x2160)) = box30502_13_gram56_run0 := by decide +kernel

theorem box30502_13_gram56_run : box30502_13_gram54_right.bind (run row30502Orientation.signs 1 0x2160) = box30502_13_gram56_run0 :=
  box30502_13_gram56_run0_eq

def box30502_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram56_run0 0 0 2 3 (156870775212408) false).map Grid.toRows)
def box30502_13_gram56_left : Option (Grid 12) := box30502_13_gram56_leftRows.map Grid.ofRows
theorem box30502_13_gram56_left_eq : splitChild? row30502Orientation.signs box30502_13_gram56_run0 0 0 2 3 (156870775212408) false = box30502_13_gram56_left := by decide +kernel

def box30502_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram56_run0 0 0 2 3 (156870775212408) true).map Grid.toRows)
def box30502_13_gram56_right : Option (Grid 12) := box30502_13_gram56_rightRows.map Grid.ofRows
theorem box30502_13_gram56_right_eq : splitChild? row30502Orientation.signs box30502_13_gram56_run0 0 0 2 3 (156870775212408) true = box30502_13_gram56_right := by decide +kernel

def box30502_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram56_left.bind (run row30502Orientation.signs 3 0x928381303120))).map Grid.toRows)
def box30502_13_gram57_run0 : Option (Grid 12) := box30502_13_gram57_run0Rows.map Grid.ofRows
theorem box30502_13_gram57_run0_eq : (box30502_13_gram56_left.bind (run row30502Orientation.signs 3 0x928381303120)) = box30502_13_gram57_run0 := by decide +kernel

theorem box30502_13_gram57_run : box30502_13_gram56_left.bind (run row30502Orientation.signs 3 0x928381303120) = box30502_13_gram57_run0 :=
  box30502_13_gram57_run0_eq

def box30502_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram57_run0 0 0 0 5 (170760264365659) false).map Grid.toRows)
def box30502_13_gram57_left : Option (Grid 12) := box30502_13_gram57_leftRows.map Grid.ofRows
theorem box30502_13_gram57_left_eq : splitChild? row30502Orientation.signs box30502_13_gram57_run0 0 0 0 5 (170760264365659) false = box30502_13_gram57_left := by decide +kernel

def box30502_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram57_run0 0 0 0 5 (170760264365659) true).map Grid.toRows)
def box30502_13_gram57_right : Option (Grid 12) := box30502_13_gram57_rightRows.map Grid.ofRows
theorem box30502_13_gram57_right_eq : splitChild? row30502Orientation.signs box30502_13_gram57_run0 0 0 0 5 (170760264365659) true = box30502_13_gram57_right := by decide +kernel

def box30502_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_13_gram57_right.bind (run row30502Orientation.signs 4 0x8120216060522150))).map Grid.toRows)
def box30502_13_gram61_run0 : Option (Grid 12) := box30502_13_gram61_run0Rows.map Grid.ofRows
theorem box30502_13_gram61_run0_eq : (box30502_13_gram57_right.bind (run row30502Orientation.signs 4 0x8120216060522150)) = box30502_13_gram61_run0 := by decide +kernel

theorem box30502_13_gram61_run : box30502_13_gram57_right.bind (run row30502Orientation.signs 4 0x8120216060522150) = box30502_13_gram61_run0 :=
  box30502_13_gram61_run0_eq

def box30502_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram61_run0 0 0 2 3 (135339361360728) false).map Grid.toRows)
def box30502_13_gram61_left : Option (Grid 12) := box30502_13_gram61_leftRows.map Grid.ofRows
theorem box30502_13_gram61_left_eq : splitChild? row30502Orientation.signs box30502_13_gram61_run0 0 0 2 3 (135339361360728) false = box30502_13_gram61_left := by decide +kernel

def box30502_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_13_gram61_run0 0 0 2 3 (135339361360728) true).map Grid.toRows)
def box30502_13_gram61_right : Option (Grid 12) := box30502_13_gram61_rightRows.map Grid.ofRows
theorem box30502_13_gram61_right_eq : splitChild? row30502Orientation.signs box30502_13_gram61_run0 0 0 2 3 (135339361360728) true = box30502_13_gram61_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
