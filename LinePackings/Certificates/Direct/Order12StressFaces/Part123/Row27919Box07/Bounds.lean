module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27919 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27919_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27919Pattern row27919Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box27919_7_start : Option (Grid 12) := box27919_7_startRows.map Grid.ofRows
theorem box27919_7_start_eq : (some (angleStart row27919Pattern row27919Cuts (206373934487043, 206743370393976))) = box27919_7_start := by decide +kernel

def box27919_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_start.bind (run row27919Orientation.signs 3 0x92b5b1526152))).map Grid.toRows)
def box27919_7_gram0_run0 : Option (Grid 12) := box27919_7_gram0_run0Rows.map Grid.ofRows
theorem box27919_7_gram0_run0_eq : (box27919_7_start.bind (run row27919Orientation.signs 3 0x92b5b1526152)) = box27919_7_gram0_run0 := by decide +kernel

theorem box27919_7_gram0_run : box27919_7_start.bind (run row27919Orientation.signs 3 0x92b5b1526152) = box27919_7_gram0_run0 :=
  box27919_7_gram0_run0_eq

def box27919_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram0_run0 0 0 1 7 (-113944985933378) false).map Grid.toRows)
def box27919_7_gram0_left : Option (Grid 12) := box27919_7_gram0_leftRows.map Grid.ofRows
theorem box27919_7_gram0_left_eq : splitChild? row27919Orientation.signs box27919_7_gram0_run0 0 0 1 7 (-113944985933378) false = box27919_7_gram0_left := by decide +kernel

def box27919_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram0_run0 0 0 1 7 (-113944985933378) true).map Grid.toRows)
def box27919_7_gram0_right : Option (Grid 12) := box27919_7_gram0_rightRows.map Grid.ofRows
theorem box27919_7_gram0_right_eq : splitChild? row27919Orientation.signs box27919_7_gram0_run0 0 0 1 7 (-113944985933378) true = box27919_7_gram0_right := by decide +kernel

theorem box27919_7_gram24_run : box27919_7_gram0_right.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram0_right :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram0_right

def box27919_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram0_right 0 0 3 7 (113944985933378) false).map Grid.toRows)
def box27919_7_gram24_left : Option (Grid 12) := box27919_7_gram24_leftRows.map Grid.ofRows
theorem box27919_7_gram24_left_eq : splitChild? row27919Orientation.signs box27919_7_gram0_right 0 0 3 7 (113944985933378) false = box27919_7_gram24_left := by decide +kernel

def box27919_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram0_right 0 0 3 7 (113944985933378) true).map Grid.toRows)
def box27919_7_gram24_right : Option (Grid 12) := box27919_7_gram24_rightRows.map Grid.ofRows
theorem box27919_7_gram24_right_eq : splitChild? row27919Orientation.signs box27919_7_gram0_right 0 0 3 7 (113944985933378) true = box27919_7_gram24_right := by decide +kernel

theorem box27919_7_gram25_run : box27919_7_gram24_left.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram24_left :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram24_left

def box27919_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram24_left 0 0 1 7 (-67545793703079) false).map Grid.toRows)
def box27919_7_gram25_left : Option (Grid 12) := box27919_7_gram25_leftRows.map Grid.ofRows
theorem box27919_7_gram25_left_eq : splitChild? row27919Orientation.signs box27919_7_gram24_left 0 0 1 7 (-67545793703079) false = box27919_7_gram25_left := by decide +kernel

def box27919_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram24_left 0 0 1 7 (-67545793703079) true).map Grid.toRows)
def box27919_7_gram25_right : Option (Grid 12) := box27919_7_gram25_rightRows.map Grid.ofRows
theorem box27919_7_gram25_right_eq : splitChild? row27919Orientation.signs box27919_7_gram24_left 0 0 1 7 (-67545793703079) true = box27919_7_gram25_right := by decide +kernel

def box27919_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram25_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
def box27919_7_gram26_run0 : Option (Grid 12) := box27919_7_gram26_run0Rows.map Grid.ofRows
theorem box27919_7_gram26_run0_eq : (box27919_7_gram25_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_7_gram26_run0 := by decide +kernel

theorem box27919_7_gram26_run : box27919_7_gram25_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_7_gram26_run0 :=
  box27919_7_gram26_run0_eq

def box27919_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram26_run0 0 0 3 7 (67545793703079) false).map Grid.toRows)
def box27919_7_gram26_left : Option (Grid 12) := box27919_7_gram26_leftRows.map Grid.ofRows
theorem box27919_7_gram26_left_eq : splitChild? row27919Orientation.signs box27919_7_gram26_run0 0 0 3 7 (67545793703079) false = box27919_7_gram26_left := by decide +kernel

def box27919_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram26_run0 0 0 3 7 (67545793703079) true).map Grid.toRows)
def box27919_7_gram26_right : Option (Grid 12) := box27919_7_gram26_rightRows.map Grid.ofRows
theorem box27919_7_gram26_right_eq : splitChild? row27919Orientation.signs box27919_7_gram26_run0 0 0 3 7 (67545793703079) true = box27919_7_gram26_right := by decide +kernel

theorem box27919_7_gram76_run : box27919_7_gram26_right.bind (run row27919Orientation.signs 0 0x0) = box27919_7_gram26_right :=
  run_from_zero row27919Orientation.signs 0 box27919_7_gram26_right

def box27919_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram26_right 0 0 1 7 (-90745389818229) false).map Grid.toRows)
def box27919_7_gram76_left : Option (Grid 12) := box27919_7_gram76_leftRows.map Grid.ofRows
theorem box27919_7_gram76_left_eq : splitChild? row27919Orientation.signs box27919_7_gram26_right 0 0 1 7 (-90745389818229) false = box27919_7_gram76_left := by decide +kernel

def box27919_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram26_right 0 0 1 7 (-90745389818229) true).map Grid.toRows)
def box27919_7_gram76_right : Option (Grid 12) := box27919_7_gram76_rightRows.map Grid.ofRows
theorem box27919_7_gram76_right_eq : splitChild? row27919Orientation.signs box27919_7_gram26_right 0 0 1 7 (-90745389818229) true = box27919_7_gram76_right := by decide +kernel

def box27919_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_7_gram76_right.bind (run row27919Orientation.signs 3 0x985385415471))).map Grid.toRows)
def box27919_7_gram92_run0 : Option (Grid 12) := box27919_7_gram92_run0Rows.map Grid.ofRows
theorem box27919_7_gram92_run0_eq : (box27919_7_gram76_right.bind (run row27919Orientation.signs 3 0x985385415471)) = box27919_7_gram92_run0 := by decide +kernel

theorem box27919_7_gram92_run : box27919_7_gram76_right.bind (run row27919Orientation.signs 3 0x985385415471) = box27919_7_gram92_run0 :=
  box27919_7_gram92_run0_eq

def box27919_7_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram92_run0 0 0 3 7 (90745389818228) false).map Grid.toRows)
def box27919_7_gram92_left : Option (Grid 12) := box27919_7_gram92_leftRows.map Grid.ofRows
theorem box27919_7_gram92_left_eq : splitChild? row27919Orientation.signs box27919_7_gram92_run0 0 0 3 7 (90745389818228) false = box27919_7_gram92_left := by decide +kernel

def box27919_7_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_7_gram92_run0 0 0 3 7 (90745389818228) true).map Grid.toRows)
def box27919_7_gram92_right : Option (Grid 12) := box27919_7_gram92_rightRows.map Grid.ofRows
theorem box27919_7_gram92_right_eq : splitChild? row27919Orientation.signs box27919_7_gram92_run0 0 0 3 7 (90745389818228) true = box27919_7_gram92_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
