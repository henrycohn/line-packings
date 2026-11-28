module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box30300_1_start : Option (Grid 12) := box30300_1_startRows.map Grid.ofRows
theorem box30300_1_start_eq : (some (angleStart row30300Pattern row30300Cuts (204157319045446, 204526754952379))) = box30300_1_start := by decide +kernel

def box30300_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_start.bind (run row30300Orientation.signs 6 0x6032326096b8b49893429042))).map Grid.toRows)
def box30300_1_gram0_run0 : Option (Grid 12) := box30300_1_gram0_run0Rows.map Grid.ofRows
theorem box30300_1_gram0_run0_eq : (box30300_1_start.bind (run row30300Orientation.signs 6 0x6032326096b8b49893429042)) = box30300_1_gram0_run0 := by decide +kernel

theorem box30300_1_gram0_run : box30300_1_start.bind (run row30300Orientation.signs 6 0x6032326096b8b49893429042) = box30300_1_gram0_run0 :=
  box30300_1_gram0_run0_eq

def box30300_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram0_run0 0 0 4 5 (109603744591009) false).map Grid.toRows)
def box30300_1_gram0_left : Option (Grid 12) := box30300_1_gram0_leftRows.map Grid.ofRows
theorem box30300_1_gram0_left_eq : splitChild? row30300Orientation.signs box30300_1_gram0_run0 0 0 4 5 (109603744591009) false = box30300_1_gram0_left := by decide +kernel

def box30300_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram0_run0 0 0 4 5 (109603744591009) true).map Grid.toRows)
def box30300_1_gram0_right : Option (Grid 12) := box30300_1_gram0_rightRows.map Grid.ofRows
theorem box30300_1_gram0_right_eq : splitChild? row30300Orientation.signs box30300_1_gram0_run0 0 0 4 5 (109603744591009) true = box30300_1_gram0_right := by decide +kernel

theorem box30300_1_gram1_run : box30300_1_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_1_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_1_gram0_left

def box30300_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram0_left 0 0 5 6 (104856942486389) false).map Grid.toRows)
def box30300_1_gram1_left : Option (Grid 12) := box30300_1_gram1_leftRows.map Grid.ofRows
theorem box30300_1_gram1_left_eq : splitChild? row30300Orientation.signs box30300_1_gram0_left 0 0 5 6 (104856942486389) false = box30300_1_gram1_left := by decide +kernel

def box30300_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram0_left 0 0 5 6 (104856942486389) true).map Grid.toRows)
def box30300_1_gram1_right : Option (Grid 12) := box30300_1_gram1_rightRows.map Grid.ofRows
theorem box30300_1_gram1_right_eq : splitChild? row30300Orientation.signs box30300_1_gram0_left 0 0 5 6 (104856942486389) true = box30300_1_gram1_right := by decide +kernel

def box30300_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041))).map Grid.toRows)
def box30300_1_gram64_run0 : Option (Grid 12) := box30300_1_gram64_run0Rows.map Grid.ofRows
theorem box30300_1_gram64_run0_eq : (box30300_1_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041)) = box30300_1_gram64_run0 := by decide +kernel

theorem box30300_1_gram64_run : box30300_1_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041) = box30300_1_gram64_run0 :=
  box30300_1_gram64_run0_eq

def box30300_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram64_run0 0 0 5 6 (77666886971908) false).map Grid.toRows)
def box30300_1_gram64_left : Option (Grid 12) := box30300_1_gram64_leftRows.map Grid.ofRows
theorem box30300_1_gram64_left_eq : splitChild? row30300Orientation.signs box30300_1_gram64_run0 0 0 5 6 (77666886971908) false = box30300_1_gram64_left := by decide +kernel

def box30300_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram64_run0 0 0 5 6 (77666886971908) true).map Grid.toRows)
def box30300_1_gram64_right : Option (Grid 12) := box30300_1_gram64_rightRows.map Grid.ofRows
theorem box30300_1_gram64_right_eq : splitChild? row30300Orientation.signs box30300_1_gram64_run0 0 0 5 6 (77666886971908) true = box30300_1_gram64_right := by decide +kernel

def box30300_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_1_gram64_left.bind (run row30300Orientation.signs 3 0x904140515486))).map Grid.toRows)
def box30300_1_gram65_run0 : Option (Grid 12) := box30300_1_gram65_run0Rows.map Grid.ofRows
theorem box30300_1_gram65_run0_eq : (box30300_1_gram64_left.bind (run row30300Orientation.signs 3 0x904140515486)) = box30300_1_gram65_run0 := by decide +kernel

theorem box30300_1_gram65_run : box30300_1_gram64_left.bind (run row30300Orientation.signs 3 0x904140515486) = box30300_1_gram65_run0 :=
  box30300_1_gram65_run0_eq

def box30300_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram65_run0 0 0 4 5 (146671684080252) false).map Grid.toRows)
def box30300_1_gram65_left : Option (Grid 12) := box30300_1_gram65_leftRows.map Grid.ofRows
theorem box30300_1_gram65_left_eq : splitChild? row30300Orientation.signs box30300_1_gram65_run0 0 0 4 5 (146671684080252) false = box30300_1_gram65_left := by decide +kernel

def box30300_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_1_gram65_run0 0 0 4 5 (146671684080252) true).map Grid.toRows)
def box30300_1_gram65_right : Option (Grid 12) := box30300_1_gram65_rightRows.map Grid.ofRows
theorem box30300_1_gram65_right_eq : splitChild? row30300Orientation.signs box30300_1_gram65_run0 0 0 4 5 (146671684080252) true = box30300_1_gram65_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
