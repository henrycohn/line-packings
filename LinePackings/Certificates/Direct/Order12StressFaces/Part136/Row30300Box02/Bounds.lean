module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30300Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30300 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30300_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30300Pattern row30300Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box30300_2_start : Option (Grid 12) := box30300_2_startRows.map Grid.ofRows
theorem box30300_2_start_eq : (some (angleStart row30300Pattern row30300Cuts (204526754952379, 204896190859312))) = box30300_2_start := by decide +kernel

def box30300_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498))).map Grid.toRows)
def box30300_2_gram0_run0 : Option (Grid 12) := box30300_2_gram0_run0Rows.map Grid.ofRows
theorem box30300_2_gram0_run0_eq : (box30300_2_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498)) = box30300_2_gram0_run0 := by decide +kernel

theorem box30300_2_gram0_run : box30300_2_start.bind (run row30300Orientation.signs 4 0x6032326096b8b498) = box30300_2_gram0_run0 :=
  box30300_2_gram0_run0_eq

def box30300_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram0_run0 0 0 4 5 (110324860391599) false).map Grid.toRows)
def box30300_2_gram0_left : Option (Grid 12) := box30300_2_gram0_leftRows.map Grid.ofRows
theorem box30300_2_gram0_left_eq : splitChild? row30300Orientation.signs box30300_2_gram0_run0 0 0 4 5 (110324860391599) false = box30300_2_gram0_left := by decide +kernel

def box30300_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram0_run0 0 0 4 5 (110324860391599) true).map Grid.toRows)
def box30300_2_gram0_right : Option (Grid 12) := box30300_2_gram0_rightRows.map Grid.ofRows
theorem box30300_2_gram0_right_eq : splitChild? row30300Orientation.signs box30300_2_gram0_run0 0 0 4 5 (110324860391599) true = box30300_2_gram0_right := by decide +kernel

theorem box30300_2_gram1_run : box30300_2_gram0_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram0_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram0_left

def box30300_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram0_left 0 0 5 6 (105053565890281) false).map Grid.toRows)
def box30300_2_gram1_left : Option (Grid 12) := box30300_2_gram1_leftRows.map Grid.ofRows
theorem box30300_2_gram1_left_eq : splitChild? row30300Orientation.signs box30300_2_gram0_left 0 0 5 6 (105053565890281) false = box30300_2_gram1_left := by decide +kernel

def box30300_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram0_left 0 0 5 6 (105053565890281) true).map Grid.toRows)
def box30300_2_gram1_right : Option (Grid 12) := box30300_2_gram1_rightRows.map Grid.ofRows
theorem box30300_2_gram1_right_eq : splitChild? row30300Orientation.signs box30300_2_gram0_left 0 0 5 6 (105053565890281) true = box30300_2_gram1_right := by decide +kernel

theorem box30300_2_gram2_run : box30300_2_gram1_left.bind (run row30300Orientation.signs 0 0x0) = box30300_2_gram1_left :=
  run_from_zero row30300Orientation.signs 0 box30300_2_gram1_left

def box30300_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram1_left 0 0 4 5 (63039195157742) false).map Grid.toRows)
def box30300_2_gram2_left : Option (Grid 12) := box30300_2_gram2_leftRows.map Grid.ofRows
theorem box30300_2_gram2_left_eq : splitChild? row30300Orientation.signs box30300_2_gram1_left 0 0 4 5 (63039195157742) false = box30300_2_gram2_left := by decide +kernel

def box30300_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram1_left 0 0 4 5 (63039195157742) true).map Grid.toRows)
def box30300_2_gram2_right : Option (Grid 12) := box30300_2_gram2_rightRows.map Grid.ofRows
theorem box30300_2_gram2_right_eq : splitChild? row30300Orientation.signs box30300_2_gram1_left 0 0 4 5 (63039195157742) true = box30300_2_gram2_right := by decide +kernel

def box30300_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041))).map Grid.toRows)
def box30300_2_gram74_run0 : Option (Grid 12) := box30300_2_gram74_run0Rows.map Grid.ofRows
theorem box30300_2_gram74_run0_eq : (box30300_2_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041)) = box30300_2_gram74_run0 := by decide +kernel

theorem box30300_2_gram74_run : box30300_2_gram0_right.bind (run row30300Orientation.signs 5 0xa0525320a25450425041) = box30300_2_gram74_run0 :=
  box30300_2_gram74_run0_eq

def box30300_2_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram74_run0 0 0 5 6 (77747045627367) false).map Grid.toRows)
def box30300_2_gram74_left : Option (Grid 12) := box30300_2_gram74_leftRows.map Grid.ofRows
theorem box30300_2_gram74_left_eq : splitChild? row30300Orientation.signs box30300_2_gram74_run0 0 0 5 6 (77747045627367) false = box30300_2_gram74_left := by decide +kernel

def box30300_2_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram74_run0 0 0 5 6 (77747045627367) true).map Grid.toRows)
def box30300_2_gram74_right : Option (Grid 12) := box30300_2_gram74_rightRows.map Grid.ofRows
theorem box30300_2_gram74_right_eq : splitChild? row30300Orientation.signs box30300_2_gram74_run0 0 0 5 6 (77747045627367) true = box30300_2_gram74_right := by decide +kernel

def box30300_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30300_2_gram74_left.bind (run row30300Orientation.signs 3 0x904140515486))).map Grid.toRows)
def box30300_2_gram75_run0 : Option (Grid 12) := box30300_2_gram75_run0Rows.map Grid.ofRows
theorem box30300_2_gram75_run0_eq : (box30300_2_gram74_left.bind (run row30300Orientation.signs 3 0x904140515486)) = box30300_2_gram75_run0 := by decide +kernel

theorem box30300_2_gram75_run : box30300_2_gram74_left.bind (run row30300Orientation.signs 3 0x904140515486) = box30300_2_gram75_run0 :=
  box30300_2_gram75_run0_eq

def box30300_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram75_run0 0 0 4 5 (146236053148046) false).map Grid.toRows)
def box30300_2_gram75_left : Option (Grid 12) := box30300_2_gram75_leftRows.map Grid.ofRows
theorem box30300_2_gram75_left_eq : splitChild? row30300Orientation.signs box30300_2_gram75_run0 0 0 4 5 (146236053148046) false = box30300_2_gram75_left := by decide +kernel

def box30300_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30300Orientation.signs box30300_2_gram75_run0 0 0 4 5 (146236053148046) true).map Grid.toRows)
def box30300_2_gram75_right : Option (Grid 12) := box30300_2_gram75_rightRows.map Grid.ofRows
theorem box30300_2_gram75_right_eq : splitChild? row30300Orientation.signs box30300_2_gram75_run0 0 0 4 5 (146236053148046) true = box30300_2_gram75_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
