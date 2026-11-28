module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30612_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30612Pattern row30612Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30612_8_start : Option (Grid 12) := box30612_8_startRows.map Grid.ofRows
theorem box30612_8_start_eq : (some (angleStart row30612Pattern row30612Cuts (209329421742506, 209698857649439))) = box30612_8_start := by decide +kernel

def box30612_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_start.bind (run row30612Orientation.signs 7 0xa297914395b24061403131603140))).map Grid.toRows)
def box30612_8_gram0_run0 : Option (Grid 12) := box30612_8_gram0_run0Rows.map Grid.ofRows
theorem box30612_8_gram0_run0_eq : (box30612_8_start.bind (run row30612Orientation.signs 7 0xa297914395b24061403131603140)) = box30612_8_gram0_run0 := by decide +kernel

theorem box30612_8_gram0_run : box30612_8_start.bind (run row30612Orientation.signs 7 0xa297914395b24061403131603140) = box30612_8_gram0_run0 :=
  box30612_8_gram0_run0_eq

def box30612_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram0_run0 0 0 8 10 (-115344141586572) false).map Grid.toRows)
def box30612_8_gram0_left : Option (Grid 12) := box30612_8_gram0_leftRows.map Grid.ofRows
theorem box30612_8_gram0_left_eq : splitChild? row30612Orientation.signs box30612_8_gram0_run0 0 0 8 10 (-115344141586572) false = box30612_8_gram0_left := by decide +kernel

def box30612_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram0_run0 0 0 8 10 (-115344141586572) true).map Grid.toRows)
def box30612_8_gram0_right : Option (Grid 12) := box30612_8_gram0_rightRows.map Grid.ofRows
theorem box30612_8_gram0_right_eq : splitChild? row30612Orientation.signs box30612_8_gram0_run0 0 0 8 10 (-115344141586572) true = box30612_8_gram0_right := by decide +kernel

theorem box30612_8_gram22_run : box30612_8_gram0_right.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram0_right :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram0_right

def box30612_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram0_right 0 0 8 9 (113967486704656) false).map Grid.toRows)
def box30612_8_gram22_left : Option (Grid 12) := box30612_8_gram22_leftRows.map Grid.ofRows
theorem box30612_8_gram22_left_eq : splitChild? row30612Orientation.signs box30612_8_gram0_right 0 0 8 9 (113967486704656) false = box30612_8_gram22_left := by decide +kernel

def box30612_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram0_right 0 0 8 9 (113967486704656) true).map Grid.toRows)
def box30612_8_gram22_right : Option (Grid 12) := box30612_8_gram22_rightRows.map Grid.ofRows
theorem box30612_8_gram22_right_eq : splitChild? row30612Orientation.signs box30612_8_gram0_right 0 0 8 9 (113967486704656) true = box30612_8_gram22_right := by decide +kernel

theorem box30612_8_gram23_run : box30612_8_gram22_left.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram22_left :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram22_left

def box30612_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram22_left 0 0 8 10 (-72610256770087) false).map Grid.toRows)
def box30612_8_gram23_left : Option (Grid 12) := box30612_8_gram23_leftRows.map Grid.ofRows
theorem box30612_8_gram23_left_eq : splitChild? row30612Orientation.signs box30612_8_gram22_left 0 0 8 10 (-72610256770087) false = box30612_8_gram23_left := by decide +kernel

def box30612_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram22_left 0 0 8 10 (-72610256770087) true).map Grid.toRows)
def box30612_8_gram23_right : Option (Grid 12) := box30612_8_gram23_rightRows.map Grid.ofRows
theorem box30612_8_gram23_right_eq : splitChild? row30612Orientation.signs box30612_8_gram22_left 0 0 8 10 (-72610256770087) true = box30612_8_gram23_right := by decide +kernel

theorem box30612_8_gram24_run : box30612_8_gram23_left.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram23_left :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram23_left

def box30612_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram23_left 0 0 8 9 (71921929329129) false).map Grid.toRows)
def box30612_8_gram24_left : Option (Grid 12) := box30612_8_gram24_leftRows.map Grid.ofRows
theorem box30612_8_gram24_left_eq : splitChild? row30612Orientation.signs box30612_8_gram23_left 0 0 8 9 (71921929329129) false = box30612_8_gram24_left := by decide +kernel

def box30612_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram23_left 0 0 8 9 (71921929329129) true).map Grid.toRows)
def box30612_8_gram24_right : Option (Grid 12) := box30612_8_gram24_rightRows.map Grid.ofRows
theorem box30612_8_gram24_right_eq : splitChild? row30612Orientation.signs box30612_8_gram23_left 0 0 8 9 (71921929329129) true = box30612_8_gram24_right := by decide +kernel

theorem box30612_8_gram26_run : box30612_8_gram24_right.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram24_right :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram24_right

def box30612_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram24_right 0 0 8 10 (-93977199178330) false).map Grid.toRows)
def box30612_8_gram26_left : Option (Grid 12) := box30612_8_gram26_leftRows.map Grid.ofRows
theorem box30612_8_gram26_left_eq : splitChild? row30612Orientation.signs box30612_8_gram24_right 0 0 8 10 (-93977199178330) false = box30612_8_gram26_left := by decide +kernel

def box30612_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram24_right 0 0 8 10 (-93977199178330) true).map Grid.toRows)
def box30612_8_gram26_right : Option (Grid 12) := box30612_8_gram26_rightRows.map Grid.ofRows
theorem box30612_8_gram26_right_eq : splitChild? row30612Orientation.signs box30612_8_gram24_right 0 0 8 10 (-93977199178330) true = box30612_8_gram26_right := by decide +kernel

def box30612_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram26_left.bind (run row30612Orientation.signs 1 0x82a7))).map Grid.toRows)
def box30612_8_gram27_run0 : Option (Grid 12) := box30612_8_gram27_run0Rows.map Grid.ofRows
theorem box30612_8_gram27_run0_eq : (box30612_8_gram26_left.bind (run row30612Orientation.signs 1 0x82a7)) = box30612_8_gram27_run0 := by decide +kernel

theorem box30612_8_gram27_run : box30612_8_gram26_left.bind (run row30612Orientation.signs 1 0x82a7) = box30612_8_gram27_run0 :=
  box30612_8_gram27_run0_eq

def box30612_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram27_run0 0 0 8 9 (92944708016892) false).map Grid.toRows)
def box30612_8_gram27_left : Option (Grid 12) := box30612_8_gram27_leftRows.map Grid.ofRows
theorem box30612_8_gram27_left_eq : splitChild? row30612Orientation.signs box30612_8_gram27_run0 0 0 8 9 (92944708016892) false = box30612_8_gram27_left := by decide +kernel

def box30612_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram27_run0 0 0 8 9 (92944708016892) true).map Grid.toRows)
def box30612_8_gram27_right : Option (Grid 12) := box30612_8_gram27_rightRows.map Grid.ofRows
theorem box30612_8_gram27_right_eq : splitChild? row30612Orientation.signs box30612_8_gram27_run0 0 0 8 9 (92944708016892) true = box30612_8_gram27_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
