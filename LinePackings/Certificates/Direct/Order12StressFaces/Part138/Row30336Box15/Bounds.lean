module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30336 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30336_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30336Pattern row30336Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30336_15_start : Option (Grid 12) := box30336_15_startRows.map Grid.ofRows
theorem box30336_15_start_eq : (some (angleStart row30336Pattern row30336Cuts (209329421742506, 209698857649439))) = box30336_15_start := by decide +kernel

def box30336_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_start.bind (run row30336Orientation.signs 6 0x74b9a1b491b482a37263a943))).map Grid.toRows)
def box30336_15_gram0_run0 : Option (Grid 12) := box30336_15_gram0_run0Rows.map Grid.ofRows
theorem box30336_15_gram0_run0_eq : (box30336_15_start.bind (run row30336Orientation.signs 6 0x74b9a1b491b482a37263a943)) = box30336_15_gram0_run0 := by decide +kernel

theorem box30336_15_gram0_run : box30336_15_start.bind (run row30336Orientation.signs 6 0x74b9a1b491b482a37263a943) = box30336_15_gram0_run0 :=
  box30336_15_gram0_run0_eq

def box30336_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram0_run0 0 0 4 7 (-115344141586572) false).map Grid.toRows)
def box30336_15_gram0_left : Option (Grid 12) := box30336_15_gram0_leftRows.map Grid.ofRows
theorem box30336_15_gram0_left_eq : splitChild? row30336Orientation.signs box30336_15_gram0_run0 0 0 4 7 (-115344141586572) false = box30336_15_gram0_left := by decide +kernel

def box30336_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram0_run0 0 0 4 7 (-115344141586572) true).map Grid.toRows)
def box30336_15_gram0_right : Option (Grid 12) := box30336_15_gram0_rightRows.map Grid.ofRows
theorem box30336_15_gram0_right_eq : splitChild? row30336Orientation.signs box30336_15_gram0_run0 0 0 4 7 (-115344141586572) true = box30336_15_gram0_right := by decide +kernel

theorem box30336_15_gram4_run : box30336_15_gram0_right.bind (run row30336Orientation.signs 0 0x0) = box30336_15_gram0_right :=
  run_from_zero row30336Orientation.signs 0 box30336_15_gram0_right

def box30336_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram0_right 0 0 7 8 (115344141586572) false).map Grid.toRows)
def box30336_15_gram4_left : Option (Grid 12) := box30336_15_gram4_leftRows.map Grid.ofRows
theorem box30336_15_gram4_left_eq : splitChild? row30336Orientation.signs box30336_15_gram0_right 0 0 7 8 (115344141586572) false = box30336_15_gram4_left := by decide +kernel

def box30336_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram0_right 0 0 7 8 (115344141586572) true).map Grid.toRows)
def box30336_15_gram4_right : Option (Grid 12) := box30336_15_gram4_rightRows.map Grid.ofRows
theorem box30336_15_gram4_right_eq : splitChild? row30336Orientation.signs box30336_15_gram0_right 0 0 7 8 (115344141586572) true = box30336_15_gram4_right := by decide +kernel

theorem box30336_15_gram5_run : box30336_15_gram4_left.bind (run row30336Orientation.signs 0 0x0) = box30336_15_gram4_left :=
  run_from_zero row30336Orientation.signs 0 box30336_15_gram4_left

def box30336_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram4_left 0 0 4 7 (-72610256770087) false).map Grid.toRows)
def box30336_15_gram5_left : Option (Grid 12) := box30336_15_gram5_leftRows.map Grid.ofRows
theorem box30336_15_gram5_left_eq : splitChild? row30336Orientation.signs box30336_15_gram4_left 0 0 4 7 (-72610256770087) false = box30336_15_gram5_left := by decide +kernel

def box30336_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram4_left 0 0 4 7 (-72610256770087) true).map Grid.toRows)
def box30336_15_gram5_right : Option (Grid 12) := box30336_15_gram5_rightRows.map Grid.ofRows
theorem box30336_15_gram5_right_eq : splitChild? row30336Orientation.signs box30336_15_gram4_left 0 0 4 7 (-72610256770087) true = box30336_15_gram5_right := by decide +kernel

def box30336_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram5_left.bind (run row30336Orientation.signs 4 0xa19771b471a4a974))).map Grid.toRows)
def box30336_15_gram6_run0 : Option (Grid 12) := box30336_15_gram6_run0Rows.map Grid.ofRows
theorem box30336_15_gram6_run0_eq : (box30336_15_gram5_left.bind (run row30336Orientation.signs 4 0xa19771b471a4a974)) = box30336_15_gram6_run0 := by decide +kernel

theorem box30336_15_gram6_run : box30336_15_gram5_left.bind (run row30336Orientation.signs 4 0xa19771b471a4a974) = box30336_15_gram6_run0 :=
  box30336_15_gram6_run0_eq

def box30336_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram6_run0 0 0 7 8 (72610256770087) false).map Grid.toRows)
def box30336_15_gram6_left : Option (Grid 12) := box30336_15_gram6_leftRows.map Grid.ofRows
theorem box30336_15_gram6_left_eq : splitChild? row30336Orientation.signs box30336_15_gram6_run0 0 0 7 8 (72610256770087) false = box30336_15_gram6_left := by decide +kernel

def box30336_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram6_run0 0 0 7 8 (72610256770087) true).map Grid.toRows)
def box30336_15_gram6_right : Option (Grid 12) := box30336_15_gram6_rightRows.map Grid.ofRows
theorem box30336_15_gram6_right_eq : splitChild? row30336Orientation.signs box30336_15_gram6_run0 0 0 7 8 (72610256770087) true = box30336_15_gram6_right := by decide +kernel

def box30336_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_15_gram6_right.bind (run row30336Orientation.signs 2 0xa6946487))).map Grid.toRows)
def box30336_15_gram8_run0 : Option (Grid 12) := box30336_15_gram8_run0Rows.map Grid.ofRows
theorem box30336_15_gram8_run0_eq : (box30336_15_gram6_right.bind (run row30336Orientation.signs 2 0xa6946487)) = box30336_15_gram8_run0 := by decide +kernel

theorem box30336_15_gram8_run : box30336_15_gram6_right.bind (run row30336Orientation.signs 2 0xa6946487) = box30336_15_gram8_run0 :=
  box30336_15_gram8_run0_eq

def box30336_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram8_run0 0 0 4 7 (-93977199178330) false).map Grid.toRows)
def box30336_15_gram8_left : Option (Grid 12) := box30336_15_gram8_leftRows.map Grid.ofRows
theorem box30336_15_gram8_left_eq : splitChild? row30336Orientation.signs box30336_15_gram8_run0 0 0 4 7 (-93977199178330) false = box30336_15_gram8_left := by decide +kernel

def box30336_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_15_gram8_run0 0 0 4 7 (-93977199178330) true).map Grid.toRows)
def box30336_15_gram8_right : Option (Grid 12) := box30336_15_gram8_rightRows.map Grid.ofRows
theorem box30336_15_gram8_right_eq : splitChild? row30336Orientation.signs box30336_15_gram8_run0 0 0 4 7 (-93977199178330) true = box30336_15_gram8_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
