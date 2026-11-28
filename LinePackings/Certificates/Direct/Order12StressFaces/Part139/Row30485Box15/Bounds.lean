module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30485 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30485_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30485Pattern row30485Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30485_15_start : Option (Grid 12) := box30485_15_startRows.map Grid.ofRows
theorem box30485_15_start_eq : (some (angleStart row30485Pattern row30485Cuts (209329421742506, 209698857649439))) = box30485_15_start := by decide +kernel

def box30485_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_start.bind (run row30485Orientation.signs 5 0x5497a397957460825082))).map Grid.toRows)
def box30485_15_gram0_run0 : Option (Grid 12) := box30485_15_gram0_run0Rows.map Grid.ofRows
theorem box30485_15_gram0_run0_eq : (box30485_15_start.bind (run row30485Orientation.signs 5 0x5497a397957460825082)) = box30485_15_gram0_run0 := by decide +kernel

theorem box30485_15_gram0_run : box30485_15_start.bind (run row30485Orientation.signs 5 0x5497a397957460825082) = box30485_15_gram0_run0 :=
  box30485_15_gram0_run0_eq

def box30485_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram0_run0 0 0 5 6 (110285339064662) false).map Grid.toRows)
def box30485_15_gram0_left : Option (Grid 12) := box30485_15_gram0_leftRows.map Grid.ofRows
theorem box30485_15_gram0_left_eq : splitChild? row30485Orientation.signs box30485_15_gram0_run0 0 0 5 6 (110285339064662) false = box30485_15_gram0_left := by decide +kernel

def box30485_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram0_run0 0 0 5 6 (110285339064662) true).map Grid.toRows)
def box30485_15_gram0_right : Option (Grid 12) := box30485_15_gram0_rightRows.map Grid.ofRows
theorem box30485_15_gram0_right_eq : splitChild? row30485Orientation.signs box30485_15_gram0_run0 0 0 5 6 (110285339064662) true = box30485_15_gram0_right := by decide +kernel

def box30485_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram0_left.bind (run row30485Orientation.signs 4 0x4072706550627652))).map Grid.toRows)
def box30485_15_gram1_run0 : Option (Grid 12) := box30485_15_gram1_run0Rows.map Grid.ofRows
theorem box30485_15_gram1_run0_eq : (box30485_15_gram0_left.bind (run row30485Orientation.signs 4 0x4072706550627652)) = box30485_15_gram1_run0 := by decide +kernel

theorem box30485_15_gram1_run : box30485_15_gram0_left.bind (run row30485Orientation.signs 4 0x4072706550627652) = box30485_15_gram1_run0 :=
  box30485_15_gram1_run0_eq

def box30485_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram1_run0 0 0 4 5 (95157150744308) false).map Grid.toRows)
def box30485_15_gram1_left : Option (Grid 12) := box30485_15_gram1_leftRows.map Grid.ofRows
theorem box30485_15_gram1_left_eq : splitChild? row30485Orientation.signs box30485_15_gram1_run0 0 0 4 5 (95157150744308) false = box30485_15_gram1_left := by decide +kernel

def box30485_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram1_run0 0 0 4 5 (95157150744308) true).map Grid.toRows)
def box30485_15_gram1_right : Option (Grid 12) := box30485_15_gram1_rightRows.map Grid.ofRows
theorem box30485_15_gram1_right_eq : splitChild? row30485Orientation.signs box30485_15_gram1_run0 0 0 4 5 (95157150744308) true = box30485_15_gram1_right := by decide +kernel

theorem box30485_15_gram2_run : box30485_15_gram1_left.bind (run row30485Orientation.signs 0 0x0) = box30485_15_gram1_left :=
  run_from_zero row30485Orientation.signs 0 box30485_15_gram1_left

def box30485_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram1_left 0 0 5 6 (72019611320777) false).map Grid.toRows)
def box30485_15_gram2_left : Option (Grid 12) := box30485_15_gram2_leftRows.map Grid.ofRows
theorem box30485_15_gram2_left_eq : splitChild? row30485Orientation.signs box30485_15_gram1_left 0 0 5 6 (72019611320777) false = box30485_15_gram2_left := by decide +kernel

def box30485_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram1_left 0 0 5 6 (72019611320777) true).map Grid.toRows)
def box30485_15_gram2_right : Option (Grid 12) := box30485_15_gram2_rightRows.map Grid.ofRows
theorem box30485_15_gram2_right_eq : splitChild? row30485Orientation.signs box30485_15_gram1_left 0 0 5 6 (72019611320777) true = box30485_15_gram2_right := by decide +kernel

def box30485_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram2_right.bind (run row30485Orientation.signs 3 0x4072b2657065))).map Grid.toRows)
def box30485_15_gram4_run0 : Option (Grid 12) := box30485_15_gram4_run0Rows.map Grid.ofRows
theorem box30485_15_gram4_run0_eq : (box30485_15_gram2_right.bind (run row30485Orientation.signs 3 0x4072b2657065)) = box30485_15_gram4_run0 := by decide +kernel

theorem box30485_15_gram4_run : box30485_15_gram2_right.bind (run row30485Orientation.signs 3 0x4072b2657065) = box30485_15_gram4_run0 :=
  box30485_15_gram4_run0_eq

def box30485_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram4_run0 0 0 4 5 (62516761348955) false).map Grid.toRows)
def box30485_15_gram4_left : Option (Grid 12) := box30485_15_gram4_leftRows.map Grid.ofRows
theorem box30485_15_gram4_left_eq : splitChild? row30485Orientation.signs box30485_15_gram4_run0 0 0 4 5 (62516761348955) false = box30485_15_gram4_left := by decide +kernel

def box30485_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram4_run0 0 0 4 5 (62516761348955) true).map Grid.toRows)
def box30485_15_gram4_right : Option (Grid 12) := box30485_15_gram4_rightRows.map Grid.ofRows
theorem box30485_15_gram4_right_eq : splitChild? row30485Orientation.signs box30485_15_gram4_run0 0 0 4 5 (62516761348955) true = box30485_15_gram4_right := by decide +kernel

def box30485_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654))).map Grid.toRows)
def box30485_15_gram5_run0 : Option (Grid 12) := box30485_15_gram5_run0Rows.map Grid.ofRows
theorem box30485_15_gram5_run0_eq : (box30485_15_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654)) = box30485_15_gram5_run0 := by decide +kernel

theorem box30485_15_gram5_run : box30485_15_gram4_left.bind (run row30485Orientation.signs 4 0xb475b7a9b7627654) = box30485_15_gram5_run0 :=
  box30485_15_gram5_run0_eq

def box30485_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram5_run0 0 0 5 6 (91152475192719) false).map Grid.toRows)
def box30485_15_gram5_left : Option (Grid 12) := box30485_15_gram5_leftRows.map Grid.ofRows
theorem box30485_15_gram5_left_eq : splitChild? row30485Orientation.signs box30485_15_gram5_run0 0 0 5 6 (91152475192719) false = box30485_15_gram5_left := by decide +kernel

def box30485_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram5_run0 0 0 5 6 (91152475192719) true).map Grid.toRows)
def box30485_15_gram5_right : Option (Grid 12) := box30485_15_gram5_rightRows.map Grid.ofRows
theorem box30485_15_gram5_right_eq : splitChild? row30485Orientation.signs box30485_15_gram5_run0 0 0 5 6 (91152475192719) true = box30485_15_gram5_right := by decide +kernel

def box30485_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram5_right.bind (run row30485Orientation.signs 6 0xb497b7622180b26581655062))).map Grid.toRows)
def box30485_15_gram23_run0 : Option (Grid 12) := box30485_15_gram23_run0Rows.map Grid.ofRows
theorem box30485_15_gram23_run0_eq : (box30485_15_gram5_right.bind (run row30485Orientation.signs 6 0xb497b7622180b26581655062)) = box30485_15_gram23_run0 := by decide +kernel

theorem box30485_15_gram23_run : box30485_15_gram5_right.bind (run row30485Orientation.signs 6 0xb497b7622180b26581655062) = box30485_15_gram23_run0 :=
  box30485_15_gram23_run0_eq

def box30485_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram23_run0 0 0 4 5 (46196566651278) false).map Grid.toRows)
def box30485_15_gram23_left : Option (Grid 12) := box30485_15_gram23_leftRows.map Grid.ofRows
theorem box30485_15_gram23_left_eq : splitChild? row30485Orientation.signs box30485_15_gram23_run0 0 0 4 5 (46196566651278) false = box30485_15_gram23_left := by decide +kernel

def box30485_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram23_run0 0 0 4 5 (46196566651278) true).map Grid.toRows)
def box30485_15_gram23_right : Option (Grid 12) := box30485_15_gram23_rightRows.map Grid.ofRows
theorem box30485_15_gram23_right_eq : splitChild? row30485Orientation.signs box30485_15_gram23_run0 0 0 4 5 (46196566651278) true = box30485_15_gram23_right := by decide +kernel

def box30485_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_15_gram23_right.bind (run row30485Orientation.signs 8 0x504161a4a154407242b6b4657065a564))).map Grid.toRows)
def box30485_15_gram29_run0 : Option (Grid 12) := box30485_15_gram29_run0Rows.map Grid.ofRows
theorem box30485_15_gram29_run0_eq : (box30485_15_gram23_right.bind (run row30485Orientation.signs 8 0x504161a4a154407242b6b4657065a564)) = box30485_15_gram29_run0 := by decide +kernel

theorem box30485_15_gram29_run : box30485_15_gram23_right.bind (run row30485Orientation.signs 8 0x504161a4a154407242b6b4657065a564) = box30485_15_gram29_run0 :=
  box30485_15_gram29_run0_eq

def box30485_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram29_run0 0 0 5 6 (100718907128690) false).map Grid.toRows)
def box30485_15_gram29_left : Option (Grid 12) := box30485_15_gram29_leftRows.map Grid.ofRows
theorem box30485_15_gram29_left_eq : splitChild? row30485Orientation.signs box30485_15_gram29_run0 0 0 5 6 (100718907128690) false = box30485_15_gram29_left := by decide +kernel

def box30485_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_15_gram29_run0 0 0 5 6 (100718907128690) true).map Grid.toRows)
def box30485_15_gram29_right : Option (Grid 12) := box30485_15_gram29_rightRows.map Grid.ofRows
theorem box30485_15_gram29_right_eq : splitChild? row30485Orientation.signs box30485_15_gram29_run0 0 0 5 6 (100718907128690) true = box30485_15_gram29_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
