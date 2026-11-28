module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27689_15_start : Option (Grid 12) := box27689_15_startRows.map Grid.ofRows
theorem box27689_15_start_eq : (some (angleStart row27689Pattern row27689Cuts (209329421742506, 209698857649439))) = box27689_15_start := by decide +kernel

def box27689_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_start.bind (run row27689Orientation.signs 8 0x76b23210b27676b221306487b27676b2))).map Grid.toRows)
def box27689_15_gram0_run0 : Option (Grid 12) := box27689_15_gram0_run0Rows.map Grid.ofRows
theorem box27689_15_gram0_run0_eq : (box27689_15_start.bind (run row27689Orientation.signs 8 0x76b23210b27676b221306487b27676b2)) = box27689_15_gram0_run0 := by decide +kernel

theorem box27689_15_gram0_run : box27689_15_start.bind (run row27689Orientation.signs 8 0x76b23210b27676b221306487b27676b2) = box27689_15_gram0_run0 :=
  box27689_15_gram0_run0_eq

def box27689_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram0_run0 0 0 3 7 (121726370613165) false).map Grid.toRows)
def box27689_15_gram0_left : Option (Grid 12) := box27689_15_gram0_leftRows.map Grid.ofRows
theorem box27689_15_gram0_left_eq : splitChild? row27689Orientation.signs box27689_15_gram0_run0 0 0 3 7 (121726370613165) false = box27689_15_gram0_left := by decide +kernel

def box27689_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram0_run0 0 0 3 7 (121726370613165) true).map Grid.toRows)
def box27689_15_gram0_right : Option (Grid 12) := box27689_15_gram0_rightRows.map Grid.ofRows
theorem box27689_15_gram0_right_eq : splitChild? row27689Orientation.signs box27689_15_gram0_run0 0 0 3 7 (121726370613165) true = box27689_15_gram0_right := by decide +kernel

theorem box27689_15_gram1_run : box27689_15_gram0_left.bind (run row27689Orientation.signs 0 0x0) = box27689_15_gram0_left :=
  run_from_zero row27689Orientation.signs 0 box27689_15_gram0_left

def box27689_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram0_left 0 0 1 7 (-115290780448616) false).map Grid.toRows)
def box27689_15_gram1_left : Option (Grid 12) := box27689_15_gram1_leftRows.map Grid.ofRows
theorem box27689_15_gram1_left_eq : splitChild? row27689Orientation.signs box27689_15_gram0_left 0 0 1 7 (-115290780448616) false = box27689_15_gram1_left := by decide +kernel

def box27689_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram0_left 0 0 1 7 (-115290780448616) true).map Grid.toRows)
def box27689_15_gram1_right : Option (Grid 12) := box27689_15_gram1_rightRows.map Grid.ofRows
theorem box27689_15_gram1_right_eq : splitChild? row27689Orientation.signs box27689_15_gram0_left 0 0 1 7 (-115290780448616) true = box27689_15_gram1_right := by decide +kernel

theorem box27689_15_gram3_run : box27689_15_gram1_right.bind (run row27689Orientation.signs 0 0x0) = box27689_15_gram1_right :=
  run_from_zero row27689Orientation.signs 0 box27689_15_gram1_right

def box27689_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram1_right 0 0 3 7 (77740127095028) false).map Grid.toRows)
def box27689_15_gram3_left : Option (Grid 12) := box27689_15_gram3_leftRows.map Grid.ofRows
theorem box27689_15_gram3_left_eq : splitChild? row27689Orientation.signs box27689_15_gram1_right 0 0 3 7 (77740127095028) false = box27689_15_gram3_left := by decide +kernel

def box27689_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram1_right 0 0 3 7 (77740127095028) true).map Grid.toRows)
def box27689_15_gram3_right : Option (Grid 12) := box27689_15_gram3_rightRows.map Grid.ofRows
theorem box27689_15_gram3_right_eq : splitChild? row27689Orientation.signs box27689_15_gram1_right 0 0 3 7 (77740127095028) true = box27689_15_gram3_right := by decide +kernel

def box27689_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram3_left.bind (run row27689Orientation.signs 2 0xb083b387))).map Grid.toRows)
def box27689_15_gram4_run0 : Option (Grid 12) := box27689_15_gram4_run0Rows.map Grid.ofRows
theorem box27689_15_gram4_run0_eq : (box27689_15_gram3_left.bind (run row27689Orientation.signs 2 0xb083b387)) = box27689_15_gram4_run0 := by decide +kernel

theorem box27689_15_gram4_run : box27689_15_gram3_left.bind (run row27689Orientation.signs 2 0xb083b387) = box27689_15_gram4_run0 :=
  box27689_15_gram4_run0_eq

def box27689_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram4_run0 0 0 1 7 (-72583576201109) false).map Grid.toRows)
def box27689_15_gram4_left : Option (Grid 12) := box27689_15_gram4_leftRows.map Grid.ofRows
theorem box27689_15_gram4_left_eq : splitChild? row27689Orientation.signs box27689_15_gram4_run0 0 0 1 7 (-72583576201109) false = box27689_15_gram4_left := by decide +kernel

def box27689_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram4_run0 0 0 1 7 (-72583576201109) true).map Grid.toRows)
def box27689_15_gram4_right : Option (Grid 12) := box27689_15_gram4_rightRows.map Grid.ofRows
theorem box27689_15_gram4_right_eq : splitChild? row27689Orientation.signs box27689_15_gram4_run0 0 0 1 7 (-72583576201109) true = box27689_15_gram4_right := by decide +kernel

def box27689_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram4_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
def box27689_15_gram5_run0 : Option (Grid 12) := box27689_15_gram5_run0Rows.map Grid.ofRows
theorem box27689_15_gram5_run0_eq : (box27689_15_gram4_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_15_gram5_run0 := by decide +kernel

theorem box27689_15_gram5_run : box27689_15_gram4_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_15_gram5_run0 :=
  box27689_15_gram5_run0_eq

def box27689_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram5_run0 0 0 3 7 (55747005335960) false).map Grid.toRows)
def box27689_15_gram5_left : Option (Grid 12) := box27689_15_gram5_leftRows.map Grid.ofRows
theorem box27689_15_gram5_left_eq : splitChild? row27689Orientation.signs box27689_15_gram5_run0 0 0 3 7 (55747005335960) false = box27689_15_gram5_left := by decide +kernel

def box27689_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram5_run0 0 0 3 7 (55747005335960) true).map Grid.toRows)
def box27689_15_gram5_right : Option (Grid 12) := box27689_15_gram5_rightRows.map Grid.ofRows
theorem box27689_15_gram5_right_eq : splitChild? row27689Orientation.signs box27689_15_gram5_run0 0 0 3 7 (55747005335960) true = box27689_15_gram5_right := by decide +kernel

def box27689_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387))).map Grid.toRows)
def box27689_15_gram23_run0 : Option (Grid 12) := box27689_15_gram23_run0Rows.map Grid.ofRows
theorem box27689_15_gram23_run0_eq : (box27689_15_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387)) = box27689_15_gram23_run0 := by decide +kernel

theorem box27689_15_gram23_run : box27689_15_gram5_right.bind (run row27689Orientation.signs 2 0x75a3a387) = box27689_15_gram23_run0 :=
  box27689_15_gram23_run0_eq

def box27689_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram23_run0 0 0 1 7 (-93937178324863) false).map Grid.toRows)
def box27689_15_gram23_left : Option (Grid 12) := box27689_15_gram23_leftRows.map Grid.ofRows
theorem box27689_15_gram23_left_eq : splitChild? row27689Orientation.signs box27689_15_gram23_run0 0 0 1 7 (-93937178324863) false = box27689_15_gram23_left := by decide +kernel

def box27689_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram23_run0 0 0 1 7 (-93937178324863) true).map Grid.toRows)
def box27689_15_gram23_right : Option (Grid 12) := box27689_15_gram23_rightRows.map Grid.ofRows
theorem box27689_15_gram23_right_eq : splitChild? row27689Orientation.signs box27689_15_gram23_run0 0 0 1 7 (-93937178324863) true = box27689_15_gram23_right := by decide +kernel

def box27689_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram23_right.bind (run row27689Orientation.signs 1 0x8671))).map Grid.toRows)
def box27689_15_gram25_run0 : Option (Grid 12) := box27689_15_gram25_run0Rows.map Grid.ofRows
theorem box27689_15_gram25_run0_eq : (box27689_15_gram23_right.bind (run row27689Orientation.signs 1 0x8671)) = box27689_15_gram25_run0 := by decide +kernel

theorem box27689_15_gram25_run : box27689_15_gram23_right.bind (run row27689Orientation.signs 1 0x8671) = box27689_15_gram25_run0 :=
  box27689_15_gram25_run0_eq

def box27689_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram25_run0 0 0 3 7 (66743566215494) false).map Grid.toRows)
def box27689_15_gram25_left : Option (Grid 12) := box27689_15_gram25_leftRows.map Grid.ofRows
theorem box27689_15_gram25_left_eq : splitChild? row27689Orientation.signs box27689_15_gram25_run0 0 0 3 7 (66743566215494) false = box27689_15_gram25_left := by decide +kernel

def box27689_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram25_run0 0 0 3 7 (66743566215494) true).map Grid.toRows)
def box27689_15_gram25_right : Option (Grid 12) := box27689_15_gram25_rightRows.map Grid.ofRows
theorem box27689_15_gram25_right_eq : splitChild? row27689Orientation.signs box27689_15_gram25_run0 0 0 3 7 (66743566215494) true = box27689_15_gram25_right := by decide +kernel

def box27689_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4))).map Grid.toRows)
def box27689_15_gram44_run0 : Option (Grid 12) := box27689_15_gram44_run0Rows.map Grid.ofRows
theorem box27689_15_gram44_run0_eq : (box27689_15_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4)) = box27689_15_gram44_run0 := by decide +kernel

theorem box27689_15_gram44_run : box27689_15_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4) = box27689_15_gram44_run0 :=
  box27689_15_gram44_run0_eq

def box27689_15_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram44_run0 0 0 3 7 (55747005335960) false).map Grid.toRows)
def box27689_15_gram44_left : Option (Grid 12) := box27689_15_gram44_leftRows.map Grid.ofRows
theorem box27689_15_gram44_left_eq : splitChild? row27689Orientation.signs box27689_15_gram44_run0 0 0 3 7 (55747005335960) false = box27689_15_gram44_left := by decide +kernel

def box27689_15_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram44_run0 0 0 3 7 (55747005335960) true).map Grid.toRows)
def box27689_15_gram44_right : Option (Grid 12) := box27689_15_gram44_rightRows.map Grid.ofRows
theorem box27689_15_gram44_right_eq : splitChild? row27689Orientation.signs box27689_15_gram44_run0 0 0 3 7 (55747005335960) true = box27689_15_gram44_right := by decide +kernel

def box27689_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram44_left.bind (run row27689Orientation.signs 9 0x43b9b490b3876387b084b083a17380737031))).map Grid.toRows)
def box27689_15_gram45_run0 : Option (Grid 12) := box27689_15_gram45_run0Rows.map Grid.ofRows
theorem box27689_15_gram45_run0_eq : (box27689_15_gram44_left.bind (run row27689Orientation.signs 9 0x43b9b490b3876387b084b083a17380737031)) = box27689_15_gram45_run0 := by decide +kernel

theorem box27689_15_gram45_run : box27689_15_gram44_left.bind (run row27689Orientation.signs 9 0x43b9b490b3876387b084b083a17380737031) = box27689_15_gram45_run0 :=
  box27689_15_gram45_run0_eq

def box27689_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram45_run0 0 0 1 7 (-51229974077356) false).map Grid.toRows)
def box27689_15_gram45_left : Option (Grid 12) := box27689_15_gram45_leftRows.map Grid.ofRows
theorem box27689_15_gram45_left_eq : splitChild? row27689Orientation.signs box27689_15_gram45_run0 0 0 1 7 (-51229974077356) false = box27689_15_gram45_left := by decide +kernel

def box27689_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram45_run0 0 0 1 7 (-51229974077356) true).map Grid.toRows)
def box27689_15_gram45_right : Option (Grid 12) := box27689_15_gram45_rightRows.map Grid.ofRows
theorem box27689_15_gram45_right_eq : splitChild? row27689Orientation.signs box27689_15_gram45_run0 0 0 1 7 (-51229974077356) true = box27689_15_gram45_right := by decide +kernel

theorem box27689_15_gram62_run : box27689_15_gram44_right.bind (run row27689Orientation.signs 0 0x0) = box27689_15_gram44_right :=
  run_from_zero row27689Orientation.signs 0 box27689_15_gram44_right

def box27689_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram44_right 0 0 1 7 (-51229974077356) false).map Grid.toRows)
def box27689_15_gram62_left : Option (Grid 12) := box27689_15_gram62_leftRows.map Grid.ofRows
theorem box27689_15_gram62_left_eq : splitChild? row27689Orientation.signs box27689_15_gram44_right 0 0 1 7 (-51229974077356) false = box27689_15_gram62_left := by decide +kernel

def box27689_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram44_right 0 0 1 7 (-51229974077356) true).map Grid.toRows)
def box27689_15_gram62_right : Option (Grid 12) := box27689_15_gram62_rightRows.map Grid.ofRows
theorem box27689_15_gram62_right_eq : splitChild? row27689Orientation.signs box27689_15_gram44_right 0 0 1 7 (-51229974077356) true = box27689_15_gram62_right := by decide +kernel

def box27689_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram62_left.bind (run row27689Orientation.signs 4 0xa471a087a1737031))).map Grid.toRows)
def box27689_15_gram63_run0 : Option (Grid 12) := box27689_15_gram63_run0Rows.map Grid.ofRows
theorem box27689_15_gram63_run0_eq : (box27689_15_gram62_left.bind (run row27689Orientation.signs 4 0xa471a087a1737031)) = box27689_15_gram63_run0 := by decide +kernel

theorem box27689_15_gram63_run : box27689_15_gram62_left.bind (run row27689Orientation.signs 4 0xa471a087a1737031) = box27689_15_gram63_run0 :=
  box27689_15_gram63_run0_eq

def box27689_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram63_run0 0 0 3 7 (66743566215494) false).map Grid.toRows)
def box27689_15_gram63_left : Option (Grid 12) := box27689_15_gram63_leftRows.map Grid.ofRows
theorem box27689_15_gram63_left_eq : splitChild? row27689Orientation.signs box27689_15_gram63_run0 0 0 3 7 (66743566215494) false = box27689_15_gram63_left := by decide +kernel

def box27689_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram63_run0 0 0 3 7 (66743566215494) true).map Grid.toRows)
def box27689_15_gram63_right : Option (Grid 12) := box27689_15_gram63_rightRows.map Grid.ofRows
theorem box27689_15_gram63_right_eq : splitChild? row27689Orientation.signs box27689_15_gram63_run0 0 0 3 7 (66743566215494) true = box27689_15_gram63_right := by decide +kernel

def box27689_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram3_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
def box27689_15_gram99_run0 : Option (Grid 12) := box27689_15_gram99_run0Rows.map Grid.ofRows
theorem box27689_15_gram99_run0_eq : (box27689_15_gram3_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_15_gram99_run0 := by decide +kernel

theorem box27689_15_gram99_run : box27689_15_gram3_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_15_gram99_run0 :=
  box27689_15_gram99_run0_eq

def box27689_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram99_run0 0 0 1 7 (-72583576201109) false).map Grid.toRows)
def box27689_15_gram99_left : Option (Grid 12) := box27689_15_gram99_leftRows.map Grid.ofRows
theorem box27689_15_gram99_left_eq : splitChild? row27689Orientation.signs box27689_15_gram99_run0 0 0 1 7 (-72583576201109) false = box27689_15_gram99_left := by decide +kernel

def box27689_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram99_run0 0 0 1 7 (-72583576201109) true).map Grid.toRows)
def box27689_15_gram99_right : Option (Grid 12) := box27689_15_gram99_rightRows.map Grid.ofRows
theorem box27689_15_gram99_right_eq : splitChild? row27689Orientation.signs box27689_15_gram99_run0 0 0 1 7 (-72583576201109) true = box27689_15_gram99_right := by decide +kernel

theorem box27689_15_gram103_run : box27689_15_gram99_right.bind (run row27689Orientation.signs 0 0x0) = box27689_15_gram99_right :=
  run_from_zero row27689Orientation.signs 0 box27689_15_gram99_right

def box27689_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram99_right 0 0 3 7 (99733248854096) false).map Grid.toRows)
def box27689_15_gram103_left : Option (Grid 12) := box27689_15_gram103_leftRows.map Grid.ofRows
theorem box27689_15_gram103_left_eq : splitChild? row27689Orientation.signs box27689_15_gram99_right 0 0 3 7 (99733248854096) false = box27689_15_gram103_left := by decide +kernel

def box27689_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram99_right 0 0 3 7 (99733248854096) true).map Grid.toRows)
def box27689_15_gram103_right : Option (Grid 12) := box27689_15_gram103_rightRows.map Grid.ofRows
theorem box27689_15_gram103_right_eq : splitChild? row27689Orientation.signs box27689_15_gram99_right 0 0 3 7 (99733248854096) true = box27689_15_gram103_right := by decide +kernel

def box27689_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_15_gram103_left.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
def box27689_15_gram104_run0 : Option (Grid 12) := box27689_15_gram104_run0Rows.map Grid.ofRows
theorem box27689_15_gram104_run0_eq : (box27689_15_gram103_left.bind (run row27689Orientation.signs 1 0xb387)) = box27689_15_gram104_run0 := by decide +kernel

theorem box27689_15_gram104_run : box27689_15_gram103_left.bind (run row27689Orientation.signs 1 0xb387) = box27689_15_gram104_run0 :=
  box27689_15_gram104_run0_eq

def box27689_15_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram104_run0 0 0 1 7 (-51229974077356) false).map Grid.toRows)
def box27689_15_gram104_left : Option (Grid 12) := box27689_15_gram104_leftRows.map Grid.ofRows
theorem box27689_15_gram104_left_eq : splitChild? row27689Orientation.signs box27689_15_gram104_run0 0 0 1 7 (-51229974077356) false = box27689_15_gram104_left := by decide +kernel

def box27689_15_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_15_gram104_run0 0 0 1 7 (-51229974077356) true).map Grid.toRows)
def box27689_15_gram104_right : Option (Grid 12) := box27689_15_gram104_rightRows.map Grid.ofRows
theorem box27689_15_gram104_right_eq : splitChild? row27689Orientation.signs box27689_15_gram104_run0 0 0 1 7 (-51229974077356) true = box27689_15_gram104_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
