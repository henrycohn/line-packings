module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box12184_14_start : Option (Grid 12) := box12184_14_startRows.map Grid.ofRows
theorem box12184_14_start_eq : (some (angleStart row12184Pattern row12184Cuts (208959985835573, 209329421742506))) = box12184_14_start := by decide +kernel

def box12184_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_start.bind (run row12184Orientation.signs 12 0x32102130321065b2213072bab3a853a7a2b582b5b26587a3))).map Grid.toRows)
def box12184_14_gram0_run0 : Option (Grid 12) := box12184_14_gram0_run0Rows.map Grid.ofRows
theorem box12184_14_gram0_run0_eq : (box12184_14_start.bind (run row12184Orientation.signs 12 0x32102130321065b2213072bab3a853a7a2b582b5b26587a3)) = box12184_14_gram0_run0 := by decide +kernel

theorem box12184_14_gram0_run : box12184_14_start.bind (run row12184Orientation.signs 12 0x32102130321065b2213072bab3a853a7a2b582b5b26587a3) = box12184_14_gram0_run0 :=
  box12184_14_gram0_run0_eq

def box12184_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram0_run0 0 0 0 5 (119053892000608) false).map Grid.toRows)
def box12184_14_gram0_left : Option (Grid 12) := box12184_14_gram0_leftRows.map Grid.ofRows
theorem box12184_14_gram0_left_eq : splitChild? row12184Orientation.signs box12184_14_gram0_run0 0 0 0 5 (119053892000608) false = box12184_14_gram0_left := by decide +kernel

def box12184_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram0_run0 0 0 0 5 (119053892000608) true).map Grid.toRows)
def box12184_14_gram0_right : Option (Grid 12) := box12184_14_gram0_rightRows.map Grid.ofRows
theorem box12184_14_gram0_right_eq : splitChild? row12184Orientation.signs box12184_14_gram0_run0 0 0 0 5 (119053892000608) true = box12184_14_gram0_right := by decide +kernel

def box12184_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_14_gram16_run0 : Option (Grid 12) := box12184_14_gram16_run0Rows.map Grid.ofRows
theorem box12184_14_gram16_run0_eq : (box12184_14_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_14_gram16_run0 := by decide +kernel

theorem box12184_14_gram16_run : box12184_14_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_14_gram16_run0 :=
  box12184_14_gram16_run0_eq

def box12184_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_run0 0 0 0 7 (121023470286590) false).map Grid.toRows)
def box12184_14_gram16_left : Option (Grid 12) := box12184_14_gram16_leftRows.map Grid.ofRows
theorem box12184_14_gram16_left_eq : splitChild? row12184Orientation.signs box12184_14_gram16_run0 0 0 0 7 (121023470286590) false = box12184_14_gram16_left := by decide +kernel

def box12184_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_run0 0 0 0 7 (121023470286590) true).map Grid.toRows)
def box12184_14_gram16_right : Option (Grid 12) := box12184_14_gram16_rightRows.map Grid.ofRows
theorem box12184_14_gram16_right_eq : splitChild? row12184Orientation.signs box12184_14_gram16_run0 0 0 0 7 (121023470286590) true = box12184_14_gram16_right := by decide +kernel

theorem box12184_14_gram17_run : box12184_14_gram16_left.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram16_left :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram16_left

def box12184_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_left 0 0 0 5 (164191656871557) false).map Grid.toRows)
def box12184_14_gram17_left : Option (Grid 12) := box12184_14_gram17_leftRows.map Grid.ofRows
theorem box12184_14_gram17_left_eq : splitChild? row12184Orientation.signs box12184_14_gram16_left 0 0 0 5 (164191656871557) false = box12184_14_gram17_left := by decide +kernel

def box12184_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_left 0 0 0 5 (164191656871557) true).map Grid.toRows)
def box12184_14_gram17_right : Option (Grid 12) := box12184_14_gram17_rightRows.map Grid.ofRows
theorem box12184_14_gram17_right_eq : splitChild? row12184Orientation.signs box12184_14_gram16_left 0 0 0 5 (164191656871557) true = box12184_14_gram17_right := by decide +kernel

def box12184_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_14_gram23_run0 : Option (Grid 12) := box12184_14_gram23_run0Rows.map Grid.ofRows
theorem box12184_14_gram23_run0_eq : (box12184_14_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_14_gram23_run0 := by decide +kernel

theorem box12184_14_gram23_run : box12184_14_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_14_gram23_run0 :=
  box12184_14_gram23_run0_eq

def box12184_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram23_run0 0 0 0 7 (76870494558632) false).map Grid.toRows)
def box12184_14_gram23_left : Option (Grid 12) := box12184_14_gram23_leftRows.map Grid.ofRows
theorem box12184_14_gram23_left_eq : splitChild? row12184Orientation.signs box12184_14_gram23_run0 0 0 0 7 (76870494558632) false = box12184_14_gram23_left := by decide +kernel

def box12184_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram23_run0 0 0 0 7 (76870494558632) true).map Grid.toRows)
def box12184_14_gram23_right : Option (Grid 12) := box12184_14_gram23_rightRows.map Grid.ofRows
theorem box12184_14_gram23_right_eq : splitChild? row12184Orientation.signs box12184_14_gram23_run0 0 0 0 7 (76870494558632) true = box12184_14_gram23_right := by decide +kernel

def box12184_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_14_gram23_right.bind (run row12184Orientation.signs 1 0x2170))).map Grid.toRows)
def box12184_14_gram27_run0 : Option (Grid 12) := box12184_14_gram27_run0Rows.map Grid.ofRows
theorem box12184_14_gram27_run0_eq : (box12184_14_gram23_right.bind (run row12184Orientation.signs 1 0x2170)) = box12184_14_gram27_run0 := by decide +kernel

theorem box12184_14_gram27_run : box12184_14_gram23_right.bind (run row12184Orientation.signs 1 0x2170) = box12184_14_gram27_run0 :=
  box12184_14_gram27_run0_eq

def box12184_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram27_run0 0 0 0 5 (186760539307031) false).map Grid.toRows)
def box12184_14_gram27_left : Option (Grid 12) := box12184_14_gram27_leftRows.map Grid.ofRows
theorem box12184_14_gram27_left_eq : splitChild? row12184Orientation.signs box12184_14_gram27_run0 0 0 0 5 (186760539307031) false = box12184_14_gram27_left := by decide +kernel

def box12184_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram27_run0 0 0 0 5 (186760539307031) true).map Grid.toRows)
def box12184_14_gram27_right : Option (Grid 12) := box12184_14_gram27_rightRows.map Grid.ofRows
theorem box12184_14_gram27_right_eq : splitChild? row12184Orientation.signs box12184_14_gram27_run0 0 0 0 5 (186760539307031) true = box12184_14_gram27_right := by decide +kernel

theorem box12184_14_gram54_run : box12184_14_gram16_right.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram16_right :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram16_right

def box12184_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_right 0 0 0 5 (164191656871557) false).map Grid.toRows)
def box12184_14_gram54_left : Option (Grid 12) := box12184_14_gram54_leftRows.map Grid.ofRows
theorem box12184_14_gram54_left_eq : splitChild? row12184Orientation.signs box12184_14_gram16_right 0 0 0 5 (164191656871557) false = box12184_14_gram54_left := by decide +kernel

def box12184_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram16_right 0 0 0 5 (164191656871557) true).map Grid.toRows)
def box12184_14_gram54_right : Option (Grid 12) := box12184_14_gram54_rightRows.map Grid.ofRows
theorem box12184_14_gram54_right_eq : splitChild? row12184Orientation.signs box12184_14_gram16_right 0 0 0 5 (164191656871557) true = box12184_14_gram54_right := by decide +kernel

theorem box12184_14_gram55_run : box12184_14_gram54_left.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram54_left :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram54_left

def box12184_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram54_left 0 0 0 7 (165176446014548) false).map Grid.toRows)
def box12184_14_gram55_left : Option (Grid 12) := box12184_14_gram55_leftRows.map Grid.ofRows
theorem box12184_14_gram55_left_eq : splitChild? row12184Orientation.signs box12184_14_gram54_left 0 0 0 7 (165176446014548) false = box12184_14_gram55_left := by decide +kernel

def box12184_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram54_left 0 0 0 7 (165176446014548) true).map Grid.toRows)
def box12184_14_gram55_right : Option (Grid 12) := box12184_14_gram55_rightRows.map Grid.ofRows
theorem box12184_14_gram55_right_eq : splitChild? row12184Orientation.signs box12184_14_gram54_left 0 0 0 7 (165176446014548) true = box12184_14_gram55_right := by decide +kernel

theorem box12184_14_gram71_run : box12184_14_gram55_right.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram55_right :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram55_right

def box12184_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram55_right 0 0 0 5 (141622774436082) false).map Grid.toRows)
def box12184_14_gram71_left : Option (Grid 12) := box12184_14_gram71_leftRows.map Grid.ofRows
theorem box12184_14_gram71_left_eq : splitChild? row12184Orientation.signs box12184_14_gram55_right 0 0 0 5 (141622774436082) false = box12184_14_gram71_left := by decide +kernel

def box12184_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram55_right 0 0 0 5 (141622774436082) true).map Grid.toRows)
def box12184_14_gram71_right : Option (Grid 12) := box12184_14_gram71_rightRows.map Grid.ofRows
theorem box12184_14_gram71_right_eq : splitChild? row12184Orientation.signs box12184_14_gram55_right 0 0 0 5 (141622774436082) true = box12184_14_gram71_right := by decide +kernel

theorem box12184_14_gram90_run : box12184_14_gram54_right.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram54_right :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram54_right

def box12184_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram54_right 0 0 0 7 (161659985086076) false).map Grid.toRows)
def box12184_14_gram90_left : Option (Grid 12) := box12184_14_gram90_leftRows.map Grid.ofRows
theorem box12184_14_gram90_left_eq : splitChild? row12184Orientation.signs box12184_14_gram54_right 0 0 0 7 (161659985086076) false = box12184_14_gram90_left := by decide +kernel

def box12184_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram54_right 0 0 0 7 (161659985086076) true).map Grid.toRows)
def box12184_14_gram90_right : Option (Grid 12) := box12184_14_gram90_rightRows.map Grid.ofRows
theorem box12184_14_gram90_right_eq : splitChild? row12184Orientation.signs box12184_14_gram54_right 0 0 0 7 (161659985086076) true = box12184_14_gram90_right := by decide +kernel

theorem box12184_14_gram91_run : box12184_14_gram90_left.bind (run row12184Orientation.signs 0 0x0) = box12184_14_gram90_left :=
  run_from_zero row12184Orientation.signs 0 box12184_14_gram90_left

def box12184_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram90_left 0 0 0 5 (186760539307031) false).map Grid.toRows)
def box12184_14_gram91_left : Option (Grid 12) := box12184_14_gram91_leftRows.map Grid.ofRows
theorem box12184_14_gram91_left_eq : splitChild? row12184Orientation.signs box12184_14_gram90_left 0 0 0 5 (186760539307031) false = box12184_14_gram91_left := by decide +kernel

def box12184_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_14_gram90_left 0 0 0 5 (186760539307031) true).map Grid.toRows)
def box12184_14_gram91_right : Option (Grid 12) := box12184_14_gram91_rightRows.map Grid.ofRows
theorem box12184_14_gram91_right_eq : splitChild? row12184Orientation.signs box12184_14_gram90_left 0 0 0 5 (186760539307031) true = box12184_14_gram91_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
