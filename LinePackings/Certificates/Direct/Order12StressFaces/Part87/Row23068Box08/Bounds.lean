module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box23068_8_start : Option (Grid 12) := box23068_8_startRows.map Grid.ofRows
theorem box23068_8_start_eq : (some (angleStart row23068Pattern row23068Cuts (206743370393976, 207112806300908))) = box23068_8_start := by decide +kernel

def box23068_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_start.bind (run row23068Orientation.signs 3 0xb481a5314390))).map Grid.toRows)
def box23068_8_gram0_run0 : Option (Grid 12) := box23068_8_gram0_run0Rows.map Grid.ofRows
theorem box23068_8_gram0_run0_eq : (box23068_8_start.bind (run row23068Orientation.signs 3 0xb481a5314390)) = box23068_8_gram0_run0 := by decide +kernel

theorem box23068_8_gram0_run : box23068_8_start.bind (run row23068Orientation.signs 3 0xb481a5314390) = box23068_8_gram0_run0 :=
  box23068_8_gram0_run0_eq

def box23068_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram0_run0 0 0 1 11 (82033218937202) false).map Grid.toRows)
def box23068_8_gram0_left : Option (Grid 12) := box23068_8_gram0_leftRows.map Grid.ofRows
theorem box23068_8_gram0_left_eq : splitChild? row23068Orientation.signs box23068_8_gram0_run0 0 0 1 11 (82033218937202) false = box23068_8_gram0_left := by decide +kernel

def box23068_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram0_run0 0 0 1 11 (82033218937202) true).map Grid.toRows)
def box23068_8_gram0_right : Option (Grid 12) := box23068_8_gram0_rightRows.map Grid.ofRows
theorem box23068_8_gram0_right_eq : splitChild? row23068Orientation.signs box23068_8_gram0_run0 0 0 1 11 (82033218937202) true = box23068_8_gram0_right := by decide +kernel

def box23068_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23068_8_gram1_run0 : Option (Grid 12) := box23068_8_gram1_run0Rows.map Grid.ofRows
theorem box23068_8_gram1_run0_eq : (box23068_8_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23068_8_gram1_run0 := by decide +kernel

theorem box23068_8_gram1_run : box23068_8_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23068_8_gram1_run0 :=
  box23068_8_gram1_run0_eq

def box23068_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram1_run0 0 0 0 5 (164112082235980) false).map Grid.toRows)
def box23068_8_gram1_left : Option (Grid 12) := box23068_8_gram1_leftRows.map Grid.ofRows
theorem box23068_8_gram1_left_eq : splitChild? row23068Orientation.signs box23068_8_gram1_run0 0 0 0 5 (164112082235980) false = box23068_8_gram1_left := by decide +kernel

def box23068_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram1_run0 0 0 0 5 (164112082235980) true).map Grid.toRows)
def box23068_8_gram1_right : Option (Grid 12) := box23068_8_gram1_rightRows.map Grid.ofRows
theorem box23068_8_gram1_right_eq : splitChild? row23068Orientation.signs box23068_8_gram1_run0 0 0 0 5 (164112082235980) true = box23068_8_gram1_right := by decide +kernel

theorem box23068_8_gram3_run : box23068_8_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_8_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_8_gram1_right

def box23068_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram1_right 0 0 1 11 (52132126667647) false).map Grid.toRows)
def box23068_8_gram3_left : Option (Grid 12) := box23068_8_gram3_leftRows.map Grid.ofRows
theorem box23068_8_gram3_left_eq : splitChild? row23068Orientation.signs box23068_8_gram1_right 0 0 1 11 (52132126667647) false = box23068_8_gram3_left := by decide +kernel

def box23068_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram1_right 0 0 1 11 (52132126667647) true).map Grid.toRows)
def box23068_8_gram3_right : Option (Grid 12) := box23068_8_gram3_rightRows.map Grid.ofRows
theorem box23068_8_gram3_right_eq : splitChild? row23068Orientation.signs box23068_8_gram1_right 0 0 1 11 (52132126667647) true = box23068_8_gram3_right := by decide +kernel

def box23068_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram3_right.bind (run row23068Orientation.signs 4 0x71207032805185b1))).map Grid.toRows)
def box23068_8_gram17_run0 : Option (Grid 12) := box23068_8_gram17_run0Rows.map Grid.ofRows
theorem box23068_8_gram17_run0_eq : (box23068_8_gram3_right.bind (run row23068Orientation.signs 4 0x71207032805185b1)) = box23068_8_gram17_run0 := by decide +kernel

theorem box23068_8_gram17_run : box23068_8_gram3_right.bind (run row23068Orientation.signs 4 0x71207032805185b1) = box23068_8_gram17_run0 :=
  box23068_8_gram17_run0_eq

def box23068_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram17_run0 0 0 0 5 (185612444268444) false).map Grid.toRows)
def box23068_8_gram17_left : Option (Grid 12) := box23068_8_gram17_leftRows.map Grid.ofRows
theorem box23068_8_gram17_left_eq : splitChild? row23068Orientation.signs box23068_8_gram17_run0 0 0 0 5 (185612444268444) false = box23068_8_gram17_left := by decide +kernel

def box23068_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram17_run0 0 0 0 5 (185612444268444) true).map Grid.toRows)
def box23068_8_gram17_right : Option (Grid 12) := box23068_8_gram17_rightRows.map Grid.ofRows
theorem box23068_8_gram17_right_eq : splitChild? row23068Orientation.signs box23068_8_gram17_run0 0 0 0 5 (185612444268444) true = box23068_8_gram17_right := by decide +kernel

def box23068_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram0_right.bind (run row23068Orientation.signs 17 0x21303210b18521535021213032102153213032102153213032102153ba8121303210))).map Grid.toRows)
def box23068_8_gram38_run0 : Option (Grid 12) := box23068_8_gram38_run0Rows.map Grid.ofRows
theorem box23068_8_gram38_run0_eq : (box23068_8_gram0_right.bind (run row23068Orientation.signs 17 0x21303210b18521535021213032102153213032102153213032102153ba8121303210)) = box23068_8_gram38_run0 := by decide +kernel

theorem box23068_8_gram38_run : box23068_8_gram0_right.bind (run row23068Orientation.signs 17 0x21303210b18521535021213032102153213032102153213032102153ba8121303210) = box23068_8_gram38_run0 :=
  box23068_8_gram38_run0_eq

def box23068_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram38_run0 0 0 0 5 (164112082235980) false).map Grid.toRows)
def box23068_8_gram38_left : Option (Grid 12) := box23068_8_gram38_leftRows.map Grid.ofRows
theorem box23068_8_gram38_left_eq : splitChild? row23068Orientation.signs box23068_8_gram38_run0 0 0 0 5 (164112082235980) false = box23068_8_gram38_left := by decide +kernel

def box23068_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram38_run0 0 0 0 5 (164112082235980) true).map Grid.toRows)
def box23068_8_gram38_right : Option (Grid 12) := box23068_8_gram38_rightRows.map Grid.ofRows
theorem box23068_8_gram38_right_eq : splitChild? row23068Orientation.signs box23068_8_gram38_run0 0 0 0 5 (164112082235980) true = box23068_8_gram38_right := by decide +kernel

def box23068_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram38_right.bind (run row23068Orientation.signs 2 0x21535310))).map Grid.toRows)
def box23068_8_gram40_run0 : Option (Grid 12) := box23068_8_gram40_run0Rows.map Grid.ofRows
theorem box23068_8_gram40_run0_eq : (box23068_8_gram38_right.bind (run row23068Orientation.signs 2 0x21535310)) = box23068_8_gram40_run0 := by decide +kernel

theorem box23068_8_gram40_run : box23068_8_gram38_right.bind (run row23068Orientation.signs 2 0x21535310) = box23068_8_gram40_run0 :=
  box23068_8_gram40_run0_eq

def box23068_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram40_run0 0 0 1 11 (110596981611388) false).map Grid.toRows)
def box23068_8_gram40_left : Option (Grid 12) := box23068_8_gram40_leftRows.map Grid.ofRows
theorem box23068_8_gram40_left_eq : splitChild? row23068Orientation.signs box23068_8_gram40_run0 0 0 1 11 (110596981611388) false = box23068_8_gram40_left := by decide +kernel

def box23068_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram40_run0 0 0 1 11 (110596981611388) true).map Grid.toRows)
def box23068_8_gram40_right : Option (Grid 12) := box23068_8_gram40_rightRows.map Grid.ofRows
theorem box23068_8_gram40_right_eq : splitChild? row23068Orientation.signs box23068_8_gram40_run0 0 0 1 11 (110596981611388) true = box23068_8_gram40_right := by decide +kernel

def box23068_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_8_gram40_left.bind (run row23068Orientation.signs 3 0x7120703285b1))).map Grid.toRows)
def box23068_8_gram41_run0 : Option (Grid 12) := box23068_8_gram41_run0Rows.map Grid.ofRows
theorem box23068_8_gram41_run0_eq : (box23068_8_gram40_left.bind (run row23068Orientation.signs 3 0x7120703285b1)) = box23068_8_gram41_run0 := by decide +kernel

theorem box23068_8_gram41_run : box23068_8_gram40_left.bind (run row23068Orientation.signs 3 0x7120703285b1) = box23068_8_gram41_run0 :=
  box23068_8_gram41_run0_eq

def box23068_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram41_run0 0 0 0 5 (185612444268444) false).map Grid.toRows)
def box23068_8_gram41_left : Option (Grid 12) := box23068_8_gram41_leftRows.map Grid.ofRows
theorem box23068_8_gram41_left_eq : splitChild? row23068Orientation.signs box23068_8_gram41_run0 0 0 0 5 (185612444268444) false = box23068_8_gram41_left := by decide +kernel

def box23068_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_8_gram41_run0 0 0 0 5 (185612444268444) true).map Grid.toRows)
def box23068_8_gram41_right : Option (Grid 12) := box23068_8_gram41_rightRows.map Grid.ofRows
theorem box23068_8_gram41_right_eq : splitChild? row23068Orientation.signs box23068_8_gram41_run0 0 0 0 5 (185612444268444) true = box23068_8_gram41_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
