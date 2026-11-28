module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12184Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12184 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12184_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12184Pattern row12184Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box12184_13_start : Option (Grid 12) := box12184_13_startRows.map Grid.ofRows
theorem box12184_13_start_eq : (some (angleStart row12184Pattern row12184Cuts (208590549928640, 208959985835573))) = box12184_13_start := by decide +kernel

def box12184_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_start.bind (run row12184Orientation.signs 11 0x321072baa2b56375b26565b221303210213053a782b6))).map Grid.toRows)
def box12184_13_gram0_run0 : Option (Grid 12) := box12184_13_gram0_run0Rows.map Grid.ofRows
theorem box12184_13_gram0_run0_eq : (box12184_13_start.bind (run row12184Orientation.signs 11 0x321072baa2b56375b26565b221303210213053a782b6)) = box12184_13_gram0_run0 := by decide +kernel

theorem box12184_13_gram0_run : box12184_13_start.bind (run row12184Orientation.signs 11 0x321072baa2b56375b26565b221303210213053a782b6) = box12184_13_gram0_run0 :=
  box12184_13_gram0_run0_eq

def box12184_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram0_run0 0 0 0 5 (118321138968950) false).map Grid.toRows)
def box12184_13_gram0_left : Option (Grid 12) := box12184_13_gram0_leftRows.map Grid.ofRows
theorem box12184_13_gram0_left_eq : splitChild? row12184Orientation.signs box12184_13_gram0_run0 0 0 0 5 (118321138968950) false = box12184_13_gram0_left := by decide +kernel

def box12184_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram0_run0 0 0 0 5 (118321138968950) true).map Grid.toRows)
def box12184_13_gram0_right : Option (Grid 12) := box12184_13_gram0_rightRows.map Grid.ofRows
theorem box12184_13_gram0_right_eq : splitChild? row12184Orientation.signs box12184_13_gram0_run0 0 0 0 5 (118321138968950) true = box12184_13_gram0_right := by decide +kernel

def box12184_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_13_gram16_run0 : Option (Grid 12) := box12184_13_gram16_run0Rows.map Grid.ofRows
theorem box12184_13_gram16_run0_eq : (box12184_13_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_13_gram16_run0 := by decide +kernel

theorem box12184_13_gram16_run : box12184_13_gram0_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_13_gram16_run0 :=
  box12184_13_gram16_run0_eq

def box12184_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_run0 0 0 0 7 (120321873988820) false).map Grid.toRows)
def box12184_13_gram16_left : Option (Grid 12) := box12184_13_gram16_leftRows.map Grid.ofRows
theorem box12184_13_gram16_left_eq : splitChild? row12184Orientation.signs box12184_13_gram16_run0 0 0 0 7 (120321873988820) false = box12184_13_gram16_left := by decide +kernel

def box12184_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_run0 0 0 0 7 (120321873988820) true).map Grid.toRows)
def box12184_13_gram16_right : Option (Grid 12) := box12184_13_gram16_rightRows.map Grid.ofRows
theorem box12184_13_gram16_right_eq : splitChild? row12184Orientation.signs box12184_13_gram16_run0 0 0 0 7 (120321873988820) true = box12184_13_gram16_right := by decide +kernel

theorem box12184_13_gram17_run : box12184_13_gram16_left.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram16_left :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram16_left

def box12184_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_left 0 0 0 5 (163640562402261) false).map Grid.toRows)
def box12184_13_gram17_left : Option (Grid 12) := box12184_13_gram17_leftRows.map Grid.ofRows
theorem box12184_13_gram17_left_eq : splitChild? row12184Orientation.signs box12184_13_gram16_left 0 0 0 5 (163640562402261) false = box12184_13_gram17_left := by decide +kernel

def box12184_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_left 0 0 0 5 (163640562402261) true).map Grid.toRows)
def box12184_13_gram17_right : Option (Grid 12) := box12184_13_gram17_rightRows.map Grid.ofRows
theorem box12184_13_gram17_right_eq : splitChild? row12184Orientation.signs box12184_13_gram16_left 0 0 0 5 (163640562402261) true = box12184_13_gram17_right := by decide +kernel

def box12184_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052))).map Grid.toRows)
def box12184_13_gram23_run0 : Option (Grid 12) := box12184_13_gram23_run0Rows.map Grid.ofRows
theorem box12184_13_gram23_run0_eq : (box12184_13_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052)) = box12184_13_gram23_run0 := by decide +kernel

theorem box12184_13_gram23_run : box12184_13_gram17_right.bind (run row12184Orientation.signs 2 0xa0526052) = box12184_13_gram23_run0 :=
  box12184_13_gram23_run0_eq

def box12184_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram23_run0 0 0 0 7 (76002818065444) false).map Grid.toRows)
def box12184_13_gram23_left : Option (Grid 12) := box12184_13_gram23_leftRows.map Grid.ofRows
theorem box12184_13_gram23_left_eq : splitChild? row12184Orientation.signs box12184_13_gram23_run0 0 0 0 7 (76002818065444) false = box12184_13_gram23_left := by decide +kernel

def box12184_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram23_run0 0 0 0 7 (76002818065444) true).map Grid.toRows)
def box12184_13_gram23_right : Option (Grid 12) := box12184_13_gram23_rightRows.map Grid.ofRows
theorem box12184_13_gram23_right_eq : splitChild? row12184Orientation.signs box12184_13_gram23_run0 0 0 0 7 (76002818065444) true = box12184_13_gram23_right := by decide +kernel

def box12184_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram23_right.bind (run row12184Orientation.signs 1 0x2170))).map Grid.toRows)
def box12184_13_gram27_run0 : Option (Grid 12) := box12184_13_gram27_run0Rows.map Grid.ofRows
theorem box12184_13_gram27_run0_eq : (box12184_13_gram23_right.bind (run row12184Orientation.signs 1 0x2170)) = box12184_13_gram27_run0 := by decide +kernel

theorem box12184_13_gram27_run : box12184_13_gram23_right.bind (run row12184Orientation.signs 1 0x2170) = box12184_13_gram27_run0 :=
  box12184_13_gram27_run0_eq

def box12184_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram27_run0 0 0 0 5 (186300274118917) false).map Grid.toRows)
def box12184_13_gram27_left : Option (Grid 12) := box12184_13_gram27_leftRows.map Grid.ofRows
theorem box12184_13_gram27_left_eq : splitChild? row12184Orientation.signs box12184_13_gram27_run0 0 0 0 5 (186300274118917) false = box12184_13_gram27_left := by decide +kernel

def box12184_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram27_run0 0 0 0 5 (186300274118917) true).map Grid.toRows)
def box12184_13_gram27_right : Option (Grid 12) := box12184_13_gram27_rightRows.map Grid.ofRows
theorem box12184_13_gram27_right_eq : splitChild? row12184Orientation.signs box12184_13_gram27_run0 0 0 0 5 (186300274118917) true = box12184_13_gram27_right := by decide +kernel

theorem box12184_13_gram50_run : box12184_13_gram16_right.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram16_right :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram16_right

def box12184_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_right 0 0 0 5 (163640562402261) false).map Grid.toRows)
def box12184_13_gram50_left : Option (Grid 12) := box12184_13_gram50_leftRows.map Grid.ofRows
theorem box12184_13_gram50_left_eq : splitChild? row12184Orientation.signs box12184_13_gram16_right 0 0 0 5 (163640562402261) false = box12184_13_gram50_left := by decide +kernel

def box12184_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram16_right 0 0 0 5 (163640562402261) true).map Grid.toRows)
def box12184_13_gram50_right : Option (Grid 12) := box12184_13_gram50_rightRows.map Grid.ofRows
theorem box12184_13_gram50_right_eq : splitChild? row12184Orientation.signs box12184_13_gram16_right 0 0 0 5 (163640562402261) true = box12184_13_gram50_right := by decide +kernel

theorem box12184_13_gram51_run : box12184_13_gram50_left.bind (run row12184Orientation.signs 0 0x0) = box12184_13_gram50_left :=
  run_from_zero row12184Orientation.signs 0 box12184_13_gram50_left

def box12184_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram50_left 0 0 0 7 (164640929912196) false).map Grid.toRows)
def box12184_13_gram51_left : Option (Grid 12) := box12184_13_gram51_leftRows.map Grid.ofRows
theorem box12184_13_gram51_left_eq : splitChild? row12184Orientation.signs box12184_13_gram50_left 0 0 0 7 (164640929912196) false = box12184_13_gram51_left := by decide +kernel

def box12184_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram50_left 0 0 0 7 (164640929912196) true).map Grid.toRows)
def box12184_13_gram51_right : Option (Grid 12) := box12184_13_gram51_rightRows.map Grid.ofRows
theorem box12184_13_gram51_right_eq : splitChild? row12184Orientation.signs box12184_13_gram50_left 0 0 0 7 (164640929912196) true = box12184_13_gram51_right := by decide +kernel

def box12184_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram51_right.bind (run row12184Orientation.signs 1 0x6075))).map Grid.toRows)
def box12184_13_gram65_run0 : Option (Grid 12) := box12184_13_gram65_run0Rows.map Grid.ofRows
theorem box12184_13_gram65_run0_eq : (box12184_13_gram51_right.bind (run row12184Orientation.signs 1 0x6075)) = box12184_13_gram65_run0 := by decide +kernel

theorem box12184_13_gram65_run : box12184_13_gram51_right.bind (run row12184Orientation.signs 1 0x6075) = box12184_13_gram65_run0 :=
  box12184_13_gram65_run0_eq

def box12184_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram65_run0 0 0 0 5 (140980850685605) false).map Grid.toRows)
def box12184_13_gram65_left : Option (Grid 12) := box12184_13_gram65_leftRows.map Grid.ofRows
theorem box12184_13_gram65_left_eq : splitChild? row12184Orientation.signs box12184_13_gram65_run0 0 0 0 5 (140980850685605) false = box12184_13_gram65_left := by decide +kernel

def box12184_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram65_run0 0 0 0 5 (140980850685605) true).map Grid.toRows)
def box12184_13_gram65_right : Option (Grid 12) := box12184_13_gram65_rightRows.map Grid.ofRows
theorem box12184_13_gram65_right_eq : splitChild? row12184Orientation.signs box12184_13_gram65_run0 0 0 0 5 (140980850685605) true = box12184_13_gram65_right := by decide +kernel

def box12184_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram50_right.bind (run row12184Orientation.signs 2 0x60756052))).map Grid.toRows)
def box12184_13_gram82_run0 : Option (Grid 12) := box12184_13_gram82_run0Rows.map Grid.ofRows
theorem box12184_13_gram82_run0_eq : (box12184_13_gram50_right.bind (run row12184Orientation.signs 2 0x60756052)) = box12184_13_gram82_run0 := by decide +kernel

theorem box12184_13_gram82_run : box12184_13_gram50_right.bind (run row12184Orientation.signs 2 0x60756052) = box12184_13_gram82_run0 :=
  box12184_13_gram82_run0_eq

def box12184_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram82_run0 0 0 0 7 (161711495572108) false).map Grid.toRows)
def box12184_13_gram82_left : Option (Grid 12) := box12184_13_gram82_leftRows.map Grid.ofRows
theorem box12184_13_gram82_left_eq : splitChild? row12184Orientation.signs box12184_13_gram82_run0 0 0 0 7 (161711495572108) false = box12184_13_gram82_left := by decide +kernel

def box12184_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram82_run0 0 0 0 7 (161711495572108) true).map Grid.toRows)
def box12184_13_gram82_right : Option (Grid 12) := box12184_13_gram82_rightRows.map Grid.ofRows
theorem box12184_13_gram82_right_eq : splitChild? row12184Orientation.signs box12184_13_gram82_run0 0 0 0 7 (161711495572108) true = box12184_13_gram82_right := by decide +kernel

def box12184_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12184_13_gram82_left.bind (run row12184Orientation.signs 2 0x61306370))).map Grid.toRows)
def box12184_13_gram83_run0 : Option (Grid 12) := box12184_13_gram83_run0Rows.map Grid.ofRows
theorem box12184_13_gram83_run0_eq : (box12184_13_gram82_left.bind (run row12184Orientation.signs 2 0x61306370)) = box12184_13_gram83_run0 := by decide +kernel

theorem box12184_13_gram83_run : box12184_13_gram82_left.bind (run row12184Orientation.signs 2 0x61306370) = box12184_13_gram83_run0 :=
  box12184_13_gram83_run0_eq

def box12184_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram83_run0 0 0 0 5 (186300274118917) false).map Grid.toRows)
def box12184_13_gram83_left : Option (Grid 12) := box12184_13_gram83_leftRows.map Grid.ofRows
theorem box12184_13_gram83_left_eq : splitChild? row12184Orientation.signs box12184_13_gram83_run0 0 0 0 5 (186300274118917) false = box12184_13_gram83_left := by decide +kernel

def box12184_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12184Orientation.signs box12184_13_gram83_run0 0 0 0 5 (186300274118917) true).map Grid.toRows)
def box12184_13_gram83_right : Option (Grid 12) := box12184_13_gram83_rightRows.map Grid.ofRows
theorem box12184_13_gram83_right_eq : splitChild? row12184Orientation.signs box12184_13_gram83_run0 0 0 0 5 (186300274118917) true = box12184_13_gram83_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
