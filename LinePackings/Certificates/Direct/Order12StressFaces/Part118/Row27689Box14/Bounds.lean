module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27689 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27689_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27689Pattern row27689Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box27689_14_start : Option (Grid 12) := box27689_14_startRows.map Grid.ofRows
theorem box27689_14_start_eq : (some (angleStart row27689Pattern row27689Cuts (208959985835573, 209329421742506))) = box27689_14_start := by decide +kernel

def box27689_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_start.bind (run row27689Orientation.signs 5 0x76b2b27676b264b78271))).map Grid.toRows)
def box27689_14_gram0_run0 : Option (Grid 12) := box27689_14_gram0_run0Rows.map Grid.ofRows
theorem box27689_14_gram0_run0_eq : (box27689_14_start.bind (run row27689Orientation.signs 5 0x76b2b27676b264b78271)) = box27689_14_gram0_run0 := by decide +kernel

theorem box27689_14_gram0_run : box27689_14_start.bind (run row27689Orientation.signs 5 0x76b2b27676b264b78271) = box27689_14_gram0_run0 :=
  box27689_14_gram0_run0_eq

def box27689_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram0_run0 0 0 3 7 (121023470286590) false).map Grid.toRows)
def box27689_14_gram0_left : Option (Grid 12) := box27689_14_gram0_leftRows.map Grid.ofRows
theorem box27689_14_gram0_left_eq : splitChild? row27689Orientation.signs box27689_14_gram0_run0 0 0 3 7 (121023470286590) false = box27689_14_gram0_left := by decide +kernel

def box27689_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram0_run0 0 0 3 7 (121023470286590) true).map Grid.toRows)
def box27689_14_gram0_right : Option (Grid 12) := box27689_14_gram0_rightRows.map Grid.ofRows
theorem box27689_14_gram0_right_eq : splitChild? row27689Orientation.signs box27689_14_gram0_run0 0 0 3 7 (121023470286590) true = box27689_14_gram0_right := by decide +kernel

theorem box27689_14_gram1_run : box27689_14_gram0_left.bind (run row27689Orientation.signs 0 0x0) = box27689_14_gram0_left :=
  run_from_zero row27689Orientation.signs 0 box27689_14_gram0_left

def box27689_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram0_left 0 0 1 7 (-115280204358798) false).map Grid.toRows)
def box27689_14_gram1_left : Option (Grid 12) := box27689_14_gram1_leftRows.map Grid.ofRows
theorem box27689_14_gram1_left_eq : splitChild? row27689Orientation.signs box27689_14_gram0_left 0 0 1 7 (-115280204358798) false = box27689_14_gram1_left := by decide +kernel

def box27689_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram0_left 0 0 1 7 (-115280204358798) true).map Grid.toRows)
def box27689_14_gram1_right : Option (Grid 12) := box27689_14_gram1_rightRows.map Grid.ofRows
theorem box27689_14_gram1_right_eq : splitChild? row27689Orientation.signs box27689_14_gram0_left 0 0 1 7 (-115280204358798) true = box27689_14_gram1_right := by decide +kernel

theorem box27689_14_gram3_run : box27689_14_gram1_right.bind (run row27689Orientation.signs 0 0x0) = box27689_14_gram1_right :=
  run_from_zero row27689Orientation.signs 0 box27689_14_gram1_right

def box27689_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram1_right 0 0 3 7 (76870494558632) false).map Grid.toRows)
def box27689_14_gram3_left : Option (Grid 12) := box27689_14_gram3_leftRows.map Grid.ofRows
theorem box27689_14_gram3_left_eq : splitChild? row27689Orientation.signs box27689_14_gram1_right 0 0 3 7 (76870494558632) false = box27689_14_gram3_left := by decide +kernel

def box27689_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram1_right 0 0 3 7 (76870494558632) true).map Grid.toRows)
def box27689_14_gram3_right : Option (Grid 12) := box27689_14_gram3_rightRows.map Grid.ofRows
theorem box27689_14_gram3_right_eq : splitChild? row27689Orientation.signs box27689_14_gram1_right 0 0 3 7 (76870494558632) true = box27689_14_gram3_right := by decide +kernel

def box27689_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram3_left.bind (run row27689Orientation.signs 1 0xb387))).map Grid.toRows)
def box27689_14_gram4_run0 : Option (Grid 12) := box27689_14_gram4_run0Rows.map Grid.ofRows
theorem box27689_14_gram4_run0_eq : (box27689_14_gram3_left.bind (run row27689Orientation.signs 1 0xb387)) = box27689_14_gram4_run0 := by decide +kernel

theorem box27689_14_gram4_run : box27689_14_gram3_left.bind (run row27689Orientation.signs 1 0xb387) = box27689_14_gram4_run0 :=
  box27689_14_gram4_run0_eq

def box27689_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram4_run0 0 0 1 7 (-72029283308754) false).map Grid.toRows)
def box27689_14_gram4_left : Option (Grid 12) := box27689_14_gram4_leftRows.map Grid.ofRows
theorem box27689_14_gram4_left_eq : splitChild? row27689Orientation.signs box27689_14_gram4_run0 0 0 1 7 (-72029283308754) false = box27689_14_gram4_left := by decide +kernel

def box27689_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram4_run0 0 0 1 7 (-72029283308754) true).map Grid.toRows)
def box27689_14_gram4_right : Option (Grid 12) := box27689_14_gram4_rightRows.map Grid.ofRows
theorem box27689_14_gram4_right_eq : splitChild? row27689Orientation.signs box27689_14_gram4_run0 0 0 1 7 (-72029283308754) true = box27689_14_gram4_right := by decide +kernel

def box27689_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram4_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
def box27689_14_gram5_run0 : Option (Grid 12) := box27689_14_gram5_run0Rows.map Grid.ofRows
theorem box27689_14_gram5_run0_eq : (box27689_14_gram4_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_14_gram5_run0 := by decide +kernel

theorem box27689_14_gram5_run : box27689_14_gram4_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_14_gram5_run0 :=
  box27689_14_gram5_run0_eq

def box27689_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram5_run0 0 0 3 7 (54794006694653) false).map Grid.toRows)
def box27689_14_gram5_left : Option (Grid 12) := box27689_14_gram5_leftRows.map Grid.ofRows
theorem box27689_14_gram5_left_eq : splitChild? row27689Orientation.signs box27689_14_gram5_run0 0 0 3 7 (54794006694653) false = box27689_14_gram5_left := by decide +kernel

def box27689_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram5_run0 0 0 3 7 (54794006694653) true).map Grid.toRows)
def box27689_14_gram5_right : Option (Grid 12) := box27689_14_gram5_rightRows.map Grid.ofRows
theorem box27689_14_gram5_right_eq : splitChild? row27689Orientation.signs box27689_14_gram5_run0 0 0 3 7 (54794006694653) true = box27689_14_gram5_right := by decide +kernel

def box27689_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram5_right.bind (run row27689Orientation.signs 6 0x75a39541543143a7a3879173))).map Grid.toRows)
def box27689_14_gram21_run0 : Option (Grid 12) := box27689_14_gram21_run0Rows.map Grid.ofRows
theorem box27689_14_gram21_run0_eq : (box27689_14_gram5_right.bind (run row27689Orientation.signs 6 0x75a39541543143a7a3879173)) = box27689_14_gram21_run0 := by decide +kernel

theorem box27689_14_gram21_run : box27689_14_gram5_right.bind (run row27689Orientation.signs 6 0x75a39541543143a7a3879173) = box27689_14_gram21_run0 :=
  box27689_14_gram21_run0_eq

def box27689_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram21_run0 0 0 1 7 (-93654743833776) false).map Grid.toRows)
def box27689_14_gram21_left : Option (Grid 12) := box27689_14_gram21_leftRows.map Grid.ofRows
theorem box27689_14_gram21_left_eq : splitChild? row27689Orientation.signs box27689_14_gram21_run0 0 0 1 7 (-93654743833776) false = box27689_14_gram21_left := by decide +kernel

def box27689_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram21_run0 0 0 1 7 (-93654743833776) true).map Grid.toRows)
def box27689_14_gram21_right : Option (Grid 12) := box27689_14_gram21_rightRows.map Grid.ofRows
theorem box27689_14_gram21_right_eq : splitChild? row27689Orientation.signs box27689_14_gram21_run0 0 0 1 7 (-93654743833776) true = box27689_14_gram21_right := by decide +kernel

def box27689_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4))).map Grid.toRows)
def box27689_14_gram38_run0 : Option (Grid 12) := box27689_14_gram38_run0Rows.map Grid.ofRows
theorem box27689_14_gram38_run0_eq : (box27689_14_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4)) = box27689_14_gram38_run0 := by decide +kernel

theorem box27689_14_gram38_run : box27689_14_gram4_right.bind (run row27689Orientation.signs 4 0xb481b193917497b4) = box27689_14_gram38_run0 :=
  box27689_14_gram38_run0_eq

def box27689_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram38_run0 0 0 3 7 (54794006694653) false).map Grid.toRows)
def box27689_14_gram38_left : Option (Grid 12) := box27689_14_gram38_leftRows.map Grid.ofRows
theorem box27689_14_gram38_left_eq : splitChild? row27689Orientation.signs box27689_14_gram38_run0 0 0 3 7 (54794006694653) false = box27689_14_gram38_left := by decide +kernel

def box27689_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram38_run0 0 0 3 7 (54794006694653) true).map Grid.toRows)
def box27689_14_gram38_right : Option (Grid 12) := box27689_14_gram38_rightRows.map Grid.ofRows
theorem box27689_14_gram38_right_eq : splitChild? row27689Orientation.signs box27689_14_gram38_run0 0 0 3 7 (54794006694653) true = box27689_14_gram38_right := by decide +kernel

theorem box27689_14_gram56_run : box27689_14_gram38_right.bind (run row27689Orientation.signs 0 0x0) = box27689_14_gram38_right :=
  run_from_zero row27689Orientation.signs 0 box27689_14_gram38_right

def box27689_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram38_right 0 0 1 7 (-50403822783732) false).map Grid.toRows)
def box27689_14_gram56_left : Option (Grid 12) := box27689_14_gram56_leftRows.map Grid.ofRows
theorem box27689_14_gram56_left_eq : splitChild? row27689Orientation.signs box27689_14_gram38_right 0 0 1 7 (-50403822783732) false = box27689_14_gram56_left := by decide +kernel

def box27689_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram38_right 0 0 1 7 (-50403822783732) true).map Grid.toRows)
def box27689_14_gram56_right : Option (Grid 12) := box27689_14_gram56_rightRows.map Grid.ofRows
theorem box27689_14_gram56_right_eq : splitChild? row27689Orientation.signs box27689_14_gram38_right 0 0 1 7 (-50403822783732) true = box27689_14_gram56_right := by decide +kernel

def box27689_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_14_gram3_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
def box27689_14_gram87_run0 : Option (Grid 12) := box27689_14_gram87_run0Rows.map Grid.ofRows
theorem box27689_14_gram87_run0_eq : (box27689_14_gram3_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_14_gram87_run0 := by decide +kernel

theorem box27689_14_gram87_run : box27689_14_gram3_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_14_gram87_run0 :=
  box27689_14_gram87_run0_eq

def box27689_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram87_run0 0 0 1 7 (-72029283308754) false).map Grid.toRows)
def box27689_14_gram87_left : Option (Grid 12) := box27689_14_gram87_leftRows.map Grid.ofRows
theorem box27689_14_gram87_left_eq : splitChild? row27689Orientation.signs box27689_14_gram87_run0 0 0 1 7 (-72029283308754) false = box27689_14_gram87_left := by decide +kernel

def box27689_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram87_run0 0 0 1 7 (-72029283308754) true).map Grid.toRows)
def box27689_14_gram87_right : Option (Grid 12) := box27689_14_gram87_rightRows.map Grid.ofRows
theorem box27689_14_gram87_right_eq : splitChild? row27689Orientation.signs box27689_14_gram87_run0 0 0 1 7 (-72029283308754) true = box27689_14_gram87_right := by decide +kernel

theorem box27689_14_gram91_run : box27689_14_gram87_right.bind (run row27689Orientation.signs 0 0x0) = box27689_14_gram87_right :=
  run_from_zero row27689Orientation.signs 0 box27689_14_gram87_right

def box27689_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram87_right 0 0 3 7 (98946982422611) false).map Grid.toRows)
def box27689_14_gram91_left : Option (Grid 12) := box27689_14_gram91_leftRows.map Grid.ofRows
theorem box27689_14_gram91_left_eq : splitChild? row27689Orientation.signs box27689_14_gram87_right 0 0 3 7 (98946982422611) false = box27689_14_gram91_left := by decide +kernel

def box27689_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_14_gram87_right 0 0 3 7 (98946982422611) true).map Grid.toRows)
def box27689_14_gram91_right : Option (Grid 12) := box27689_14_gram91_rightRows.map Grid.ofRows
theorem box27689_14_gram91_right_eq : splitChild? row27689Orientation.signs box27689_14_gram87_right 0 0 3 7 (98946982422611) true = box27689_14_gram91_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
