module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box27658_11_start : Option (Grid 12) := box27658_11_startRows.map Grid.ofRows
theorem box27658_11_start_eq : (some (angleStart row27658Pattern row27658Cuts (207851678114774, 208221114021707))) = box27658_11_start := by decide +kernel

def box27658_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_start.bind (run row27658Orientation.signs 4 0x9784b18476536152))).map Grid.toRows)
def box27658_11_gram0_run0 : Option (Grid 12) := box27658_11_gram0_run0Rows.map Grid.ofRows
theorem box27658_11_gram0_run0_eq : (box27658_11_start.bind (run row27658Orientation.signs 4 0x9784b18476536152)) = box27658_11_gram0_run0 := by decide +kernel

theorem box27658_11_gram0_run : box27658_11_start.bind (run row27658Orientation.signs 4 0x9784b18476536152) = box27658_11_gram0_run0 :=
  box27658_11_gram0_run0_eq

def box27658_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram0_run0 0 0 1 7 (-115052523533645) false).map Grid.toRows)
def box27658_11_gram0_left : Option (Grid 12) := box27658_11_gram0_leftRows.map Grid.ofRows
theorem box27658_11_gram0_left_eq : splitChild? row27658Orientation.signs box27658_11_gram0_run0 0 0 1 7 (-115052523533645) false = box27658_11_gram0_left := by decide +kernel

def box27658_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram0_run0 0 0 1 7 (-115052523533645) true).map Grid.toRows)
def box27658_11_gram0_right : Option (Grid 12) := box27658_11_gram0_rightRows.map Grid.ofRows
theorem box27658_11_gram0_right_eq : splitChild? row27658Orientation.signs box27658_11_gram0_run0 0 0 1 7 (-115052523533645) true = box27658_11_gram0_right := by decide +kernel

def box27658_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram0_left.bind (run row27658Orientation.signs 9 0x974150217130a17591749173827173517041))).map Grid.toRows)
def box27658_11_gram1_run0 : Option (Grid 12) := box27658_11_gram1_run0Rows.map Grid.ofRows
theorem box27658_11_gram1_run0_eq : (box27658_11_gram0_left.bind (run row27658Orientation.signs 9 0x974150217130a17591749173827173517041)) = box27658_11_gram1_run0 := by decide +kernel

theorem box27658_11_gram1_run : box27658_11_gram0_left.bind (run row27658Orientation.signs 9 0x974150217130a17591749173827173517041) = box27658_11_gram1_run0 :=
  box27658_11_gram1_run0_eq

def box27658_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram1_run0 0 0 0 7 (82264878535736) false).map Grid.toRows)
def box27658_11_gram1_left : Option (Grid 12) := box27658_11_gram1_leftRows.map Grid.ofRows
theorem box27658_11_gram1_left_eq : splitChild? row27658Orientation.signs box27658_11_gram1_run0 0 0 0 7 (82264878535736) false = box27658_11_gram1_left := by decide +kernel

def box27658_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram1_run0 0 0 0 7 (82264878535736) true).map Grid.toRows)
def box27658_11_gram1_right : Option (Grid 12) := box27658_11_gram1_rightRows.map Grid.ofRows
theorem box27658_11_gram1_right_eq : splitChild? row27658Orientation.signs box27658_11_gram1_run0 0 0 0 7 (82264878535736) true = box27658_11_gram1_right := by decide +kernel

def box27658_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram1_left.bind (run row27658Orientation.signs 2 0x95749740))).map Grid.toRows)
def box27658_11_gram2_run0 : Option (Grid 12) := box27658_11_gram2_run0Rows.map Grid.ofRows
theorem box27658_11_gram2_run0_eq : (box27658_11_gram1_left.bind (run row27658Orientation.signs 2 0x95749740)) = box27658_11_gram2_run0 := by decide +kernel

theorem box27658_11_gram2_run : box27658_11_gram1_left.bind (run row27658Orientation.signs 2 0x95749740) = box27658_11_gram2_run0 :=
  box27658_11_gram2_run0_eq

def box27658_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram2_run0 0 0 0 7 (53880424470417) false).map Grid.toRows)
def box27658_11_gram2_left : Option (Grid 12) := box27658_11_gram2_leftRows.map Grid.ofRows
theorem box27658_11_gram2_left_eq : splitChild? row27658Orientation.signs box27658_11_gram2_run0 0 0 0 7 (53880424470417) false = box27658_11_gram2_left := by decide +kernel

def box27658_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram2_run0 0 0 0 7 (53880424470417) true).map Grid.toRows)
def box27658_11_gram2_right : Option (Grid 12) := box27658_11_gram2_rightRows.map Grid.ofRows
theorem box27658_11_gram2_right_eq : splitChild? row27658Orientation.signs box27658_11_gram2_run0 0 0 0 7 (53880424470417) true = box27658_11_gram2_right := by decide +kernel

def box27658_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_11_gram10_run0 : Option (Grid 12) := box27658_11_gram10_run0Rows.map Grid.ofRows
theorem box27658_11_gram10_run0_eq : (box27658_11_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_11_gram10_run0 := by decide +kernel

theorem box27658_11_gram10_run : box27658_11_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_11_gram10_run0 :=
  box27658_11_gram10_run0_eq

def box27658_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram10_run0 0 0 1 7 (-130099788582439) false).map Grid.toRows)
def box27658_11_gram10_left : Option (Grid 12) := box27658_11_gram10_leftRows.map Grid.ofRows
theorem box27658_11_gram10_left_eq : splitChild? row27658Orientation.signs box27658_11_gram10_run0 0 0 1 7 (-130099788582439) false = box27658_11_gram10_left := by decide +kernel

def box27658_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram10_run0 0 0 1 7 (-130099788582439) true).map Grid.toRows)
def box27658_11_gram10_right : Option (Grid 12) := box27658_11_gram10_rightRows.map Grid.ofRows
theorem box27658_11_gram10_right_eq : splitChild? row27658Orientation.signs box27658_11_gram10_run0 0 0 1 7 (-130099788582439) true = box27658_11_gram10_right := by decide +kernel

def box27658_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371))).map Grid.toRows)
def box27658_11_gram16_run0 : Option (Grid 12) := box27658_11_gram16_run0Rows.map Grid.ofRows
theorem box27658_11_gram16_run0_eq : (box27658_11_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371)) = box27658_11_gram16_run0 := by decide +kernel

theorem box27658_11_gram16_run : box27658_11_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371) = box27658_11_gram16_run0 :=
  box27658_11_gram16_run0_eq

def box27658_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram16_run0 0 0 0 7 (68072651503076) false).map Grid.toRows)
def box27658_11_gram16_left : Option (Grid 12) := box27658_11_gram16_leftRows.map Grid.ofRows
theorem box27658_11_gram16_left_eq : splitChild? row27658Orientation.signs box27658_11_gram16_run0 0 0 0 7 (68072651503076) false = box27658_11_gram16_left := by decide +kernel

def box27658_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram16_run0 0 0 0 7 (68072651503076) true).map Grid.toRows)
def box27658_11_gram16_right : Option (Grid 12) := box27658_11_gram16_rightRows.map Grid.ofRows
theorem box27658_11_gram16_right_eq : splitChild? row27658Orientation.signs box27658_11_gram16_run0 0 0 0 7 (68072651503076) true = box27658_11_gram16_right := by decide +kernel

theorem box27658_11_gram38_run : box27658_11_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram0_right

def box27658_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram0_right 0 0 0 7 (113624103092562) false).map Grid.toRows)
def box27658_11_gram38_left : Option (Grid 12) := box27658_11_gram38_leftRows.map Grid.ofRows
theorem box27658_11_gram38_left_eq : splitChild? row27658Orientation.signs box27658_11_gram0_right 0 0 0 7 (113624103092562) false = box27658_11_gram38_left := by decide +kernel

def box27658_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram0_right 0 0 0 7 (113624103092562) true).map Grid.toRows)
def box27658_11_gram38_right : Option (Grid 12) := box27658_11_gram38_rightRows.map Grid.ofRows
theorem box27658_11_gram38_right_eq : splitChild? row27658Orientation.signs box27658_11_gram0_right 0 0 0 7 (113624103092562) true = box27658_11_gram38_right := by decide +kernel

theorem box27658_11_gram39_run : box27658_11_gram38_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram38_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram38_left

def box27658_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram38_left 0 0 1 7 (-70274246969372) false).map Grid.toRows)
def box27658_11_gram39_left : Option (Grid 12) := box27658_11_gram39_leftRows.map Grid.ofRows
theorem box27658_11_gram39_left_eq : splitChild? row27658Orientation.signs box27658_11_gram38_left 0 0 1 7 (-70274246969372) false = box27658_11_gram39_left := by decide +kernel

def box27658_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram38_left 0 0 1 7 (-70274246969372) true).map Grid.toRows)
def box27658_11_gram39_right : Option (Grid 12) := box27658_11_gram39_rightRows.map Grid.ofRows
theorem box27658_11_gram39_right_eq : splitChild? row27658Orientation.signs box27658_11_gram38_left 0 0 1 7 (-70274246969372) true = box27658_11_gram39_right := by decide +kernel

theorem box27658_11_gram40_run : box27658_11_gram39_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram39_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram39_left

def box27658_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram39_left 0 0 0 7 (69560036748830) false).map Grid.toRows)
def box27658_11_gram40_left : Option (Grid 12) := box27658_11_gram40_leftRows.map Grid.ofRows
theorem box27658_11_gram40_left_eq : splitChild? row27658Orientation.signs box27658_11_gram39_left 0 0 0 7 (69560036748830) false = box27658_11_gram40_left := by decide +kernel

def box27658_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram39_left 0 0 0 7 (69560036748830) true).map Grid.toRows)
def box27658_11_gram40_right : Option (Grid 12) := box27658_11_gram40_rightRows.map Grid.ofRows
theorem box27658_11_gram40_right_eq : splitChild? row27658Orientation.signs box27658_11_gram39_left 0 0 0 7 (69560036748830) true = box27658_11_gram40_right := by decide +kernel

theorem box27658_11_gram52_run : box27658_11_gram40_right.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram40_right :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram40_right

def box27658_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram40_right 0 0 1 7 (-92663385251509) false).map Grid.toRows)
def box27658_11_gram52_left : Option (Grid 12) := box27658_11_gram52_leftRows.map Grid.ofRows
theorem box27658_11_gram52_left_eq : splitChild? row27658Orientation.signs box27658_11_gram40_right 0 0 1 7 (-92663385251509) false = box27658_11_gram52_left := by decide +kernel

def box27658_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram40_right 0 0 1 7 (-92663385251509) true).map Grid.toRows)
def box27658_11_gram52_right : Option (Grid 12) := box27658_11_gram52_rightRows.map Grid.ofRows
theorem box27658_11_gram52_right_eq : splitChild? row27658Orientation.signs box27658_11_gram40_right 0 0 1 7 (-92663385251509) true = box27658_11_gram52_right := by decide +kernel

def box27658_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram52_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_11_gram53_run0 : Option (Grid 12) := box27658_11_gram53_run0Rows.map Grid.ofRows
theorem box27658_11_gram53_run0_eq : (box27658_11_gram52_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_11_gram53_run0 := by decide +kernel

theorem box27658_11_gram53_run : box27658_11_gram52_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_11_gram53_run0 :=
  box27658_11_gram53_run0_eq

def box27658_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram53_run0 0 0 0 7 (91592069920696) false).map Grid.toRows)
def box27658_11_gram53_left : Option (Grid 12) := box27658_11_gram53_leftRows.map Grid.ofRows
theorem box27658_11_gram53_left_eq : splitChild? row27658Orientation.signs box27658_11_gram53_run0 0 0 0 7 (91592069920696) false = box27658_11_gram53_left := by decide +kernel

def box27658_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram53_run0 0 0 0 7 (91592069920696) true).map Grid.toRows)
def box27658_11_gram53_right : Option (Grid 12) := box27658_11_gram53_rightRows.map Grid.ofRows
theorem box27658_11_gram53_right_eq : splitChild? row27658Orientation.signs box27658_11_gram53_run0 0 0 0 7 (91592069920696) true = box27658_11_gram53_right := by decide +kernel

theorem box27658_11_gram54_run : box27658_11_gram53_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram53_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram53_left

def box27658_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram53_left 0 0 1 7 (-103857954392577) false).map Grid.toRows)
def box27658_11_gram54_left : Option (Grid 12) := box27658_11_gram54_leftRows.map Grid.ofRows
theorem box27658_11_gram54_left_eq : splitChild? row27658Orientation.signs box27658_11_gram53_left 0 0 1 7 (-103857954392577) false = box27658_11_gram54_left := by decide +kernel

def box27658_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram53_left 0 0 1 7 (-103857954392577) true).map Grid.toRows)
def box27658_11_gram54_right : Option (Grid 12) := box27658_11_gram54_rightRows.map Grid.ofRows
theorem box27658_11_gram54_right_eq : splitChild? row27658Orientation.signs box27658_11_gram53_left 0 0 1 7 (-103857954392577) true = box27658_11_gram54_right := by decide +kernel

def box27658_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram52_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_11_gram106_run0 : Option (Grid 12) := box27658_11_gram106_run0Rows.map Grid.ofRows
theorem box27658_11_gram106_run0_eq : (box27658_11_gram52_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_11_gram106_run0 := by decide +kernel

theorem box27658_11_gram106_run : box27658_11_gram52_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_11_gram106_run0 :=
  box27658_11_gram106_run0_eq

def box27658_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram106_run0 0 0 0 7 (91592069920696) false).map Grid.toRows)
def box27658_11_gram106_left : Option (Grid 12) := box27658_11_gram106_leftRows.map Grid.ofRows
theorem box27658_11_gram106_left_eq : splitChild? row27658Orientation.signs box27658_11_gram106_run0 0 0 0 7 (91592069920696) false = box27658_11_gram106_left := by decide +kernel

def box27658_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram106_run0 0 0 0 7 (91592069920696) true).map Grid.toRows)
def box27658_11_gram106_right : Option (Grid 12) := box27658_11_gram106_rightRows.map Grid.ofRows
theorem box27658_11_gram106_right_eq : splitChild? row27658Orientation.signs box27658_11_gram106_run0 0 0 0 7 (91592069920696) true = box27658_11_gram106_right := by decide +kernel

def box27658_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram106_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_11_gram122_run0 : Option (Grid 12) := box27658_11_gram122_run0Rows.map Grid.ofRows
theorem box27658_11_gram122_run0_eq : (box27658_11_gram106_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_11_gram122_run0 := by decide +kernel

theorem box27658_11_gram122_run : box27658_11_gram106_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_11_gram122_run0 :=
  box27658_11_gram122_run0_eq

def box27658_11_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram122_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
def box27658_11_gram122_left : Option (Grid 12) := box27658_11_gram122_leftRows.map Grid.ofRows
theorem box27658_11_gram122_left_eq : splitChild? row27658Orientation.signs box27658_11_gram122_run0 0 0 1 7 (-81468816110441) false = box27658_11_gram122_left := by decide +kernel

def box27658_11_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram122_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
def box27658_11_gram122_right : Option (Grid 12) := box27658_11_gram122_rightRows.map Grid.ofRows
theorem box27658_11_gram122_right_eq : splitChild? row27658Orientation.signs box27658_11_gram122_run0 0 0 1 7 (-81468816110441) true = box27658_11_gram122_right := by decide +kernel

theorem box27658_11_gram156_run : box27658_11_gram38_right.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram38_right :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram38_right

def box27658_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram38_right 0 0 1 7 (-70274246969372) false).map Grid.toRows)
def box27658_11_gram156_left : Option (Grid 12) := box27658_11_gram156_leftRows.map Grid.ofRows
theorem box27658_11_gram156_left_eq : splitChild? row27658Orientation.signs box27658_11_gram38_right 0 0 1 7 (-70274246969372) false = box27658_11_gram156_left := by decide +kernel

def box27658_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram38_right 0 0 1 7 (-70274246969372) true).map Grid.toRows)
def box27658_11_gram156_right : Option (Grid 12) := box27658_11_gram156_rightRows.map Grid.ofRows
theorem box27658_11_gram156_right_eq : splitChild? row27658Orientation.signs box27658_11_gram38_right 0 0 1 7 (-70274246969372) true = box27658_11_gram156_right := by decide +kernel

def box27658_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram156_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_11_gram157_run0 : Option (Grid 12) := box27658_11_gram157_run0Rows.map Grid.ofRows
theorem box27658_11_gram157_run0_eq : (box27658_11_gram156_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_11_gram157_run0 := by decide +kernel

theorem box27658_11_gram157_run : box27658_11_gram156_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_11_gram157_run0 :=
  box27658_11_gram157_run0_eq

def box27658_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram157_run0 0 0 0 7 (157236624610620) false).map Grid.toRows)
def box27658_11_gram157_left : Option (Grid 12) := box27658_11_gram157_leftRows.map Grid.ofRows
theorem box27658_11_gram157_left_eq : splitChild? row27658Orientation.signs box27658_11_gram157_run0 0 0 0 7 (157236624610620) false = box27658_11_gram157_left := by decide +kernel

def box27658_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram157_run0 0 0 0 7 (157236624610620) true).map Grid.toRows)
def box27658_11_gram157_right : Option (Grid 12) := box27658_11_gram157_rightRows.map Grid.ofRows
theorem box27658_11_gram157_right_eq : splitChild? row27658Orientation.signs box27658_11_gram157_run0 0 0 0 7 (157236624610620) true = box27658_11_gram157_right := by decide +kernel

theorem box27658_11_gram158_run : box27658_11_gram157_left.bind (run row27658Orientation.signs 0 0x0) = box27658_11_gram157_left :=
  run_from_zero row27658Orientation.signs 0 box27658_11_gram157_left

def box27658_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram157_left 0 0 0 7 (135430363851591) false).map Grid.toRows)
def box27658_11_gram158_left : Option (Grid 12) := box27658_11_gram158_leftRows.map Grid.ofRows
theorem box27658_11_gram158_left_eq : splitChild? row27658Orientation.signs box27658_11_gram157_left 0 0 0 7 (135430363851591) false = box27658_11_gram158_left := by decide +kernel

def box27658_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram157_left 0 0 0 7 (135430363851591) true).map Grid.toRows)
def box27658_11_gram158_right : Option (Grid 12) := box27658_11_gram158_rightRows.map Grid.ofRows
theorem box27658_11_gram158_right_eq : splitChild? row27658Orientation.signs box27658_11_gram157_left 0 0 0 7 (135430363851591) true = box27658_11_gram158_right := by decide +kernel

def box27658_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram158_left.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
def box27658_11_gram159_run0 : Option (Grid 12) := box27658_11_gram159_run0Rows.map Grid.ofRows
theorem box27658_11_gram159_run0_eq : (box27658_11_gram158_left.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_11_gram159_run0 := by decide +kernel

theorem box27658_11_gram159_run : box27658_11_gram158_left.bind (run row27658Orientation.signs 2 0x43505071) = box27658_11_gram159_run0 :=
  box27658_11_gram159_run0_eq

def box27658_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram159_run0 0 0 1 7 (-88338372387496) false).map Grid.toRows)
def box27658_11_gram159_left : Option (Grid 12) := box27658_11_gram159_leftRows.map Grid.ofRows
theorem box27658_11_gram159_left_eq : splitChild? row27658Orientation.signs box27658_11_gram159_run0 0 0 1 7 (-88338372387496) false = box27658_11_gram159_left := by decide +kernel

def box27658_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram159_run0 0 0 1 7 (-88338372387496) true).map Grid.toRows)
def box27658_11_gram159_right : Option (Grid 12) := box27658_11_gram159_rightRows.map Grid.ofRows
theorem box27658_11_gram159_right_eq : splitChild? row27658Orientation.signs box27658_11_gram159_run0 0 0 1 7 (-88338372387496) true = box27658_11_gram159_right := by decide +kernel

def box27658_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_11_gram159_right.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
def box27658_11_gram161_run0 : Option (Grid 12) := box27658_11_gram161_run0Rows.map Grid.ofRows
theorem box27658_11_gram161_run0_eq : (box27658_11_gram159_right.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_11_gram161_run0 := by decide +kernel

theorem box27658_11_gram161_run : box27658_11_gram159_right.bind (run row27658Orientation.signs 2 0x43505071) = box27658_11_gram161_run0 :=
  box27658_11_gram161_run0_eq

def box27658_11_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram161_run0 0 0 0 7 (124527233472076) false).map Grid.toRows)
def box27658_11_gram161_left : Option (Grid 12) := box27658_11_gram161_leftRows.map Grid.ofRows
theorem box27658_11_gram161_left_eq : splitChild? row27658Orientation.signs box27658_11_gram161_run0 0 0 0 7 (124527233472076) false = box27658_11_gram161_left := by decide +kernel

def box27658_11_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_11_gram161_run0 0 0 0 7 (124527233472076) true).map Grid.toRows)
def box27658_11_gram161_right : Option (Grid 12) := box27658_11_gram161_rightRows.map Grid.ofRows
theorem box27658_11_gram161_right_eq : splitChild? row27658Orientation.signs box27658_11_gram161_run0 0 0 0 7 (124527233472076) true = box27658_11_gram161_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
