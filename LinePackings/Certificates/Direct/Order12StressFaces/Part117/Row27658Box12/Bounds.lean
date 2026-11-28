module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box27658_12_start : Option (Grid 12) := box27658_12_startRows.map Grid.ofRows
theorem box27658_12_start_eq : (some (angleStart row27658Pattern row27658Cuts (208221114021707, 208590549928640))) = box27658_12_start := by decide +kernel

def box27658_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_start.bind (run row27658Orientation.signs 5 0x321021509784b1846152))).map Grid.toRows)
def box27658_12_gram0_run0 : Option (Grid 12) := box27658_12_gram0_run0Rows.map Grid.ofRows
theorem box27658_12_gram0_run0_eq : (box27658_12_start.bind (run row27658Orientation.signs 5 0x321021509784b1846152)) = box27658_12_gram0_run0 := by decide +kernel

theorem box27658_12_gram0_run : box27658_12_start.bind (run row27658Orientation.signs 5 0x321021509784b1846152) = box27658_12_gram0_run0 :=
  box27658_12_gram0_run0_eq

def box27658_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram0_run0 0 0 1 7 (-115134239152676) false).map Grid.toRows)
def box27658_12_gram0_left : Option (Grid 12) := box27658_12_gram0_leftRows.map Grid.ofRows
theorem box27658_12_gram0_left_eq : splitChild? row27658Orientation.signs box27658_12_gram0_run0 0 0 1 7 (-115134239152676) false = box27658_12_gram0_left := by decide +kernel

def box27658_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram0_run0 0 0 1 7 (-115134239152676) true).map Grid.toRows)
def box27658_12_gram0_right : Option (Grid 12) := box27658_12_gram0_rightRows.map Grid.ofRows
theorem box27658_12_gram0_right_eq : splitChild? row27658Orientation.signs box27658_12_gram0_run0 0 0 1 7 (-115134239152676) true = box27658_12_gram0_right := by decide +kernel

def box27658_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram0_left.bind (run row27658Orientation.signs 7 0x9741713091749173827173517041))).map Grid.toRows)
def box27658_12_gram1_run0 : Option (Grid 12) := box27658_12_gram1_run0Rows.map Grid.ofRows
theorem box27658_12_gram1_run0_eq : (box27658_12_gram0_left.bind (run row27658Orientation.signs 7 0x9741713091749173827173517041)) = box27658_12_gram1_run0 := by decide +kernel

theorem box27658_12_gram1_run : box27658_12_gram0_left.bind (run row27658Orientation.signs 7 0x9741713091749173827173517041) = box27658_12_gram1_run0 :=
  box27658_12_gram1_run0_eq

def box27658_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram1_run0 0 0 0 7 (82617212734041) false).map Grid.toRows)
def box27658_12_gram1_left : Option (Grid 12) := box27658_12_gram1_leftRows.map Grid.ofRows
theorem box27658_12_gram1_left_eq : splitChild? row27658Orientation.signs box27658_12_gram1_run0 0 0 0 7 (82617212734041) false = box27658_12_gram1_left := by decide +kernel

def box27658_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram1_run0 0 0 0 7 (82617212734041) true).map Grid.toRows)
def box27658_12_gram1_right : Option (Grid 12) := box27658_12_gram1_rightRows.map Grid.ofRows
theorem box27658_12_gram1_right_eq : splitChild? row27658Orientation.signs box27658_12_gram1_run0 0 0 0 7 (82617212734041) true = box27658_12_gram1_right := by decide +kernel

def box27658_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram1_left.bind (run row27658Orientation.signs 2 0x95749740))).map Grid.toRows)
def box27658_12_gram2_run0 : Option (Grid 12) := box27658_12_gram2_run0Rows.map Grid.ofRows
theorem box27658_12_gram2_run0_eq : (box27658_12_gram1_left.bind (run row27658Orientation.signs 2 0x95749740)) = box27658_12_gram2_run0 := by decide +kernel

theorem box27658_12_gram2_run : box27658_12_gram1_left.bind (run row27658Orientation.signs 2 0x95749740) = box27658_12_gram2_run0 :=
  box27658_12_gram2_run0_eq

def box27658_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram2_run0 0 0 0 7 (54602687109249) false).map Grid.toRows)
def box27658_12_gram2_left : Option (Grid 12) := box27658_12_gram2_leftRows.map Grid.ofRows
theorem box27658_12_gram2_left_eq : splitChild? row27658Orientation.signs box27658_12_gram2_run0 0 0 0 7 (54602687109249) false = box27658_12_gram2_left := by decide +kernel

def box27658_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram2_run0 0 0 0 7 (54602687109249) true).map Grid.toRows)
def box27658_12_gram2_right : Option (Grid 12) := box27658_12_gram2_rightRows.map Grid.ofRows
theorem box27658_12_gram2_right_eq : splitChild? row27658Orientation.signs box27658_12_gram2_run0 0 0 0 7 (54602687109249) true = box27658_12_gram2_right := by decide +kernel

def box27658_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_12_gram10_run0 : Option (Grid 12) := box27658_12_gram10_run0Rows.map Grid.ofRows
theorem box27658_12_gram10_run0_eq : (box27658_12_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_12_gram10_run0 := by decide +kernel

theorem box27658_12_gram10_run : box27658_12_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_12_gram10_run0 :=
  box27658_12_gram10_run0_eq

def box27658_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram10_run0 0 0 1 7 (-129450612967958) false).map Grid.toRows)
def box27658_12_gram10_left : Option (Grid 12) := box27658_12_gram10_leftRows.map Grid.ofRows
theorem box27658_12_gram10_left_eq : splitChild? row27658Orientation.signs box27658_12_gram10_run0 0 0 1 7 (-129450612967958) false = box27658_12_gram10_left := by decide +kernel

def box27658_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram10_run0 0 0 1 7 (-129450612967958) true).map Grid.toRows)
def box27658_12_gram10_right : Option (Grid 12) := box27658_12_gram10_rightRows.map Grid.ofRows
theorem box27658_12_gram10_right_eq : splitChild? row27658Orientation.signs box27658_12_gram10_run0 0 0 1 7 (-129450612967958) true = box27658_12_gram10_right := by decide +kernel

def box27658_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram10_right.bind (run row27658Orientation.signs 2 0x54714371))).map Grid.toRows)
def box27658_12_gram16_run0 : Option (Grid 12) := box27658_12_gram16_run0Rows.map Grid.ofRows
theorem box27658_12_gram16_run0_eq : (box27658_12_gram10_right.bind (run row27658Orientation.signs 2 0x54714371)) = box27658_12_gram16_run0 := by decide +kernel

theorem box27658_12_gram16_run : box27658_12_gram10_right.bind (run row27658Orientation.signs 2 0x54714371) = box27658_12_gram16_run0 :=
  box27658_12_gram16_run0_eq

def box27658_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram16_run0 0 0 0 7 (68609949921645) false).map Grid.toRows)
def box27658_12_gram16_left : Option (Grid 12) := box27658_12_gram16_leftRows.map Grid.ofRows
theorem box27658_12_gram16_left_eq : splitChild? row27658Orientation.signs box27658_12_gram16_run0 0 0 0 7 (68609949921645) false = box27658_12_gram16_left := by decide +kernel

def box27658_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram16_run0 0 0 0 7 (68609949921645) true).map Grid.toRows)
def box27658_12_gram16_right : Option (Grid 12) := box27658_12_gram16_rightRows.map Grid.ofRows
theorem box27658_12_gram16_right_eq : splitChild? row27658Orientation.signs box27658_12_gram16_run0 0 0 0 7 (68609949921645) true = box27658_12_gram16_right := by decide +kernel

def box27658_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram16_left.bind (run row27658Orientation.signs 15 0x21303210b083507353415021435021303210b38450212130807332707310))).map Grid.toRows)
def box27658_12_gram17_run0 : Option (Grid 12) := box27658_12_gram17_run0Rows.map Grid.ofRows
theorem box27658_12_gram17_run0_eq : (box27658_12_gram16_left.bind (run row27658Orientation.signs 15 0x21303210b083507353415021435021303210b38450212130807332707310)) = box27658_12_gram17_run0 := by decide +kernel

theorem box27658_12_gram17_run : box27658_12_gram16_left.bind (run row27658Orientation.signs 15 0x21303210b083507353415021435021303210b38450212130807332707310) = box27658_12_gram17_run0 :=
  box27658_12_gram17_run0_eq

def box27658_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram17_run0 0 0 1 7 (-122292426060317) false).map Grid.toRows)
def box27658_12_gram17_left : Option (Grid 12) := box27658_12_gram17_leftRows.map Grid.ofRows
theorem box27658_12_gram17_left_eq : splitChild? row27658Orientation.signs box27658_12_gram17_run0 0 0 1 7 (-122292426060317) false = box27658_12_gram17_left := by decide +kernel

def box27658_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram17_run0 0 0 1 7 (-122292426060317) true).map Grid.toRows)
def box27658_12_gram17_right : Option (Grid 12) := box27658_12_gram17_rightRows.map Grid.ofRows
theorem box27658_12_gram17_right_eq : splitChild? row27658Orientation.signs box27658_12_gram17_run0 0 0 1 7 (-122292426060317) true = box27658_12_gram17_right := by decide +kernel

theorem box27658_12_gram38_run : box27658_12_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram0_right

def box27658_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram0_right 0 0 0 7 (113718984572452) false).map Grid.toRows)
def box27658_12_gram38_left : Option (Grid 12) := box27658_12_gram38_leftRows.map Grid.ofRows
theorem box27658_12_gram38_left_eq : splitChild? row27658Orientation.signs box27658_12_gram0_right 0 0 0 7 (113718984572452) false = box27658_12_gram38_left := by decide +kernel

def box27658_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram0_right 0 0 0 7 (113718984572452) true).map Grid.toRows)
def box27658_12_gram38_right : Option (Grid 12) := box27658_12_gram38_rightRows.map Grid.ofRows
theorem box27658_12_gram38_right_eq : splitChild? row27658Orientation.signs box27658_12_gram0_right 0 0 0 7 (113718984572452) true = box27658_12_gram38_right := by decide +kernel

theorem box27658_12_gram39_run : box27658_12_gram38_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram38_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram38_left

def box27658_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram38_left 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27658_12_gram39_left : Option (Grid 12) := box27658_12_gram39_leftRows.map Grid.ofRows
theorem box27658_12_gram39_left_eq : splitChild? row27658Orientation.signs box27658_12_gram38_left 0 0 1 7 (-70861200318567) false = box27658_12_gram39_left := by decide +kernel

def box27658_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram38_left 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27658_12_gram39_right : Option (Grid 12) := box27658_12_gram39_rightRows.map Grid.ofRows
theorem box27658_12_gram39_right_eq : splitChild? row27658Orientation.signs box27658_12_gram38_left 0 0 1 7 (-70861200318567) true = box27658_12_gram39_right := by decide +kernel

theorem box27658_12_gram40_run : box27658_12_gram39_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram39_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram39_left

def box27658_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram39_left 0 0 0 7 (70153573028455) false).map Grid.toRows)
def box27658_12_gram40_left : Option (Grid 12) := box27658_12_gram40_leftRows.map Grid.ofRows
theorem box27658_12_gram40_left_eq : splitChild? row27658Orientation.signs box27658_12_gram39_left 0 0 0 7 (70153573028455) false = box27658_12_gram40_left := by decide +kernel

def box27658_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram39_left 0 0 0 7 (70153573028455) true).map Grid.toRows)
def box27658_12_gram40_right : Option (Grid 12) := box27658_12_gram40_rightRows.map Grid.ofRows
theorem box27658_12_gram40_right_eq : splitChild? row27658Orientation.signs box27658_12_gram39_left 0 0 0 7 (70153573028455) true = box27658_12_gram40_right := by decide +kernel

theorem box27658_12_gram54_run : box27658_12_gram40_right.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram40_right :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram40_right

def box27658_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram40_right 0 0 1 7 (-92997719735622) false).map Grid.toRows)
def box27658_12_gram54_left : Option (Grid 12) := box27658_12_gram54_leftRows.map Grid.ofRows
theorem box27658_12_gram54_left_eq : splitChild? row27658Orientation.signs box27658_12_gram40_right 0 0 1 7 (-92997719735622) false = box27658_12_gram54_left := by decide +kernel

def box27658_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram40_right 0 0 1 7 (-92997719735622) true).map Grid.toRows)
def box27658_12_gram54_right : Option (Grid 12) := box27658_12_gram54_rightRows.map Grid.ofRows
theorem box27658_12_gram54_right_eq : splitChild? row27658Orientation.signs box27658_12_gram40_right 0 0 1 7 (-92997719735622) true = box27658_12_gram54_right := by decide +kernel

def box27658_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram54_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_12_gram55_run0 : Option (Grid 12) := box27658_12_gram55_run0Rows.map Grid.ofRows
theorem box27658_12_gram55_run0_eq : (box27658_12_gram54_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_12_gram55_run0 := by decide +kernel

theorem box27658_12_gram55_run : box27658_12_gram54_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_12_gram55_run0 :=
  box27658_12_gram55_run0_eq

def box27658_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_run0 0 0 0 7 (91936278800453) false).map Grid.toRows)
def box27658_12_gram55_left : Option (Grid 12) := box27658_12_gram55_leftRows.map Grid.ofRows
theorem box27658_12_gram55_left_eq : splitChild? row27658Orientation.signs box27658_12_gram55_run0 0 0 0 7 (91936278800453) false = box27658_12_gram55_left := by decide +kernel

def box27658_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_run0 0 0 0 7 (91936278800453) true).map Grid.toRows)
def box27658_12_gram55_right : Option (Grid 12) := box27658_12_gram55_rightRows.map Grid.ofRows
theorem box27658_12_gram55_right_eq : splitChild? row27658Orientation.signs box27658_12_gram55_run0 0 0 0 7 (91936278800453) true = box27658_12_gram55_right := by decide +kernel

theorem box27658_12_gram56_run : box27658_12_gram55_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram55_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram55_left

def box27658_12_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_left 0 0 1 7 (-104065979444149) false).map Grid.toRows)
def box27658_12_gram56_left : Option (Grid 12) := box27658_12_gram56_leftRows.map Grid.ofRows
theorem box27658_12_gram56_left_eq : splitChild? row27658Orientation.signs box27658_12_gram55_left 0 0 1 7 (-104065979444149) false = box27658_12_gram56_left := by decide +kernel

def box27658_12_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram55_left 0 0 1 7 (-104065979444149) true).map Grid.toRows)
def box27658_12_gram56_right : Option (Grid 12) := box27658_12_gram56_rightRows.map Grid.ofRows
theorem box27658_12_gram56_right_eq : splitChild? row27658Orientation.signs box27658_12_gram55_left 0 0 1 7 (-104065979444149) true = box27658_12_gram56_right := by decide +kernel

def box27658_12_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram56_left.bind (run row27658Orientation.signs 3 0x547143718271))).map Grid.toRows)
def box27658_12_gram57_run0 : Option (Grid 12) := box27658_12_gram57_run0Rows.map Grid.ofRows
theorem box27658_12_gram57_run0_eq : (box27658_12_gram56_left.bind (run row27658Orientation.signs 3 0x547143718271)) = box27658_12_gram57_run0 := by decide +kernel

theorem box27658_12_gram57_run : box27658_12_gram56_left.bind (run row27658Orientation.signs 3 0x547143718271) = box27658_12_gram57_run0 :=
  box27658_12_gram57_run0_eq

def box27658_12_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram57_run0 0 0 0 7 (81044925914454) false).map Grid.toRows)
def box27658_12_gram57_left : Option (Grid 12) := box27658_12_gram57_leftRows.map Grid.ofRows
theorem box27658_12_gram57_left_eq : splitChild? row27658Orientation.signs box27658_12_gram57_run0 0 0 0 7 (81044925914454) false = box27658_12_gram57_left := by decide +kernel

def box27658_12_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram57_run0 0 0 0 7 (81044925914454) true).map Grid.toRows)
def box27658_12_gram57_right : Option (Grid 12) := box27658_12_gram57_rightRows.map Grid.ofRows
theorem box27658_12_gram57_right_eq : splitChild? row27658Orientation.signs box27658_12_gram57_run0 0 0 0 7 (81044925914454) true = box27658_12_gram57_right := by decide +kernel

def box27658_12_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram54_right.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_12_gram114_run0 : Option (Grid 12) := box27658_12_gram114_run0Rows.map Grid.ofRows
theorem box27658_12_gram114_run0_eq : (box27658_12_gram54_right.bind (run row27658Orientation.signs 1 0x5471)) = box27658_12_gram114_run0 := by decide +kernel

theorem box27658_12_gram114_run : box27658_12_gram54_right.bind (run row27658Orientation.signs 1 0x5471) = box27658_12_gram114_run0 :=
  box27658_12_gram114_run0_eq

def box27658_12_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram114_run0 0 0 0 7 (91936278800453) false).map Grid.toRows)
def box27658_12_gram114_left : Option (Grid 12) := box27658_12_gram114_leftRows.map Grid.ofRows
theorem box27658_12_gram114_left_eq : splitChild? row27658Orientation.signs box27658_12_gram114_run0 0 0 0 7 (91936278800453) false = box27658_12_gram114_left := by decide +kernel

def box27658_12_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram114_run0 0 0 0 7 (91936278800453) true).map Grid.toRows)
def box27658_12_gram114_right : Option (Grid 12) := box27658_12_gram114_rightRows.map Grid.ofRows
theorem box27658_12_gram114_right_eq : splitChild? row27658Orientation.signs box27658_12_gram114_run0 0 0 0 7 (91936278800453) true = box27658_12_gram114_right := by decide +kernel

def box27658_12_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram114_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_12_gram134_run0 : Option (Grid 12) := box27658_12_gram134_run0Rows.map Grid.ofRows
theorem box27658_12_gram134_run0_eq : (box27658_12_gram114_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_12_gram134_run0 := by decide +kernel

theorem box27658_12_gram134_run : box27658_12_gram114_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_12_gram134_run0 :=
  box27658_12_gram134_run0_eq

def box27658_12_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram134_run0 0 0 1 7 (-81929460027095) false).map Grid.toRows)
def box27658_12_gram134_left : Option (Grid 12) := box27658_12_gram134_leftRows.map Grid.ofRows
theorem box27658_12_gram134_left_eq : splitChild? row27658Orientation.signs box27658_12_gram134_run0 0 0 1 7 (-81929460027095) false = box27658_12_gram134_left := by decide +kernel

def box27658_12_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram134_run0 0 0 1 7 (-81929460027095) true).map Grid.toRows)
def box27658_12_gram134_right : Option (Grid 12) := box27658_12_gram134_rightRows.map Grid.ofRows
theorem box27658_12_gram134_right_eq : splitChild? row27658Orientation.signs box27658_12_gram134_run0 0 0 1 7 (-81929460027095) true = box27658_12_gram134_right := by decide +kernel

theorem box27658_12_gram170_run : box27658_12_gram38_right.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram38_right :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram38_right

def box27658_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram38_right 0 0 1 7 (-70861200318567) false).map Grid.toRows)
def box27658_12_gram170_left : Option (Grid 12) := box27658_12_gram170_leftRows.map Grid.ofRows
theorem box27658_12_gram170_left_eq : splitChild? row27658Orientation.signs box27658_12_gram38_right 0 0 1 7 (-70861200318567) false = box27658_12_gram170_left := by decide +kernel

def box27658_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram38_right 0 0 1 7 (-70861200318567) true).map Grid.toRows)
def box27658_12_gram170_right : Option (Grid 12) := box27658_12_gram170_rightRows.map Grid.ofRows
theorem box27658_12_gram170_right_eq : splitChild? row27658Orientation.signs box27658_12_gram38_right 0 0 1 7 (-70861200318567) true = box27658_12_gram170_right := by decide +kernel

def box27658_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram170_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_12_gram171_run0 : Option (Grid 12) := box27658_12_gram171_run0Rows.map Grid.ofRows
theorem box27658_12_gram171_run0_eq : (box27658_12_gram170_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_12_gram171_run0 := by decide +kernel

theorem box27658_12_gram171_run : box27658_12_gram170_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_12_gram171_run0 :=
  box27658_12_gram171_run0_eq

def box27658_12_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram171_run0 0 0 0 7 (156704931719430) false).map Grid.toRows)
def box27658_12_gram171_left : Option (Grid 12) := box27658_12_gram171_leftRows.map Grid.ofRows
theorem box27658_12_gram171_left_eq : splitChild? row27658Orientation.signs box27658_12_gram171_run0 0 0 0 7 (156704931719430) false = box27658_12_gram171_left := by decide +kernel

def box27658_12_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram171_run0 0 0 0 7 (156704931719430) true).map Grid.toRows)
def box27658_12_gram171_right : Option (Grid 12) := box27658_12_gram171_rightRows.map Grid.ofRows
theorem box27658_12_gram171_right_eq : splitChild? row27658Orientation.signs box27658_12_gram171_run0 0 0 0 7 (156704931719430) true = box27658_12_gram171_right := by decide +kernel

theorem box27658_12_gram172_run : box27658_12_gram171_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram171_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram171_left

def box27658_12_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram171_left 0 0 0 7 (135211958145941) false).map Grid.toRows)
def box27658_12_gram172_left : Option (Grid 12) := box27658_12_gram172_leftRows.map Grid.ofRows
theorem box27658_12_gram172_left_eq : splitChild? row27658Orientation.signs box27658_12_gram171_left 0 0 0 7 (135211958145941) false = box27658_12_gram172_left := by decide +kernel

def box27658_12_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram171_left 0 0 0 7 (135211958145941) true).map Grid.toRows)
def box27658_12_gram172_right : Option (Grid 12) := box27658_12_gram172_rightRows.map Grid.ofRows
theorem box27658_12_gram172_right_eq : splitChild? row27658Orientation.signs box27658_12_gram171_left 0 0 0 7 (135211958145941) true = box27658_12_gram172_right := by decide +kernel

def box27658_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram172_left.bind (run row27658Orientation.signs 2 0x43505071))).map Grid.toRows)
def box27658_12_gram173_run0 : Option (Grid 12) := box27658_12_gram173_run0Rows.map Grid.ofRows
theorem box27658_12_gram173_run0_eq : (box27658_12_gram172_left.bind (run row27658Orientation.signs 2 0x43505071)) = box27658_12_gram173_run0 := by decide +kernel

theorem box27658_12_gram173_run : box27658_12_gram172_left.bind (run row27658Orientation.signs 2 0x43505071) = box27658_12_gram173_run0 :=
  box27658_12_gram173_run0_eq

def box27658_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram173_run0 0 0 1 7 (-88111759147113) false).map Grid.toRows)
def box27658_12_gram173_left : Option (Grid 12) := box27658_12_gram173_leftRows.map Grid.ofRows
theorem box27658_12_gram173_left_eq : splitChild? row27658Orientation.signs box27658_12_gram173_run0 0 0 1 7 (-88111759147113) false = box27658_12_gram173_left := by decide +kernel

def box27658_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram173_run0 0 0 1 7 (-88111759147113) true).map Grid.toRows)
def box27658_12_gram173_right : Option (Grid 12) := box27658_12_gram173_rightRows.map Grid.ofRows
theorem box27658_12_gram173_right_eq : splitChild? row27658Orientation.signs box27658_12_gram173_run0 0 0 1 7 (-88111759147113) true = box27658_12_gram173_right := by decide +kernel

def box27658_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_12_gram173_right.bind (run row27658Orientation.signs 1 0x7653))).map Grid.toRows)
def box27658_12_gram175_run0 : Option (Grid 12) := box27658_12_gram175_run0Rows.map Grid.ofRows
theorem box27658_12_gram175_run0_eq : (box27658_12_gram173_right.bind (run row27658Orientation.signs 1 0x7653)) = box27658_12_gram175_run0 := by decide +kernel

theorem box27658_12_gram175_run : box27658_12_gram173_right.bind (run row27658Orientation.signs 1 0x7653) = box27658_12_gram175_run0 :=
  box27658_12_gram175_run0_eq

def box27658_12_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram175_run0 0 0 0 7 (124465471359196) false).map Grid.toRows)
def box27658_12_gram175_left : Option (Grid 12) := box27658_12_gram175_leftRows.map Grid.ofRows
theorem box27658_12_gram175_left_eq : splitChild? row27658Orientation.signs box27658_12_gram175_run0 0 0 0 7 (124465471359196) false = box27658_12_gram175_left := by decide +kernel

def box27658_12_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram175_run0 0 0 0 7 (124465471359196) true).map Grid.toRows)
def box27658_12_gram175_right : Option (Grid 12) := box27658_12_gram175_rightRows.map Grid.ofRows
theorem box27658_12_gram175_right_eq : splitChild? row27658Orientation.signs box27658_12_gram175_run0 0 0 0 7 (124465471359196) true = box27658_12_gram175_right := by decide +kernel

theorem box27658_12_gram176_run : box27658_12_gram175_left.bind (run row27658Orientation.signs 0 0x0) = box27658_12_gram175_left :=
  run_from_zero row27658Orientation.signs 0 box27658_12_gram175_left

def box27658_12_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram175_left 0 0 1 7 (-79486479732840) false).map Grid.toRows)
def box27658_12_gram176_left : Option (Grid 12) := box27658_12_gram176_leftRows.map Grid.ofRows
theorem box27658_12_gram176_left_eq : splitChild? row27658Orientation.signs box27658_12_gram175_left 0 0 1 7 (-79486479732840) false = box27658_12_gram176_left := by decide +kernel

def box27658_12_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_12_gram175_left 0 0 1 7 (-79486479732840) true).map Grid.toRows)
def box27658_12_gram176_right : Option (Grid 12) := box27658_12_gram176_rightRows.map Grid.ofRows
theorem box27658_12_gram176_right_eq : splitChild? row27658Orientation.signs box27658_12_gram175_left 0 0 1 7 (-79486479732840) true = box27658_12_gram176_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
