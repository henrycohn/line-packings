module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27658_10_start : Option (Grid 12) := box27658_10_startRows.map Grid.ofRows
theorem box27658_10_start_eq : (some (angleStart row27658Pattern row27658Cuts (207482242207841, 207851678114774))) = box27658_10_start := by decide +kernel

def box27658_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_start.bind (run row27658Orientation.signs 3 0xb184a1526152))).map Grid.toRows)
def box27658_10_gram0_run0 : Option (Grid 12) := box27658_10_gram0_run0Rows.map Grid.ofRows
theorem box27658_10_gram0_run0_eq : (box27658_10_start.bind (run row27658Orientation.signs 3 0xb184a1526152)) = box27658_10_gram0_run0 := by decide +kernel

theorem box27658_10_gram0_run : box27658_10_start.bind (run row27658Orientation.signs 3 0xb184a1526152) = box27658_10_gram0_run0 :=
  box27658_10_gram0_run0_eq

def box27658_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram0_run0 0 0 1 7 (-114965182942013) false).map Grid.toRows)
def box27658_10_gram0_left : Option (Grid 12) := box27658_10_gram0_leftRows.map Grid.ofRows
theorem box27658_10_gram0_left_eq : splitChild? row27658Orientation.signs box27658_10_gram0_run0 0 0 1 7 (-114965182942013) false = box27658_10_gram0_left := by decide +kernel

def box27658_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram0_run0 0 0 1 7 (-114965182942013) true).map Grid.toRows)
def box27658_10_gram0_right : Option (Grid 12) := box27658_10_gram0_rightRows.map Grid.ofRows
theorem box27658_10_gram0_right_eq : splitChild? row27658Orientation.signs box27658_10_gram0_run0 0 0 1 7 (-114965182942013) true = box27658_10_gram0_right := by decide +kernel

def box27658_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram0_left.bind (run row27658Orientation.signs 5 0x3210a175827132717041))).map Grid.toRows)
def box27658_10_gram1_run0 : Option (Grid 12) := box27658_10_gram1_run0Rows.map Grid.ofRows
theorem box27658_10_gram1_run0_eq : (box27658_10_gram0_left.bind (run row27658Orientation.signs 5 0x3210a175827132717041)) = box27658_10_gram1_run0 := by decide +kernel

theorem box27658_10_gram1_run : box27658_10_gram0_left.bind (run row27658Orientation.signs 5 0x3210a175827132717041) = box27658_10_gram1_run0 :=
  box27658_10_gram1_run0_eq

def box27658_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram1_run0 0 0 0 7 (81916699738507) false).map Grid.toRows)
def box27658_10_gram1_left : Option (Grid 12) := box27658_10_gram1_leftRows.map Grid.ofRows
theorem box27658_10_gram1_left_eq : splitChild? row27658Orientation.signs box27658_10_gram1_run0 0 0 0 7 (81916699738507) false = box27658_10_gram1_left := by decide +kernel

def box27658_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram1_run0 0 0 0 7 (81916699738507) true).map Grid.toRows)
def box27658_10_gram1_right : Option (Grid 12) := box27658_10_gram1_rightRows.map Grid.ofRows
theorem box27658_10_gram1_right_eq : splitChild? row27658Orientation.signs box27658_10_gram1_run0 0 0 0 7 (81916699738507) true = box27658_10_gram1_right := by decide +kernel

theorem box27658_10_gram2_run : box27658_10_gram1_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram1_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram1_left

def box27658_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram1_left 0 0 0 7 (53161209301378) false).map Grid.toRows)
def box27658_10_gram2_left : Option (Grid 12) := box27658_10_gram2_leftRows.map Grid.ofRows
theorem box27658_10_gram2_left_eq : splitChild? row27658Orientation.signs box27658_10_gram1_left 0 0 0 7 (53161209301378) false = box27658_10_gram2_left := by decide +kernel

def box27658_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram1_left 0 0 0 7 (53161209301378) true).map Grid.toRows)
def box27658_10_gram2_right : Option (Grid 12) := box27658_10_gram2_rightRows.map Grid.ofRows
theorem box27658_10_gram2_right_eq : splitChild? row27658Orientation.signs box27658_10_gram1_left 0 0 0 7 (53161209301378) true = box27658_10_gram2_right := by decide +kernel

def box27658_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram2_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_10_gram10_run0 : Option (Grid 12) := box27658_10_gram10_run0Rows.map Grid.ofRows
theorem box27658_10_gram10_run0_eq : (box27658_10_gram2_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_10_gram10_run0 := by decide +kernel

theorem box27658_10_gram10_run : box27658_10_gram2_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_10_gram10_run0 :=
  box27658_10_gram10_run0_eq

def box27658_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram10_run0 0 0 1 7 (-130742997529919) false).map Grid.toRows)
def box27658_10_gram10_left : Option (Grid 12) := box27658_10_gram10_leftRows.map Grid.ofRows
theorem box27658_10_gram10_left_eq : splitChild? row27658Orientation.signs box27658_10_gram10_run0 0 0 1 7 (-130742997529919) false = box27658_10_gram10_left := by decide +kernel

def box27658_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram10_run0 0 0 1 7 (-130742997529919) true).map Grid.toRows)
def box27658_10_gram10_right : Option (Grid 12) := box27658_10_gram10_rightRows.map Grid.ofRows
theorem box27658_10_gram10_right_eq : splitChild? row27658Orientation.signs box27658_10_gram10_run0 0 0 1 7 (-130742997529919) true = box27658_10_gram10_right := by decide +kernel

def box27658_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371))).map Grid.toRows)
def box27658_10_gram16_run0 : Option (Grid 12) := box27658_10_gram16_run0Rows.map Grid.ofRows
theorem box27658_10_gram16_run0_eq : (box27658_10_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371)) = box27658_10_gram16_run0 := by decide +kernel

theorem box27658_10_gram16_run : box27658_10_gram10_right.bind (run row27658Orientation.signs 2 0xb3844371) = box27658_10_gram16_run0 :=
  box27658_10_gram16_run0_eq

def box27658_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram16_run0 0 0 0 7 (67538954519942) false).map Grid.toRows)
def box27658_10_gram16_left : Option (Grid 12) := box27658_10_gram16_leftRows.map Grid.ofRows
theorem box27658_10_gram16_left_eq : splitChild? row27658Orientation.signs box27658_10_gram16_run0 0 0 0 7 (67538954519942) false = box27658_10_gram16_left := by decide +kernel

def box27658_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram16_run0 0 0 0 7 (67538954519942) true).map Grid.toRows)
def box27658_10_gram16_right : Option (Grid 12) := box27658_10_gram16_rightRows.map Grid.ofRows
theorem box27658_10_gram16_right_eq : splitChild? row27658Orientation.signs box27658_10_gram16_run0 0 0 0 7 (67538954519942) true = box27658_10_gram16_right := by decide +kernel

theorem box27658_10_gram38_run : box27658_10_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram0_right

def box27658_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram0_right 0 0 0 7 (113523452323222) false).map Grid.toRows)
def box27658_10_gram38_left : Option (Grid 12) := box27658_10_gram38_leftRows.map Grid.ofRows
theorem box27658_10_gram38_left_eq : splitChild? row27658Orientation.signs box27658_10_gram0_right 0 0 0 7 (113523452323222) false = box27658_10_gram38_left := by decide +kernel

def box27658_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram0_right 0 0 0 7 (113523452323222) true).map Grid.toRows)
def box27658_10_gram38_right : Option (Grid 12) := box27658_10_gram38_rightRows.map Grid.ofRows
theorem box27658_10_gram38_right_eq : splitChild? row27658Orientation.signs box27658_10_gram0_right 0 0 0 7 (113523452323222) true = box27658_10_gram38_right := by decide +kernel

theorem box27658_10_gram39_run : box27658_10_gram38_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram38_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram38_left

def box27658_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram38_left 0 0 1 7 (-69685450903132) false).map Grid.toRows)
def box27658_10_gram39_left : Option (Grid 12) := box27658_10_gram39_leftRows.map Grid.ofRows
theorem box27658_10_gram39_left_eq : splitChild? row27658Orientation.signs box27658_10_gram38_left 0 0 1 7 (-69685450903132) false = box27658_10_gram39_left := by decide +kernel

def box27658_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram38_left 0 0 1 7 (-69685450903132) true).map Grid.toRows)
def box27658_10_gram39_right : Option (Grid 12) := box27658_10_gram39_rightRows.map Grid.ofRows
theorem box27658_10_gram39_right_eq : splitChild? row27658Orientation.signs box27658_10_gram38_left 0 0 1 7 (-69685450903132) true = box27658_10_gram39_right := by decide +kernel

theorem box27658_10_gram40_run : box27658_10_gram39_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram39_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram39_left

def box27658_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram39_left 0 0 0 7 (68964585593736) false).map Grid.toRows)
def box27658_10_gram40_left : Option (Grid 12) := box27658_10_gram40_leftRows.map Grid.ofRows
theorem box27658_10_gram40_left_eq : splitChild? row27658Orientation.signs box27658_10_gram39_left 0 0 0 7 (68964585593736) false = box27658_10_gram40_left := by decide +kernel

def box27658_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram39_left 0 0 0 7 (68964585593736) true).map Grid.toRows)
def box27658_10_gram40_right : Option (Grid 12) := box27658_10_gram40_rightRows.map Grid.ofRows
theorem box27658_10_gram40_right_eq : splitChild? row27658Orientation.signs box27658_10_gram39_left 0 0 0 7 (68964585593736) true = box27658_10_gram40_right := by decide +kernel

theorem box27658_10_gram52_run : box27658_10_gram40_right.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram40_right :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram40_right

def box27658_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram40_right 0 0 1 7 (-92325316922573) false).map Grid.toRows)
def box27658_10_gram52_left : Option (Grid 12) := box27658_10_gram52_leftRows.map Grid.ofRows
theorem box27658_10_gram52_left_eq : splitChild? row27658Orientation.signs box27658_10_gram40_right 0 0 1 7 (-92325316922573) false = box27658_10_gram52_left := by decide +kernel

def box27658_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram40_right 0 0 1 7 (-92325316922573) true).map Grid.toRows)
def box27658_10_gram52_right : Option (Grid 12) := box27658_10_gram52_rightRows.map Grid.ofRows
theorem box27658_10_gram52_right_eq : splitChild? row27658Orientation.signs box27658_10_gram40_right 0 0 1 7 (-92325316922573) true = box27658_10_gram52_right := by decide +kernel

def box27658_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram52_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_10_gram53_run0 : Option (Grid 12) := box27658_10_gram53_run0Rows.map Grid.ofRows
theorem box27658_10_gram53_run0_eq : (box27658_10_gram52_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_10_gram53_run0 := by decide +kernel

theorem box27658_10_gram53_run : box27658_10_gram52_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_10_gram53_run0 :=
  box27658_10_gram53_run0_eq

def box27658_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram53_run0 0 0 0 7 (91244018958479) false).map Grid.toRows)
def box27658_10_gram53_left : Option (Grid 12) := box27658_10_gram53_leftRows.map Grid.ofRows
theorem box27658_10_gram53_left_eq : splitChild? row27658Orientation.signs box27658_10_gram53_run0 0 0 0 7 (91244018958479) false = box27658_10_gram53_left := by decide +kernel

def box27658_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram53_run0 0 0 0 7 (91244018958479) true).map Grid.toRows)
def box27658_10_gram53_right : Option (Grid 12) := box27658_10_gram53_rightRows.map Grid.ofRows
theorem box27658_10_gram53_right_eq : splitChild? row27658Orientation.signs box27658_10_gram53_run0 0 0 0 7 (91244018958479) true = box27658_10_gram53_right := by decide +kernel

theorem box27658_10_gram54_run : box27658_10_gram53_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram53_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram53_left

def box27658_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram53_left 0 0 1 7 (-103645249932293) false).map Grid.toRows)
def box27658_10_gram54_left : Option (Grid 12) := box27658_10_gram54_leftRows.map Grid.ofRows
theorem box27658_10_gram54_left_eq : splitChild? row27658Orientation.signs box27658_10_gram53_left 0 0 1 7 (-103645249932293) false = box27658_10_gram54_left := by decide +kernel

def box27658_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram53_left 0 0 1 7 (-103645249932293) true).map Grid.toRows)
def box27658_10_gram54_right : Option (Grid 12) := box27658_10_gram54_rightRows.map Grid.ofRows
theorem box27658_10_gram54_right_eq : splitChild? row27658Orientation.signs box27658_10_gram53_left 0 0 1 7 (-103645249932293) true = box27658_10_gram54_right := by decide +kernel

def box27658_10_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram52_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_10_gram104_run0 : Option (Grid 12) := box27658_10_gram104_run0Rows.map Grid.ofRows
theorem box27658_10_gram104_run0_eq : (box27658_10_gram52_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_10_gram104_run0 := by decide +kernel

theorem box27658_10_gram104_run : box27658_10_gram52_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_10_gram104_run0 :=
  box27658_10_gram104_run0_eq

def box27658_10_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram104_run0 0 0 0 7 (91244018958479) false).map Grid.toRows)
def box27658_10_gram104_left : Option (Grid 12) := box27658_10_gram104_leftRows.map Grid.ofRows
theorem box27658_10_gram104_left_eq : splitChild? row27658Orientation.signs box27658_10_gram104_run0 0 0 0 7 (91244018958479) false = box27658_10_gram104_left := by decide +kernel

def box27658_10_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram104_run0 0 0 0 7 (91244018958479) true).map Grid.toRows)
def box27658_10_gram104_right : Option (Grid 12) := box27658_10_gram104_rightRows.map Grid.ofRows
theorem box27658_10_gram104_right_eq : splitChild? row27658Orientation.signs box27658_10_gram104_run0 0 0 0 7 (91244018958479) true = box27658_10_gram104_right := by decide +kernel

def box27658_10_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram104_right.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_10_gram114_run0 : Option (Grid 12) := box27658_10_gram114_run0Rows.map Grid.ofRows
theorem box27658_10_gram114_run0_eq : (box27658_10_gram104_right.bind (run row27658Orientation.signs 1 0x8071)) = box27658_10_gram114_run0 := by decide +kernel

theorem box27658_10_gram114_run : box27658_10_gram104_right.bind (run row27658Orientation.signs 1 0x8071) = box27658_10_gram114_run0 :=
  box27658_10_gram114_run0_eq

def box27658_10_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram114_run0 0 0 1 7 (-81005383912853) false).map Grid.toRows)
def box27658_10_gram114_left : Option (Grid 12) := box27658_10_gram114_leftRows.map Grid.ofRows
theorem box27658_10_gram114_left_eq : splitChild? row27658Orientation.signs box27658_10_gram114_run0 0 0 1 7 (-81005383912853) false = box27658_10_gram114_left := by decide +kernel

def box27658_10_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram114_run0 0 0 1 7 (-81005383912853) true).map Grid.toRows)
def box27658_10_gram114_right : Option (Grid 12) := box27658_10_gram114_rightRows.map Grid.ofRows
theorem box27658_10_gram114_right_eq : splitChild? row27658Orientation.signs box27658_10_gram114_run0 0 0 1 7 (-81005383912853) true = box27658_10_gram114_right := by decide +kernel

theorem box27658_10_gram148_run : box27658_10_gram38_right.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram38_right :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram38_right

def box27658_10_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram38_right 0 0 1 7 (-69685450903132) false).map Grid.toRows)
def box27658_10_gram148_left : Option (Grid 12) := box27658_10_gram148_leftRows.map Grid.ofRows
theorem box27658_10_gram148_left_eq : splitChild? row27658Orientation.signs box27658_10_gram38_right 0 0 1 7 (-69685450903132) false = box27658_10_gram148_left := by decide +kernel

def box27658_10_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram38_right 0 0 1 7 (-69685450903132) true).map Grid.toRows)
def box27658_10_gram148_right : Option (Grid 12) := box27658_10_gram148_rightRows.map Grid.ofRows
theorem box27658_10_gram148_right_eq : splitChild? row27658Orientation.signs box27658_10_gram38_right 0 0 1 7 (-69685450903132) true = box27658_10_gram148_right := by decide +kernel

def box27658_10_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram148_left.bind (run row27658Orientation.signs 1 0x8071))).map Grid.toRows)
def box27658_10_gram149_run0 : Option (Grid 12) := box27658_10_gram149_run0Rows.map Grid.ofRows
theorem box27658_10_gram149_run0_eq : (box27658_10_gram148_left.bind (run row27658Orientation.signs 1 0x8071)) = box27658_10_gram149_run0 := by decide +kernel

theorem box27658_10_gram149_run : box27658_10_gram148_left.bind (run row27658Orientation.signs 1 0x8071) = box27658_10_gram149_run0 :=
  box27658_10_gram149_run0_eq

def box27658_10_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram149_run0 0 0 0 7 (157762173589390) false).map Grid.toRows)
def box27658_10_gram149_left : Option (Grid 12) := box27658_10_gram149_leftRows.map Grid.ofRows
theorem box27658_10_gram149_left_eq : splitChild? row27658Orientation.signs box27658_10_gram149_run0 0 0 0 7 (157762173589390) false = box27658_10_gram149_left := by decide +kernel

def box27658_10_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram149_run0 0 0 0 7 (157762173589390) true).map Grid.toRows)
def box27658_10_gram149_right : Option (Grid 12) := box27658_10_gram149_rightRows.map Grid.ofRows
theorem box27658_10_gram149_right_eq : splitChild? row27658Orientation.signs box27658_10_gram149_run0 0 0 0 7 (157762173589390) true = box27658_10_gram149_right := by decide +kernel

theorem box27658_10_gram150_run : box27658_10_gram149_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram149_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram149_left

def box27658_10_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram149_left 0 0 1 7 (-92068179872774) false).map Grid.toRows)
def box27658_10_gram150_left : Option (Grid 12) := box27658_10_gram150_leftRows.map Grid.ofRows
theorem box27658_10_gram150_left_eq : splitChild? row27658Orientation.signs box27658_10_gram149_left 0 0 1 7 (-92068179872774) false = box27658_10_gram150_left := by decide +kernel

def box27658_10_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram149_left 0 0 1 7 (-92068179872774) true).map Grid.toRows)
def box27658_10_gram150_right : Option (Grid 12) := box27658_10_gram150_rightRows.map Grid.ofRows
theorem box27658_10_gram150_right_eq : splitChild? row27658Orientation.signs box27658_10_gram149_left 0 0 1 7 (-92068179872774) true = box27658_10_gram150_right := by decide +kernel

def box27658_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_10_gram150_right.bind (run row27658Orientation.signs 2 0x85415471))).map Grid.toRows)
def box27658_10_gram152_run0 : Option (Grid 12) := box27658_10_gram152_run0Rows.map Grid.ofRows
theorem box27658_10_gram152_run0_eq : (box27658_10_gram150_right.bind (run row27658Orientation.signs 2 0x85415471)) = box27658_10_gram152_run0 := by decide +kernel

theorem box27658_10_gram152_run : box27658_10_gram150_right.bind (run row27658Orientation.signs 2 0x85415471) = box27658_10_gram152_run0 :=
  box27658_10_gram152_run0_eq

def box27658_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram152_run0 0 0 0 7 (135642812956306) false).map Grid.toRows)
def box27658_10_gram152_left : Option (Grid 12) := box27658_10_gram152_leftRows.map Grid.ofRows
theorem box27658_10_gram152_left_eq : splitChild? row27658Orientation.signs box27658_10_gram152_run0 0 0 0 7 (135642812956306) false = box27658_10_gram152_left := by decide +kernel

def box27658_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram152_run0 0 0 0 7 (135642812956306) true).map Grid.toRows)
def box27658_10_gram152_right : Option (Grid 12) := box27658_10_gram152_rightRows.map Grid.ofRows
theorem box27658_10_gram152_right_eq : splitChild? row27658Orientation.signs box27658_10_gram152_run0 0 0 0 7 (135642812956306) true = box27658_10_gram152_right := by decide +kernel

theorem box27658_10_gram153_run : box27658_10_gram152_left.bind (run row27658Orientation.signs 0 0x0) = box27658_10_gram152_left :=
  run_from_zero row27658Orientation.signs 0 box27658_10_gram152_left

def box27658_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram152_left 0 0 1 7 (-80876815387953) false).map Grid.toRows)
def box27658_10_gram153_left : Option (Grid 12) := box27658_10_gram153_leftRows.map Grid.ofRows
theorem box27658_10_gram153_left_eq : splitChild? row27658Orientation.signs box27658_10_gram152_left 0 0 1 7 (-80876815387953) false = box27658_10_gram153_left := by decide +kernel

def box27658_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_10_gram152_left 0 0 1 7 (-80876815387953) true).map Grid.toRows)
def box27658_10_gram153_right : Option (Grid 12) := box27658_10_gram153_rightRows.map Grid.ofRows
theorem box27658_10_gram153_right_eq : splitChild? row27658Orientation.signs box27658_10_gram152_left 0 0 1 7 (-80876815387953) true = box27658_10_gram153_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
