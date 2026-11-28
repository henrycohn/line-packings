module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27688 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27688_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27688Pattern row27688Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box27688_15_start : Option (Grid 12) := box27688_15_startRows.map Grid.ofRows
theorem box27688_15_start_eq : (some (angleStart row27688Pattern row27688Cuts (209329421742506, 209698857649439))) = box27688_15_start := by decide +kernel

def box27688_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_start.bind (run row27688Orientation.signs 15 0x3210b27676b22130321073a896b7a4b792b7b397b27676b2548143902130))).map Grid.toRows)
def box27688_15_gram0_run0 : Option (Grid 12) := box27688_15_gram0_run0Rows.map Grid.ofRows
theorem box27688_15_gram0_run0_eq : (box27688_15_start.bind (run row27688Orientation.signs 15 0x3210b27676b22130321073a896b7a4b792b7b397b27676b2548143902130)) = box27688_15_gram0_run0 := by decide +kernel

theorem box27688_15_gram0_run : box27688_15_start.bind (run row27688Orientation.signs 15 0x3210b27676b22130321073a896b7a4b792b7b397b27676b2548143902130) = box27688_15_gram0_run0 :=
  box27688_15_gram0_run0_eq

def box27688_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram0_run0 0 0 1 7 (-115344141586572) false).map Grid.toRows)
def box27688_15_gram0_left : Option (Grid 12) := box27688_15_gram0_leftRows.map Grid.ofRows
theorem box27688_15_gram0_left_eq : splitChild? row27688Orientation.signs box27688_15_gram0_run0 0 0 1 7 (-115344141586572) false = box27688_15_gram0_left := by decide +kernel

def box27688_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram0_run0 0 0 1 7 (-115344141586572) true).map Grid.toRows)
def box27688_15_gram0_right : Option (Grid 12) := box27688_15_gram0_rightRows.map Grid.ofRows
theorem box27688_15_gram0_right_eq : splitChild? row27688Orientation.signs box27688_15_gram0_run0 0 0 1 7 (-115344141586572) true = box27688_15_gram0_right := by decide +kernel

theorem box27688_15_gram16_run : box27688_15_gram0_right.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram0_right :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram0_right

def box27688_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram0_right 0 0 3 7 (104701788894059) false).map Grid.toRows)
def box27688_15_gram16_left : Option (Grid 12) := box27688_15_gram16_leftRows.map Grid.ofRows
theorem box27688_15_gram16_left_eq : splitChild? row27688Orientation.signs box27688_15_gram0_right 0 0 3 7 (104701788894059) false = box27688_15_gram16_left := by decide +kernel

def box27688_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram0_right 0 0 3 7 (104701788894059) true).map Grid.toRows)
def box27688_15_gram16_right : Option (Grid 12) := box27688_15_gram16_rightRows.map Grid.ofRows
theorem box27688_15_gram16_right_eq : splitChild? row27688Orientation.signs box27688_15_gram0_right 0 0 3 7 (104701788894059) true = box27688_15_gram16_right := by decide +kernel

theorem box27688_15_gram17_run : box27688_15_gram16_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram16_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram16_left

def box27688_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram16_left 0 0 1 7 (-72610256770087) false).map Grid.toRows)
def box27688_15_gram17_left : Option (Grid 12) := box27688_15_gram17_leftRows.map Grid.ofRows
theorem box27688_15_gram17_left_eq : splitChild? row27688Orientation.signs box27688_15_gram16_left 0 0 1 7 (-72610256770087) false = box27688_15_gram17_left := by decide +kernel

def box27688_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram16_left 0 0 1 7 (-72610256770087) true).map Grid.toRows)
def box27688_15_gram17_right : Option (Grid 12) := box27688_15_gram17_rightRows.map Grid.ofRows
theorem box27688_15_gram17_right_eq : splitChild? row27688Orientation.signs box27688_15_gram16_left 0 0 1 7 (-72610256770087) true = box27688_15_gram17_right := by decide +kernel

theorem box27688_15_gram18_run : box27688_15_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram17_left

def box27688_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram17_left 0 0 3 7 (67289080423830) false).map Grid.toRows)
def box27688_15_gram18_left : Option (Grid 12) := box27688_15_gram18_leftRows.map Grid.ofRows
theorem box27688_15_gram18_left_eq : splitChild? row27688Orientation.signs box27688_15_gram17_left 0 0 3 7 (67289080423830) false = box27688_15_gram18_left := by decide +kernel

def box27688_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram17_left 0 0 3 7 (67289080423830) true).map Grid.toRows)
def box27688_15_gram18_right : Option (Grid 12) := box27688_15_gram18_rightRows.map Grid.ofRows
theorem box27688_15_gram18_right_eq : splitChild? row27688Orientation.signs box27688_15_gram17_left 0 0 3 7 (67289080423830) true = box27688_15_gram18_right := by decide +kernel

theorem box27688_15_gram19_run : box27688_15_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram18_left

def box27688_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram18_left 0 0 1 7 (-93977199178330) false).map Grid.toRows)
def box27688_15_gram19_left : Option (Grid 12) := box27688_15_gram19_leftRows.map Grid.ofRows
theorem box27688_15_gram19_left_eq : splitChild? row27688Orientation.signs box27688_15_gram18_left 0 0 1 7 (-93977199178330) false = box27688_15_gram19_left := by decide +kernel

def box27688_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram18_left 0 0 1 7 (-93977199178330) true).map Grid.toRows)
def box27688_15_gram19_right : Option (Grid 12) := box27688_15_gram19_rightRows.map Grid.ofRows
theorem box27688_15_gram19_right_eq : splitChild? row27688Orientation.signs box27688_15_gram18_left 0 0 1 7 (-93977199178330) true = box27688_15_gram19_right := by decide +kernel

def box27688_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram19_left.bind (run row27688Orientation.signs 1 0x8271))).map Grid.toRows)
def box27688_15_gram20_run0 : Option (Grid 12) := box27688_15_gram20_run0Rows.map Grid.ofRows
theorem box27688_15_gram20_run0_eq : (box27688_15_gram19_left.bind (run row27688Orientation.signs 1 0x8271)) = box27688_15_gram20_run0 := by decide +kernel

theorem box27688_15_gram20_run : box27688_15_gram19_left.bind (run row27688Orientation.signs 1 0x8271) = box27688_15_gram20_run0 :=
  box27688_15_gram20_run0_eq

def box27688_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram20_run0 0 0 3 7 (48582726188716) false).map Grid.toRows)
def box27688_15_gram20_left : Option (Grid 12) := box27688_15_gram20_leftRows.map Grid.ofRows
theorem box27688_15_gram20_left_eq : splitChild? row27688Orientation.signs box27688_15_gram20_run0 0 0 3 7 (48582726188716) false = box27688_15_gram20_left := by decide +kernel

def box27688_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram20_run0 0 0 3 7 (48582726188716) true).map Grid.toRows)
def box27688_15_gram20_right : Option (Grid 12) := box27688_15_gram20_rightRows.map Grid.ofRows
theorem box27688_15_gram20_right_eq : splitChild? row27688Orientation.signs box27688_15_gram20_run0 0 0 3 7 (48582726188716) true = box27688_15_gram20_right := by decide +kernel

theorem box27688_15_gram51_run : box27688_15_gram19_right.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram19_right :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram19_right

def box27688_15_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram19_right 0 0 3 7 (48582726188716) false).map Grid.toRows)
def box27688_15_gram51_left : Option (Grid 12) := box27688_15_gram51_leftRows.map Grid.ofRows
theorem box27688_15_gram51_left_eq : splitChild? row27688Orientation.signs box27688_15_gram19_right 0 0 3 7 (48582726188716) false = box27688_15_gram51_left := by decide +kernel

def box27688_15_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram19_right 0 0 3 7 (48582726188716) true).map Grid.toRows)
def box27688_15_gram51_right : Option (Grid 12) := box27688_15_gram51_rightRows.map Grid.ofRows
theorem box27688_15_gram51_right_eq : splitChild? row27688Orientation.signs box27688_15_gram19_right 0 0 3 7 (48582726188716) true = box27688_15_gram51_right := by decide +kernel

def box27688_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram51_left.bind (run row27688Orientation.signs 1 0xa387))).map Grid.toRows)
def box27688_15_gram52_run0 : Option (Grid 12) := box27688_15_gram52_run0Rows.map Grid.ofRows
theorem box27688_15_gram52_run0_eq : (box27688_15_gram51_left.bind (run row27688Orientation.signs 1 0xa387)) = box27688_15_gram52_run0 := by decide +kernel

theorem box27688_15_gram52_run : box27688_15_gram51_left.bind (run row27688Orientation.signs 1 0xa387) = box27688_15_gram52_run0 :=
  box27688_15_gram52_run0_eq

def box27688_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram52_run0 0 0 1 7 (-83293727974209) false).map Grid.toRows)
def box27688_15_gram52_left : Option (Grid 12) := box27688_15_gram52_leftRows.map Grid.ofRows
theorem box27688_15_gram52_left_eq : splitChild? row27688Orientation.signs box27688_15_gram52_run0 0 0 1 7 (-83293727974209) false = box27688_15_gram52_left := by decide +kernel

def box27688_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram52_run0 0 0 1 7 (-83293727974209) true).map Grid.toRows)
def box27688_15_gram52_right : Option (Grid 12) := box27688_15_gram52_rightRows.map Grid.ofRows
theorem box27688_15_gram52_right_eq : splitChild? row27688Orientation.signs box27688_15_gram52_run0 0 0 1 7 (-83293727974209) true = box27688_15_gram52_right := by decide +kernel

def box27688_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram52_right.bind (run row27688Orientation.signs 3 0x43a7a471a187))).map Grid.toRows)
def box27688_15_gram66_run0 : Option (Grid 12) := box27688_15_gram66_run0Rows.map Grid.ofRows
theorem box27688_15_gram66_run0_eq : (box27688_15_gram52_right.bind (run row27688Orientation.signs 3 0x43a7a471a187)) = box27688_15_gram66_run0 := by decide +kernel

theorem box27688_15_gram66_run : box27688_15_gram52_right.bind (run row27688Orientation.signs 3 0x43a7a471a187) = box27688_15_gram66_run0 :=
  box27688_15_gram66_run0_eq

def box27688_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram66_run0 0 0 3 7 (39229549071159) false).map Grid.toRows)
def box27688_15_gram66_left : Option (Grid 12) := box27688_15_gram66_leftRows.map Grid.ofRows
theorem box27688_15_gram66_left_eq : splitChild? row27688Orientation.signs box27688_15_gram66_run0 0 0 3 7 (39229549071159) false = box27688_15_gram66_left := by decide +kernel

def box27688_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram66_run0 0 0 3 7 (39229549071159) true).map Grid.toRows)
def box27688_15_gram66_right : Option (Grid 12) := box27688_15_gram66_rightRows.map Grid.ofRows
theorem box27688_15_gram66_right_eq : splitChild? row27688Orientation.signs box27688_15_gram66_run0 0 0 3 7 (39229549071159) true = box27688_15_gram66_right := by decide +kernel

def box27688_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram51_right.bind (run row27688Orientation.signs 7 0x43a7a471a387a187a08781737031))).map Grid.toRows)
def box27688_15_gram81_run0 : Option (Grid 12) := box27688_15_gram81_run0Rows.map Grid.ofRows
theorem box27688_15_gram81_run0_eq : (box27688_15_gram51_right.bind (run row27688Orientation.signs 7 0x43a7a471a387a187a08781737031)) = box27688_15_gram81_run0 := by decide +kernel

theorem box27688_15_gram81_run : box27688_15_gram51_right.bind (run row27688Orientation.signs 7 0x43a7a471a387a187a08781737031) = box27688_15_gram81_run0 :=
  box27688_15_gram81_run0_eq

def box27688_15_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram81_run0 0 0 1 7 (-83293727974209) false).map Grid.toRows)
def box27688_15_gram81_left : Option (Grid 12) := box27688_15_gram81_leftRows.map Grid.ofRows
theorem box27688_15_gram81_left_eq : splitChild? row27688Orientation.signs box27688_15_gram81_run0 0 0 1 7 (-83293727974209) false = box27688_15_gram81_left := by decide +kernel

def box27688_15_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram81_run0 0 0 1 7 (-83293727974209) true).map Grid.toRows)
def box27688_15_gram81_right : Option (Grid 12) := box27688_15_gram81_rightRows.map Grid.ofRows
theorem box27688_15_gram81_right_eq : splitChild? row27688Orientation.signs box27688_15_gram81_run0 0 0 1 7 (-83293727974209) true = box27688_15_gram81_right := by decide +kernel

def box27688_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram17_right.bind (run row27688Orientation.signs 2 0xa1877541))).map Grid.toRows)
def box27688_15_gram107_run0 : Option (Grid 12) := box27688_15_gram107_run0Rows.map Grid.ofRows
theorem box27688_15_gram107_run0_eq : (box27688_15_gram17_right.bind (run row27688Orientation.signs 2 0xa1877541)) = box27688_15_gram107_run0 := by decide +kernel

theorem box27688_15_gram107_run : box27688_15_gram17_right.bind (run row27688Orientation.signs 2 0xa1877541) = box27688_15_gram107_run0 :=
  box27688_15_gram107_run0_eq

def box27688_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram107_run0 0 0 3 7 (67289080423830) false).map Grid.toRows)
def box27688_15_gram107_left : Option (Grid 12) := box27688_15_gram107_leftRows.map Grid.ofRows
theorem box27688_15_gram107_left_eq : splitChild? row27688Orientation.signs box27688_15_gram107_run0 0 0 3 7 (67289080423830) false = box27688_15_gram107_left := by decide +kernel

def box27688_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram107_run0 0 0 3 7 (67289080423830) true).map Grid.toRows)
def box27688_15_gram107_right : Option (Grid 12) := box27688_15_gram107_rightRows.map Grid.ofRows
theorem box27688_15_gram107_right_eq : splitChild? row27688Orientation.signs box27688_15_gram107_run0 0 0 3 7 (67289080423830) true = box27688_15_gram107_right := by decide +kernel

theorem box27688_15_gram108_run : box27688_15_gram107_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram107_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram107_left

def box27688_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram107_left 0 0 1 7 (-51243314361845) false).map Grid.toRows)
def box27688_15_gram108_left : Option (Grid 12) := box27688_15_gram108_leftRows.map Grid.ofRows
theorem box27688_15_gram108_left_eq : splitChild? row27688Orientation.signs box27688_15_gram107_left 0 0 1 7 (-51243314361845) false = box27688_15_gram108_left := by decide +kernel

def box27688_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram107_left 0 0 1 7 (-51243314361845) true).map Grid.toRows)
def box27688_15_gram108_right : Option (Grid 12) := box27688_15_gram108_rightRows.map Grid.ofRows
theorem box27688_15_gram108_right_eq : splitChild? row27688Orientation.signs box27688_15_gram107_left 0 0 1 7 (-51243314361845) true = box27688_15_gram108_right := by decide +kernel

theorem box27688_15_gram109_run : box27688_15_gram108_left.bind (run row27688Orientation.signs 0 0x0) = box27688_15_gram108_left :=
  run_from_zero row27688Orientation.signs 0 box27688_15_gram108_left

def box27688_15_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram108_left 0 0 3 7 (48582726188716) false).map Grid.toRows)
def box27688_15_gram109_left : Option (Grid 12) := box27688_15_gram109_leftRows.map Grid.ofRows
theorem box27688_15_gram109_left_eq : splitChild? row27688Orientation.signs box27688_15_gram108_left 0 0 3 7 (48582726188716) false = box27688_15_gram109_left := by decide +kernel

def box27688_15_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram108_left 0 0 3 7 (48582726188716) true).map Grid.toRows)
def box27688_15_gram109_right : Option (Grid 12) := box27688_15_gram109_rightRows.map Grid.ofRows
theorem box27688_15_gram109_right_eq : splitChild? row27688Orientation.signs box27688_15_gram108_left 0 0 3 7 (48582726188716) true = box27688_15_gram109_right := by decide +kernel

def box27688_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_15_gram109_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187))).map Grid.toRows)
def box27688_15_gram110_run0 : Option (Grid 12) := box27688_15_gram110_run0Rows.map Grid.ofRows
theorem box27688_15_gram110_run0_eq : (box27688_15_gram109_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187)) = box27688_15_gram110_run0 := by decide +kernel

theorem box27688_15_gram110_run : box27688_15_gram109_left.bind (run row27688Orientation.signs 4 0x43a7a471a387a187) = box27688_15_gram110_run0 :=
  box27688_15_gram110_run0_eq

def box27688_15_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram110_run0 0 0 1 7 (-61926785565966) false).map Grid.toRows)
def box27688_15_gram110_left : Option (Grid 12) := box27688_15_gram110_leftRows.map Grid.ofRows
theorem box27688_15_gram110_left_eq : splitChild? row27688Orientation.signs box27688_15_gram110_run0 0 0 1 7 (-61926785565966) false = box27688_15_gram110_left := by decide +kernel

def box27688_15_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_15_gram110_run0 0 0 1 7 (-61926785565966) true).map Grid.toRows)
def box27688_15_gram110_right : Option (Grid 12) := box27688_15_gram110_rightRows.map Grid.ofRows
theorem box27688_15_gram110_right_eq : splitChild? row27688Orientation.signs box27688_15_gram110_run0 0 0 1 7 (-61926785565966) true = box27688_15_gram110_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
