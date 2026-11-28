module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (195507329128337, 195937194194333)))).map Grid.toRows)
def box17503_3_start : Option (Grid 11) := box17503_3_startRows.map Grid.ofRows
theorem box17503_3_start_eq : (some (angleStart row17503Pattern row17503Cuts (195507329128337, 195937194194333))) = box17503_3_start := by decide +kernel

def box17503_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_3_gram0_run0 : Option (Grid 11) := box17503_3_gram0_run0Rows.map Grid.ofRows
theorem box17503_3_gram0_run0_eq : (box17503_3_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130)) = box17503_3_gram0_run0 := by decide +kernel

def box17503_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210))).map Grid.toRows)
def box17503_3_gram0_run8 : Option (Grid 11) := box17503_3_gram0_run8Rows.map Grid.ofRows
theorem box17503_3_gram0_run8_eq : (box17503_3_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210)) = box17503_3_gram0_run8 := by decide +kernel

theorem box17503_3_gram0_run : box17503_3_start.bind (run row17503Orientation.signs 13 0x6120213032102130321021303210213032102130321040312130) = box17503_3_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6120213032102130321021303210213032102130321040312130 box17503_3_gram0_run0_eq (box17503_3_gram0_run8_eq)

def box17503_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram0_run8 0 0 1 10 (93026894887998) false).map Grid.toRows)
def box17503_3_gram0_left : Option (Grid 11) := box17503_3_gram0_leftRows.map Grid.ofRows
theorem box17503_3_gram0_left_eq : splitChild? row17503Orientation.signs box17503_3_gram0_run8 0 0 1 10 (93026894887998) false = box17503_3_gram0_left := by decide +kernel

def box17503_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram0_run8 0 0 1 10 (93026894887998) true).map Grid.toRows)
def box17503_3_gram0_right : Option (Grid 11) := box17503_3_gram0_rightRows.map Grid.ofRows
theorem box17503_3_gram0_right_eq : splitChild? row17503Orientation.signs box17503_3_gram0_run8 0 0 1 10 (93026894887998) true = box17503_3_gram0_right := by decide +kernel

theorem box17503_3_gram1_run : box17503_3_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram0_left

def box17503_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram0_left 0 0 8 10 (-93026894887999) false).map Grid.toRows)
def box17503_3_gram1_left : Option (Grid 11) := box17503_3_gram1_leftRows.map Grid.ofRows
theorem box17503_3_gram1_left_eq : splitChild? row17503Orientation.signs box17503_3_gram0_left 0 0 8 10 (-93026894887999) false = box17503_3_gram1_left := by decide +kernel

def box17503_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram0_left 0 0 8 10 (-93026894887999) true).map Grid.toRows)
def box17503_3_gram1_right : Option (Grid 11) := box17503_3_gram1_rightRows.map Grid.ofRows
theorem box17503_3_gram1_right_eq : splitChild? row17503Orientation.signs box17503_3_gram0_left 0 0 8 10 (-93026894887999) true = box17503_3_gram1_right := by decide +kernel

def box17503_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_3_gram2_run0 : Option (Grid 11) := box17503_3_gram2_run0Rows.map Grid.ofRows
theorem box17503_3_gram2_run0_eq : (box17503_3_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_3_gram2_run0 := by decide +kernel

theorem box17503_3_gram2_run : box17503_3_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_3_gram2_run0 :=
  box17503_3_gram2_run0_eq

def box17503_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram2_run0 0 0 1 8 (96362820814061) false).map Grid.toRows)
def box17503_3_gram2_left : Option (Grid 11) := box17503_3_gram2_leftRows.map Grid.ofRows
theorem box17503_3_gram2_left_eq : splitChild? row17503Orientation.signs box17503_3_gram2_run0 0 0 1 8 (96362820814061) false = box17503_3_gram2_left := by decide +kernel

def box17503_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram2_run0 0 0 1 8 (96362820814061) true).map Grid.toRows)
def box17503_3_gram2_right : Option (Grid 11) := box17503_3_gram2_rightRows.map Grid.ofRows
theorem box17503_3_gram2_right_eq : splitChild? row17503Orientation.signs box17503_3_gram2_run0 0 0 1 8 (96362820814061) true = box17503_3_gram2_right := by decide +kernel

theorem box17503_3_gram24_run : box17503_3_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram2_right

def box17503_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram2_right 0 0 1 10 (41571745234831) false).map Grid.toRows)
def box17503_3_gram24_left : Option (Grid 11) := box17503_3_gram24_leftRows.map Grid.ofRows
theorem box17503_3_gram24_left_eq : splitChild? row17503Orientation.signs box17503_3_gram2_right 0 0 1 10 (41571745234831) false = box17503_3_gram24_left := by decide +kernel

def box17503_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram2_right 0 0 1 10 (41571745234831) true).map Grid.toRows)
def box17503_3_gram24_right : Option (Grid 11) := box17503_3_gram24_rightRows.map Grid.ofRows
theorem box17503_3_gram24_right_eq : splitChild? row17503Orientation.signs box17503_3_gram2_right 0 0 1 10 (41571745234831) true = box17503_3_gram24_right := by decide +kernel

theorem box17503_3_gram25_run : box17503_3_gram24_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram24_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram24_left

def box17503_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram24_left 0 0 8 10 (-144482044541166) false).map Grid.toRows)
def box17503_3_gram25_left : Option (Grid 11) := box17503_3_gram25_leftRows.map Grid.ofRows
theorem box17503_3_gram25_left_eq : splitChild? row17503Orientation.signs box17503_3_gram24_left 0 0 8 10 (-144482044541166) false = box17503_3_gram25_left := by decide +kernel

def box17503_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram24_left 0 0 8 10 (-144482044541166) true).map Grid.toRows)
def box17503_3_gram25_right : Option (Grid 11) := box17503_3_gram25_rightRows.map Grid.ofRows
theorem box17503_3_gram25_right_eq : splitChild? row17503Orientation.signs box17503_3_gram24_left 0 0 8 10 (-144482044541166) true = box17503_3_gram25_right := by decide +kernel

theorem box17503_3_gram78_run : box17503_3_gram24_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram24_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram24_right

def box17503_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram24_right 0 0 8 10 (-144482044541166) false).map Grid.toRows)
def box17503_3_gram78_left : Option (Grid 11) := box17503_3_gram78_leftRows.map Grid.ofRows
theorem box17503_3_gram78_left_eq : splitChild? row17503Orientation.signs box17503_3_gram24_right 0 0 8 10 (-144482044541166) false = box17503_3_gram78_left := by decide +kernel

def box17503_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram24_right 0 0 8 10 (-144482044541166) true).map Grid.toRows)
def box17503_3_gram78_right : Option (Grid 11) := box17503_3_gram78_rightRows.map Grid.ofRows
theorem box17503_3_gram78_right_eq : splitChild? row17503Orientation.signs box17503_3_gram24_right 0 0 8 10 (-144482044541166) true = box17503_3_gram78_right := by decide +kernel

def box17503_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram78_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5))).map Grid.toRows)
def box17503_3_gram79_run0 : Option (Grid 11) := box17503_3_gram79_run0Rows.map Grid.ofRows
theorem box17503_3_gram79_run0_eq : (box17503_3_gram78_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5)) = box17503_3_gram79_run0 := by decide +kernel

def box17503_3_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram79_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_3_gram79_run8 : Option (Grid 11) := box17503_3_gram79_run8Rows.map Grid.ofRows
theorem box17503_3_gram79_run8_eq : (box17503_3_gram79_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_3_gram79_run8 := by decide +kernel

theorem box17503_3_gram79_run : box17503_3_gram78_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5) = box17503_3_gram79_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28584a5 box17503_3_gram79_run0_eq (box17503_3_gram79_run8_eq)

def box17503_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram79_run8 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram79_left : Option (Grid 11) := box17503_3_gram79_leftRows.map Grid.ofRows
theorem box17503_3_gram79_left_eq : splitChild? row17503Orientation.signs box17503_3_gram79_run8 0 0 1 8 (146150007504197) false = box17503_3_gram79_left := by decide +kernel

def box17503_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram79_run8 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram79_right : Option (Grid 11) := box17503_3_gram79_rightRows.map Grid.ofRows
theorem box17503_3_gram79_right_eq : splitChild? row17503Orientation.signs box17503_3_gram79_run8 0 0 1 8 (146150007504197) true = box17503_3_gram79_right := by decide +kernel

theorem box17503_3_gram152_run : box17503_3_gram78_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram78_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram78_right

def box17503_3_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram78_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram152_left : Option (Grid 11) := box17503_3_gram152_leftRows.map Grid.ofRows
theorem box17503_3_gram152_left_eq : splitChild? row17503Orientation.signs box17503_3_gram78_right 0 0 1 8 (146150007504197) false = box17503_3_gram152_left := by decide +kernel

def box17503_3_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram78_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram152_right : Option (Grid 11) := box17503_3_gram152_rightRows.map Grid.ofRows
theorem box17503_3_gram152_right_eq : splitChild? row17503Orientation.signs box17503_3_gram78_right 0 0 1 8 (146150007504197) true = box17503_3_gram152_right := by decide +kernel

def box17503_3_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram152_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_3_gram170_run0 : Option (Grid 11) := box17503_3_gram170_run0Rows.map Grid.ofRows
theorem box17503_3_gram170_run0_eq : (box17503_3_gram152_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram170_run0 := by decide +kernel

theorem box17503_3_gram170_run : box17503_3_gram152_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram170_run0 :=
  box17503_3_gram170_run0_eq

def box17503_3_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram170_run0 0 0 1 10 (67299320061414) false).map Grid.toRows)
def box17503_3_gram170_left : Option (Grid 11) := box17503_3_gram170_leftRows.map Grid.ofRows
theorem box17503_3_gram170_left_eq : splitChild? row17503Orientation.signs box17503_3_gram170_run0 0 0 1 10 (67299320061414) false = box17503_3_gram170_left := by decide +kernel

def box17503_3_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram170_run0 0 0 1 10 (67299320061414) true).map Grid.toRows)
def box17503_3_gram170_right : Option (Grid 11) := box17503_3_gram170_rightRows.map Grid.ofRows
theorem box17503_3_gram170_right_eq : splitChild? row17503Orientation.signs box17503_3_gram170_run0 0 0 1 10 (67299320061414) true = box17503_3_gram170_right := by decide +kernel

def box17503_3_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_3_gram292_run0 : Option (Grid 11) := box17503_3_gram292_run0Rows.map Grid.ofRows
theorem box17503_3_gram292_run0_eq : (box17503_3_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_3_gram292_run0 := by decide +kernel

theorem box17503_3_gram292_run : box17503_3_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_3_gram292_run0 :=
  box17503_3_gram292_run0_eq

def box17503_3_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram292_run0 0 0 8 10 (-93026894887999) false).map Grid.toRows)
def box17503_3_gram292_left : Option (Grid 11) := box17503_3_gram292_leftRows.map Grid.ofRows
theorem box17503_3_gram292_left_eq : splitChild? row17503Orientation.signs box17503_3_gram292_run0 0 0 8 10 (-93026894887999) false = box17503_3_gram292_left := by decide +kernel

def box17503_3_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram292_run0 0 0 8 10 (-93026894887999) true).map Grid.toRows)
def box17503_3_gram292_right : Option (Grid 11) := box17503_3_gram292_rightRows.map Grid.ofRows
theorem box17503_3_gram292_right_eq : splitChild? row17503Orientation.signs box17503_3_gram292_run0 0 0 8 10 (-93026894887999) true = box17503_3_gram292_right := by decide +kernel

def box17503_3_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram292_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_3_gram293_run0 : Option (Grid 11) := box17503_3_gram293_run0Rows.map Grid.ofRows
theorem box17503_3_gram293_run0_eq : (box17503_3_gram292_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_3_gram293_run0 := by decide +kernel

theorem box17503_3_gram293_run : box17503_3_gram292_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_3_gram293_run0 :=
  box17503_3_gram293_run0_eq

def box17503_3_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram293_run0 0 0 1 8 (96362820814061) false).map Grid.toRows)
def box17503_3_gram293_left : Option (Grid 11) := box17503_3_gram293_leftRows.map Grid.ofRows
theorem box17503_3_gram293_left_eq : splitChild? row17503Orientation.signs box17503_3_gram293_run0 0 0 1 8 (96362820814061) false = box17503_3_gram293_left := by decide +kernel

def box17503_3_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram293_run0 0 0 1 8 (96362820814061) true).map Grid.toRows)
def box17503_3_gram293_right : Option (Grid 11) := box17503_3_gram293_rightRows.map Grid.ofRows
theorem box17503_3_gram293_right_eq : splitChild? row17503Orientation.signs box17503_3_gram293_run0 0 0 1 8 (96362820814061) true = box17503_3_gram293_right := by decide +kernel

def box17503_3_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram293_left.bind (run row17503Orientation.signs 1 0x8731))).map Grid.toRows)
def box17503_3_gram294_run0 : Option (Grid 11) := box17503_3_gram294_run0Rows.map Grid.ofRows
theorem box17503_3_gram294_run0_eq : (box17503_3_gram293_left.bind (run row17503Orientation.signs 1 0x8731)) = box17503_3_gram294_run0 := by decide +kernel

theorem box17503_3_gram294_run : box17503_3_gram293_left.bind (run row17503Orientation.signs 1 0x8731) = box17503_3_gram294_run0 :=
  box17503_3_gram294_run0_eq

def box17503_3_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram294_run0 0 0 1 10 (144482044541165) false).map Grid.toRows)
def box17503_3_gram294_left : Option (Grid 11) := box17503_3_gram294_leftRows.map Grid.ofRows
theorem box17503_3_gram294_left_eq : splitChild? row17503Orientation.signs box17503_3_gram294_run0 0 0 1 10 (144482044541165) false = box17503_3_gram294_left := by decide +kernel

def box17503_3_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram294_run0 0 0 1 10 (144482044541165) true).map Grid.toRows)
def box17503_3_gram294_right : Option (Grid 11) := box17503_3_gram294_rightRows.map Grid.ofRows
theorem box17503_3_gram294_right_eq : splitChild? row17503Orientation.signs box17503_3_gram294_run0 0 0 1 10 (144482044541165) true = box17503_3_gram294_right := by decide +kernel

def box17503_3_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram294_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_3_gram342_run0 : Option (Grid 11) := box17503_3_gram342_run0Rows.map Grid.ofRows
theorem box17503_3_gram342_run0_eq : (box17503_3_gram294_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram342_run0 := by decide +kernel

theorem box17503_3_gram342_run : box17503_3_gram294_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram342_run0 :=
  box17503_3_gram342_run0_eq

def box17503_3_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram342_run0 0 0 8 10 (-144482044541166) false).map Grid.toRows)
def box17503_3_gram342_left : Option (Grid 11) := box17503_3_gram342_leftRows.map Grid.ofRows
theorem box17503_3_gram342_left_eq : splitChild? row17503Orientation.signs box17503_3_gram342_run0 0 0 8 10 (-144482044541166) false = box17503_3_gram342_left := by decide +kernel

def box17503_3_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram342_run0 0 0 8 10 (-144482044541166) true).map Grid.toRows)
def box17503_3_gram342_right : Option (Grid 11) := box17503_3_gram342_rightRows.map Grid.ofRows
theorem box17503_3_gram342_right_eq : splitChild? row17503Orientation.signs box17503_3_gram342_run0 0 0 8 10 (-144482044541166) true = box17503_3_gram342_right := by decide +kernel

theorem box17503_3_gram403_run : box17503_3_gram293_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram293_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram293_right

def box17503_3_gram403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram293_right 0 0 1 10 (144482044541165) false).map Grid.toRows)
def box17503_3_gram403_left : Option (Grid 11) := box17503_3_gram403_leftRows.map Grid.ofRows
theorem box17503_3_gram403_left_eq : splitChild? row17503Orientation.signs box17503_3_gram293_right 0 0 1 10 (144482044541165) false = box17503_3_gram403_left := by decide +kernel

def box17503_3_gram403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram293_right 0 0 1 10 (144482044541165) true).map Grid.toRows)
def box17503_3_gram403_right : Option (Grid 11) := box17503_3_gram403_rightRows.map Grid.ofRows
theorem box17503_3_gram403_right_eq : splitChild? row17503Orientation.signs box17503_3_gram293_right 0 0 1 10 (144482044541165) true = box17503_3_gram403_right := by decide +kernel

theorem box17503_3_gram404_run : box17503_3_gram403_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram403_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram403_left

def box17503_3_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram403_left 0 0 8 10 (-144482044541166) false).map Grid.toRows)
def box17503_3_gram404_left : Option (Grid 11) := box17503_3_gram404_leftRows.map Grid.ofRows
theorem box17503_3_gram404_left_eq : splitChild? row17503Orientation.signs box17503_3_gram403_left 0 0 8 10 (-144482044541166) false = box17503_3_gram404_left := by decide +kernel

def box17503_3_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram403_left 0 0 8 10 (-144482044541166) true).map Grid.toRows)
def box17503_3_gram404_right : Option (Grid 11) := box17503_3_gram404_rightRows.map Grid.ofRows
theorem box17503_3_gram404_right_eq : splitChild? row17503Orientation.signs box17503_3_gram403_left 0 0 8 10 (-144482044541166) true = box17503_3_gram404_right := by decide +kernel

theorem box17503_3_gram446_run : box17503_3_gram404_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram404_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram404_right

def box17503_3_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram404_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram446_left : Option (Grid 11) := box17503_3_gram446_leftRows.map Grid.ofRows
theorem box17503_3_gram446_left_eq : splitChild? row17503Orientation.signs box17503_3_gram404_right 0 0 1 8 (146150007504197) false = box17503_3_gram446_left := by decide +kernel

def box17503_3_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram404_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram446_right : Option (Grid 11) := box17503_3_gram446_rightRows.map Grid.ofRows
theorem box17503_3_gram446_right_eq : splitChild? row17503Orientation.signs box17503_3_gram404_right 0 0 1 8 (146150007504197) true = box17503_3_gram446_right := by decide +kernel

theorem box17503_3_gram447_run : box17503_3_gram446_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram446_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram446_left

def box17503_3_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram446_left 0 0 1 10 (118754469714581) false).map Grid.toRows)
def box17503_3_gram447_left : Option (Grid 11) := box17503_3_gram447_leftRows.map Grid.ofRows
theorem box17503_3_gram447_left_eq : splitChild? row17503Orientation.signs box17503_3_gram446_left 0 0 1 10 (118754469714581) false = box17503_3_gram447_left := by decide +kernel

def box17503_3_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram446_left 0 0 1 10 (118754469714581) true).map Grid.toRows)
def box17503_3_gram447_right : Option (Grid 11) := box17503_3_gram447_rightRows.map Grid.ofRows
theorem box17503_3_gram447_right_eq : splitChild? row17503Orientation.signs box17503_3_gram446_left 0 0 1 10 (118754469714581) true = box17503_3_gram447_right := by decide +kernel

def box17503_3_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram446_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_3_gram512_run0 : Option (Grid 11) := box17503_3_gram512_run0Rows.map Grid.ofRows
theorem box17503_3_gram512_run0_eq : (box17503_3_gram446_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram512_run0 := by decide +kernel

theorem box17503_3_gram512_run : box17503_3_gram446_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram512_run0 :=
  box17503_3_gram512_run0_eq

def box17503_3_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram512_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
def box17503_3_gram512_left : Option (Grid 11) := box17503_3_gram512_leftRows.map Grid.ofRows
theorem box17503_3_gram512_left_eq : splitChild? row17503Orientation.signs box17503_3_gram512_run0 0 0 1 10 (118754469714581) false = box17503_3_gram512_left := by decide +kernel

def box17503_3_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram512_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
def box17503_3_gram512_right : Option (Grid 11) := box17503_3_gram512_rightRows.map Grid.ofRows
theorem box17503_3_gram512_right_eq : splitChild? row17503Orientation.signs box17503_3_gram512_run0 0 0 1 10 (118754469714581) true = box17503_3_gram512_right := by decide +kernel

def box17503_3_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram512_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_3_gram513_run0 : Option (Grid 11) := box17503_3_gram513_run0Rows.map Grid.ofRows
theorem box17503_3_gram513_run0_eq : (box17503_3_gram512_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_3_gram513_run0 := by decide +kernel

theorem box17503_3_gram513_run : box17503_3_gram512_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_3_gram513_run0 :=
  box17503_3_gram513_run0_eq

def box17503_3_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram513_run0 0 0 8 10 (-118754469714583) false).map Grid.toRows)
def box17503_3_gram513_left : Option (Grid 11) := box17503_3_gram513_leftRows.map Grid.ofRows
theorem box17503_3_gram513_left_eq : splitChild? row17503Orientation.signs box17503_3_gram513_run0 0 0 8 10 (-118754469714583) false = box17503_3_gram513_left := by decide +kernel

def box17503_3_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram513_run0 0 0 8 10 (-118754469714583) true).map Grid.toRows)
def box17503_3_gram513_right : Option (Grid 11) := box17503_3_gram513_rightRows.map Grid.ofRows
theorem box17503_3_gram513_right_eq : splitChild? row17503Orientation.signs box17503_3_gram513_run0 0 0 8 10 (-118754469714583) true = box17503_3_gram513_right := by decide +kernel

theorem box17503_3_gram583_run : box17503_3_gram403_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram403_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram403_right

def box17503_3_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram403_right 0 0 8 10 (-144482044541166) false).map Grid.toRows)
def box17503_3_gram583_left : Option (Grid 11) := box17503_3_gram583_leftRows.map Grid.ofRows
theorem box17503_3_gram583_left_eq : splitChild? row17503Orientation.signs box17503_3_gram403_right 0 0 8 10 (-144482044541166) false = box17503_3_gram583_left := by decide +kernel

def box17503_3_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram403_right 0 0 8 10 (-144482044541166) true).map Grid.toRows)
def box17503_3_gram583_right : Option (Grid 11) := box17503_3_gram583_rightRows.map Grid.ofRows
theorem box17503_3_gram583_right_eq : splitChild? row17503Orientation.signs box17503_3_gram403_right 0 0 8 10 (-144482044541166) true = box17503_3_gram583_right := by decide +kernel

theorem box17503_3_gram593_run : box17503_3_gram583_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram583_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram583_right

def box17503_3_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram583_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram593_left : Option (Grid 11) := box17503_3_gram593_leftRows.map Grid.ofRows
theorem box17503_3_gram593_left_eq : splitChild? row17503Orientation.signs box17503_3_gram583_right 0 0 1 8 (146150007504197) false = box17503_3_gram593_left := by decide +kernel

def box17503_3_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram583_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram593_right : Option (Grid 11) := box17503_3_gram593_rightRows.map Grid.ofRows
theorem box17503_3_gram593_right_eq : splitChild? row17503Orientation.signs box17503_3_gram583_right 0 0 1 8 (146150007504197) true = box17503_3_gram593_right := by decide +kernel

theorem box17503_3_gram594_run : box17503_3_gram593_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram593_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram593_left

def box17503_3_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram593_left 0 0 1 10 (170209619367749) false).map Grid.toRows)
def box17503_3_gram594_left : Option (Grid 11) := box17503_3_gram594_leftRows.map Grid.ofRows
theorem box17503_3_gram594_left_eq : splitChild? row17503Orientation.signs box17503_3_gram593_left 0 0 1 10 (170209619367749) false = box17503_3_gram594_left := by decide +kernel

def box17503_3_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram593_left 0 0 1 10 (170209619367749) true).map Grid.toRows)
def box17503_3_gram594_right : Option (Grid 11) := box17503_3_gram594_rightRows.map Grid.ofRows
theorem box17503_3_gram594_right_eq : splitChild? row17503Orientation.signs box17503_3_gram593_left 0 0 1 10 (170209619367749) true = box17503_3_gram594_right := by decide +kernel

theorem box17503_3_gram656_run : box17503_3_gram292_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram292_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram292_right

def box17503_3_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram292_right 0 0 1 8 (96362820814061) false).map Grid.toRows)
def box17503_3_gram656_left : Option (Grid 11) := box17503_3_gram656_leftRows.map Grid.ofRows
theorem box17503_3_gram656_left_eq : splitChild? row17503Orientation.signs box17503_3_gram292_right 0 0 1 8 (96362820814061) false = box17503_3_gram656_left := by decide +kernel

def box17503_3_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram292_right 0 0 1 8 (96362820814061) true).map Grid.toRows)
def box17503_3_gram656_right : Option (Grid 11) := box17503_3_gram656_rightRows.map Grid.ofRows
theorem box17503_3_gram656_right_eq : splitChild? row17503Orientation.signs box17503_3_gram292_right 0 0 1 8 (96362820814061) true = box17503_3_gram656_right := by decide +kernel

theorem box17503_3_gram690_run : box17503_3_gram656_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram656_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram656_right

def box17503_3_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram656_right 0 0 1 10 (144482044541165) false).map Grid.toRows)
def box17503_3_gram690_left : Option (Grid 11) := box17503_3_gram690_leftRows.map Grid.ofRows
theorem box17503_3_gram690_left_eq : splitChild? row17503Orientation.signs box17503_3_gram656_right 0 0 1 10 (144482044541165) false = box17503_3_gram690_left := by decide +kernel

def box17503_3_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram656_right 0 0 1 10 (144482044541165) true).map Grid.toRows)
def box17503_3_gram690_right : Option (Grid 11) := box17503_3_gram690_rightRows.map Grid.ofRows
theorem box17503_3_gram690_right_eq : splitChild? row17503Orientation.signs box17503_3_gram656_right 0 0 1 10 (144482044541165) true = box17503_3_gram690_right := by decide +kernel

theorem box17503_3_gram691_run : box17503_3_gram690_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram690_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram690_left

def box17503_3_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram690_left 0 0 8 10 (-41571745234832) false).map Grid.toRows)
def box17503_3_gram691_left : Option (Grid 11) := box17503_3_gram691_leftRows.map Grid.ofRows
theorem box17503_3_gram691_left_eq : splitChild? row17503Orientation.signs box17503_3_gram690_left 0 0 8 10 (-41571745234832) false = box17503_3_gram691_left := by decide +kernel

def box17503_3_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram690_left 0 0 8 10 (-41571745234832) true).map Grid.toRows)
def box17503_3_gram691_right : Option (Grid 11) := box17503_3_gram691_rightRows.map Grid.ofRows
theorem box17503_3_gram691_right_eq : splitChild? row17503Orientation.signs box17503_3_gram690_left 0 0 8 10 (-41571745234832) true = box17503_3_gram691_right := by decide +kernel

theorem box17503_3_gram692_run : box17503_3_gram691_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram691_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram691_left

def box17503_3_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram691_left 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram692_left : Option (Grid 11) := box17503_3_gram692_leftRows.map Grid.ofRows
theorem box17503_3_gram692_left_eq : splitChild? row17503Orientation.signs box17503_3_gram691_left 0 0 1 8 (146150007504197) false = box17503_3_gram692_left := by decide +kernel

def box17503_3_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram691_left 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram692_right : Option (Grid 11) := box17503_3_gram692_rightRows.map Grid.ofRows
theorem box17503_3_gram692_right_eq : splitChild? row17503Orientation.signs box17503_3_gram691_left 0 0 1 8 (146150007504197) true = box17503_3_gram692_right := by decide +kernel

def box17503_3_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram692_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_3_gram724_run0 : Option (Grid 11) := box17503_3_gram724_run0Rows.map Grid.ofRows
theorem box17503_3_gram724_run0_eq : (box17503_3_gram692_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram724_run0 := by decide +kernel

theorem box17503_3_gram724_run : box17503_3_gram692_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram724_run0 :=
  box17503_3_gram724_run0_eq

def box17503_3_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram724_run0 0 0 1 10 (118754469714581) false).map Grid.toRows)
def box17503_3_gram724_left : Option (Grid 11) := box17503_3_gram724_leftRows.map Grid.ofRows
theorem box17503_3_gram724_left_eq : splitChild? row17503Orientation.signs box17503_3_gram724_run0 0 0 1 10 (118754469714581) false = box17503_3_gram724_left := by decide +kernel

def box17503_3_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram724_run0 0 0 1 10 (118754469714581) true).map Grid.toRows)
def box17503_3_gram724_right : Option (Grid 11) := box17503_3_gram724_rightRows.map Grid.ofRows
theorem box17503_3_gram724_right_eq : splitChild? row17503Orientation.signs box17503_3_gram724_run0 0 0 1 10 (118754469714581) true = box17503_3_gram724_right := by decide +kernel

def box17503_3_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram724_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_3_gram760_run0 : Option (Grid 11) := box17503_3_gram760_run0Rows.map Grid.ofRows
theorem box17503_3_gram760_run0_eq : (box17503_3_gram724_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_3_gram760_run0 := by decide +kernel

theorem box17503_3_gram760_run : box17503_3_gram724_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_3_gram760_run0 :=
  box17503_3_gram760_run0_eq

def box17503_3_gram760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_run0 0 0 8 10 (-67299320061416) false).map Grid.toRows)
def box17503_3_gram760_left : Option (Grid 11) := box17503_3_gram760_leftRows.map Grid.ofRows
theorem box17503_3_gram760_left_eq : splitChild? row17503Orientation.signs box17503_3_gram760_run0 0 0 8 10 (-67299320061416) false = box17503_3_gram760_left := by decide +kernel

def box17503_3_gram760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram760_run0 0 0 8 10 (-67299320061416) true).map Grid.toRows)
def box17503_3_gram760_right : Option (Grid 11) := box17503_3_gram760_rightRows.map Grid.ofRows
theorem box17503_3_gram760_right_eq : splitChild? row17503Orientation.signs box17503_3_gram760_run0 0 0 8 10 (-67299320061416) true = box17503_3_gram760_right := by decide +kernel

theorem box17503_3_gram815_run : box17503_3_gram691_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram691_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram691_right

def box17503_3_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram691_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram815_left : Option (Grid 11) := box17503_3_gram815_leftRows.map Grid.ofRows
theorem box17503_3_gram815_left_eq : splitChild? row17503Orientation.signs box17503_3_gram691_right 0 0 1 8 (146150007504197) false = box17503_3_gram815_left := by decide +kernel

def box17503_3_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram691_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram815_right : Option (Grid 11) := box17503_3_gram815_rightRows.map Grid.ofRows
theorem box17503_3_gram815_right_eq : splitChild? row17503Orientation.signs box17503_3_gram691_right 0 0 1 8 (146150007504197) true = box17503_3_gram815_right := by decide +kernel

def box17503_3_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram815_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_3_gram829_run0 : Option (Grid 11) := box17503_3_gram829_run0Rows.map Grid.ofRows
theorem box17503_3_gram829_run0_eq : (box17503_3_gram815_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram829_run0 := by decide +kernel

theorem box17503_3_gram829_run : box17503_3_gram815_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram829_run0 :=
  box17503_3_gram829_run0_eq

def box17503_3_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram829_run0 0 0 8 10 (-15844170408248) false).map Grid.toRows)
def box17503_3_gram829_left : Option (Grid 11) := box17503_3_gram829_leftRows.map Grid.ofRows
theorem box17503_3_gram829_left_eq : splitChild? row17503Orientation.signs box17503_3_gram829_run0 0 0 8 10 (-15844170408248) false = box17503_3_gram829_left := by decide +kernel

def box17503_3_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram829_run0 0 0 8 10 (-15844170408248) true).map Grid.toRows)
def box17503_3_gram829_right : Option (Grid 11) := box17503_3_gram829_rightRows.map Grid.ofRows
theorem box17503_3_gram829_right_eq : splitChild? row17503Orientation.signs box17503_3_gram829_run0 0 0 8 10 (-15844170408248) true = box17503_3_gram829_right := by decide +kernel

def box17503_3_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram690_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_3_gram876_run0 : Option (Grid 11) := box17503_3_gram876_run0Rows.map Grid.ofRows
theorem box17503_3_gram876_run0_eq : (box17503_3_gram690_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_3_gram876_run0 := by decide +kernel

theorem box17503_3_gram876_run : box17503_3_gram690_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_3_gram876_run0 :=
  box17503_3_gram876_run0_eq

def box17503_3_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_run0 0 0 8 10 (-41571745234832) false).map Grid.toRows)
def box17503_3_gram876_left : Option (Grid 11) := box17503_3_gram876_leftRows.map Grid.ofRows
theorem box17503_3_gram876_left_eq : splitChild? row17503Orientation.signs box17503_3_gram876_run0 0 0 8 10 (-41571745234832) false = box17503_3_gram876_left := by decide +kernel

def box17503_3_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_run0 0 0 8 10 (-41571745234832) true).map Grid.toRows)
def box17503_3_gram876_right : Option (Grid 11) := box17503_3_gram876_rightRows.map Grid.ofRows
theorem box17503_3_gram876_right_eq : splitChild? row17503Orientation.signs box17503_3_gram876_run0 0 0 8 10 (-41571745234832) true = box17503_3_gram876_right := by decide +kernel

theorem box17503_3_gram877_run : box17503_3_gram876_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram876_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram876_left

def box17503_3_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_left 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram877_left : Option (Grid 11) := box17503_3_gram877_leftRows.map Grid.ofRows
theorem box17503_3_gram877_left_eq : splitChild? row17503Orientation.signs box17503_3_gram876_left 0 0 1 8 (146150007504197) false = box17503_3_gram877_left := by decide +kernel

def box17503_3_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_left 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram877_right : Option (Grid 11) := box17503_3_gram877_rightRows.map Grid.ofRows
theorem box17503_3_gram877_right_eq : splitChild? row17503Orientation.signs box17503_3_gram876_left 0 0 1 8 (146150007504197) true = box17503_3_gram877_right := by decide +kernel

theorem box17503_3_gram878_run : box17503_3_gram877_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram877_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram877_left

def box17503_3_gram878_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram877_left 0 0 1 10 (170209619367749) false).map Grid.toRows)
def box17503_3_gram878_left : Option (Grid 11) := box17503_3_gram878_leftRows.map Grid.ofRows
theorem box17503_3_gram878_left_eq : splitChild? row17503Orientation.signs box17503_3_gram877_left 0 0 1 10 (170209619367749) false = box17503_3_gram878_left := by decide +kernel

def box17503_3_gram878_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram877_left 0 0 1 10 (170209619367749) true).map Grid.toRows)
def box17503_3_gram878_right : Option (Grid 11) := box17503_3_gram878_rightRows.map Grid.ofRows
theorem box17503_3_gram878_right_eq : splitChild? row17503Orientation.signs box17503_3_gram877_left 0 0 1 10 (170209619367749) true = box17503_3_gram878_right := by decide +kernel

def box17503_3_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_3_gram877_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_3_gram963_run0 : Option (Grid 11) := box17503_3_gram963_run0Rows.map Grid.ofRows
theorem box17503_3_gram963_run0_eq : (box17503_3_gram877_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_3_gram963_run0 := by decide +kernel

theorem box17503_3_gram963_run : box17503_3_gram877_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_3_gram963_run0 :=
  box17503_3_gram963_run0_eq

def box17503_3_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram963_run0 0 0 1 10 (170209619367749) false).map Grid.toRows)
def box17503_3_gram963_left : Option (Grid 11) := box17503_3_gram963_leftRows.map Grid.ofRows
theorem box17503_3_gram963_left_eq : splitChild? row17503Orientation.signs box17503_3_gram963_run0 0 0 1 10 (170209619367749) false = box17503_3_gram963_left := by decide +kernel

def box17503_3_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram963_run0 0 0 1 10 (170209619367749) true).map Grid.toRows)
def box17503_3_gram963_right : Option (Grid 11) := box17503_3_gram963_rightRows.map Grid.ofRows
theorem box17503_3_gram963_right_eq : splitChild? row17503Orientation.signs box17503_3_gram963_run0 0 0 1 10 (170209619367749) true = box17503_3_gram963_right := by decide +kernel

theorem box17503_3_gram1008_run : box17503_3_gram876_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram876_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram876_right

def box17503_3_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_right 0 0 1 8 (146150007504197) false).map Grid.toRows)
def box17503_3_gram1008_left : Option (Grid 11) := box17503_3_gram1008_leftRows.map Grid.ofRows
theorem box17503_3_gram1008_left_eq : splitChild? row17503Orientation.signs box17503_3_gram876_right 0 0 1 8 (146150007504197) false = box17503_3_gram1008_left := by decide +kernel

def box17503_3_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram876_right 0 0 1 8 (146150007504197) true).map Grid.toRows)
def box17503_3_gram1008_right : Option (Grid 11) := box17503_3_gram1008_rightRows.map Grid.ofRows
theorem box17503_3_gram1008_right_eq : splitChild? row17503Orientation.signs box17503_3_gram876_right 0 0 1 8 (146150007504197) true = box17503_3_gram1008_right := by decide +kernel

theorem box17503_3_gram1046_run : box17503_3_gram1008_right.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1008_right :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1008_right

def box17503_3_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1008_right 0 0 1 10 (170209619367749) false).map Grid.toRows)
def box17503_3_gram1046_left : Option (Grid 11) := box17503_3_gram1046_leftRows.map Grid.ofRows
theorem box17503_3_gram1046_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1008_right 0 0 1 10 (170209619367749) false = box17503_3_gram1046_left := by decide +kernel

def box17503_3_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1008_right 0 0 1 10 (170209619367749) true).map Grid.toRows)
def box17503_3_gram1046_right : Option (Grid 11) := box17503_3_gram1046_rightRows.map Grid.ofRows
theorem box17503_3_gram1046_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1008_right 0 0 1 10 (170209619367749) true = box17503_3_gram1046_right := by decide +kernel

theorem box17503_3_gram1047_run : box17503_3_gram1046_left.bind (run row17503Orientation.signs 0 0x0) = box17503_3_gram1046_left :=
  run_from_zero row17503Orientation.signs 0 box17503_3_gram1046_left

def box17503_3_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1046_left 0 0 8 10 (-15844170408248) false).map Grid.toRows)
def box17503_3_gram1047_left : Option (Grid 11) := box17503_3_gram1047_leftRows.map Grid.ofRows
theorem box17503_3_gram1047_left_eq : splitChild? row17503Orientation.signs box17503_3_gram1046_left 0 0 8 10 (-15844170408248) false = box17503_3_gram1047_left := by decide +kernel

def box17503_3_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_3_gram1046_left 0 0 8 10 (-15844170408248) true).map Grid.toRows)
def box17503_3_gram1047_right : Option (Grid 11) := box17503_3_gram1047_rightRows.map Grid.ofRows
theorem box17503_3_gram1047_right_eq : splitChild? row17503Orientation.signs box17503_3_gram1046_left 0 0 8 10 (-15844170408248) true = box17503_3_gram1047_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
