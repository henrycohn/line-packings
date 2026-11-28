module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box17503_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17503Pattern row17503Cuts (199376114722296, 199805979788291)))).map Grid.toRows)
def box17503_12_start : Option (Grid 11) := box17503_12_startRows.map Grid.ofRows
theorem box17503_12_start_eq : (some (angleStart row17503Pattern row17503Cuts (199376114722296, 199805979788291))) = box17503_12_start := by decide +kernel

def box17503_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130))).map Grid.toRows)
def box17503_12_gram0_run0 : Option (Grid 11) := box17503_12_gram0_run0Rows.map Grid.ofRows
theorem box17503_12_gram0_run0_eq : (box17503_12_start.bind (run row17503Orientation.signs 8 0x6120213032102130321021303210213032102130321040312130)) = box17503_12_gram0_run0 := by decide +kernel

def box17503_12_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210))).map Grid.toRows)
def box17503_12_gram0_run8 : Option (Grid 11) := box17503_12_gram0_run8Rows.map Grid.ofRows
theorem box17503_12_gram0_run8_eq : (box17503_12_gram0_run0.bind (run row17503Orientation.signs 5 0x61202130321021303210)) = box17503_12_gram0_run8 := by decide +kernel

theorem box17503_12_gram0_run : box17503_12_start.bind (run row17503Orientation.signs 13 0x6120213032102130321021303210213032102130321040312130) = box17503_12_gram0_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x6120213032102130321021303210213032102130321040312130 box17503_12_gram0_run0_eq (box17503_12_gram0_run8_eq)

def box17503_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram0_run8 0 0 1 10 (100388837219630) false).map Grid.toRows)
def box17503_12_gram0_left : Option (Grid 11) := box17503_12_gram0_leftRows.map Grid.ofRows
theorem box17503_12_gram0_left_eq : splitChild? row17503Orientation.signs box17503_12_gram0_run8 0 0 1 10 (100388837219630) false = box17503_12_gram0_left := by decide +kernel

def box17503_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram0_run8 0 0 1 10 (100388837219630) true).map Grid.toRows)
def box17503_12_gram0_right : Option (Grid 11) := box17503_12_gram0_rightRows.map Grid.ofRows
theorem box17503_12_gram0_right_eq : splitChild? row17503Orientation.signs box17503_12_gram0_run8 0 0 1 10 (100388837219630) true = box17503_12_gram0_right := by decide +kernel

theorem box17503_12_gram1_run : box17503_12_gram0_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram0_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram0_left

def box17503_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram0_left 0 0 8 10 (-100388837219631) false).map Grid.toRows)
def box17503_12_gram1_left : Option (Grid 11) := box17503_12_gram1_leftRows.map Grid.ofRows
theorem box17503_12_gram1_left_eq : splitChild? row17503Orientation.signs box17503_12_gram0_left 0 0 8 10 (-100388837219631) false = box17503_12_gram1_left := by decide +kernel

def box17503_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram0_left 0 0 8 10 (-100388837219631) true).map Grid.toRows)
def box17503_12_gram1_right : Option (Grid 11) := box17503_12_gram1_rightRows.map Grid.ofRows
theorem box17503_12_gram1_right_eq : splitChild? row17503Orientation.signs box17503_12_gram0_left 0 0 8 10 (-100388837219631) true = box17503_12_gram1_right := by decide +kernel

def box17503_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1_left.bind (run row17503Orientation.signs 1 0x82a5))).map Grid.toRows)
def box17503_12_gram2_run0 : Option (Grid 11) := box17503_12_gram2_run0Rows.map Grid.ofRows
theorem box17503_12_gram2_run0_eq : (box17503_12_gram1_left.bind (run row17503Orientation.signs 1 0x82a5)) = box17503_12_gram2_run0 := by decide +kernel

theorem box17503_12_gram2_run : box17503_12_gram1_left.bind (run row17503Orientation.signs 1 0x82a5) = box17503_12_gram2_run0 :=
  box17503_12_gram2_run0_eq

def box17503_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2_run0 0 0 1 8 (103280678211929) false).map Grid.toRows)
def box17503_12_gram2_left : Option (Grid 11) := box17503_12_gram2_leftRows.map Grid.ofRows
theorem box17503_12_gram2_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2_run0 0 0 1 8 (103280678211929) false = box17503_12_gram2_left := by decide +kernel

def box17503_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2_run0 0 0 1 8 (103280678211929) true).map Grid.toRows)
def box17503_12_gram2_right : Option (Grid 11) := box17503_12_gram2_rightRows.map Grid.ofRows
theorem box17503_12_gram2_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2_run0 0 0 1 8 (103280678211929) true = box17503_12_gram2_right := by decide +kernel

theorem box17503_12_gram44_run : box17503_12_gram2_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram2_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram2_right

def box17503_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2_right 0 0 1 10 (50680265935300) false).map Grid.toRows)
def box17503_12_gram44_left : Option (Grid 11) := box17503_12_gram44_leftRows.map Grid.ofRows
theorem box17503_12_gram44_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2_right 0 0 1 10 (50680265935300) false = box17503_12_gram44_left := by decide +kernel

def box17503_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2_right 0 0 1 10 (50680265935300) true).map Grid.toRows)
def box17503_12_gram44_right : Option (Grid 11) := box17503_12_gram44_rightRows.map Grid.ofRows
theorem box17503_12_gram44_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2_right 0 0 1 10 (50680265935300) true = box17503_12_gram44_right := by decide +kernel

theorem box17503_12_gram45_run : box17503_12_gram44_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram44_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram44_left

def box17503_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram44_left 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram45_left : Option (Grid 11) := box17503_12_gram45_leftRows.map Grid.ofRows
theorem box17503_12_gram45_left_eq : splitChild? row17503Orientation.signs box17503_12_gram44_left 0 0 8 10 (-150097408503961) false = box17503_12_gram45_left := by decide +kernel

def box17503_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram44_left 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram45_right : Option (Grid 11) := box17503_12_gram45_rightRows.map Grid.ofRows
theorem box17503_12_gram45_right_eq : splitChild? row17503Orientation.signs box17503_12_gram44_left 0 0 8 10 (-150097408503961) true = box17503_12_gram45_right := by decide +kernel

def box17503_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram45_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5))).map Grid.toRows)
def box17503_12_gram46_run0 : Option (Grid 11) := box17503_12_gram46_run0Rows.map Grid.ofRows
theorem box17503_12_gram46_run0_eq : (box17503_12_gram45_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28584a5)) = box17503_12_gram46_run0 := by decide +kernel

def box17503_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram46_run0.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
def box17503_12_gram46_run8 : Option (Grid 11) := box17503_12_gram46_run8Rows.map Grid.ofRows
theorem box17503_12_gram46_run8_eq : (box17503_12_gram46_run0.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_12_gram46_run8 := by decide +kernel

theorem box17503_12_gram46_run : box17503_12_gram45_left.bind (run row17503Orientation.signs 10 0xa28582a5a28582a5a28582a5a28582a5a28584a5) = box17503_12_gram46_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a5a28582a5a28582a5a28582a5a28584a5 box17503_12_gram46_run0_eq (box17503_12_gram46_run8_eq)

def box17503_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram46_run8 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram46_left : Option (Grid 11) := box17503_12_gram46_leftRows.map Grid.ofRows
theorem box17503_12_gram46_left_eq : splitChild? row17503Orientation.signs box17503_12_gram46_run8 0 0 1 8 (151543329000110) false = box17503_12_gram46_left := by decide +kernel

def box17503_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram46_run8 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram46_right : Option (Grid 11) := box17503_12_gram46_rightRows.map Grid.ofRows
theorem box17503_12_gram46_right_eq : splitChild? row17503Orientation.signs box17503_12_gram46_run8 0 0 1 8 (151543329000110) true = box17503_12_gram46_right := by decide +kernel

def box17503_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram45_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
def box17503_12_gram111_run0 : Option (Grid 11) := box17503_12_gram111_run0Rows.map Grid.ofRows
theorem box17503_12_gram111_run0_eq : (box17503_12_gram45_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_12_gram111_run0 := by decide +kernel

theorem box17503_12_gram111_run : box17503_12_gram45_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_12_gram111_run0 :=
  box17503_12_gram111_run0_eq

def box17503_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram111_run0 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram111_left : Option (Grid 11) := box17503_12_gram111_leftRows.map Grid.ofRows
theorem box17503_12_gram111_left_eq : splitChild? row17503Orientation.signs box17503_12_gram111_run0 0 0 1 8 (151543329000110) false = box17503_12_gram111_left := by decide +kernel

def box17503_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram111_run0 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram111_right : Option (Grid 11) := box17503_12_gram111_rightRows.map Grid.ofRows
theorem box17503_12_gram111_right_eq : splitChild? row17503Orientation.signs box17503_12_gram111_run0 0 0 1 8 (151543329000110) true = box17503_12_gram111_right := by decide +kernel

theorem box17503_12_gram160_run : box17503_12_gram44_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram44_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram44_right

def box17503_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram44_right 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram160_left : Option (Grid 11) := box17503_12_gram160_leftRows.map Grid.ofRows
theorem box17503_12_gram160_left_eq : splitChild? row17503Orientation.signs box17503_12_gram44_right 0 0 8 10 (-150097408503961) false = box17503_12_gram160_left := by decide +kernel

def box17503_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram44_right 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram160_right : Option (Grid 11) := box17503_12_gram160_rightRows.map Grid.ofRows
theorem box17503_12_gram160_right_eq : splitChild? row17503Orientation.signs box17503_12_gram44_right 0 0 8 10 (-150097408503961) true = box17503_12_gram160_right := by decide +kernel

def box17503_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram160_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a285))).map Grid.toRows)
def box17503_12_gram161_run0 : Option (Grid 11) := box17503_12_gram161_run0Rows.map Grid.ofRows
theorem box17503_12_gram161_run0_eq : (box17503_12_gram160_left.bind (run row17503Orientation.signs 8 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a285)) = box17503_12_gram161_run0 := by decide +kernel

def box17503_12_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram161_run0.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285))).map Grid.toRows)
def box17503_12_gram161_run8 : Option (Grid 11) := box17503_12_gram161_run8Rows.map Grid.ofRows
theorem box17503_12_gram161_run8_eq : (box17503_12_gram161_run0.bind (run row17503Orientation.signs 5 0xa28582a5a28582a5a285)) = box17503_12_gram161_run8 := by decide +kernel

theorem box17503_12_gram161_run : box17503_12_gram160_left.bind (run row17503Orientation.signs 13 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a285) = box17503_12_gram161_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a5a28582a5a28582a5a28582a5a28582a5a28582a5a285 box17503_12_gram161_run0_eq (box17503_12_gram161_run8_eq)

def box17503_12_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram161_run8 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram161_left : Option (Grid 11) := box17503_12_gram161_leftRows.map Grid.ofRows
theorem box17503_12_gram161_left_eq : splitChild? row17503Orientation.signs box17503_12_gram161_run8 0 0 1 8 (151543329000110) false = box17503_12_gram161_left := by decide +kernel

def box17503_12_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram161_run8 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram161_right : Option (Grid 11) := box17503_12_gram161_rightRows.map Grid.ofRows
theorem box17503_12_gram161_right_eq : splitChild? row17503Orientation.signs box17503_12_gram161_run8 0 0 1 8 (151543329000110) true = box17503_12_gram161_right := by decide +kernel

theorem box17503_12_gram162_run : box17503_12_gram161_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram161_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram161_left

def box17503_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram161_left 0 0 1 10 (75534551577465) false).map Grid.toRows)
def box17503_12_gram162_left : Option (Grid 11) := box17503_12_gram162_leftRows.map Grid.ofRows
theorem box17503_12_gram162_left_eq : splitChild? row17503Orientation.signs box17503_12_gram161_left 0 0 1 10 (75534551577465) false = box17503_12_gram162_left := by decide +kernel

def box17503_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram161_left 0 0 1 10 (75534551577465) true).map Grid.toRows)
def box17503_12_gram162_right : Option (Grid 11) := box17503_12_gram162_rightRows.map Grid.ofRows
theorem box17503_12_gram162_right_eq : splitChild? row17503Orientation.signs box17503_12_gram161_left 0 0 1 10 (75534551577465) true = box17503_12_gram162_right := by decide +kernel

def box17503_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram162_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
def box17503_12_gram198_run0 : Option (Grid 11) := box17503_12_gram198_run0Rows.map Grid.ofRows
theorem box17503_12_gram198_run0_eq : (box17503_12_gram162_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_12_gram198_run0 := by decide +kernel

theorem box17503_12_gram198_run : box17503_12_gram162_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_12_gram198_run0 :=
  box17503_12_gram198_run0_eq

def box17503_12_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram198_run0 0 0 8 10 (-174951694146126) false).map Grid.toRows)
def box17503_12_gram198_left : Option (Grid 11) := box17503_12_gram198_leftRows.map Grid.ofRows
theorem box17503_12_gram198_left_eq : splitChild? row17503Orientation.signs box17503_12_gram198_run0 0 0 8 10 (-174951694146126) false = box17503_12_gram198_left := by decide +kernel

def box17503_12_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram198_run0 0 0 8 10 (-174951694146126) true).map Grid.toRows)
def box17503_12_gram198_right : Option (Grid 11) := box17503_12_gram198_rightRows.map Grid.ofRows
theorem box17503_12_gram198_right_eq : splitChild? row17503Orientation.signs box17503_12_gram198_run0 0 0 8 10 (-174951694146126) true = box17503_12_gram198_right := by decide +kernel

theorem box17503_12_gram288_run : box17503_12_gram160_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram160_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram160_right

def box17503_12_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram160_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram288_left : Option (Grid 11) := box17503_12_gram288_leftRows.map Grid.ofRows
theorem box17503_12_gram288_left_eq : splitChild? row17503Orientation.signs box17503_12_gram160_right 0 0 1 8 (151543329000110) false = box17503_12_gram288_left := by decide +kernel

def box17503_12_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram160_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram288_right : Option (Grid 11) := box17503_12_gram288_rightRows.map Grid.ofRows
theorem box17503_12_gram288_right_eq : splitChild? row17503Orientation.signs box17503_12_gram160_right 0 0 1 8 (151543329000110) true = box17503_12_gram288_right := by decide +kernel

def box17503_12_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram288_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram330_run0 : Option (Grid 11) := box17503_12_gram330_run0Rows.map Grid.ofRows
theorem box17503_12_gram330_run0_eq : (box17503_12_gram288_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram330_run0 := by decide +kernel

theorem box17503_12_gram330_run : box17503_12_gram288_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram330_run0 :=
  box17503_12_gram330_run0_eq

def box17503_12_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
def box17503_12_gram330_left : Option (Grid 11) := box17503_12_gram330_leftRows.map Grid.ofRows
theorem box17503_12_gram330_left_eq : splitChild? row17503Orientation.signs box17503_12_gram330_run0 0 0 1 10 (75534551577465) false = box17503_12_gram330_left := by decide +kernel

def box17503_12_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
def box17503_12_gram330_right : Option (Grid 11) := box17503_12_gram330_rightRows.map Grid.ofRows
theorem box17503_12_gram330_right_eq : splitChild? row17503Orientation.signs box17503_12_gram330_run0 0 0 1 10 (75534551577465) true = box17503_12_gram330_right := by decide +kernel

theorem box17503_12_gram382_run : box17503_12_gram330_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram330_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram330_right

def box17503_12_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_right 0 0 8 10 (-125243122861796) false).map Grid.toRows)
def box17503_12_gram382_left : Option (Grid 11) := box17503_12_gram382_leftRows.map Grid.ofRows
theorem box17503_12_gram382_left_eq : splitChild? row17503Orientation.signs box17503_12_gram330_right 0 0 8 10 (-125243122861796) false = box17503_12_gram382_left := by decide +kernel

def box17503_12_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram330_right 0 0 8 10 (-125243122861796) true).map Grid.toRows)
def box17503_12_gram382_right : Option (Grid 11) := box17503_12_gram382_rightRows.map Grid.ofRows
theorem box17503_12_gram382_right_eq : splitChild? row17503Orientation.signs box17503_12_gram330_right 0 0 8 10 (-125243122861796) true = box17503_12_gram382_right := by decide +kernel

def box17503_12_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram382_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
def box17503_12_gram383_run0 : Option (Grid 11) := box17503_12_gram383_run0Rows.map Grid.ofRows
theorem box17503_12_gram383_run0_eq : (box17503_12_gram382_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_12_gram383_run0 := by decide +kernel

theorem box17503_12_gram383_run : box17503_12_gram382_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_12_gram383_run0 :=
  box17503_12_gram383_run0_eq

def box17503_12_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram383_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram383_left : Option (Grid 11) := box17503_12_gram383_leftRows.map Grid.ofRows
theorem box17503_12_gram383_left_eq : splitChild? row17503Orientation.signs box17503_12_gram383_run0 0 0 1 8 (175674654394200) false = box17503_12_gram383_left := by decide +kernel

def box17503_12_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram383_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram383_right : Option (Grid 11) := box17503_12_gram383_rightRows.map Grid.ofRows
theorem box17503_12_gram383_right_eq : splitChild? row17503Orientation.signs box17503_12_gram383_run0 0 0 1 8 (175674654394200) true = box17503_12_gram383_right := by decide +kernel

theorem box17503_12_gram420_run : box17503_12_gram382_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram382_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram382_right

def box17503_12_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram382_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram420_left : Option (Grid 11) := box17503_12_gram420_leftRows.map Grid.ofRows
theorem box17503_12_gram420_left_eq : splitChild? row17503Orientation.signs box17503_12_gram382_right 0 0 1 8 (175674654394200) false = box17503_12_gram420_left := by decide +kernel

def box17503_12_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram382_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram420_right : Option (Grid 11) := box17503_12_gram420_rightRows.map Grid.ofRows
theorem box17503_12_gram420_right_eq : splitChild? row17503Orientation.signs box17503_12_gram382_right 0 0 1 8 (175674654394200) true = box17503_12_gram420_right := by decide +kernel

def box17503_12_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram420_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram438_run0 : Option (Grid 11) := box17503_12_gram438_run0Rows.map Grid.ofRows
theorem box17503_12_gram438_run0_eq : (box17503_12_gram420_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram438_run0 := by decide +kernel

theorem box17503_12_gram438_run : box17503_12_gram420_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram438_run0 :=
  box17503_12_gram438_run0_eq

def box17503_12_gram438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram438_run0 0 0 1 10 (87961694398547) false).map Grid.toRows)
def box17503_12_gram438_left : Option (Grid 11) := box17503_12_gram438_leftRows.map Grid.ofRows
theorem box17503_12_gram438_left_eq : splitChild? row17503Orientation.signs box17503_12_gram438_run0 0 0 1 10 (87961694398547) false = box17503_12_gram438_left := by decide +kernel

def box17503_12_gram438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram438_run0 0 0 1 10 (87961694398547) true).map Grid.toRows)
def box17503_12_gram438_right : Option (Grid 11) := box17503_12_gram438_rightRows.map Grid.ofRows
theorem box17503_12_gram438_right_eq : splitChild? row17503Orientation.signs box17503_12_gram438_run0 0 0 1 10 (87961694398547) true = box17503_12_gram438_right := by decide +kernel

theorem box17503_12_gram471_run : box17503_12_gram1_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1_right

def box17503_12_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1_right 0 0 1 8 (103280678211929) false).map Grid.toRows)
def box17503_12_gram471_left : Option (Grid 11) := box17503_12_gram471_leftRows.map Grid.ofRows
theorem box17503_12_gram471_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1_right 0 0 1 8 (103280678211929) false = box17503_12_gram471_left := by decide +kernel

def box17503_12_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1_right 0 0 1 8 (103280678211929) true).map Grid.toRows)
def box17503_12_gram471_right : Option (Grid 11) := box17503_12_gram471_rightRows.map Grid.ofRows
theorem box17503_12_gram471_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1_right 0 0 1 8 (103280678211929) true = box17503_12_gram471_right := by decide +kernel

theorem box17503_12_gram477_run : box17503_12_gram471_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram471_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram471_right

def box17503_12_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram471_right 0 0 8 10 (-50680265935301) false).map Grid.toRows)
def box17503_12_gram477_left : Option (Grid 11) := box17503_12_gram477_leftRows.map Grid.ofRows
theorem box17503_12_gram477_left_eq : splitChild? row17503Orientation.signs box17503_12_gram471_right 0 0 8 10 (-50680265935301) false = box17503_12_gram477_left := by decide +kernel

def box17503_12_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram471_right 0 0 8 10 (-50680265935301) true).map Grid.toRows)
def box17503_12_gram477_right : Option (Grid 11) := box17503_12_gram477_rightRows.map Grid.ofRows
theorem box17503_12_gram477_right_eq : splitChild? row17503Orientation.signs box17503_12_gram471_right 0 0 8 10 (-50680265935301) true = box17503_12_gram477_right := by decide +kernel

theorem box17503_12_gram478_run : box17503_12_gram477_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram477_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram477_left

def box17503_12_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram477_left 0 0 1 10 (50680265935300) false).map Grid.toRows)
def box17503_12_gram478_left : Option (Grid 11) := box17503_12_gram478_leftRows.map Grid.ofRows
theorem box17503_12_gram478_left_eq : splitChild? row17503Orientation.signs box17503_12_gram477_left 0 0 1 10 (50680265935300) false = box17503_12_gram478_left := by decide +kernel

def box17503_12_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram477_left 0 0 1 10 (50680265935300) true).map Grid.toRows)
def box17503_12_gram478_right : Option (Grid 11) := box17503_12_gram478_rightRows.map Grid.ofRows
theorem box17503_12_gram478_right_eq : splitChild? row17503Orientation.signs box17503_12_gram477_left 0 0 1 10 (50680265935300) true = box17503_12_gram478_right := by decide +kernel

theorem box17503_12_gram490_run : box17503_12_gram478_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram478_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram478_right

def box17503_12_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram478_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram490_left : Option (Grid 11) := box17503_12_gram490_leftRows.map Grid.ofRows
theorem box17503_12_gram490_left_eq : splitChild? row17503Orientation.signs box17503_12_gram478_right 0 0 1 8 (151543329000110) false = box17503_12_gram490_left := by decide +kernel

def box17503_12_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram478_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram490_right : Option (Grid 11) := box17503_12_gram490_rightRows.map Grid.ofRows
theorem box17503_12_gram490_right_eq : splitChild? row17503Orientation.signs box17503_12_gram478_right 0 0 1 8 (151543329000110) true = box17503_12_gram490_right := by decide +kernel

def box17503_12_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram490_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram506_run0 : Option (Grid 11) := box17503_12_gram506_run0Rows.map Grid.ofRows
theorem box17503_12_gram506_run0_eq : (box17503_12_gram490_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram506_run0 := by decide +kernel

theorem box17503_12_gram506_run : box17503_12_gram490_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram506_run0 :=
  box17503_12_gram506_run0_eq

def box17503_12_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram506_run0 0 0 1 10 (75534551577465) false).map Grid.toRows)
def box17503_12_gram506_left : Option (Grid 11) := box17503_12_gram506_leftRows.map Grid.ofRows
theorem box17503_12_gram506_left_eq : splitChild? row17503Orientation.signs box17503_12_gram506_run0 0 0 1 10 (75534551577465) false = box17503_12_gram506_left := by decide +kernel

def box17503_12_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram506_run0 0 0 1 10 (75534551577465) true).map Grid.toRows)
def box17503_12_gram506_right : Option (Grid 11) := box17503_12_gram506_rightRows.map Grid.ofRows
theorem box17503_12_gram506_right_eq : splitChild? row17503Orientation.signs box17503_12_gram506_run0 0 0 1 10 (75534551577465) true = box17503_12_gram506_right := by decide +kernel

def box17503_12_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram506_right.bind (run row17503Orientation.signs 2 0x51a4a371))).map Grid.toRows)
def box17503_12_gram532_run0 : Option (Grid 11) := box17503_12_gram532_run0Rows.map Grid.ofRows
theorem box17503_12_gram532_run0_eq : (box17503_12_gram506_right.bind (run row17503Orientation.signs 2 0x51a4a371)) = box17503_12_gram532_run0 := by decide +kernel

theorem box17503_12_gram532_run : box17503_12_gram506_right.bind (run row17503Orientation.signs 2 0x51a4a371) = box17503_12_gram532_run0 :=
  box17503_12_gram532_run0_eq

def box17503_12_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram532_left : Option (Grid 11) := box17503_12_gram532_leftRows.map Grid.ofRows
theorem box17503_12_gram532_left_eq : splitChild? row17503Orientation.signs box17503_12_gram532_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram532_left := by decide +kernel

def box17503_12_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram532_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram532_right : Option (Grid 11) := box17503_12_gram532_rightRows.map Grid.ofRows
theorem box17503_12_gram532_right_eq : splitChild? row17503Orientation.signs box17503_12_gram532_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram532_right := by decide +kernel

def box17503_12_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_12_gram636_run0 : Option (Grid 11) := box17503_12_gram636_run0Rows.map Grid.ofRows
theorem box17503_12_gram636_run0_eq : (box17503_12_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_12_gram636_run0 := by decide +kernel

theorem box17503_12_gram636_run : box17503_12_gram0_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_12_gram636_run0 :=
  box17503_12_gram636_run0_eq

def box17503_12_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram636_run0 0 0 8 10 (-100388837219631) false).map Grid.toRows)
def box17503_12_gram636_left : Option (Grid 11) := box17503_12_gram636_leftRows.map Grid.ofRows
theorem box17503_12_gram636_left_eq : splitChild? row17503Orientation.signs box17503_12_gram636_run0 0 0 8 10 (-100388837219631) false = box17503_12_gram636_left := by decide +kernel

def box17503_12_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram636_run0 0 0 8 10 (-100388837219631) true).map Grid.toRows)
def box17503_12_gram636_right : Option (Grid 11) := box17503_12_gram636_rightRows.map Grid.ofRows
theorem box17503_12_gram636_right_eq : splitChild? row17503Orientation.signs box17503_12_gram636_run0 0 0 8 10 (-100388837219631) true = box17503_12_gram636_right := by decide +kernel

def box17503_12_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram636_left.bind (run row17503Orientation.signs 2 0x82a5a285))).map Grid.toRows)
def box17503_12_gram637_run0 : Option (Grid 11) := box17503_12_gram637_run0Rows.map Grid.ofRows
theorem box17503_12_gram637_run0_eq : (box17503_12_gram636_left.bind (run row17503Orientation.signs 2 0x82a5a285)) = box17503_12_gram637_run0 := by decide +kernel

theorem box17503_12_gram637_run : box17503_12_gram636_left.bind (run row17503Orientation.signs 2 0x82a5a285) = box17503_12_gram637_run0 :=
  box17503_12_gram637_run0_eq

def box17503_12_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_run0 0 0 1 8 (103280678211929) false).map Grid.toRows)
def box17503_12_gram637_left : Option (Grid 11) := box17503_12_gram637_leftRows.map Grid.ofRows
theorem box17503_12_gram637_left_eq : splitChild? row17503Orientation.signs box17503_12_gram637_run0 0 0 1 8 (103280678211929) false = box17503_12_gram637_left := by decide +kernel

def box17503_12_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_run0 0 0 1 8 (103280678211929) true).map Grid.toRows)
def box17503_12_gram637_right : Option (Grid 11) := box17503_12_gram637_rightRows.map Grid.ofRows
theorem box17503_12_gram637_right_eq : splitChild? row17503Orientation.signs box17503_12_gram637_run0 0 0 1 8 (103280678211929) true = box17503_12_gram637_right := by decide +kernel

theorem box17503_12_gram638_run : box17503_12_gram637_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram637_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram637_left

def box17503_12_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_left 0 0 1 10 (150097408503960) false).map Grid.toRows)
def box17503_12_gram638_left : Option (Grid 11) := box17503_12_gram638_leftRows.map Grid.ofRows
theorem box17503_12_gram638_left_eq : splitChild? row17503Orientation.signs box17503_12_gram637_left 0 0 1 10 (150097408503960) false = box17503_12_gram638_left := by decide +kernel

def box17503_12_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_left 0 0 1 10 (150097408503960) true).map Grid.toRows)
def box17503_12_gram638_right : Option (Grid 11) := box17503_12_gram638_rightRows.map Grid.ofRows
theorem box17503_12_gram638_right_eq : splitChild? row17503Orientation.signs box17503_12_gram637_left 0 0 1 10 (150097408503960) true = box17503_12_gram638_right := by decide +kernel

theorem box17503_12_gram639_run : box17503_12_gram638_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram638_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram638_left

def box17503_12_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram638_left 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram639_left : Option (Grid 11) := box17503_12_gram639_leftRows.map Grid.ofRows
theorem box17503_12_gram639_left_eq : splitChild? row17503Orientation.signs box17503_12_gram638_left 0 0 8 10 (-150097408503961) false = box17503_12_gram639_left := by decide +kernel

def box17503_12_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram638_left 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram639_right : Option (Grid 11) := box17503_12_gram639_rightRows.map Grid.ofRows
theorem box17503_12_gram639_right_eq : splitChild? row17503Orientation.signs box17503_12_gram638_left 0 0 8 10 (-150097408503961) true = box17503_12_gram639_right := by decide +kernel

def box17503_12_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram638_right.bind (run row17503Orientation.signs 2 0xa341a041))).map Grid.toRows)
def box17503_12_gram722_run0 : Option (Grid 11) := box17503_12_gram722_run0Rows.map Grid.ofRows
theorem box17503_12_gram722_run0_eq : (box17503_12_gram638_right.bind (run row17503Orientation.signs 2 0xa341a041)) = box17503_12_gram722_run0 := by decide +kernel

theorem box17503_12_gram722_run : box17503_12_gram638_right.bind (run row17503Orientation.signs 2 0xa341a041) = box17503_12_gram722_run0 :=
  box17503_12_gram722_run0_eq

def box17503_12_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram722_run0 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram722_left : Option (Grid 11) := box17503_12_gram722_leftRows.map Grid.ofRows
theorem box17503_12_gram722_left_eq : splitChild? row17503Orientation.signs box17503_12_gram722_run0 0 0 8 10 (-150097408503961) false = box17503_12_gram722_left := by decide +kernel

def box17503_12_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram722_run0 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram722_right : Option (Grid 11) := box17503_12_gram722_rightRows.map Grid.ofRows
theorem box17503_12_gram722_right_eq : splitChild? row17503Orientation.signs box17503_12_gram722_run0 0 0 8 10 (-150097408503961) true = box17503_12_gram722_right := by decide +kernel

theorem box17503_12_gram740_run : box17503_12_gram722_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram722_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram722_right

def box17503_12_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram722_right 0 0 1 8 (55018027423748) false).map Grid.toRows)
def box17503_12_gram740_left : Option (Grid 11) := box17503_12_gram740_leftRows.map Grid.ofRows
theorem box17503_12_gram740_left_eq : splitChild? row17503Orientation.signs box17503_12_gram722_right 0 0 1 8 (55018027423748) false = box17503_12_gram740_left := by decide +kernel

def box17503_12_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram722_right 0 0 1 8 (55018027423748) true).map Grid.toRows)
def box17503_12_gram740_right : Option (Grid 11) := box17503_12_gram740_rightRows.map Grid.ofRows
theorem box17503_12_gram740_right_eq : splitChild? row17503Orientation.signs box17503_12_gram722_right 0 0 1 8 (55018027423748) true = box17503_12_gram740_right := by decide +kernel

theorem box17503_12_gram752_run : box17503_12_gram740_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram740_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram740_right

def box17503_12_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram740_right 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram752_left : Option (Grid 11) := box17503_12_gram752_leftRows.map Grid.ofRows
theorem box17503_12_gram752_left_eq : splitChild? row17503Orientation.signs box17503_12_gram740_right 0 0 1 10 (174951694146125) false = box17503_12_gram752_left := by decide +kernel

def box17503_12_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram740_right 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram752_right : Option (Grid 11) := box17503_12_gram752_rightRows.map Grid.ofRows
theorem box17503_12_gram752_right_eq : splitChild? row17503Orientation.signs box17503_12_gram740_right 0 0 1 10 (174951694146125) true = box17503_12_gram752_right := by decide +kernel

theorem box17503_12_gram803_run : box17503_12_gram637_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram637_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram637_right

def box17503_12_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_right 0 0 1 10 (150097408503960) false).map Grid.toRows)
def box17503_12_gram803_left : Option (Grid 11) := box17503_12_gram803_leftRows.map Grid.ofRows
theorem box17503_12_gram803_left_eq : splitChild? row17503Orientation.signs box17503_12_gram637_right 0 0 1 10 (150097408503960) false = box17503_12_gram803_left := by decide +kernel

def box17503_12_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram637_right 0 0 1 10 (150097408503960) true).map Grid.toRows)
def box17503_12_gram803_right : Option (Grid 11) := box17503_12_gram803_rightRows.map Grid.ofRows
theorem box17503_12_gram803_right_eq : splitChild? row17503Orientation.signs box17503_12_gram637_right 0 0 1 10 (150097408503960) true = box17503_12_gram803_right := by decide +kernel

theorem box17503_12_gram804_run : box17503_12_gram803_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram803_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram803_left

def box17503_12_gram804_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram803_left 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram804_left : Option (Grid 11) := box17503_12_gram804_leftRows.map Grid.ofRows
theorem box17503_12_gram804_left_eq : splitChild? row17503Orientation.signs box17503_12_gram803_left 0 0 8 10 (-150097408503961) false = box17503_12_gram804_left := by decide +kernel

def box17503_12_gram804_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram803_left 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram804_right : Option (Grid 11) := box17503_12_gram804_rightRows.map Grid.ofRows
theorem box17503_12_gram804_right_eq : splitChild? row17503Orientation.signs box17503_12_gram803_left 0 0 8 10 (-150097408503961) true = box17503_12_gram804_right := by decide +kernel

def box17503_12_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram804_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5))).map Grid.toRows)
def box17503_12_gram805_run0 : Option (Grid 11) := box17503_12_gram805_run0Rows.map Grid.ofRows
theorem box17503_12_gram805_run0_eq : (box17503_12_gram804_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5)) = box17503_12_gram805_run0 := by decide +kernel

theorem box17503_12_gram805_run : box17503_12_gram804_left.bind (run row17503Orientation.signs 5 0x82a5a28582a5a28582a5) = box17503_12_gram805_run0 :=
  box17503_12_gram805_run0_eq

def box17503_12_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram805_run0 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram805_left : Option (Grid 11) := box17503_12_gram805_leftRows.map Grid.ofRows
theorem box17503_12_gram805_left_eq : splitChild? row17503Orientation.signs box17503_12_gram805_run0 0 0 1 8 (151543329000110) false = box17503_12_gram805_left := by decide +kernel

def box17503_12_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram805_run0 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram805_right : Option (Grid 11) := box17503_12_gram805_rightRows.map Grid.ofRows
theorem box17503_12_gram805_right_eq : splitChild? row17503Orientation.signs box17503_12_gram805_run0 0 0 1 8 (151543329000110) true = box17503_12_gram805_right := by decide +kernel

def box17503_12_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram805_left.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
def box17503_12_gram806_run0 : Option (Grid 11) := box17503_12_gram806_run0Rows.map Grid.ofRows
theorem box17503_12_gram806_run0_eq : (box17503_12_gram805_left.bind (run row17503Orientation.signs 1 0x9381)) = box17503_12_gram806_run0 := by decide +kernel

theorem box17503_12_gram806_run : box17503_12_gram805_left.bind (run row17503Orientation.signs 1 0x9381) = box17503_12_gram806_run0 :=
  box17503_12_gram806_run0_eq

def box17503_12_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram806_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram806_left : Option (Grid 11) := box17503_12_gram806_leftRows.map Grid.ofRows
theorem box17503_12_gram806_left_eq : splitChild? row17503Orientation.signs box17503_12_gram806_run0 0 0 1 10 (125243122861795) false = box17503_12_gram806_left := by decide +kernel

def box17503_12_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram806_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram806_right : Option (Grid 11) := box17503_12_gram806_rightRows.map Grid.ofRows
theorem box17503_12_gram806_right_eq : splitChild? row17503Orientation.signs box17503_12_gram806_run0 0 0 1 10 (125243122861795) true = box17503_12_gram806_right := by decide +kernel

theorem box17503_12_gram860_run : box17503_12_gram804_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram804_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram804_right

def box17503_12_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram804_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram860_left : Option (Grid 11) := box17503_12_gram860_leftRows.map Grid.ofRows
theorem box17503_12_gram860_left_eq : splitChild? row17503Orientation.signs box17503_12_gram804_right 0 0 1 8 (151543329000110) false = box17503_12_gram860_left := by decide +kernel

def box17503_12_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram804_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram860_right : Option (Grid 11) := box17503_12_gram860_rightRows.map Grid.ofRows
theorem box17503_12_gram860_right_eq : splitChild? row17503Orientation.signs box17503_12_gram804_right 0 0 1 8 (151543329000110) true = box17503_12_gram860_right := by decide +kernel

theorem box17503_12_gram861_run : box17503_12_gram860_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram860_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram860_left

def box17503_12_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram860_left 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram861_left : Option (Grid 11) := box17503_12_gram861_leftRows.map Grid.ofRows
theorem box17503_12_gram861_left_eq : splitChild? row17503Orientation.signs box17503_12_gram860_left 0 0 1 10 (125243122861795) false = box17503_12_gram861_left := by decide +kernel

def box17503_12_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram860_left 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram861_right : Option (Grid 11) := box17503_12_gram861_rightRows.map Grid.ofRows
theorem box17503_12_gram861_right_eq : splitChild? row17503Orientation.signs box17503_12_gram860_left 0 0 1 10 (125243122861795) true = box17503_12_gram861_right := by decide +kernel

theorem box17503_12_gram862_run : box17503_12_gram861_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram861_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram861_left

def box17503_12_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram861_left 0 0 8 10 (-125243122861796) false).map Grid.toRows)
def box17503_12_gram862_left : Option (Grid 11) := box17503_12_gram862_leftRows.map Grid.ofRows
theorem box17503_12_gram862_left_eq : splitChild? row17503Orientation.signs box17503_12_gram861_left 0 0 8 10 (-125243122861796) false = box17503_12_gram862_left := by decide +kernel

def box17503_12_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram861_left 0 0 8 10 (-125243122861796) true).map Grid.toRows)
def box17503_12_gram862_right : Option (Grid 11) := box17503_12_gram862_rightRows.map Grid.ofRows
theorem box17503_12_gram862_right_eq : splitChild? row17503Orientation.signs box17503_12_gram861_left 0 0 8 10 (-125243122861796) true = box17503_12_gram862_right := by decide +kernel

def box17503_12_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram861_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_12_gram917_run0 : Option (Grid 11) := box17503_12_gram917_run0Rows.map Grid.ofRows
theorem box17503_12_gram917_run0_eq : (box17503_12_gram861_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram917_run0 := by decide +kernel

theorem box17503_12_gram917_run : box17503_12_gram861_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram917_run0 :=
  box17503_12_gram917_run0_eq

def box17503_12_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram917_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
def box17503_12_gram917_left : Option (Grid 11) := box17503_12_gram917_leftRows.map Grid.ofRows
theorem box17503_12_gram917_left_eq : splitChild? row17503Orientation.signs box17503_12_gram917_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram917_left := by decide +kernel

def box17503_12_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram917_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
def box17503_12_gram917_right : Option (Grid 11) := box17503_12_gram917_rightRows.map Grid.ofRows
theorem box17503_12_gram917_right_eq : splitChild? row17503Orientation.signs box17503_12_gram917_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram917_right := by decide +kernel

def box17503_12_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram860_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram976_run0 : Option (Grid 11) := box17503_12_gram976_run0Rows.map Grid.ofRows
theorem box17503_12_gram976_run0_eq : (box17503_12_gram860_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram976_run0 := by decide +kernel

theorem box17503_12_gram976_run : box17503_12_gram860_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram976_run0 :=
  box17503_12_gram976_run0_eq

def box17503_12_gram976_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram976_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram976_left : Option (Grid 11) := box17503_12_gram976_leftRows.map Grid.ofRows
theorem box17503_12_gram976_left_eq : splitChild? row17503Orientation.signs box17503_12_gram976_run0 0 0 1 10 (125243122861795) false = box17503_12_gram976_left := by decide +kernel

def box17503_12_gram976_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram976_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram976_right : Option (Grid 11) := box17503_12_gram976_rightRows.map Grid.ofRows
theorem box17503_12_gram976_right_eq : splitChild? row17503Orientation.signs box17503_12_gram976_run0 0 0 1 10 (125243122861795) true = box17503_12_gram976_right := by decide +kernel

theorem box17503_12_gram977_run : box17503_12_gram976_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram976_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram976_left

def box17503_12_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram976_left 0 0 8 10 (-125243122861796) false).map Grid.toRows)
def box17503_12_gram977_left : Option (Grid 11) := box17503_12_gram977_leftRows.map Grid.ofRows
theorem box17503_12_gram977_left_eq : splitChild? row17503Orientation.signs box17503_12_gram976_left 0 0 8 10 (-125243122861796) false = box17503_12_gram977_left := by decide +kernel

def box17503_12_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram976_left 0 0 8 10 (-125243122861796) true).map Grid.toRows)
def box17503_12_gram977_right : Option (Grid 11) := box17503_12_gram977_rightRows.map Grid.ofRows
theorem box17503_12_gram977_right_eq : splitChild? row17503Orientation.signs box17503_12_gram976_left 0 0 8 10 (-125243122861796) true = box17503_12_gram977_right := by decide +kernel

theorem box17503_12_gram1005_run : box17503_12_gram977_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram977_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram977_right

def box17503_12_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram977_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1005_left : Option (Grid 11) := box17503_12_gram1005_leftRows.map Grid.ofRows
theorem box17503_12_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_12_gram977_right 0 0 1 8 (175674654394200) false = box17503_12_gram1005_left := by decide +kernel

def box17503_12_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram977_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1005_right : Option (Grid 11) := box17503_12_gram1005_rightRows.map Grid.ofRows
theorem box17503_12_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_12_gram977_right 0 0 1 8 (175674654394200) true = box17503_12_gram1005_right := by decide +kernel

def box17503_12_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1005_right.bind (run row17503Orientation.signs 2 0x75a88431))).map Grid.toRows)
def box17503_12_gram1043_run0 : Option (Grid 11) := box17503_12_gram1043_run0Rows.map Grid.ofRows
theorem box17503_12_gram1043_run0_eq : (box17503_12_gram1005_right.bind (run row17503Orientation.signs 2 0x75a88431)) = box17503_12_gram1043_run0 := by decide +kernel

theorem box17503_12_gram1043_run : box17503_12_gram1005_right.bind (run row17503Orientation.signs 2 0x75a88431) = box17503_12_gram1043_run0 :=
  box17503_12_gram1043_run0_eq

def box17503_12_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1043_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
def box17503_12_gram1043_left : Option (Grid 11) := box17503_12_gram1043_leftRows.map Grid.ofRows
theorem box17503_12_gram1043_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1043_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1043_left := by decide +kernel

def box17503_12_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1043_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
def box17503_12_gram1043_right : Option (Grid 11) := box17503_12_gram1043_rightRows.map Grid.ofRows
theorem box17503_12_gram1043_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1043_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1043_right := by decide +kernel

theorem box17503_12_gram1109_run : box17503_12_gram803_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram803_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram803_right

def box17503_12_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram803_right 0 0 8 10 (-150097408503961) false).map Grid.toRows)
def box17503_12_gram1109_left : Option (Grid 11) := box17503_12_gram1109_leftRows.map Grid.ofRows
theorem box17503_12_gram1109_left_eq : splitChild? row17503Orientation.signs box17503_12_gram803_right 0 0 8 10 (-150097408503961) false = box17503_12_gram1109_left := by decide +kernel

def box17503_12_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram803_right 0 0 8 10 (-150097408503961) true).map Grid.toRows)
def box17503_12_gram1109_right : Option (Grid 11) := box17503_12_gram1109_rightRows.map Grid.ofRows
theorem box17503_12_gram1109_right_eq : splitChild? row17503Orientation.signs box17503_12_gram803_right 0 0 8 10 (-150097408503961) true = box17503_12_gram1109_right := by decide +kernel

theorem box17503_12_gram1111_run : box17503_12_gram1109_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1109_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1109_right

def box17503_12_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1109_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram1111_left : Option (Grid 11) := box17503_12_gram1111_leftRows.map Grid.ofRows
theorem box17503_12_gram1111_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1109_right 0 0 1 8 (151543329000110) false = box17503_12_gram1111_left := by decide +kernel

def box17503_12_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1109_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram1111_right : Option (Grid 11) := box17503_12_gram1111_rightRows.map Grid.ofRows
theorem box17503_12_gram1111_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1109_right 0 0 1 8 (151543329000110) true = box17503_12_gram1111_right := by decide +kernel

theorem box17503_12_gram1112_run : box17503_12_gram1111_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1111_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1111_left

def box17503_12_gram1112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1111_left 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram1112_left : Option (Grid 11) := box17503_12_gram1112_leftRows.map Grid.ofRows
theorem box17503_12_gram1112_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1111_left 0 0 1 10 (174951694146125) false = box17503_12_gram1112_left := by decide +kernel

def box17503_12_gram1112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1111_left 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram1112_right : Option (Grid 11) := box17503_12_gram1112_rightRows.map Grid.ofRows
theorem box17503_12_gram1112_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1111_left 0 0 1 10 (174951694146125) true = box17503_12_gram1112_right := by decide +kernel

def box17503_12_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1112_left.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
def box17503_12_gram1113_run0 : Option (Grid 11) := box17503_12_gram1113_run0Rows.map Grid.ofRows
theorem box17503_12_gram1113_run0_eq : (box17503_12_gram1112_left.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_12_gram1113_run0 := by decide +kernel

theorem box17503_12_gram1113_run : box17503_12_gram1112_left.bind (run row17503Orientation.signs 1 0x91a4) = box17503_12_gram1113_run0 :=
  box17503_12_gram1113_run0_eq

def box17503_12_gram1113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1113_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
def box17503_12_gram1113_left : Option (Grid 11) := box17503_12_gram1113_leftRows.map Grid.ofRows
theorem box17503_12_gram1113_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1113_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram1113_left := by decide +kernel

def box17503_12_gram1113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1113_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
def box17503_12_gram1113_right : Option (Grid 11) := box17503_12_gram1113_rightRows.map Grid.ofRows
theorem box17503_12_gram1113_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1113_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram1113_right := by decide +kernel

theorem box17503_12_gram1160_run : box17503_12_gram636_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram636_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram636_right

def box17503_12_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram636_right 0 0 1 8 (103280678211929) false).map Grid.toRows)
def box17503_12_gram1160_left : Option (Grid 11) := box17503_12_gram1160_leftRows.map Grid.ofRows
theorem box17503_12_gram1160_left_eq : splitChild? row17503Orientation.signs box17503_12_gram636_right 0 0 1 8 (103280678211929) false = box17503_12_gram1160_left := by decide +kernel

def box17503_12_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram636_right 0 0 1 8 (103280678211929) true).map Grid.toRows)
def box17503_12_gram1160_right : Option (Grid 11) := box17503_12_gram1160_rightRows.map Grid.ofRows
theorem box17503_12_gram1160_right_eq : splitChild? row17503Orientation.signs box17503_12_gram636_right 0 0 1 8 (103280678211929) true = box17503_12_gram1160_right := by decide +kernel

theorem box17503_12_gram1161_run : box17503_12_gram1160_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1160_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1160_left

def box17503_12_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1160_left 0 0 1 10 (150097408503960) false).map Grid.toRows)
def box17503_12_gram1161_left : Option (Grid 11) := box17503_12_gram1161_leftRows.map Grid.ofRows
theorem box17503_12_gram1161_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1160_left 0 0 1 10 (150097408503960) false = box17503_12_gram1161_left := by decide +kernel

def box17503_12_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1160_left 0 0 1 10 (150097408503960) true).map Grid.toRows)
def box17503_12_gram1161_right : Option (Grid 11) := box17503_12_gram1161_rightRows.map Grid.ofRows
theorem box17503_12_gram1161_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1160_left 0 0 1 10 (150097408503960) true = box17503_12_gram1161_right := by decide +kernel

theorem box17503_12_gram1226_run : box17503_12_gram1160_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1160_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1160_right

def box17503_12_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1160_right 0 0 1 10 (150097408503960) false).map Grid.toRows)
def box17503_12_gram1226_left : Option (Grid 11) := box17503_12_gram1226_leftRows.map Grid.ofRows
theorem box17503_12_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1160_right 0 0 1 10 (150097408503960) false = box17503_12_gram1226_left := by decide +kernel

def box17503_12_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1160_right 0 0 1 10 (150097408503960) true).map Grid.toRows)
def box17503_12_gram1226_right : Option (Grid 11) := box17503_12_gram1226_rightRows.map Grid.ofRows
theorem box17503_12_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1160_right 0 0 1 10 (150097408503960) true = box17503_12_gram1226_right := by decide +kernel

theorem box17503_12_gram1227_run : box17503_12_gram1226_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1226_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1226_left

def box17503_12_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1226_left 0 0 8 10 (-50680265935301) false).map Grid.toRows)
def box17503_12_gram1227_left : Option (Grid 11) := box17503_12_gram1227_leftRows.map Grid.ofRows
theorem box17503_12_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1226_left 0 0 8 10 (-50680265935301) false = box17503_12_gram1227_left := by decide +kernel

def box17503_12_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1226_left 0 0 8 10 (-50680265935301) true).map Grid.toRows)
def box17503_12_gram1227_right : Option (Grid 11) := box17503_12_gram1227_rightRows.map Grid.ofRows
theorem box17503_12_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1226_left 0 0 8 10 (-50680265935301) true = box17503_12_gram1227_right := by decide +kernel

theorem box17503_12_gram1228_run : box17503_12_gram1227_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1227_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1227_left

def box17503_12_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1227_left 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram1228_left : Option (Grid 11) := box17503_12_gram1228_leftRows.map Grid.ofRows
theorem box17503_12_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1227_left 0 0 1 8 (151543329000110) false = box17503_12_gram1228_left := by decide +kernel

def box17503_12_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1227_left 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram1228_right : Option (Grid 11) := box17503_12_gram1228_rightRows.map Grid.ofRows
theorem box17503_12_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1227_left 0 0 1 8 (151543329000110) true = box17503_12_gram1228_right := by decide +kernel

def box17503_12_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1228_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
def box17503_12_gram1229_run0 : Option (Grid 11) := box17503_12_gram1229_run0Rows.map Grid.ofRows
theorem box17503_12_gram1229_run0_eq : (box17503_12_gram1228_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_12_gram1229_run0 := by decide +kernel

theorem box17503_12_gram1229_run : box17503_12_gram1228_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_12_gram1229_run0 :=
  box17503_12_gram1229_run0_eq

def box17503_12_gram1229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1229_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram1229_left : Option (Grid 11) := box17503_12_gram1229_leftRows.map Grid.ofRows
theorem box17503_12_gram1229_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1229_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1229_left := by decide +kernel

def box17503_12_gram1229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1229_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram1229_right : Option (Grid 11) := box17503_12_gram1229_rightRows.map Grid.ofRows
theorem box17503_12_gram1229_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1229_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1229_right := by decide +kernel

def box17503_12_gram1298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1228_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram1298_run0 : Option (Grid 11) := box17503_12_gram1298_run0Rows.map Grid.ofRows
theorem box17503_12_gram1298_run0_eq : (box17503_12_gram1228_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram1298_run0 := by decide +kernel

theorem box17503_12_gram1298_run : box17503_12_gram1228_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram1298_run0 :=
  box17503_12_gram1298_run0_eq

def box17503_12_gram1298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1298_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram1298_left : Option (Grid 11) := box17503_12_gram1298_leftRows.map Grid.ofRows
theorem box17503_12_gram1298_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1298_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1298_left := by decide +kernel

def box17503_12_gram1298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1298_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram1298_right : Option (Grid 11) := box17503_12_gram1298_rightRows.map Grid.ofRows
theorem box17503_12_gram1298_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1298_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1298_right := by decide +kernel

theorem box17503_12_gram1299_run : box17503_12_gram1298_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1298_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1298_left

def box17503_12_gram1299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1298_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram1299_left : Option (Grid 11) := box17503_12_gram1299_leftRows.map Grid.ofRows
theorem box17503_12_gram1299_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1298_left 0 0 8 10 (-75534551577466) false = box17503_12_gram1299_left := by decide +kernel

def box17503_12_gram1299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1298_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram1299_right : Option (Grid 11) := box17503_12_gram1299_rightRows.map Grid.ofRows
theorem box17503_12_gram1299_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1298_left 0 0 8 10 (-75534551577466) true = box17503_12_gram1299_right := by decide +kernel

theorem box17503_12_gram1300_run : box17503_12_gram1299_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1299_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1299_left

def box17503_12_gram1300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1299_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1300_left : Option (Grid 11) := box17503_12_gram1300_leftRows.map Grid.ofRows
theorem box17503_12_gram1300_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1299_left 0 0 1 8 (175674654394200) false = box17503_12_gram1300_left := by decide +kernel

def box17503_12_gram1300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1299_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1300_right : Option (Grid 11) := box17503_12_gram1300_rightRows.map Grid.ofRows
theorem box17503_12_gram1300_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1299_left 0 0 1 8 (175674654394200) true = box17503_12_gram1300_right := by decide +kernel

def box17503_12_gram1324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1300_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram1324_run0 : Option (Grid 11) := box17503_12_gram1324_run0Rows.map Grid.ofRows
theorem box17503_12_gram1324_run0_eq : (box17503_12_gram1300_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram1324_run0 := by decide +kernel

theorem box17503_12_gram1324_run : box17503_12_gram1300_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram1324_run0 :=
  box17503_12_gram1324_run0_eq

def box17503_12_gram1324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1324_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
def box17503_12_gram1324_left : Option (Grid 11) := box17503_12_gram1324_leftRows.map Grid.ofRows
theorem box17503_12_gram1324_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1324_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1324_left := by decide +kernel

def box17503_12_gram1324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1324_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
def box17503_12_gram1324_right : Option (Grid 11) := box17503_12_gram1324_rightRows.map Grid.ofRows
theorem box17503_12_gram1324_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1324_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1324_right := by decide +kernel

def box17503_12_gram1350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1324_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4))).map Grid.toRows)
def box17503_12_gram1350_run0 : Option (Grid 11) := box17503_12_gram1350_run0Rows.map Grid.ofRows
theorem box17503_12_gram1350_run0_eq : (box17503_12_gram1324_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4)) = box17503_12_gram1350_run0 := by decide +kernel

theorem box17503_12_gram1350_run : box17503_12_gram1324_right.bind (run row17503Orientation.signs 4 0x938191a891a451a4) = box17503_12_gram1350_run0 :=
  box17503_12_gram1350_run0_eq

def box17503_12_gram1350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1350_run0 0 0 8 10 (-87961694398549) false).map Grid.toRows)
def box17503_12_gram1350_left : Option (Grid 11) := box17503_12_gram1350_leftRows.map Grid.ofRows
theorem box17503_12_gram1350_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1350_run0 0 0 8 10 (-87961694398549) false = box17503_12_gram1350_left := by decide +kernel

def box17503_12_gram1350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1350_run0 0 0 8 10 (-87961694398549) true).map Grid.toRows)
def box17503_12_gram1350_right : Option (Grid 11) := box17503_12_gram1350_rightRows.map Grid.ofRows
theorem box17503_12_gram1350_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1350_run0 0 0 8 10 (-87961694398549) true = box17503_12_gram1350_right := by decide +kernel

theorem box17503_12_gram1381_run : box17503_12_gram1299_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1299_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1299_right

def box17503_12_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1299_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1381_left : Option (Grid 11) := box17503_12_gram1381_leftRows.map Grid.ofRows
theorem box17503_12_gram1381_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1299_right 0 0 1 8 (175674654394200) false = box17503_12_gram1381_left := by decide +kernel

def box17503_12_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1299_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1381_right : Option (Grid 11) := box17503_12_gram1381_rightRows.map Grid.ofRows
theorem box17503_12_gram1381_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1299_right 0 0 1 8 (175674654394200) true = box17503_12_gram1381_right := by decide +kernel

def box17503_12_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1381_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram1397_run0 : Option (Grid 11) := box17503_12_gram1397_run0Rows.map Grid.ofRows
theorem box17503_12_gram1397_run0_eq : (box17503_12_gram1381_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram1397_run0 := by decide +kernel

theorem box17503_12_gram1397_run : box17503_12_gram1381_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram1397_run0 :=
  box17503_12_gram1397_run0_eq

def box17503_12_gram1397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1397_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
def box17503_12_gram1397_left : Option (Grid 11) := box17503_12_gram1397_leftRows.map Grid.ofRows
theorem box17503_12_gram1397_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1397_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1397_left := by decide +kernel

def box17503_12_gram1397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1397_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
def box17503_12_gram1397_right : Option (Grid 11) := box17503_12_gram1397_rightRows.map Grid.ofRows
theorem box17503_12_gram1397_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1397_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1397_right := by decide +kernel

def box17503_12_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1298_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box17503_12_gram1440_run0 : Option (Grid 11) := box17503_12_gram1440_run0Rows.map Grid.ofRows
theorem box17503_12_gram1440_run0_eq : (box17503_12_gram1298_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_12_gram1440_run0 := by decide +kernel

theorem box17503_12_gram1440_run : box17503_12_gram1298_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_12_gram1440_run0 :=
  box17503_12_gram1440_run0_eq

def box17503_12_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram1440_left : Option (Grid 11) := box17503_12_gram1440_leftRows.map Grid.ofRows
theorem box17503_12_gram1440_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1440_left := by decide +kernel

def box17503_12_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram1440_right : Option (Grid 11) := box17503_12_gram1440_rightRows.map Grid.ofRows
theorem box17503_12_gram1440_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1440_right := by decide +kernel

theorem box17503_12_gram1441_run : box17503_12_gram1440_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1440_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1440_left

def box17503_12_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1441_left : Option (Grid 11) := box17503_12_gram1441_leftRows.map Grid.ofRows
theorem box17503_12_gram1441_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_left 0 0 1 8 (175674654394200) false = box17503_12_gram1441_left := by decide +kernel

def box17503_12_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1441_right : Option (Grid 11) := box17503_12_gram1441_rightRows.map Grid.ofRows
theorem box17503_12_gram1441_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_left 0 0 1 8 (175674654394200) true = box17503_12_gram1441_right := by decide +kernel

theorem box17503_12_gram1442_run : box17503_12_gram1441_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1441_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1441_left

def box17503_12_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1441_left 0 0 1 10 (137670265682877) false).map Grid.toRows)
def box17503_12_gram1442_left : Option (Grid 11) := box17503_12_gram1442_leftRows.map Grid.ofRows
theorem box17503_12_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1441_left 0 0 1 10 (137670265682877) false = box17503_12_gram1442_left := by decide +kernel

def box17503_12_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1441_left 0 0 1 10 (137670265682877) true).map Grid.toRows)
def box17503_12_gram1442_right : Option (Grid 11) := box17503_12_gram1442_rightRows.map Grid.ofRows
theorem box17503_12_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1441_left 0 0 1 10 (137670265682877) true = box17503_12_gram1442_right := by decide +kernel

def box17503_12_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1441_right.bind (run row17503Orientation.signs 7 0x9381a31091a851a8a08184318031))).map Grid.toRows)
def box17503_12_gram1485_run0 : Option (Grid 11) := box17503_12_gram1485_run0Rows.map Grid.ofRows
theorem box17503_12_gram1485_run0_eq : (box17503_12_gram1441_right.bind (run row17503Orientation.signs 7 0x9381a31091a851a8a08184318031)) = box17503_12_gram1485_run0 := by decide +kernel

theorem box17503_12_gram1485_run : box17503_12_gram1441_right.bind (run row17503Orientation.signs 7 0x9381a31091a851a8a08184318031) = box17503_12_gram1485_run0 :=
  box17503_12_gram1485_run0_eq

def box17503_12_gram1485_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1485_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
def box17503_12_gram1485_left : Option (Grid 11) := box17503_12_gram1485_leftRows.map Grid.ofRows
theorem box17503_12_gram1485_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1485_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1485_left := by decide +kernel

def box17503_12_gram1485_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1485_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
def box17503_12_gram1485_right : Option (Grid 11) := box17503_12_gram1485_rightRows.map Grid.ofRows
theorem box17503_12_gram1485_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1485_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1485_right := by decide +kernel

theorem box17503_12_gram1512_run : box17503_12_gram1440_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1440_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1440_right

def box17503_12_gram1512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1512_left : Option (Grid 11) := box17503_12_gram1512_leftRows.map Grid.ofRows
theorem box17503_12_gram1512_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_right 0 0 1 8 (175674654394200) false = box17503_12_gram1512_left := by decide +kernel

def box17503_12_gram1512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1440_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1512_right : Option (Grid 11) := box17503_12_gram1512_rightRows.map Grid.ofRows
theorem box17503_12_gram1512_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1440_right 0 0 1 8 (175674654394200) true = box17503_12_gram1512_right := by decide +kernel

def box17503_12_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1512_right.bind (run row17503Orientation.signs 3 0x938191a88431))).map Grid.toRows)
def box17503_12_gram1532_run0 : Option (Grid 11) := box17503_12_gram1532_run0Rows.map Grid.ofRows
theorem box17503_12_gram1532_run0_eq : (box17503_12_gram1512_right.bind (run row17503Orientation.signs 3 0x938191a88431)) = box17503_12_gram1532_run0 := by decide +kernel

theorem box17503_12_gram1532_run : box17503_12_gram1512_right.bind (run row17503Orientation.signs 3 0x938191a88431) = box17503_12_gram1532_run0 :=
  box17503_12_gram1532_run0_eq

def box17503_12_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1532_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
def box17503_12_gram1532_left : Option (Grid 11) := box17503_12_gram1532_leftRows.map Grid.ofRows
theorem box17503_12_gram1532_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1532_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1532_left := by decide +kernel

def box17503_12_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1532_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
def box17503_12_gram1532_right : Option (Grid 11) := box17503_12_gram1532_rightRows.map Grid.ofRows
theorem box17503_12_gram1532_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1532_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1532_right := by decide +kernel

theorem box17503_12_gram1533_run : box17503_12_gram1532_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1532_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1532_left

def box17503_12_gram1533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1532_left 0 0 8 10 (-63107408756384) false).map Grid.toRows)
def box17503_12_gram1533_left : Option (Grid 11) := box17503_12_gram1533_leftRows.map Grid.ofRows
theorem box17503_12_gram1533_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1532_left 0 0 8 10 (-63107408756384) false = box17503_12_gram1533_left := by decide +kernel

def box17503_12_gram1533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1532_left 0 0 8 10 (-63107408756384) true).map Grid.toRows)
def box17503_12_gram1533_right : Option (Grid 11) := box17503_12_gram1533_rightRows.map Grid.ofRows
theorem box17503_12_gram1533_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1532_left 0 0 8 10 (-63107408756384) true = box17503_12_gram1533_right := by decide +kernel

theorem box17503_12_gram1581_run : box17503_12_gram1227_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1227_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1227_right

def box17503_12_gram1581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1227_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram1581_left : Option (Grid 11) := box17503_12_gram1581_leftRows.map Grid.ofRows
theorem box17503_12_gram1581_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1227_right 0 0 1 8 (151543329000110) false = box17503_12_gram1581_left := by decide +kernel

def box17503_12_gram1581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1227_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram1581_right : Option (Grid 11) := box17503_12_gram1581_rightRows.map Grid.ofRows
theorem box17503_12_gram1581_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1227_right 0 0 1 8 (151543329000110) true = box17503_12_gram1581_right := by decide +kernel

def box17503_12_gram1582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1581_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_12_gram1582_run0 : Option (Grid 11) := box17503_12_gram1582_run0Rows.map Grid.ofRows
theorem box17503_12_gram1582_run0_eq : (box17503_12_gram1581_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1582_run0 := by decide +kernel

theorem box17503_12_gram1582_run : box17503_12_gram1581_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1582_run0 :=
  box17503_12_gram1582_run0_eq

def box17503_12_gram1582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1582_run0 0 0 8 10 (-25825980293136) false).map Grid.toRows)
def box17503_12_gram1582_left : Option (Grid 11) := box17503_12_gram1582_leftRows.map Grid.ofRows
theorem box17503_12_gram1582_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1582_run0 0 0 8 10 (-25825980293136) false = box17503_12_gram1582_left := by decide +kernel

def box17503_12_gram1582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1582_run0 0 0 8 10 (-25825980293136) true).map Grid.toRows)
def box17503_12_gram1582_right : Option (Grid 11) := box17503_12_gram1582_rightRows.map Grid.ofRows
theorem box17503_12_gram1582_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1582_run0 0 0 8 10 (-25825980293136) true = box17503_12_gram1582_right := by decide +kernel

def box17503_12_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1581_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_12_gram1631_run0 : Option (Grid 11) := box17503_12_gram1631_run0Rows.map Grid.ofRows
theorem box17503_12_gram1631_run0_eq : (box17503_12_gram1581_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1631_run0 := by decide +kernel

theorem box17503_12_gram1631_run : box17503_12_gram1581_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1631_run0 :=
  box17503_12_gram1631_run0_eq

def box17503_12_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1631_run0 0 0 8 10 (-25825980293136) false).map Grid.toRows)
def box17503_12_gram1631_left : Option (Grid 11) := box17503_12_gram1631_leftRows.map Grid.ofRows
theorem box17503_12_gram1631_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1631_run0 0 0 8 10 (-25825980293136) false = box17503_12_gram1631_left := by decide +kernel

def box17503_12_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1631_run0 0 0 8 10 (-25825980293136) true).map Grid.toRows)
def box17503_12_gram1631_right : Option (Grid 11) := box17503_12_gram1631_rightRows.map Grid.ofRows
theorem box17503_12_gram1631_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1631_run0 0 0 8 10 (-25825980293136) true = box17503_12_gram1631_right := by decide +kernel

theorem box17503_12_gram1632_run : box17503_12_gram1631_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1631_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1631_left

def box17503_12_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1631_left 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram1632_left : Option (Grid 11) := box17503_12_gram1632_leftRows.map Grid.ofRows
theorem box17503_12_gram1632_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1631_left 0 0 1 10 (125243122861795) false = box17503_12_gram1632_left := by decide +kernel

def box17503_12_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1631_left 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram1632_right : Option (Grid 11) := box17503_12_gram1632_rightRows.map Grid.ofRows
theorem box17503_12_gram1632_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1631_left 0 0 1 10 (125243122861795) true = box17503_12_gram1632_right := by decide +kernel

theorem box17503_12_gram1633_run : box17503_12_gram1632_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1632_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1632_left

def box17503_12_gram1633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1632_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1633_left : Option (Grid 11) := box17503_12_gram1633_leftRows.map Grid.ofRows
theorem box17503_12_gram1633_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1632_left 0 0 1 8 (175674654394200) false = box17503_12_gram1633_left := by decide +kernel

def box17503_12_gram1633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1632_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1633_right : Option (Grid 11) := box17503_12_gram1633_rightRows.map Grid.ofRows
theorem box17503_12_gram1633_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1632_left 0 0 1 8 (175674654394200) true = box17503_12_gram1633_right := by decide +kernel

def box17503_12_gram1645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1633_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram1645_run0 : Option (Grid 11) := box17503_12_gram1645_run0Rows.map Grid.ofRows
theorem box17503_12_gram1645_run0_eq : (box17503_12_gram1633_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram1645_run0 := by decide +kernel

theorem box17503_12_gram1645_run : box17503_12_gram1633_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram1645_run0 :=
  box17503_12_gram1645_run0_eq

def box17503_12_gram1645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1645_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
def box17503_12_gram1645_left : Option (Grid 11) := box17503_12_gram1645_leftRows.map Grid.ofRows
theorem box17503_12_gram1645_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1645_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1645_left := by decide +kernel

def box17503_12_gram1645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1645_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
def box17503_12_gram1645_right : Option (Grid 11) := box17503_12_gram1645_rightRows.map Grid.ofRows
theorem box17503_12_gram1645_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1645_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1645_right := by decide +kernel

def box17503_12_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1632_right.bind (run row17503Orientation.signs 3 0x91a451a4a041))).map Grid.toRows)
def box17503_12_gram1680_run0 : Option (Grid 11) := box17503_12_gram1680_run0Rows.map Grid.ofRows
theorem box17503_12_gram1680_run0_eq : (box17503_12_gram1632_right.bind (run row17503Orientation.signs 3 0x91a451a4a041)) = box17503_12_gram1680_run0 := by decide +kernel

theorem box17503_12_gram1680_run : box17503_12_gram1632_right.bind (run row17503Orientation.signs 3 0x91a451a4a041) = box17503_12_gram1680_run0 :=
  box17503_12_gram1680_run0_eq

def box17503_12_gram1680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1680_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1680_left : Option (Grid 11) := box17503_12_gram1680_leftRows.map Grid.ofRows
theorem box17503_12_gram1680_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1680_run0 0 0 1 8 (175674654394200) false = box17503_12_gram1680_left := by decide +kernel

def box17503_12_gram1680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1680_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1680_right : Option (Grid 11) := box17503_12_gram1680_rightRows.map Grid.ofRows
theorem box17503_12_gram1680_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1680_run0 0 0 1 8 (175674654394200) true = box17503_12_gram1680_right := by decide +kernel

def box17503_12_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1680_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
def box17503_12_gram1704_run0 : Option (Grid 11) := box17503_12_gram1704_run0Rows.map Grid.ofRows
theorem box17503_12_gram1704_run0_eq : (box17503_12_gram1680_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_12_gram1704_run0 := by decide +kernel

theorem box17503_12_gram1704_run : box17503_12_gram1680_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_12_gram1704_run0 :=
  box17503_12_gram1704_run0_eq

def box17503_12_gram1704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1704_run0 0 0 1 10 (137670265682877) false).map Grid.toRows)
def box17503_12_gram1704_left : Option (Grid 11) := box17503_12_gram1704_leftRows.map Grid.ofRows
theorem box17503_12_gram1704_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1704_run0 0 0 1 10 (137670265682877) false = box17503_12_gram1704_left := by decide +kernel

def box17503_12_gram1704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1704_run0 0 0 1 10 (137670265682877) true).map Grid.toRows)
def box17503_12_gram1704_right : Option (Grid 11) := box17503_12_gram1704_rightRows.map Grid.ofRows
theorem box17503_12_gram1704_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1704_run0 0 0 1 10 (137670265682877) true = box17503_12_gram1704_right := by decide +kernel

def box17503_12_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1631_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
def box17503_12_gram1745_run0 : Option (Grid 11) := box17503_12_gram1745_run0Rows.map Grid.ofRows
theorem box17503_12_gram1745_run0_eq : (box17503_12_gram1631_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_12_gram1745_run0 := by decide +kernel

theorem box17503_12_gram1745_run : box17503_12_gram1631_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_12_gram1745_run0 :=
  box17503_12_gram1745_run0_eq

def box17503_12_gram1745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1745_run0 0 0 1 10 (125243122861795) false).map Grid.toRows)
def box17503_12_gram1745_left : Option (Grid 11) := box17503_12_gram1745_leftRows.map Grid.ofRows
theorem box17503_12_gram1745_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1745_run0 0 0 1 10 (125243122861795) false = box17503_12_gram1745_left := by decide +kernel

def box17503_12_gram1745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1745_run0 0 0 1 10 (125243122861795) true).map Grid.toRows)
def box17503_12_gram1745_right : Option (Grid 11) := box17503_12_gram1745_rightRows.map Grid.ofRows
theorem box17503_12_gram1745_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1745_run0 0 0 1 10 (125243122861795) true = box17503_12_gram1745_right := by decide +kernel

theorem box17503_12_gram1746_run : box17503_12_gram1745_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1745_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1745_left

def box17503_12_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1745_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1746_left : Option (Grid 11) := box17503_12_gram1746_leftRows.map Grid.ofRows
theorem box17503_12_gram1746_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1745_left 0 0 1 8 (175674654394200) false = box17503_12_gram1746_left := by decide +kernel

def box17503_12_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1745_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1746_right : Option (Grid 11) := box17503_12_gram1746_rightRows.map Grid.ofRows
theorem box17503_12_gram1746_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1745_left 0 0 1 8 (175674654394200) true = box17503_12_gram1746_right := by decide +kernel

def box17503_12_gram1775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1745_right.bind (run row17503Orientation.signs 6 0x84a554a151a891a451a4a041))).map Grid.toRows)
def box17503_12_gram1775_run0 : Option (Grid 11) := box17503_12_gram1775_run0Rows.map Grid.ofRows
theorem box17503_12_gram1775_run0_eq : (box17503_12_gram1745_right.bind (run row17503Orientation.signs 6 0x84a554a151a891a451a4a041)) = box17503_12_gram1775_run0 := by decide +kernel

theorem box17503_12_gram1775_run : box17503_12_gram1745_right.bind (run row17503Orientation.signs 6 0x84a554a151a891a451a4a041) = box17503_12_gram1775_run0 :=
  box17503_12_gram1775_run0_eq

def box17503_12_gram1775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1775_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1775_left : Option (Grid 11) := box17503_12_gram1775_leftRows.map Grid.ofRows
theorem box17503_12_gram1775_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1775_run0 0 0 1 8 (175674654394200) false = box17503_12_gram1775_left := by decide +kernel

def box17503_12_gram1775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1775_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1775_right : Option (Grid 11) := box17503_12_gram1775_rightRows.map Grid.ofRows
theorem box17503_12_gram1775_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1775_run0 0 0 1 8 (175674654394200) true = box17503_12_gram1775_right := by decide +kernel

def box17503_12_gram1801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1775_right.bind (run row17503Orientation.signs 4 0x9381918343818431))).map Grid.toRows)
def box17503_12_gram1801_run0 : Option (Grid 11) := box17503_12_gram1801_run0Rows.map Grid.ofRows
theorem box17503_12_gram1801_run0_eq : (box17503_12_gram1775_right.bind (run row17503Orientation.signs 4 0x9381918343818431)) = box17503_12_gram1801_run0 := by decide +kernel

theorem box17503_12_gram1801_run : box17503_12_gram1775_right.bind (run row17503Orientation.signs 4 0x9381918343818431) = box17503_12_gram1801_run0 :=
  box17503_12_gram1801_run0_eq

def box17503_12_gram1801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1801_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
def box17503_12_gram1801_left : Option (Grid 11) := box17503_12_gram1801_leftRows.map Grid.ofRows
theorem box17503_12_gram1801_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1801_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram1801_left := by decide +kernel

def box17503_12_gram1801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1801_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
def box17503_12_gram1801_right : Option (Grid 11) := box17503_12_gram1801_rightRows.map Grid.ofRows
theorem box17503_12_gram1801_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1801_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram1801_right := by decide +kernel

def box17503_12_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1226_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_12_gram1832_run0 : Option (Grid 11) := box17503_12_gram1832_run0Rows.map Grid.ofRows
theorem box17503_12_gram1832_run0_eq : (box17503_12_gram1226_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram1832_run0 := by decide +kernel

theorem box17503_12_gram1832_run : box17503_12_gram1226_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram1832_run0 :=
  box17503_12_gram1832_run0_eq

def box17503_12_gram1832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_run0 0 0 8 10 (-50680265935301) false).map Grid.toRows)
def box17503_12_gram1832_left : Option (Grid 11) := box17503_12_gram1832_leftRows.map Grid.ofRows
theorem box17503_12_gram1832_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_run0 0 0 8 10 (-50680265935301) false = box17503_12_gram1832_left := by decide +kernel

def box17503_12_gram1832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_run0 0 0 8 10 (-50680265935301) true).map Grid.toRows)
def box17503_12_gram1832_right : Option (Grid 11) := box17503_12_gram1832_rightRows.map Grid.ofRows
theorem box17503_12_gram1832_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_run0 0 0 8 10 (-50680265935301) true = box17503_12_gram1832_right := by decide +kernel

theorem box17503_12_gram1833_run : box17503_12_gram1832_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1832_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1832_left

def box17503_12_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_left 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram1833_left : Option (Grid 11) := box17503_12_gram1833_leftRows.map Grid.ofRows
theorem box17503_12_gram1833_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_left 0 0 1 8 (151543329000110) false = box17503_12_gram1833_left := by decide +kernel

def box17503_12_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_left 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram1833_right : Option (Grid 11) := box17503_12_gram1833_rightRows.map Grid.ofRows
theorem box17503_12_gram1833_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_left 0 0 1 8 (151543329000110) true = box17503_12_gram1833_right := by decide +kernel

theorem box17503_12_gram1834_run : box17503_12_gram1833_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1833_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1833_left

def box17503_12_gram1834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1833_left 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram1834_left : Option (Grid 11) := box17503_12_gram1834_leftRows.map Grid.ofRows
theorem box17503_12_gram1834_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1833_left 0 0 1 10 (174951694146125) false = box17503_12_gram1834_left := by decide +kernel

def box17503_12_gram1834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1833_left 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram1834_right : Option (Grid 11) := box17503_12_gram1834_rightRows.map Grid.ofRows
theorem box17503_12_gram1834_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1833_left 0 0 1 10 (174951694146125) true = box17503_12_gram1834_right := by decide +kernel

theorem box17503_12_gram1835_run : box17503_12_gram1834_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1834_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1834_left

def box17503_12_gram1835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1834_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram1835_left : Option (Grid 11) := box17503_12_gram1835_leftRows.map Grid.ofRows
theorem box17503_12_gram1835_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1834_left 0 0 8 10 (-75534551577466) false = box17503_12_gram1835_left := by decide +kernel

def box17503_12_gram1835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1834_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram1835_right : Option (Grid 11) := box17503_12_gram1835_rightRows.map Grid.ofRows
theorem box17503_12_gram1835_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1834_left 0 0 8 10 (-75534551577466) true = box17503_12_gram1835_right := by decide +kernel

def box17503_12_gram1892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1834_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
def box17503_12_gram1892_run0 : Option (Grid 11) := box17503_12_gram1892_run0Rows.map Grid.ofRows
theorem box17503_12_gram1892_run0_eq : (box17503_12_gram1834_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_12_gram1892_run0 := by decide +kernel

theorem box17503_12_gram1892_run : box17503_12_gram1834_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_12_gram1892_run0 :=
  box17503_12_gram1892_run0_eq

def box17503_12_gram1892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1892_run0 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram1892_left : Option (Grid 11) := box17503_12_gram1892_leftRows.map Grid.ofRows
theorem box17503_12_gram1892_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1892_run0 0 0 8 10 (-75534551577466) false = box17503_12_gram1892_left := by decide +kernel

def box17503_12_gram1892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1892_run0 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram1892_right : Option (Grid 11) := box17503_12_gram1892_rightRows.map Grid.ofRows
theorem box17503_12_gram1892_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1892_run0 0 0 8 10 (-75534551577466) true = box17503_12_gram1892_right := by decide +kernel

theorem box17503_12_gram1931_run : box17503_12_gram1833_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1833_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1833_right

def box17503_12_gram1931_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1833_right 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram1931_left : Option (Grid 11) := box17503_12_gram1931_leftRows.map Grid.ofRows
theorem box17503_12_gram1931_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1833_right 0 0 1 10 (174951694146125) false = box17503_12_gram1931_left := by decide +kernel

def box17503_12_gram1931_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1833_right 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram1931_right : Option (Grid 11) := box17503_12_gram1931_rightRows.map Grid.ofRows
theorem box17503_12_gram1931_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1833_right 0 0 1 10 (174951694146125) true = box17503_12_gram1931_right := by decide +kernel

theorem box17503_12_gram1932_run : box17503_12_gram1931_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1931_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1931_left

def box17503_12_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1931_left 0 0 8 10 (-75534551577466) false).map Grid.toRows)
def box17503_12_gram1932_left : Option (Grid 11) := box17503_12_gram1932_leftRows.map Grid.ofRows
theorem box17503_12_gram1932_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1931_left 0 0 8 10 (-75534551577466) false = box17503_12_gram1932_left := by decide +kernel

def box17503_12_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1931_left 0 0 8 10 (-75534551577466) true).map Grid.toRows)
def box17503_12_gram1932_right : Option (Grid 11) := box17503_12_gram1932_rightRows.map Grid.ofRows
theorem box17503_12_gram1932_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1931_left 0 0 8 10 (-75534551577466) true = box17503_12_gram1932_right := by decide +kernel

theorem box17503_12_gram1948_run : box17503_12_gram1932_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1932_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1932_right

def box17503_12_gram1948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1932_right 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram1948_left : Option (Grid 11) := box17503_12_gram1948_leftRows.map Grid.ofRows
theorem box17503_12_gram1948_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1932_right 0 0 1 8 (175674654394200) false = box17503_12_gram1948_left := by decide +kernel

def box17503_12_gram1948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1932_right 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram1948_right : Option (Grid 11) := box17503_12_gram1948_rightRows.map Grid.ofRows
theorem box17503_12_gram1948_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1932_right 0 0 1 8 (175674654394200) true = box17503_12_gram1948_right := by decide +kernel

theorem box17503_12_gram1986_run : box17503_12_gram1832_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1832_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1832_right

def box17503_12_gram1986_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_right 0 0 1 8 (151543329000110) false).map Grid.toRows)
def box17503_12_gram1986_left : Option (Grid 11) := box17503_12_gram1986_leftRows.map Grid.ofRows
theorem box17503_12_gram1986_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_right 0 0 1 8 (151543329000110) false = box17503_12_gram1986_left := by decide +kernel

def box17503_12_gram1986_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1832_right 0 0 1 8 (151543329000110) true).map Grid.toRows)
def box17503_12_gram1986_right : Option (Grid 11) := box17503_12_gram1986_rightRows.map Grid.ofRows
theorem box17503_12_gram1986_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1832_right 0 0 1 8 (151543329000110) true = box17503_12_gram1986_right := by decide +kernel

def box17503_12_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1986_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
def box17503_12_gram1987_run0 : Option (Grid 11) := box17503_12_gram1987_run0Rows.map Grid.ofRows
theorem box17503_12_gram1987_run0_eq : (box17503_12_gram1986_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_12_gram1987_run0 := by decide +kernel

theorem box17503_12_gram1987_run : box17503_12_gram1986_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_12_gram1987_run0 :=
  box17503_12_gram1987_run0_eq

def box17503_12_gram1987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1987_run0 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram1987_left : Option (Grid 11) := box17503_12_gram1987_leftRows.map Grid.ofRows
theorem box17503_12_gram1987_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1987_run0 0 0 1 10 (174951694146125) false = box17503_12_gram1987_left := by decide +kernel

def box17503_12_gram1987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1987_run0 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram1987_right : Option (Grid 11) := box17503_12_gram1987_rightRows.map Grid.ofRows
theorem box17503_12_gram1987_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1987_run0 0 0 1 10 (174951694146125) true = box17503_12_gram1987_right := by decide +kernel

def box17503_12_gram2027_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1987_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
def box17503_12_gram2027_run0 : Option (Grid 11) := box17503_12_gram2027_run0Rows.map Grid.ofRows
theorem box17503_12_gram2027_run0_eq : (box17503_12_gram1987_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_12_gram2027_run0 := by decide +kernel

theorem box17503_12_gram2027_run : box17503_12_gram1987_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_12_gram2027_run0 :=
  box17503_12_gram2027_run0_eq

def box17503_12_gram2027_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_run0 0 0 8 10 (-25825980293136) false).map Grid.toRows)
def box17503_12_gram2027_left : Option (Grid 11) := box17503_12_gram2027_leftRows.map Grid.ofRows
theorem box17503_12_gram2027_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_run0 0 0 8 10 (-25825980293136) false = box17503_12_gram2027_left := by decide +kernel

def box17503_12_gram2027_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2027_run0 0 0 8 10 (-25825980293136) true).map Grid.toRows)
def box17503_12_gram2027_right : Option (Grid 11) := box17503_12_gram2027_rightRows.map Grid.ofRows
theorem box17503_12_gram2027_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2027_run0 0 0 8 10 (-25825980293136) true = box17503_12_gram2027_right := by decide +kernel

theorem box17503_12_gram2074_run : box17503_12_gram1986_right.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram1986_right :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram1986_right

def box17503_12_gram2074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1986_right 0 0 1 10 (174951694146125) false).map Grid.toRows)
def box17503_12_gram2074_left : Option (Grid 11) := box17503_12_gram2074_leftRows.map Grid.ofRows
theorem box17503_12_gram2074_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1986_right 0 0 1 10 (174951694146125) false = box17503_12_gram2074_left := by decide +kernel

def box17503_12_gram2074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1986_right 0 0 1 10 (174951694146125) true).map Grid.toRows)
def box17503_12_gram2074_right : Option (Grid 11) := box17503_12_gram2074_rightRows.map Grid.ofRows
theorem box17503_12_gram2074_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1986_right 0 0 1 10 (174951694146125) true = box17503_12_gram2074_right := by decide +kernel

def box17503_12_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2074_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
def box17503_12_gram2075_run0 : Option (Grid 11) := box17503_12_gram2075_run0Rows.map Grid.ofRows
theorem box17503_12_gram2075_run0_eq : (box17503_12_gram2074_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_12_gram2075_run0 := by decide +kernel

theorem box17503_12_gram2075_run : box17503_12_gram2074_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_12_gram2075_run0 :=
  box17503_12_gram2075_run0_eq

def box17503_12_gram2075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2075_run0 0 0 8 10 (-25825980293136) false).map Grid.toRows)
def box17503_12_gram2075_left : Option (Grid 11) := box17503_12_gram2075_leftRows.map Grid.ofRows
theorem box17503_12_gram2075_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2075_run0 0 0 8 10 (-25825980293136) false = box17503_12_gram2075_left := by decide +kernel

def box17503_12_gram2075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2075_run0 0 0 8 10 (-25825980293136) true).map Grid.toRows)
def box17503_12_gram2075_right : Option (Grid 11) := box17503_12_gram2075_rightRows.map Grid.ofRows
theorem box17503_12_gram2075_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2075_run0 0 0 8 10 (-25825980293136) true = box17503_12_gram2075_right := by decide +kernel

theorem box17503_12_gram2076_run : box17503_12_gram2075_left.bind (run row17503Orientation.signs 0 0x0) = box17503_12_gram2075_left :=
  run_from_zero row17503Orientation.signs 0 box17503_12_gram2075_left

def box17503_12_gram2076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2075_left 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram2076_left : Option (Grid 11) := box17503_12_gram2076_leftRows.map Grid.ofRows
theorem box17503_12_gram2076_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2075_left 0 0 1 8 (175674654394200) false = box17503_12_gram2076_left := by decide +kernel

def box17503_12_gram2076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2075_left 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram2076_right : Option (Grid 11) := box17503_12_gram2076_rightRows.map Grid.ofRows
theorem box17503_12_gram2076_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2075_left 0 0 1 8 (175674654394200) true = box17503_12_gram2076_right := by decide +kernel

def box17503_12_gram2115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2075_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
def box17503_12_gram2115_run0 : Option (Grid 11) := box17503_12_gram2115_run0Rows.map Grid.ofRows
theorem box17503_12_gram2115_run0_eq : (box17503_12_gram2075_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_12_gram2115_run0 := by decide +kernel

theorem box17503_12_gram2115_run : box17503_12_gram2075_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_12_gram2115_run0 :=
  box17503_12_gram2115_run0_eq

def box17503_12_gram2115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2115_run0 0 0 1 8 (175674654394200) false).map Grid.toRows)
def box17503_12_gram2115_left : Option (Grid 11) := box17503_12_gram2115_leftRows.map Grid.ofRows
theorem box17503_12_gram2115_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2115_run0 0 0 1 8 (175674654394200) false = box17503_12_gram2115_left := by decide +kernel

def box17503_12_gram2115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2115_run0 0 0 1 8 (175674654394200) true).map Grid.toRows)
def box17503_12_gram2115_right : Option (Grid 11) := box17503_12_gram2115_rightRows.map Grid.ofRows
theorem box17503_12_gram2115_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2115_run0 0 0 1 8 (175674654394200) true = box17503_12_gram2115_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
