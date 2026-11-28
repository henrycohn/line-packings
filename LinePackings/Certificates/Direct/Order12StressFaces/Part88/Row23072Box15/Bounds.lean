module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box23072_15_start : Option (Grid 12) := box23072_15_startRows.map Grid.ofRows
theorem box23072_15_start_eq : (some (angleStart row23072Pattern row23072Cuts (209329421742506, 209698857649439))) = box23072_15_start := by decide +kernel

def box23072_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_start.bind (run row23072Orientation.signs 14 0x80515021a064215364902130321064a942a671852185b275a964a062))).map Grid.toRows)
def box23072_15_gram0_run0 : Option (Grid 12) := box23072_15_gram0_run0Rows.map Grid.ofRows
theorem box23072_15_gram0_run0_eq : (box23072_15_start.bind (run row23072Orientation.signs 14 0x80515021a064215364902130321064a942a671852185b275a964a062)) = box23072_15_gram0_run0 := by decide +kernel

theorem box23072_15_gram0_run : box23072_15_start.bind (run row23072Orientation.signs 14 0x80515021a064215364902130321064a942a671852185b275a964a062) = box23072_15_gram0_run0 :=
  box23072_15_gram0_run0_eq

def box23072_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram0_run0 0 0 1 11 (115344141586572) false).map Grid.toRows)
def box23072_15_gram0_left : Option (Grid 12) := box23072_15_gram0_leftRows.map Grid.ofRows
theorem box23072_15_gram0_left_eq : splitChild? row23072Orientation.signs box23072_15_gram0_run0 0 0 1 11 (115344141586572) false = box23072_15_gram0_left := by decide +kernel

def box23072_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram0_run0 0 0 1 11 (115344141586572) true).map Grid.toRows)
def box23072_15_gram0_right : Option (Grid 12) := box23072_15_gram0_rightRows.map Grid.ofRows
theorem box23072_15_gram0_right_eq : splitChild? row23072Orientation.signs box23072_15_gram0_run0 0 0 1 11 (115344141586572) true = box23072_15_gram0_right := by decide +kernel

def box23072_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram0_left.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210))).map Grid.toRows)
def box23072_15_gram1_run0 : Option (Grid 12) := box23072_15_gram1_run0Rows.map Grid.ofRows
theorem box23072_15_gram1_run0_eq : (box23072_15_gram0_left.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210)) = box23072_15_gram1_run0 := by decide +kernel

theorem box23072_15_gram1_run : box23072_15_gram0_left.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210) = box23072_15_gram1_run0 :=
  box23072_15_gram1_run0_eq

def box23072_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram1_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box23072_15_gram1_left : Option (Grid 12) := box23072_15_gram1_leftRows.map Grid.ofRows
theorem box23072_15_gram1_left_eq : splitChild? row23072Orientation.signs box23072_15_gram1_run0 0 0 0 5 (166723579380867) false = box23072_15_gram1_left := by decide +kernel

def box23072_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram1_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box23072_15_gram1_right : Option (Grid 12) := box23072_15_gram1_rightRows.map Grid.ofRows
theorem box23072_15_gram1_right_eq : splitChild? row23072Orientation.signs box23072_15_gram1_run0 0 0 0 5 (166723579380867) true = box23072_15_gram1_right := by decide +kernel

theorem box23072_15_gram3_run : box23072_15_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram1_right

def box23072_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram1_right 0 0 1 11 (72610256770087) false).map Grid.toRows)
def box23072_15_gram3_left : Option (Grid 12) := box23072_15_gram3_leftRows.map Grid.ofRows
theorem box23072_15_gram3_left_eq : splitChild? row23072Orientation.signs box23072_15_gram1_right 0 0 1 11 (72610256770087) false = box23072_15_gram3_left := by decide +kernel

def box23072_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram1_right 0 0 1 11 (72610256770087) true).map Grid.toRows)
def box23072_15_gram3_right : Option (Grid 12) := box23072_15_gram3_rightRows.map Grid.ofRows
theorem box23072_15_gram3_right_eq : splitChild? row23072Orientation.signs box23072_15_gram1_right 0 0 1 11 (72610256770087) true = box23072_15_gram3_right := by decide +kernel

theorem box23072_15_gram23_run : box23072_15_gram3_right.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram3_right :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram3_right

def box23072_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram3_right 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box23072_15_gram23_left : Option (Grid 12) := box23072_15_gram23_leftRows.map Grid.ofRows
theorem box23072_15_gram23_left_eq : splitChild? row23072Orientation.signs box23072_15_gram3_right 0 0 0 5 (188211218515153) false = box23072_15_gram23_left := by decide +kernel

def box23072_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram3_right 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box23072_15_gram23_right : Option (Grid 12) := box23072_15_gram23_rightRows.map Grid.ofRows
theorem box23072_15_gram23_right_eq : splitChild? row23072Orientation.signs box23072_15_gram3_right 0 0 0 5 (188211218515153) true = box23072_15_gram23_right := by decide +kernel

def box23072_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram23_left.bind (run row23072Orientation.signs 1 0x8051))).map Grid.toRows)
def box23072_15_gram24_run0 : Option (Grid 12) := box23072_15_gram24_run0Rows.map Grid.ofRows
theorem box23072_15_gram24_run0_eq : (box23072_15_gram23_left.bind (run row23072Orientation.signs 1 0x8051)) = box23072_15_gram24_run0 := by decide +kernel

theorem box23072_15_gram24_run : box23072_15_gram23_left.bind (run row23072Orientation.signs 1 0x8051) = box23072_15_gram24_run0 :=
  box23072_15_gram24_run0_eq

def box23072_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram24_run0 0 0 1 11 (93977199178329) false).map Grid.toRows)
def box23072_15_gram24_left : Option (Grid 12) := box23072_15_gram24_leftRows.map Grid.ofRows
theorem box23072_15_gram24_left_eq : splitChild? row23072Orientation.signs box23072_15_gram24_run0 0 0 1 11 (93977199178329) false = box23072_15_gram24_left := by decide +kernel

def box23072_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram24_run0 0 0 1 11 (93977199178329) true).map Grid.toRows)
def box23072_15_gram24_right : Option (Grid 12) := box23072_15_gram24_rightRows.map Grid.ofRows
theorem box23072_15_gram24_right_eq : splitChild? row23072Orientation.signs box23072_15_gram24_run0 0 0 1 11 (93977199178329) true = box23072_15_gram24_right := by decide +kernel

def box23072_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram24_left.bind (run row23072Orientation.signs 2 0xb210b051))).map Grid.toRows)
def box23072_15_gram25_run0 : Option (Grid 12) := box23072_15_gram25_run0Rows.map Grid.ofRows
theorem box23072_15_gram25_run0_eq : (box23072_15_gram24_left.bind (run row23072Orientation.signs 2 0xb210b051)) = box23072_15_gram25_run0 := by decide +kernel

theorem box23072_15_gram25_run : box23072_15_gram24_left.bind (run row23072Orientation.signs 2 0xb210b051) = box23072_15_gram25_run0 :=
  box23072_15_gram25_run0_eq

def box23072_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram25_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box23072_15_gram25_left : Option (Grid 12) := box23072_15_gram25_leftRows.map Grid.ofRows
theorem box23072_15_gram25_left_eq : splitChild? row23072Orientation.signs box23072_15_gram25_run0 0 0 0 5 (177467398948010) false = box23072_15_gram25_left := by decide +kernel

def box23072_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram25_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box23072_15_gram25_right : Option (Grid 12) := box23072_15_gram25_rightRows.map Grid.ofRows
theorem box23072_15_gram25_right_eq : splitChild? row23072Orientation.signs box23072_15_gram25_run0 0 0 0 5 (177467398948010) true = box23072_15_gram25_right := by decide +kernel

def box23072_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram24_right.bind (run row23072Orientation.signs 6 0x61b56052651061b561b0b051))).map Grid.toRows)
def box23072_15_gram40_run0 : Option (Grid 12) := box23072_15_gram40_run0Rows.map Grid.ofRows
theorem box23072_15_gram40_run0_eq : (box23072_15_gram24_right.bind (run row23072Orientation.signs 6 0x61b56052651061b561b0b051)) = box23072_15_gram40_run0 := by decide +kernel

theorem box23072_15_gram40_run : box23072_15_gram24_right.bind (run row23072Orientation.signs 6 0x61b56052651061b561b0b051) = box23072_15_gram40_run0 :=
  box23072_15_gram40_run0_eq

def box23072_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram40_run0 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box23072_15_gram40_left : Option (Grid 12) := box23072_15_gram40_leftRows.map Grid.ofRows
theorem box23072_15_gram40_left_eq : splitChild? row23072Orientation.signs box23072_15_gram40_run0 0 0 0 5 (177467398948010) false = box23072_15_gram40_left := by decide +kernel

def box23072_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram40_run0 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box23072_15_gram40_right : Option (Grid 12) := box23072_15_gram40_rightRows.map Grid.ofRows
theorem box23072_15_gram40_right_eq : splitChild? row23072Orientation.signs box23072_15_gram40_run0 0 0 0 5 (177467398948010) true = box23072_15_gram40_right := by decide +kernel

def box23072_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram23_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23072_15_gram61_run0 : Option (Grid 12) := box23072_15_gram61_run0Rows.map Grid.ofRows
theorem box23072_15_gram61_run0_eq : (box23072_15_gram23_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_15_gram61_run0 := by decide +kernel

theorem box23072_15_gram61_run : box23072_15_gram23_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_15_gram61_run0 :=
  box23072_15_gram61_run0_eq

def box23072_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram61_run0 0 0 1 11 (93977199178329) false).map Grid.toRows)
def box23072_15_gram61_left : Option (Grid 12) := box23072_15_gram61_leftRows.map Grid.ofRows
theorem box23072_15_gram61_left_eq : splitChild? row23072Orientation.signs box23072_15_gram61_run0 0 0 1 11 (93977199178329) false = box23072_15_gram61_left := by decide +kernel

def box23072_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram61_run0 0 0 1 11 (93977199178329) true).map Grid.toRows)
def box23072_15_gram61_right : Option (Grid 12) := box23072_15_gram61_rightRows.map Grid.ofRows
theorem box23072_15_gram61_right_eq : splitChild? row23072Orientation.signs box23072_15_gram61_run0 0 0 1 11 (93977199178329) true = box23072_15_gram61_right := by decide +kernel

theorem box23072_15_gram83_run : box23072_15_gram61_right.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram61_right :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram61_right

def box23072_15_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram61_right 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box23072_15_gram83_left : Option (Grid 12) := box23072_15_gram83_leftRows.map Grid.ofRows
theorem box23072_15_gram83_left_eq : splitChild? row23072Orientation.signs box23072_15_gram61_right 0 0 0 5 (198955038082296) false = box23072_15_gram83_left := by decide +kernel

def box23072_15_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram61_right 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box23072_15_gram83_right : Option (Grid 12) := box23072_15_gram83_rightRows.map Grid.ofRows
theorem box23072_15_gram83_right_eq : splitChild? row23072Orientation.signs box23072_15_gram61_right 0 0 0 5 (198955038082296) true = box23072_15_gram83_right := by decide +kernel

def box23072_15_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram83_left.bind (run row23072Orientation.signs 10 0x60526510605261b061b565b2b251b05180512150))).map Grid.toRows)
def box23072_15_gram84_run0 : Option (Grid 12) := box23072_15_gram84_run0Rows.map Grid.ofRows
theorem box23072_15_gram84_run0_eq : (box23072_15_gram83_left.bind (run row23072Orientation.signs 10 0x60526510605261b061b565b2b251b05180512150)) = box23072_15_gram84_run0 := by decide +kernel

theorem box23072_15_gram84_run : box23072_15_gram83_left.bind (run row23072Orientation.signs 10 0x60526510605261b061b565b2b251b05180512150) = box23072_15_gram84_run0 :=
  box23072_15_gram84_run0_eq

def box23072_15_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram84_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box23072_15_gram84_left : Option (Grid 12) := box23072_15_gram84_leftRows.map Grid.ofRows
theorem box23072_15_gram84_left_eq : splitChild? row23072Orientation.signs box23072_15_gram84_run0 0 0 1 11 (104660670382450) false = box23072_15_gram84_left := by decide +kernel

def box23072_15_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram84_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box23072_15_gram84_right : Option (Grid 12) := box23072_15_gram84_rightRows.map Grid.ofRows
theorem box23072_15_gram84_right_eq : splitChild? row23072Orientation.signs box23072_15_gram84_run0 0 0 1 11 (104660670382450) true = box23072_15_gram84_right := by decide +kernel

def box23072_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram83_right.bind (run row23072Orientation.signs 6 0x802182532153321021505310))).map Grid.toRows)
def box23072_15_gram111_run0 : Option (Grid 12) := box23072_15_gram111_run0Rows.map Grid.ofRows
theorem box23072_15_gram111_run0_eq : (box23072_15_gram83_right.bind (run row23072Orientation.signs 6 0x802182532153321021505310)) = box23072_15_gram111_run0 := by decide +kernel

theorem box23072_15_gram111_run : box23072_15_gram83_right.bind (run row23072Orientation.signs 6 0x802182532153321021505310) = box23072_15_gram111_run0 :=
  box23072_15_gram111_run0_eq

def box23072_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram111_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box23072_15_gram111_left : Option (Grid 12) := box23072_15_gram111_leftRows.map Grid.ofRows
theorem box23072_15_gram111_left_eq : splitChild? row23072Orientation.signs box23072_15_gram111_run0 0 0 1 11 (104660670382450) false = box23072_15_gram111_left := by decide +kernel

def box23072_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram111_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box23072_15_gram111_right : Option (Grid 12) := box23072_15_gram111_rightRows.map Grid.ofRows
theorem box23072_15_gram111_right_eq : splitChild? row23072Orientation.signs box23072_15_gram111_run0 0 0 1 11 (104660670382450) true = box23072_15_gram111_right := by decide +kernel

def box23072_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram111_right.bind (run row23072Orientation.signs 8 0xb490b960b46061b565b254b1b251b051))).map Grid.toRows)
def box23072_15_gram121_run0 : Option (Grid 12) := box23072_15_gram121_run0Rows.map Grid.ofRows
theorem box23072_15_gram121_run0_eq : (box23072_15_gram111_right.bind (run row23072Orientation.signs 8 0xb490b960b46061b565b254b1b251b051)) = box23072_15_gram121_run0 := by decide +kernel

theorem box23072_15_gram121_run : box23072_15_gram111_right.bind (run row23072Orientation.signs 8 0xb490b960b46061b565b254b1b251b051) = box23072_15_gram121_run0 :=
  box23072_15_gram121_run0_eq

def box23072_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram121_run0 0 0 0 5 (204326947865867) false).map Grid.toRows)
def box23072_15_gram121_left : Option (Grid 12) := box23072_15_gram121_leftRows.map Grid.ofRows
theorem box23072_15_gram121_left_eq : splitChild? row23072Orientation.signs box23072_15_gram121_run0 0 0 0 5 (204326947865867) false = box23072_15_gram121_left := by decide +kernel

def box23072_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram121_run0 0 0 0 5 (204326947865867) true).map Grid.toRows)
def box23072_15_gram121_right : Option (Grid 12) := box23072_15_gram121_rightRows.map Grid.ofRows
theorem box23072_15_gram121_right_eq : splitChild? row23072Orientation.signs box23072_15_gram121_run0 0 0 0 5 (204326947865867) true = box23072_15_gram121_right := by decide +kernel

def box23072_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram0_right.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210))).map Grid.toRows)
def box23072_15_gram136_run0 : Option (Grid 12) := box23072_15_gram136_run0Rows.map Grid.ofRows
theorem box23072_15_gram136_run0_eq : (box23072_15_gram0_right.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210)) = box23072_15_gram136_run0 := by decide +kernel

theorem box23072_15_gram136_run : box23072_15_gram0_right.bind (run row23072Orientation.signs 7 0x5021213032102153321021303210) = box23072_15_gram136_run0 :=
  box23072_15_gram136_run0_eq

def box23072_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram136_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box23072_15_gram136_left : Option (Grid 12) := box23072_15_gram136_leftRows.map Grid.ofRows
theorem box23072_15_gram136_left_eq : splitChild? row23072Orientation.signs box23072_15_gram136_run0 0 0 0 5 (166723579380867) false = box23072_15_gram136_left := by decide +kernel

def box23072_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram136_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box23072_15_gram136_right : Option (Grid 12) := box23072_15_gram136_rightRows.map Grid.ofRows
theorem box23072_15_gram136_right_eq : splitChild? row23072Orientation.signs box23072_15_gram136_run0 0 0 0 5 (166723579380867) true = box23072_15_gram136_right := by decide +kernel

def box23072_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram136_right.bind (run row23072Orientation.signs 8 0x21533210215321303210215321303210))).map Grid.toRows)
def box23072_15_gram138_run0 : Option (Grid 12) := box23072_15_gram138_run0Rows.map Grid.ofRows
theorem box23072_15_gram138_run0_eq : (box23072_15_gram136_right.bind (run row23072Orientation.signs 8 0x21533210215321303210215321303210)) = box23072_15_gram138_run0 := by decide +kernel

theorem box23072_15_gram138_run : box23072_15_gram136_right.bind (run row23072Orientation.signs 8 0x21533210215321303210215321303210) = box23072_15_gram138_run0 :=
  box23072_15_gram138_run0_eq

def box23072_15_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram138_run0 0 0 1 11 (158078026403057) false).map Grid.toRows)
def box23072_15_gram138_left : Option (Grid 12) := box23072_15_gram138_leftRows.map Grid.ofRows
theorem box23072_15_gram138_left_eq : splitChild? row23072Orientation.signs box23072_15_gram138_run0 0 0 1 11 (158078026403057) false = box23072_15_gram138_left := by decide +kernel

def box23072_15_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram138_run0 0 0 1 11 (158078026403057) true).map Grid.toRows)
def box23072_15_gram138_right : Option (Grid 12) := box23072_15_gram138_rightRows.map Grid.ofRows
theorem box23072_15_gram138_right_eq : splitChild? row23072Orientation.signs box23072_15_gram138_run0 0 0 1 11 (158078026403057) true = box23072_15_gram138_right := by decide +kernel

theorem box23072_15_gram139_run : box23072_15_gram138_left.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram138_left :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram138_left

def box23072_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram138_left 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box23072_15_gram139_left : Option (Grid 12) := box23072_15_gram139_leftRows.map Grid.ofRows
theorem box23072_15_gram139_left_eq : splitChild? row23072Orientation.signs box23072_15_gram138_left 0 0 0 5 (188211218515153) false = box23072_15_gram139_left := by decide +kernel

def box23072_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram138_left 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box23072_15_gram139_right : Option (Grid 12) := box23072_15_gram139_rightRows.map Grid.ofRows
theorem box23072_15_gram139_right_eq : splitChild? row23072Orientation.signs box23072_15_gram138_left 0 0 0 5 (188211218515153) true = box23072_15_gram139_right := by decide +kernel

theorem box23072_15_gram149_run : box23072_15_gram139_right.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram139_right :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram139_right

def box23072_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram139_right 0 0 1 11 (136711083994814) false).map Grid.toRows)
def box23072_15_gram149_left : Option (Grid 12) := box23072_15_gram149_leftRows.map Grid.ofRows
theorem box23072_15_gram149_left_eq : splitChild? row23072Orientation.signs box23072_15_gram139_right 0 0 1 11 (136711083994814) false = box23072_15_gram149_left := by decide +kernel

def box23072_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram139_right 0 0 1 11 (136711083994814) true).map Grid.toRows)
def box23072_15_gram149_right : Option (Grid 12) := box23072_15_gram149_rightRows.map Grid.ofRows
theorem box23072_15_gram149_right_eq : splitChild? row23072Orientation.signs box23072_15_gram139_right 0 0 1 11 (136711083994814) true = box23072_15_gram149_right := by decide +kernel

def box23072_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram149_left.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
def box23072_15_gram150_run0 : Option (Grid 12) := box23072_15_gram150_run0Rows.map Grid.ofRows
theorem box23072_15_gram150_run0_eq : (box23072_15_gram149_left.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_15_gram150_run0 := by decide +kernel

theorem box23072_15_gram150_run : box23072_15_gram149_left.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_15_gram150_run0 :=
  box23072_15_gram150_run0_eq

def box23072_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram150_run0 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box23072_15_gram150_left : Option (Grid 12) := box23072_15_gram150_leftRows.map Grid.ofRows
theorem box23072_15_gram150_left_eq : splitChild? row23072Orientation.signs box23072_15_gram150_run0 0 0 0 5 (198955038082296) false = box23072_15_gram150_left := by decide +kernel

def box23072_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram150_run0 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box23072_15_gram150_right : Option (Grid 12) := box23072_15_gram150_rightRows.map Grid.ofRows
theorem box23072_15_gram150_right_eq : splitChild? row23072Orientation.signs box23072_15_gram150_run0 0 0 0 5 (198955038082296) true = box23072_15_gram150_right := by decide +kernel

def box23072_15_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram150_right.bind (run row23072Orientation.signs 7 0x8021825321533210738521505310))).map Grid.toRows)
def box23072_15_gram160_run0 : Option (Grid 12) := box23072_15_gram160_run0Rows.map Grid.ofRows
theorem box23072_15_gram160_run0_eq : (box23072_15_gram150_right.bind (run row23072Orientation.signs 7 0x8021825321533210738521505310)) = box23072_15_gram160_run0 := by decide +kernel

theorem box23072_15_gram160_run : box23072_15_gram150_right.bind (run row23072Orientation.signs 7 0x8021825321533210738521505310) = box23072_15_gram160_run0 :=
  box23072_15_gram160_run0_eq

def box23072_15_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram160_run0 0 0 1 11 (126027612790693) false).map Grid.toRows)
def box23072_15_gram160_left : Option (Grid 12) := box23072_15_gram160_leftRows.map Grid.ofRows
theorem box23072_15_gram160_left_eq : splitChild? row23072Orientation.signs box23072_15_gram160_run0 0 0 1 11 (126027612790693) false = box23072_15_gram160_left := by decide +kernel

def box23072_15_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram160_run0 0 0 1 11 (126027612790693) true).map Grid.toRows)
def box23072_15_gram160_right : Option (Grid 12) := box23072_15_gram160_rightRows.map Grid.ofRows
theorem box23072_15_gram160_right_eq : splitChild? row23072Orientation.signs box23072_15_gram160_run0 0 0 1 11 (126027612790693) true = box23072_15_gram160_right := by decide +kernel

theorem box23072_15_gram161_run : box23072_15_gram160_left.bind (run row23072Orientation.signs 0 0x0) = box23072_15_gram160_left :=
  run_from_zero row23072Orientation.signs 0 box23072_15_gram160_left

def box23072_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram160_left 0 0 0 5 (204326947865867) false).map Grid.toRows)
def box23072_15_gram161_left : Option (Grid 12) := box23072_15_gram161_leftRows.map Grid.ofRows
theorem box23072_15_gram161_left_eq : splitChild? row23072Orientation.signs box23072_15_gram160_left 0 0 0 5 (204326947865867) false = box23072_15_gram161_left := by decide +kernel

def box23072_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram160_left 0 0 0 5 (204326947865867) true).map Grid.toRows)
def box23072_15_gram161_right : Option (Grid 12) := box23072_15_gram161_rightRows.map Grid.ofRows
theorem box23072_15_gram161_right_eq : splitChild? row23072Orientation.signs box23072_15_gram160_left 0 0 0 5 (204326947865867) true = box23072_15_gram161_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
