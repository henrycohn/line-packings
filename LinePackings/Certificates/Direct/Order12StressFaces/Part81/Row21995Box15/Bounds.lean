module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21995_15_start : Option (Grid 12) := box21995_15_startRows.map Grid.ofRows
theorem box21995_15_start_eq : (some (angleStart row21995Pattern row21995Cuts (209329421742506, 209698857649439))) = box21995_15_start := by decide +kernel

def box21995_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210))).map Grid.toRows)
def box21995_15_gram0_run0 : Option (Grid 12) := box21995_15_gram0_run0Rows.map Grid.ofRows
theorem box21995_15_gram0_run0_eq : (box21995_15_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210)) = box21995_15_gram0_run0 := by decide +kernel

theorem box21995_15_gram0_run : box21995_15_start.bind (run row21995Orientation.signs 7 0x8051502121303210215321303210) = box21995_15_gram0_run0 :=
  box21995_15_gram0_run0_eq

def box21995_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram0_run0 0 0 1 11 (115344141586572) false).map Grid.toRows)
def box21995_15_gram0_left : Option (Grid 12) := box21995_15_gram0_leftRows.map Grid.ofRows
theorem box21995_15_gram0_left_eq : splitChild? row21995Orientation.signs box21995_15_gram0_run0 0 0 1 11 (115344141586572) false = box21995_15_gram0_left := by decide +kernel

def box21995_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram0_run0 0 0 1 11 (115344141586572) true).map Grid.toRows)
def box21995_15_gram0_right : Option (Grid 12) := box21995_15_gram0_rightRows.map Grid.ofRows
theorem box21995_15_gram0_right_eq : splitChild? row21995Orientation.signs box21995_15_gram0_run0 0 0 1 11 (115344141586572) true = box21995_15_gram0_right := by decide +kernel

def box21995_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram0_left.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153))).map Grid.toRows)
def box21995_15_gram1_run0 : Option (Grid 12) := box21995_15_gram1_run0Rows.map Grid.ofRows
theorem box21995_15_gram1_run0_eq : (box21995_15_gram0_left.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153)) = box21995_15_gram1_run0 := by decide +kernel

theorem box21995_15_gram1_run : box21995_15_gram0_left.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153) = box21995_15_gram1_run0 :=
  box21995_15_gram1_run0_eq

def box21995_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram1_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box21995_15_gram1_left : Option (Grid 12) := box21995_15_gram1_leftRows.map Grid.ofRows
theorem box21995_15_gram1_left_eq : splitChild? row21995Orientation.signs box21995_15_gram1_run0 0 0 0 5 (166723579380867) false = box21995_15_gram1_left := by decide +kernel

def box21995_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram1_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box21995_15_gram1_right : Option (Grid 12) := box21995_15_gram1_rightRows.map Grid.ofRows
theorem box21995_15_gram1_right_eq : splitChild? row21995Orientation.signs box21995_15_gram1_run0 0 0 0 5 (166723579380867) true = box21995_15_gram1_right := by decide +kernel

theorem box21995_15_gram3_run : box21995_15_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram1_right

def box21995_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram1_right 0 0 1 11 (72610256770087) false).map Grid.toRows)
def box21995_15_gram3_left : Option (Grid 12) := box21995_15_gram3_leftRows.map Grid.ofRows
theorem box21995_15_gram3_left_eq : splitChild? row21995Orientation.signs box21995_15_gram1_right 0 0 1 11 (72610256770087) false = box21995_15_gram3_left := by decide +kernel

def box21995_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram1_right 0 0 1 11 (72610256770087) true).map Grid.toRows)
def box21995_15_gram3_right : Option (Grid 12) := box21995_15_gram3_rightRows.map Grid.ofRows
theorem box21995_15_gram3_right_eq : splitChild? row21995Orientation.signs box21995_15_gram1_right 0 0 1 11 (72610256770087) true = box21995_15_gram3_right := by decide +kernel

theorem box21995_15_gram4_run : box21995_15_gram3_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram3_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram3_left

def box21995_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram3_left 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box21995_15_gram4_left : Option (Grid 12) := box21995_15_gram4_leftRows.map Grid.ofRows
theorem box21995_15_gram4_left_eq : splitChild? row21995Orientation.signs box21995_15_gram3_left 0 0 0 5 (188211218515153) false = box21995_15_gram4_left := by decide +kernel

def box21995_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram3_left 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box21995_15_gram4_right : Option (Grid 12) := box21995_15_gram4_rightRows.map Grid.ofRows
theorem box21995_15_gram4_right_eq : splitChild? row21995Orientation.signs box21995_15_gram3_left 0 0 0 5 (188211218515153) true = box21995_15_gram4_right := by decide +kernel

def box21995_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram4_left.bind (run row21995Orientation.signs 11 0x21303210213032102130321021303210805121505310))).map Grid.toRows)
def box21995_15_gram5_run0 : Option (Grid 12) := box21995_15_gram5_run0Rows.map Grid.ofRows
theorem box21995_15_gram5_run0_eq : (box21995_15_gram4_left.bind (run row21995Orientation.signs 11 0x21303210213032102130321021303210805121505310)) = box21995_15_gram5_run0 := by decide +kernel

theorem box21995_15_gram5_run : box21995_15_gram4_left.bind (run row21995Orientation.signs 11 0x21303210213032102130321021303210805121505310) = box21995_15_gram5_run0 :=
  box21995_15_gram5_run0_eq

def box21995_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram5_run0 0 0 1 11 (51243314361844) false).map Grid.toRows)
def box21995_15_gram5_left : Option (Grid 12) := box21995_15_gram5_leftRows.map Grid.ofRows
theorem box21995_15_gram5_left_eq : splitChild? row21995Orientation.signs box21995_15_gram5_run0 0 0 1 11 (51243314361844) false = box21995_15_gram5_left := by decide +kernel

def box21995_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram5_run0 0 0 1 11 (51243314361844) true).map Grid.toRows)
def box21995_15_gram5_right : Option (Grid 12) := box21995_15_gram5_rightRows.map Grid.ofRows
theorem box21995_15_gram5_right_eq : splitChild? row21995Orientation.signs box21995_15_gram5_run0 0 0 1 11 (51243314361844) true = box21995_15_gram5_right := by decide +kernel

theorem box21995_15_gram9_run : box21995_15_gram5_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram5_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram5_right

def box21995_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram5_right 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box21995_15_gram9_left : Option (Grid 12) := box21995_15_gram9_leftRows.map Grid.ofRows
theorem box21995_15_gram9_left_eq : splitChild? row21995Orientation.signs box21995_15_gram5_right 0 0 0 5 (177467398948010) false = box21995_15_gram9_left := by decide +kernel

def box21995_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram5_right 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box21995_15_gram9_right : Option (Grid 12) := box21995_15_gram9_rightRows.map Grid.ofRows
theorem box21995_15_gram9_right_eq : splitChild? row21995Orientation.signs box21995_15_gram5_right 0 0 0 5 (177467398948010) true = box21995_15_gram9_right := by decide +kernel

def box21995_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram4_right.bind (run row21995Orientation.signs 8 0x32102153321021533210215321505310))).map Grid.toRows)
def box21995_15_gram42_run0 : Option (Grid 12) := box21995_15_gram42_run0Rows.map Grid.ofRows
theorem box21995_15_gram42_run0_eq : (box21995_15_gram4_right.bind (run row21995Orientation.signs 8 0x32102153321021533210215321505310)) = box21995_15_gram42_run0 := by decide +kernel

theorem box21995_15_gram42_run : box21995_15_gram4_right.bind (run row21995Orientation.signs 8 0x32102153321021533210215321505310) = box21995_15_gram42_run0 :=
  box21995_15_gram42_run0_eq

def box21995_15_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram42_run0 0 0 1 11 (51243314361844) false).map Grid.toRows)
def box21995_15_gram42_left : Option (Grid 12) := box21995_15_gram42_leftRows.map Grid.ofRows
theorem box21995_15_gram42_left_eq : splitChild? row21995Orientation.signs box21995_15_gram42_run0 0 0 1 11 (51243314361844) false = box21995_15_gram42_left := by decide +kernel

def box21995_15_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram42_run0 0 0 1 11 (51243314361844) true).map Grid.toRows)
def box21995_15_gram42_right : Option (Grid 12) := box21995_15_gram42_rightRows.map Grid.ofRows
theorem box21995_15_gram42_right_eq : splitChild? row21995Orientation.signs box21995_15_gram42_run0 0 0 1 11 (51243314361844) true = box21995_15_gram42_right := by decide +kernel

def box21995_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram42_right.bind (run row21995Orientation.signs 2 0xb310b051))).map Grid.toRows)
def box21995_15_gram46_run0 : Option (Grid 12) := box21995_15_gram46_run0Rows.map Grid.ofRows
theorem box21995_15_gram46_run0_eq : (box21995_15_gram42_right.bind (run row21995Orientation.signs 2 0xb310b051)) = box21995_15_gram46_run0 := by decide +kernel

theorem box21995_15_gram46_run : box21995_15_gram42_right.bind (run row21995Orientation.signs 2 0xb310b051) = box21995_15_gram46_run0 :=
  box21995_15_gram46_run0_eq

def box21995_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram46_run0 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box21995_15_gram46_left : Option (Grid 12) := box21995_15_gram46_leftRows.map Grid.ofRows
theorem box21995_15_gram46_left_eq : splitChild? row21995Orientation.signs box21995_15_gram46_run0 0 0 0 5 (198955038082296) false = box21995_15_gram46_left := by decide +kernel

def box21995_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram46_run0 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box21995_15_gram46_right : Option (Grid 12) := box21995_15_gram46_rightRows.map Grid.ofRows
theorem box21995_15_gram46_right_eq : splitChild? row21995Orientation.signs box21995_15_gram46_run0 0 0 0 5 (198955038082296) true = box21995_15_gram46_right := by decide +kernel

theorem box21995_15_gram67_run : box21995_15_gram3_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram3_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram3_right

def box21995_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram3_right 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box21995_15_gram67_left : Option (Grid 12) := box21995_15_gram67_leftRows.map Grid.ofRows
theorem box21995_15_gram67_left_eq : splitChild? row21995Orientation.signs box21995_15_gram3_right 0 0 0 5 (188211218515153) false = box21995_15_gram67_left := by decide +kernel

def box21995_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram3_right 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box21995_15_gram67_right : Option (Grid 12) := box21995_15_gram67_rightRows.map Grid.ofRows
theorem box21995_15_gram67_right_eq : splitChild? row21995Orientation.signs box21995_15_gram3_right 0 0 0 5 (188211218515153) true = box21995_15_gram67_right := by decide +kernel

def box21995_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram67_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_15_gram68_run0 : Option (Grid 12) := box21995_15_gram68_run0Rows.map Grid.ofRows
theorem box21995_15_gram68_run0_eq : (box21995_15_gram67_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_15_gram68_run0 := by decide +kernel

theorem box21995_15_gram68_run : box21995_15_gram67_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_15_gram68_run0 :=
  box21995_15_gram68_run0_eq

def box21995_15_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_run0 0 0 1 11 (93977199178329) false).map Grid.toRows)
def box21995_15_gram68_left : Option (Grid 12) := box21995_15_gram68_leftRows.map Grid.ofRows
theorem box21995_15_gram68_left_eq : splitChild? row21995Orientation.signs box21995_15_gram68_run0 0 0 1 11 (93977199178329) false = box21995_15_gram68_left := by decide +kernel

def box21995_15_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_run0 0 0 1 11 (93977199178329) true).map Grid.toRows)
def box21995_15_gram68_right : Option (Grid 12) := box21995_15_gram68_rightRows.map Grid.ofRows
theorem box21995_15_gram68_right_eq : splitChild? row21995Orientation.signs box21995_15_gram68_run0 0 0 1 11 (93977199178329) true = box21995_15_gram68_right := by decide +kernel

theorem box21995_15_gram69_run : box21995_15_gram68_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram68_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram68_left

def box21995_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_left 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box21995_15_gram69_left : Option (Grid 12) := box21995_15_gram69_leftRows.map Grid.ofRows
theorem box21995_15_gram69_left_eq : splitChild? row21995Orientation.signs box21995_15_gram68_left 0 0 0 5 (177467398948010) false = box21995_15_gram69_left := by decide +kernel

def box21995_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_left 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box21995_15_gram69_right : Option (Grid 12) := box21995_15_gram69_rightRows.map Grid.ofRows
theorem box21995_15_gram69_right_eq : splitChild? row21995Orientation.signs box21995_15_gram68_left 0 0 0 5 (177467398948010) true = box21995_15_gram69_right := by decide +kernel

def box21995_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram69_left.bind (run row21995Orientation.signs 9 0x213032107053703221307385325021505310))).map Grid.toRows)
def box21995_15_gram70_run0 : Option (Grid 12) := box21995_15_gram70_run0Rows.map Grid.ofRows
theorem box21995_15_gram70_run0_eq : (box21995_15_gram69_left.bind (run row21995Orientation.signs 9 0x213032107053703221307385325021505310)) = box21995_15_gram70_run0 := by decide +kernel

theorem box21995_15_gram70_run : box21995_15_gram69_left.bind (run row21995Orientation.signs 9 0x213032107053703221307385325021505310) = box21995_15_gram70_run0 :=
  box21995_15_gram70_run0_eq

def box21995_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram70_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
def box21995_15_gram70_left : Option (Grid 12) := box21995_15_gram70_leftRows.map Grid.ofRows
theorem box21995_15_gram70_left_eq : splitChild? row21995Orientation.signs box21995_15_gram70_run0 0 0 1 11 (83293727974208) false = box21995_15_gram70_left := by decide +kernel

def box21995_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram70_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
def box21995_15_gram70_right : Option (Grid 12) := box21995_15_gram70_rightRows.map Grid.ofRows
theorem box21995_15_gram70_right_eq : splitChild? row21995Orientation.signs box21995_15_gram70_run0 0 0 1 11 (83293727974208) true = box21995_15_gram70_right := by decide +kernel

def box21995_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram69_right.bind (run row21995Orientation.signs 2 0xb720b051))).map Grid.toRows)
def box21995_15_gram95_run0 : Option (Grid 12) := box21995_15_gram95_run0Rows.map Grid.ofRows
theorem box21995_15_gram95_run0_eq : (box21995_15_gram69_right.bind (run row21995Orientation.signs 2 0xb720b051)) = box21995_15_gram95_run0 := by decide +kernel

theorem box21995_15_gram95_run : box21995_15_gram69_right.bind (run row21995Orientation.signs 2 0xb720b051) = box21995_15_gram95_run0 :=
  box21995_15_gram95_run0_eq

def box21995_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
def box21995_15_gram95_left : Option (Grid 12) := box21995_15_gram95_leftRows.map Grid.ofRows
theorem box21995_15_gram95_left_eq : splitChild? row21995Orientation.signs box21995_15_gram95_run0 0 0 1 11 (83293727974208) false = box21995_15_gram95_left := by decide +kernel

def box21995_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
def box21995_15_gram95_right : Option (Grid 12) := box21995_15_gram95_rightRows.map Grid.ofRows
theorem box21995_15_gram95_right_eq : splitChild? row21995Orientation.signs box21995_15_gram95_run0 0 0 1 11 (83293727974208) true = box21995_15_gram95_right := by decide +kernel

theorem box21995_15_gram96_run : box21995_15_gram95_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram95_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram95_left

def box21995_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_left 0 0 0 5 (182839308731581) false).map Grid.toRows)
def box21995_15_gram96_left : Option (Grid 12) := box21995_15_gram96_leftRows.map Grid.ofRows
theorem box21995_15_gram96_left_eq : splitChild? row21995Orientation.signs box21995_15_gram95_left 0 0 0 5 (182839308731581) false = box21995_15_gram96_left := by decide +kernel

def box21995_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_left 0 0 0 5 (182839308731581) true).map Grid.toRows)
def box21995_15_gram96_right : Option (Grid 12) := box21995_15_gram96_rightRows.map Grid.ofRows
theorem box21995_15_gram96_right_eq : splitChild? row21995Orientation.signs box21995_15_gram95_left 0 0 0 5 (182839308731581) true = box21995_15_gram96_right := by decide +kernel

theorem box21995_15_gram115_run : box21995_15_gram95_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram95_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram95_right

def box21995_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_right 0 0 0 5 (182839308731581) false).map Grid.toRows)
def box21995_15_gram115_left : Option (Grid 12) := box21995_15_gram115_leftRows.map Grid.ofRows
theorem box21995_15_gram115_left_eq : splitChild? row21995Orientation.signs box21995_15_gram95_right 0 0 0 5 (182839308731581) false = box21995_15_gram115_left := by decide +kernel

def box21995_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram95_right 0 0 0 5 (182839308731581) true).map Grid.toRows)
def box21995_15_gram115_right : Option (Grid 12) := box21995_15_gram115_rightRows.map Grid.ofRows
theorem box21995_15_gram115_right_eq : splitChild? row21995Orientation.signs box21995_15_gram95_right 0 0 0 5 (182839308731581) true = box21995_15_gram115_right := by decide +kernel

theorem box21995_15_gram146_run : box21995_15_gram68_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram68_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram68_right

def box21995_15_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_right 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box21995_15_gram146_left : Option (Grid 12) := box21995_15_gram146_leftRows.map Grid.ofRows
theorem box21995_15_gram146_left_eq : splitChild? row21995Orientation.signs box21995_15_gram68_right 0 0 0 5 (177467398948010) false = box21995_15_gram146_left := by decide +kernel

def box21995_15_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram68_right 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box21995_15_gram146_right : Option (Grid 12) := box21995_15_gram146_rightRows.map Grid.ofRows
theorem box21995_15_gram146_right_eq : splitChild? row21995Orientation.signs box21995_15_gram68_right 0 0 0 5 (177467398948010) true = box21995_15_gram146_right := by decide +kernel

def box21995_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram146_left.bind (run row21995Orientation.signs 7 0x2130321070322130321073852150))).map Grid.toRows)
def box21995_15_gram147_run0 : Option (Grid 12) := box21995_15_gram147_run0Rows.map Grid.ofRows
theorem box21995_15_gram147_run0_eq : (box21995_15_gram146_left.bind (run row21995Orientation.signs 7 0x2130321070322130321073852150)) = box21995_15_gram147_run0 := by decide +kernel

theorem box21995_15_gram147_run : box21995_15_gram146_left.bind (run row21995Orientation.signs 7 0x2130321070322130321073852150) = box21995_15_gram147_run0 :=
  box21995_15_gram147_run0_eq

def box21995_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box21995_15_gram147_left : Option (Grid 12) := box21995_15_gram147_leftRows.map Grid.ofRows
theorem box21995_15_gram147_left_eq : splitChild? row21995Orientation.signs box21995_15_gram147_run0 0 0 1 11 (104660670382450) false = box21995_15_gram147_left := by decide +kernel

def box21995_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box21995_15_gram147_right : Option (Grid 12) := box21995_15_gram147_rightRows.map Grid.ofRows
theorem box21995_15_gram147_right_eq : splitChild? row21995Orientation.signs box21995_15_gram147_run0 0 0 1 11 (104660670382450) true = box21995_15_gram147_right := by decide +kernel

theorem box21995_15_gram148_run : box21995_15_gram147_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram147_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram147_left

def box21995_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_left 0 0 0 5 (172095489164438) false).map Grid.toRows)
def box21995_15_gram148_left : Option (Grid 12) := box21995_15_gram148_leftRows.map Grid.ofRows
theorem box21995_15_gram148_left_eq : splitChild? row21995Orientation.signs box21995_15_gram147_left 0 0 0 5 (172095489164438) false = box21995_15_gram148_left := by decide +kernel

def box21995_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_left 0 0 0 5 (172095489164438) true).map Grid.toRows)
def box21995_15_gram148_right : Option (Grid 12) := box21995_15_gram148_rightRows.map Grid.ofRows
theorem box21995_15_gram148_right_eq : splitChild? row21995Orientation.signs box21995_15_gram147_left 0 0 0 5 (172095489164438) true = box21995_15_gram148_right := by decide +kernel

def box21995_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram148_right.bind (run row21995Orientation.signs 14 0x21303210738582537532213032102130321073852130321021505310))).map Grid.toRows)
def box21995_15_gram150_run0 : Option (Grid 12) := box21995_15_gram150_run0Rows.map Grid.ofRows
theorem box21995_15_gram150_run0_eq : (box21995_15_gram148_right.bind (run row21995Orientation.signs 14 0x21303210738582537532213032102130321073852130321021505310)) = box21995_15_gram150_run0 := by decide +kernel

theorem box21995_15_gram150_run : box21995_15_gram148_right.bind (run row21995Orientation.signs 14 0x21303210738582537532213032102130321073852130321021505310) = box21995_15_gram150_run0 :=
  box21995_15_gram150_run0_eq

def box21995_15_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram150_run0 0 0 1 11 (99318934780389) false).map Grid.toRows)
def box21995_15_gram150_left : Option (Grid 12) := box21995_15_gram150_leftRows.map Grid.ofRows
theorem box21995_15_gram150_left_eq : splitChild? row21995Orientation.signs box21995_15_gram150_run0 0 0 1 11 (99318934780389) false = box21995_15_gram150_left := by decide +kernel

def box21995_15_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram150_run0 0 0 1 11 (99318934780389) true).map Grid.toRows)
def box21995_15_gram150_right : Option (Grid 12) := box21995_15_gram150_rightRows.map Grid.ofRows
theorem box21995_15_gram150_right_eq : splitChild? row21995Orientation.signs box21995_15_gram150_run0 0 0 1 11 (99318934780389) true = box21995_15_gram150_right := by decide +kernel

theorem box21995_15_gram161_run : box21995_15_gram147_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram147_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram147_right

def box21995_15_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_right 0 0 0 5 (172095489164438) false).map Grid.toRows)
def box21995_15_gram161_left : Option (Grid 12) := box21995_15_gram161_leftRows.map Grid.ofRows
theorem box21995_15_gram161_left_eq : splitChild? row21995Orientation.signs box21995_15_gram147_right 0 0 0 5 (172095489164438) false = box21995_15_gram161_left := by decide +kernel

def box21995_15_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram147_right 0 0 0 5 (172095489164438) true).map Grid.toRows)
def box21995_15_gram161_right : Option (Grid 12) := box21995_15_gram161_rightRows.map Grid.ofRows
theorem box21995_15_gram161_right_eq : splitChild? row21995Orientation.signs box21995_15_gram147_right 0 0 0 5 (172095489164438) true = box21995_15_gram161_right := by decide +kernel

def box21995_15_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram161_right.bind (run row21995Orientation.signs 11 0x21303210738575322130321021303210738521505310))).map Grid.toRows)
def box21995_15_gram163_run0 : Option (Grid 12) := box21995_15_gram163_run0Rows.map Grid.ofRows
theorem box21995_15_gram163_run0_eq : (box21995_15_gram161_right.bind (run row21995Orientation.signs 11 0x21303210738575322130321021303210738521505310)) = box21995_15_gram163_run0 := by decide +kernel

theorem box21995_15_gram163_run : box21995_15_gram161_right.bind (run row21995Orientation.signs 11 0x21303210738575322130321021303210738521505310) = box21995_15_gram163_run0 :=
  box21995_15_gram163_run0_eq

def box21995_15_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram163_run0 0 0 1 11 (110002405984511) false).map Grid.toRows)
def box21995_15_gram163_left : Option (Grid 12) := box21995_15_gram163_leftRows.map Grid.ofRows
theorem box21995_15_gram163_left_eq : splitChild? row21995Orientation.signs box21995_15_gram163_run0 0 0 1 11 (110002405984511) false = box21995_15_gram163_left := by decide +kernel

def box21995_15_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram163_run0 0 0 1 11 (110002405984511) true).map Grid.toRows)
def box21995_15_gram163_right : Option (Grid 12) := box21995_15_gram163_rightRows.map Grid.ofRows
theorem box21995_15_gram163_right_eq : splitChild? row21995Orientation.signs box21995_15_gram163_run0 0 0 1 11 (110002405984511) true = box21995_15_gram163_right := by decide +kernel

def box21995_15_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram146_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
def box21995_15_gram174_run0 : Option (Grid 12) := box21995_15_gram174_run0Rows.map Grid.ofRows
theorem box21995_15_gram174_run0_eq : (box21995_15_gram146_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_15_gram174_run0 := by decide +kernel

theorem box21995_15_gram174_run : box21995_15_gram146_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_15_gram174_run0 :=
  box21995_15_gram174_run0_eq

def box21995_15_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram174_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box21995_15_gram174_left : Option (Grid 12) := box21995_15_gram174_leftRows.map Grid.ofRows
theorem box21995_15_gram174_left_eq : splitChild? row21995Orientation.signs box21995_15_gram174_run0 0 0 1 11 (104660670382450) false = box21995_15_gram174_left := by decide +kernel

def box21995_15_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram174_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box21995_15_gram174_right : Option (Grid 12) := box21995_15_gram174_rightRows.map Grid.ofRows
theorem box21995_15_gram174_right_eq : splitChild? row21995Orientation.signs box21995_15_gram174_run0 0 0 1 11 (104660670382450) true = box21995_15_gram174_right := by decide +kernel

def box21995_15_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram174_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
def box21995_15_gram175_run0 : Option (Grid 12) := box21995_15_gram175_run0Rows.map Grid.ofRows
theorem box21995_15_gram175_run0_eq : (box21995_15_gram174_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_15_gram175_run0 := by decide +kernel

theorem box21995_15_gram175_run : box21995_15_gram174_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_15_gram175_run0 :=
  box21995_15_gram175_run0_eq

def box21995_15_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram175_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
def box21995_15_gram175_left : Option (Grid 12) := box21995_15_gram175_leftRows.map Grid.ofRows
theorem box21995_15_gram175_left_eq : splitChild? row21995Orientation.signs box21995_15_gram175_run0 0 0 0 5 (182839308731581) false = box21995_15_gram175_left := by decide +kernel

def box21995_15_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram175_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
def box21995_15_gram175_right : Option (Grid 12) := box21995_15_gram175_rightRows.map Grid.ofRows
theorem box21995_15_gram175_right_eq : splitChild? row21995Orientation.signs box21995_15_gram175_run0 0 0 0 5 (182839308731581) true = box21995_15_gram175_right := by decide +kernel

def box21995_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram174_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
def box21995_15_gram200_run0 : Option (Grid 12) := box21995_15_gram200_run0Rows.map Grid.ofRows
theorem box21995_15_gram200_run0_eq : (box21995_15_gram174_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_15_gram200_run0 := by decide +kernel

theorem box21995_15_gram200_run : box21995_15_gram174_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_15_gram200_run0 :=
  box21995_15_gram200_run0_eq

def box21995_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram200_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
def box21995_15_gram200_left : Option (Grid 12) := box21995_15_gram200_leftRows.map Grid.ofRows
theorem box21995_15_gram200_left_eq : splitChild? row21995Orientation.signs box21995_15_gram200_run0 0 0 0 5 (182839308731581) false = box21995_15_gram200_left := by decide +kernel

def box21995_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram200_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
def box21995_15_gram200_right : Option (Grid 12) := box21995_15_gram200_rightRows.map Grid.ofRows
theorem box21995_15_gram200_right_eq : splitChild? row21995Orientation.signs box21995_15_gram200_run0 0 0 0 5 (182839308731581) true = box21995_15_gram200_right := by decide +kernel

theorem box21995_15_gram219_run : box21995_15_gram67_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram67_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram67_right

def box21995_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram67_right 0 0 1 11 (93977199178329) false).map Grid.toRows)
def box21995_15_gram219_left : Option (Grid 12) := box21995_15_gram219_leftRows.map Grid.ofRows
theorem box21995_15_gram219_left_eq : splitChild? row21995Orientation.signs box21995_15_gram67_right 0 0 1 11 (93977199178329) false = box21995_15_gram219_left := by decide +kernel

def box21995_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram67_right 0 0 1 11 (93977199178329) true).map Grid.toRows)
def box21995_15_gram219_right : Option (Grid 12) := box21995_15_gram219_rightRows.map Grid.ofRows
theorem box21995_15_gram219_right_eq : splitChild? row21995Orientation.signs box21995_15_gram67_right 0 0 1 11 (93977199178329) true = box21995_15_gram219_right := by decide +kernel

theorem box21995_15_gram220_run : box21995_15_gram219_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram219_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram219_left

def box21995_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram219_left 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box21995_15_gram220_left : Option (Grid 12) := box21995_15_gram220_leftRows.map Grid.ofRows
theorem box21995_15_gram220_left_eq : splitChild? row21995Orientation.signs box21995_15_gram219_left 0 0 0 5 (198955038082296) false = box21995_15_gram220_left := by decide +kernel

def box21995_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram219_left 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box21995_15_gram220_right : Option (Grid 12) := box21995_15_gram220_rightRows.map Grid.ofRows
theorem box21995_15_gram220_right_eq : splitChild? row21995Orientation.signs box21995_15_gram219_left 0 0 0 5 (198955038082296) true = box21995_15_gram220_right := by decide +kernel

def box21995_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram220_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_15_gram221_run0 : Option (Grid 12) := box21995_15_gram221_run0Rows.map Grid.ofRows
theorem box21995_15_gram221_run0_eq : (box21995_15_gram220_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_15_gram221_run0 := by decide +kernel

theorem box21995_15_gram221_run : box21995_15_gram220_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_15_gram221_run0 :=
  box21995_15_gram221_run0_eq

def box21995_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_run0 0 0 1 11 (83293727974208) false).map Grid.toRows)
def box21995_15_gram221_left : Option (Grid 12) := box21995_15_gram221_leftRows.map Grid.ofRows
theorem box21995_15_gram221_left_eq : splitChild? row21995Orientation.signs box21995_15_gram221_run0 0 0 1 11 (83293727974208) false = box21995_15_gram221_left := by decide +kernel

def box21995_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_run0 0 0 1 11 (83293727974208) true).map Grid.toRows)
def box21995_15_gram221_right : Option (Grid 12) := box21995_15_gram221_rightRows.map Grid.ofRows
theorem box21995_15_gram221_right_eq : splitChild? row21995Orientation.signs box21995_15_gram221_run0 0 0 1 11 (83293727974208) true = box21995_15_gram221_right := by decide +kernel

theorem box21995_15_gram231_run : box21995_15_gram221_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram221_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram221_right

def box21995_15_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_right 0 0 0 5 (193583128298724) false).map Grid.toRows)
def box21995_15_gram231_left : Option (Grid 12) := box21995_15_gram231_leftRows.map Grid.ofRows
theorem box21995_15_gram231_left_eq : splitChild? row21995Orientation.signs box21995_15_gram221_right 0 0 0 5 (193583128298724) false = box21995_15_gram231_left := by decide +kernel

def box21995_15_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram221_right 0 0 0 5 (193583128298724) true).map Grid.toRows)
def box21995_15_gram231_right : Option (Grid 12) := box21995_15_gram231_rightRows.map Grid.ofRows
theorem box21995_15_gram231_right_eq : splitChild? row21995Orientation.signs box21995_15_gram221_right 0 0 0 5 (193583128298724) true = box21995_15_gram231_right := by decide +kernel

theorem box21995_15_gram269_run : box21995_15_gram219_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram219_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram219_right

def box21995_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram219_right 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box21995_15_gram269_left : Option (Grid 12) := box21995_15_gram269_leftRows.map Grid.ofRows
theorem box21995_15_gram269_left_eq : splitChild? row21995Orientation.signs box21995_15_gram219_right 0 0 0 5 (198955038082296) false = box21995_15_gram269_left := by decide +kernel

def box21995_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram219_right 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box21995_15_gram269_right : Option (Grid 12) := box21995_15_gram269_rightRows.map Grid.ofRows
theorem box21995_15_gram269_right_eq : splitChild? row21995Orientation.signs box21995_15_gram219_right 0 0 0 5 (198955038082296) true = box21995_15_gram269_right := by decide +kernel

def box21995_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram269_left.bind (run row21995Orientation.signs 2 0x80515310))).map Grid.toRows)
def box21995_15_gram270_run0 : Option (Grid 12) := box21995_15_gram270_run0Rows.map Grid.ofRows
theorem box21995_15_gram270_run0_eq : (box21995_15_gram269_left.bind (run row21995Orientation.signs 2 0x80515310)) = box21995_15_gram270_run0 := by decide +kernel

theorem box21995_15_gram270_run : box21995_15_gram269_left.bind (run row21995Orientation.signs 2 0x80515310) = box21995_15_gram270_run0 :=
  box21995_15_gram270_run0_eq

def box21995_15_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram270_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box21995_15_gram270_left : Option (Grid 12) := box21995_15_gram270_leftRows.map Grid.ofRows
theorem box21995_15_gram270_left_eq : splitChild? row21995Orientation.signs box21995_15_gram270_run0 0 0 1 11 (104660670382450) false = box21995_15_gram270_left := by decide +kernel

def box21995_15_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram270_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box21995_15_gram270_right : Option (Grid 12) := box21995_15_gram270_rightRows.map Grid.ofRows
theorem box21995_15_gram270_right_eq : splitChild? row21995Orientation.signs box21995_15_gram270_run0 0 0 1 11 (104660670382450) true = box21995_15_gram270_right := by decide +kernel

def box21995_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram270_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
def box21995_15_gram271_run0 : Option (Grid 12) := box21995_15_gram271_run0Rows.map Grid.ofRows
theorem box21995_15_gram271_run0_eq : (box21995_15_gram270_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_15_gram271_run0 := by decide +kernel

theorem box21995_15_gram271_run : box21995_15_gram270_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_15_gram271_run0 :=
  box21995_15_gram271_run0_eq

def box21995_15_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram271_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
def box21995_15_gram271_left : Option (Grid 12) := box21995_15_gram271_leftRows.map Grid.ofRows
theorem box21995_15_gram271_left_eq : splitChild? row21995Orientation.signs box21995_15_gram271_run0 0 0 0 5 (193583128298724) false = box21995_15_gram271_left := by decide +kernel

def box21995_15_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram271_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
def box21995_15_gram271_right : Option (Grid 12) := box21995_15_gram271_rightRows.map Grid.ofRows
theorem box21995_15_gram271_right_eq : splitChild? row21995Orientation.signs box21995_15_gram271_run0 0 0 0 5 (193583128298724) true = box21995_15_gram271_right := by decide +kernel

def box21995_15_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram270_right.bind (run row21995Orientation.signs 1 0x98b1))).map Grid.toRows)
def box21995_15_gram290_run0 : Option (Grid 12) := box21995_15_gram290_run0Rows.map Grid.ofRows
theorem box21995_15_gram290_run0_eq : (box21995_15_gram270_right.bind (run row21995Orientation.signs 1 0x98b1)) = box21995_15_gram290_run0 := by decide +kernel

theorem box21995_15_gram290_run : box21995_15_gram270_right.bind (run row21995Orientation.signs 1 0x98b1) = box21995_15_gram290_run0 :=
  box21995_15_gram290_run0_eq

def box21995_15_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram290_run0 0 0 0 5 (193583128298724) false).map Grid.toRows)
def box21995_15_gram290_left : Option (Grid 12) := box21995_15_gram290_leftRows.map Grid.ofRows
theorem box21995_15_gram290_left_eq : splitChild? row21995Orientation.signs box21995_15_gram290_run0 0 0 0 5 (193583128298724) false = box21995_15_gram290_left := by decide +kernel

def box21995_15_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram290_run0 0 0 0 5 (193583128298724) true).map Grid.toRows)
def box21995_15_gram290_right : Option (Grid 12) := box21995_15_gram290_rightRows.map Grid.ofRows
theorem box21995_15_gram290_right_eq : splitChild? row21995Orientation.signs box21995_15_gram290_run0 0 0 0 5 (193583128298724) true = box21995_15_gram290_right := by decide +kernel

def box21995_15_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram269_right.bind (run row21995Orientation.signs 6 0x802182532153321021505310))).map Grid.toRows)
def box21995_15_gram305_run0 : Option (Grid 12) := box21995_15_gram305_run0Rows.map Grid.ofRows
theorem box21995_15_gram305_run0_eq : (box21995_15_gram269_right.bind (run row21995Orientation.signs 6 0x802182532153321021505310)) = box21995_15_gram305_run0 := by decide +kernel

theorem box21995_15_gram305_run : box21995_15_gram269_right.bind (run row21995Orientation.signs 6 0x802182532153321021505310) = box21995_15_gram305_run0 :=
  box21995_15_gram305_run0_eq

def box21995_15_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_run0 0 0 1 11 (104660670382450) false).map Grid.toRows)
def box21995_15_gram305_left : Option (Grid 12) := box21995_15_gram305_leftRows.map Grid.ofRows
theorem box21995_15_gram305_left_eq : splitChild? row21995Orientation.signs box21995_15_gram305_run0 0 0 1 11 (104660670382450) false = box21995_15_gram305_left := by decide +kernel

def box21995_15_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_run0 0 0 1 11 (104660670382450) true).map Grid.toRows)
def box21995_15_gram305_right : Option (Grid 12) := box21995_15_gram305_rightRows.map Grid.ofRows
theorem box21995_15_gram305_right_eq : splitChild? row21995Orientation.signs box21995_15_gram305_run0 0 0 1 11 (104660670382450) true = box21995_15_gram305_right := by decide +kernel

theorem box21995_15_gram306_run : box21995_15_gram305_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram305_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram305_left

def box21995_15_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_left 0 0 0 5 (204326947865867) false).map Grid.toRows)
def box21995_15_gram306_left : Option (Grid 12) := box21995_15_gram306_leftRows.map Grid.ofRows
theorem box21995_15_gram306_left_eq : splitChild? row21995Orientation.signs box21995_15_gram305_left 0 0 0 5 (204326947865867) false = box21995_15_gram306_left := by decide +kernel

def box21995_15_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_left 0 0 0 5 (204326947865867) true).map Grid.toRows)
def box21995_15_gram306_right : Option (Grid 12) := box21995_15_gram306_rightRows.map Grid.ofRows
theorem box21995_15_gram306_right_eq : splitChild? row21995Orientation.signs box21995_15_gram305_left 0 0 0 5 (204326947865867) true = box21995_15_gram306_right := by decide +kernel

theorem box21995_15_gram321_run : box21995_15_gram305_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram305_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram305_right

def box21995_15_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_right 0 0 0 5 (204326947865867) false).map Grid.toRows)
def box21995_15_gram321_left : Option (Grid 12) := box21995_15_gram321_leftRows.map Grid.ofRows
theorem box21995_15_gram321_left_eq : splitChild? row21995Orientation.signs box21995_15_gram305_right 0 0 0 5 (204326947865867) false = box21995_15_gram321_left := by decide +kernel

def box21995_15_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram305_right 0 0 0 5 (204326947865867) true).map Grid.toRows)
def box21995_15_gram321_right : Option (Grid 12) := box21995_15_gram321_rightRows.map Grid.ofRows
theorem box21995_15_gram321_right_eq : splitChild? row21995Orientation.signs box21995_15_gram305_right 0 0 0 5 (204326947865867) true = box21995_15_gram321_right := by decide +kernel

def box21995_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram0_right.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153))).map Grid.toRows)
def box21995_15_gram336_run0 : Option (Grid 12) := box21995_15_gram336_run0Rows.map Grid.ofRows
theorem box21995_15_gram336_run0_eq : (box21995_15_gram0_right.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153)) = box21995_15_gram336_run0 := by decide +kernel

theorem box21995_15_gram336_run : box21995_15_gram0_right.bind (run row21995Orientation.signs 7 0x5021213032102153213032102153) = box21995_15_gram336_run0 :=
  box21995_15_gram336_run0_eq

def box21995_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram336_run0 0 0 0 5 (166723579380867) false).map Grid.toRows)
def box21995_15_gram336_left : Option (Grid 12) := box21995_15_gram336_leftRows.map Grid.ofRows
theorem box21995_15_gram336_left_eq : splitChild? row21995Orientation.signs box21995_15_gram336_run0 0 0 0 5 (166723579380867) false = box21995_15_gram336_left := by decide +kernel

def box21995_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram336_run0 0 0 0 5 (166723579380867) true).map Grid.toRows)
def box21995_15_gram336_right : Option (Grid 12) := box21995_15_gram336_rightRows.map Grid.ofRows
theorem box21995_15_gram336_right_eq : splitChild? row21995Orientation.signs box21995_15_gram336_run0 0 0 0 5 (166723579380867) true = box21995_15_gram336_right := by decide +kernel

theorem box21995_15_gram338_run : box21995_15_gram336_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram336_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram336_right

def box21995_15_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram336_right 0 0 1 11 (158078026403057) false).map Grid.toRows)
def box21995_15_gram338_left : Option (Grid 12) := box21995_15_gram338_leftRows.map Grid.ofRows
theorem box21995_15_gram338_left_eq : splitChild? row21995Orientation.signs box21995_15_gram336_right 0 0 1 11 (158078026403057) false = box21995_15_gram338_left := by decide +kernel

def box21995_15_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram336_right 0 0 1 11 (158078026403057) true).map Grid.toRows)
def box21995_15_gram338_right : Option (Grid 12) := box21995_15_gram338_rightRows.map Grid.ofRows
theorem box21995_15_gram338_right_eq : splitChild? row21995Orientation.signs box21995_15_gram336_right 0 0 1 11 (158078026403057) true = box21995_15_gram338_right := by decide +kernel

theorem box21995_15_gram339_run : box21995_15_gram338_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram338_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram338_left

def box21995_15_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram338_left 0 0 0 5 (188211218515153) false).map Grid.toRows)
def box21995_15_gram339_left : Option (Grid 12) := box21995_15_gram339_leftRows.map Grid.ofRows
theorem box21995_15_gram339_left_eq : splitChild? row21995Orientation.signs box21995_15_gram338_left 0 0 0 5 (188211218515153) false = box21995_15_gram339_left := by decide +kernel

def box21995_15_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram338_left 0 0 0 5 (188211218515153) true).map Grid.toRows)
def box21995_15_gram339_right : Option (Grid 12) := box21995_15_gram339_rightRows.map Grid.ofRows
theorem box21995_15_gram339_right_eq : splitChild? row21995Orientation.signs box21995_15_gram338_left 0 0 0 5 (188211218515153) true = box21995_15_gram339_right := by decide +kernel

def box21995_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram339_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_15_gram340_run0 : Option (Grid 12) := box21995_15_gram340_run0Rows.map Grid.ofRows
theorem box21995_15_gram340_run0_eq : (box21995_15_gram339_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_15_gram340_run0 := by decide +kernel

theorem box21995_15_gram340_run : box21995_15_gram339_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_15_gram340_run0 :=
  box21995_15_gram340_run0_eq

def box21995_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram340_run0 0 0 1 11 (136711083994814) false).map Grid.toRows)
def box21995_15_gram340_left : Option (Grid 12) := box21995_15_gram340_leftRows.map Grid.ofRows
theorem box21995_15_gram340_left_eq : splitChild? row21995Orientation.signs box21995_15_gram340_run0 0 0 1 11 (136711083994814) false = box21995_15_gram340_left := by decide +kernel

def box21995_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram340_run0 0 0 1 11 (136711083994814) true).map Grid.toRows)
def box21995_15_gram340_right : Option (Grid 12) := box21995_15_gram340_rightRows.map Grid.ofRows
theorem box21995_15_gram340_right_eq : splitChild? row21995Orientation.signs box21995_15_gram340_run0 0 0 1 11 (136711083994814) true = box21995_15_gram340_right := by decide +kernel

theorem box21995_15_gram341_run : box21995_15_gram340_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram340_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram340_left

def box21995_15_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram340_left 0 0 0 5 (177467398948010) false).map Grid.toRows)
def box21995_15_gram341_left : Option (Grid 12) := box21995_15_gram341_leftRows.map Grid.ofRows
theorem box21995_15_gram341_left_eq : splitChild? row21995Orientation.signs box21995_15_gram340_left 0 0 0 5 (177467398948010) false = box21995_15_gram341_left := by decide +kernel

def box21995_15_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram340_left 0 0 0 5 (177467398948010) true).map Grid.toRows)
def box21995_15_gram341_right : Option (Grid 12) := box21995_15_gram341_rightRows.map Grid.ofRows
theorem box21995_15_gram341_right_eq : splitChild? row21995Orientation.signs box21995_15_gram340_left 0 0 0 5 (177467398948010) true = box21995_15_gram341_right := by decide +kernel

theorem box21995_15_gram357_run : box21995_15_gram341_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram341_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram341_right

def box21995_15_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram341_right 0 0 1 11 (126027612790693) false).map Grid.toRows)
def box21995_15_gram357_left : Option (Grid 12) := box21995_15_gram357_leftRows.map Grid.ofRows
theorem box21995_15_gram357_left_eq : splitChild? row21995Orientation.signs box21995_15_gram341_right 0 0 1 11 (126027612790693) false = box21995_15_gram357_left := by decide +kernel

def box21995_15_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram341_right 0 0 1 11 (126027612790693) true).map Grid.toRows)
def box21995_15_gram357_right : Option (Grid 12) := box21995_15_gram357_rightRows.map Grid.ofRows
theorem box21995_15_gram357_right_eq : splitChild? row21995Orientation.signs box21995_15_gram341_right 0 0 1 11 (126027612790693) true = box21995_15_gram357_right := by decide +kernel

def box21995_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram357_left.bind (run row21995Orientation.signs 2 0x98b3b351))).map Grid.toRows)
def box21995_15_gram358_run0 : Option (Grid 12) := box21995_15_gram358_run0Rows.map Grid.ofRows
theorem box21995_15_gram358_run0_eq : (box21995_15_gram357_left.bind (run row21995Orientation.signs 2 0x98b3b351)) = box21995_15_gram358_run0 := by decide +kernel

theorem box21995_15_gram358_run : box21995_15_gram357_left.bind (run row21995Orientation.signs 2 0x98b3b351) = box21995_15_gram358_run0 :=
  box21995_15_gram358_run0_eq

def box21995_15_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram358_run0 0 0 0 5 (182839308731581) false).map Grid.toRows)
def box21995_15_gram358_left : Option (Grid 12) := box21995_15_gram358_leftRows.map Grid.ofRows
theorem box21995_15_gram358_left_eq : splitChild? row21995Orientation.signs box21995_15_gram358_run0 0 0 0 5 (182839308731581) false = box21995_15_gram358_left := by decide +kernel

def box21995_15_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram358_run0 0 0 0 5 (182839308731581) true).map Grid.toRows)
def box21995_15_gram358_right : Option (Grid 12) := box21995_15_gram358_rightRows.map Grid.ofRows
theorem box21995_15_gram358_right_eq : splitChild? row21995Orientation.signs box21995_15_gram358_run0 0 0 0 5 (182839308731581) true = box21995_15_gram358_right := by decide +kernel

theorem box21995_15_gram389_run : box21995_15_gram339_right.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram339_right :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram339_right

def box21995_15_gram389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram339_right 0 0 1 11 (136711083994814) false).map Grid.toRows)
def box21995_15_gram389_left : Option (Grid 12) := box21995_15_gram389_leftRows.map Grid.ofRows
theorem box21995_15_gram389_left_eq : splitChild? row21995Orientation.signs box21995_15_gram339_right 0 0 1 11 (136711083994814) false = box21995_15_gram389_left := by decide +kernel

def box21995_15_gram389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram339_right 0 0 1 11 (136711083994814) true).map Grid.toRows)
def box21995_15_gram389_right : Option (Grid 12) := box21995_15_gram389_rightRows.map Grid.ofRows
theorem box21995_15_gram389_right_eq : splitChild? row21995Orientation.signs box21995_15_gram339_right 0 0 1 11 (136711083994814) true = box21995_15_gram389_right := by decide +kernel

theorem box21995_15_gram390_run : box21995_15_gram389_left.bind (run row21995Orientation.signs 0 0x0) = box21995_15_gram389_left :=
  run_from_zero row21995Orientation.signs 0 box21995_15_gram389_left

def box21995_15_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram389_left 0 0 0 5 (198955038082296) false).map Grid.toRows)
def box21995_15_gram390_left : Option (Grid 12) := box21995_15_gram390_leftRows.map Grid.ofRows
theorem box21995_15_gram390_left_eq : splitChild? row21995Orientation.signs box21995_15_gram389_left 0 0 0 5 (198955038082296) false = box21995_15_gram390_left := by decide +kernel

def box21995_15_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram389_left 0 0 0 5 (198955038082296) true).map Grid.toRows)
def box21995_15_gram390_right : Option (Grid 12) := box21995_15_gram390_rightRows.map Grid.ofRows
theorem box21995_15_gram390_right_eq : splitChild? row21995Orientation.signs box21995_15_gram389_left 0 0 0 5 (198955038082296) true = box21995_15_gram390_right := by decide +kernel

def box21995_15_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram390_left.bind (run row21995Orientation.signs 1 0x8051))).map Grid.toRows)
def box21995_15_gram391_run0 : Option (Grid 12) := box21995_15_gram391_run0Rows.map Grid.ofRows
theorem box21995_15_gram391_run0_eq : (box21995_15_gram390_left.bind (run row21995Orientation.signs 1 0x8051)) = box21995_15_gram391_run0 := by decide +kernel

theorem box21995_15_gram391_run : box21995_15_gram390_left.bind (run row21995Orientation.signs 1 0x8051) = box21995_15_gram391_run0 :=
  box21995_15_gram391_run0_eq

def box21995_15_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram391_run0 0 0 1 11 (126027612790693) false).map Grid.toRows)
def box21995_15_gram391_left : Option (Grid 12) := box21995_15_gram391_leftRows.map Grid.ofRows
theorem box21995_15_gram391_left_eq : splitChild? row21995Orientation.signs box21995_15_gram391_run0 0 0 1 11 (126027612790693) false = box21995_15_gram391_left := by decide +kernel

def box21995_15_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram391_run0 0 0 1 11 (126027612790693) true).map Grid.toRows)
def box21995_15_gram391_right : Option (Grid 12) := box21995_15_gram391_rightRows.map Grid.ofRows
theorem box21995_15_gram391_right_eq : splitChild? row21995Orientation.signs box21995_15_gram391_run0 0 0 1 11 (126027612790693) true = box21995_15_gram391_right := by decide +kernel

def box21995_15_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_15_gram390_right.bind (run row21995Orientation.signs 4 0x809191b07385b051))).map Grid.toRows)
def box21995_15_gram420_run0 : Option (Grid 12) := box21995_15_gram420_run0Rows.map Grid.ofRows
theorem box21995_15_gram420_run0_eq : (box21995_15_gram390_right.bind (run row21995Orientation.signs 4 0x809191b07385b051)) = box21995_15_gram420_run0 := by decide +kernel

theorem box21995_15_gram420_run : box21995_15_gram390_right.bind (run row21995Orientation.signs 4 0x809191b07385b051) = box21995_15_gram420_run0 :=
  box21995_15_gram420_run0_eq

def box21995_15_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram420_run0 0 0 1 11 (126027612790693) false).map Grid.toRows)
def box21995_15_gram420_left : Option (Grid 12) := box21995_15_gram420_leftRows.map Grid.ofRows
theorem box21995_15_gram420_left_eq : splitChild? row21995Orientation.signs box21995_15_gram420_run0 0 0 1 11 (126027612790693) false = box21995_15_gram420_left := by decide +kernel

def box21995_15_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_15_gram420_run0 0 0 1 11 (126027612790693) true).map Grid.toRows)
def box21995_15_gram420_right : Option (Grid 12) := box21995_15_gram420_rightRows.map Grid.ofRows
theorem box21995_15_gram420_right_eq : splitChild? row21995Orientation.signs box21995_15_gram420_run0 0 0 1 11 (126027612790693) true = box21995_15_gram420_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
