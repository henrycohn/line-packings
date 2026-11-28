module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12133_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12133Pattern row12133Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box12133_10_start : Option (Grid 12) := box12133_10_startRows.map Grid.ofRows
theorem box12133_10_start_eq : (some (angleStart row12133Pattern row12133Cuts (207482242207841, 207851678114774))) = box12133_10_start := by decide +kernel

def box12133_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173))).map Grid.toRows)
def box12133_10_gram0_run0 : Option (Grid 12) := box12133_10_gram0_run0Rows.map Grid.ofRows
theorem box12133_10_gram0_run0_eq : (box12133_10_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173)) = box12133_10_gram0_run0 := by decide +kernel

theorem box12133_10_gram0_run : box12133_10_start.bind (run row12133Orientation.signs 14 0x612021303210213032102130321021303210213084b987b3b083b173) = box12133_10_gram0_run0 :=
  box12133_10_gram0_run0_eq

def box12133_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram0_run0 0 0 1 10 (116128698489512) false).map Grid.toRows)
def box12133_10_gram0_left : Option (Grid 12) := box12133_10_gram0_leftRows.map Grid.ofRows
theorem box12133_10_gram0_left_eq : splitChild? row12133Orientation.signs box12133_10_gram0_run0 0 0 1 10 (116128698489512) false = box12133_10_gram0_left := by decide +kernel

def box12133_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram0_run0 0 0 1 10 (116128698489512) true).map Grid.toRows)
def box12133_10_gram0_right : Option (Grid 12) := box12133_10_gram0_rightRows.map Grid.ofRows
theorem box12133_10_gram0_right_eq : splitChild? row12133Orientation.signs box12133_10_gram0_run0 0 0 1 10 (116128698489512) true = box12133_10_gram0_right := by decide +kernel

theorem box12133_10_gram1_run : box12133_10_gram0_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram0_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram0_left

def box12133_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram0_left 0 0 1 8 (118224929257558) false).map Grid.toRows)
def box12133_10_gram1_left : Option (Grid 12) := box12133_10_gram1_leftRows.map Grid.ofRows
theorem box12133_10_gram1_left_eq : splitChild? row12133Orientation.signs box12133_10_gram0_left 0 0 1 8 (118224929257558) false = box12133_10_gram1_left := by decide +kernel

def box12133_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram0_left 0 0 1 8 (118224929257558) true).map Grid.toRows)
def box12133_10_gram1_right : Option (Grid 12) := box12133_10_gram1_rightRows.map Grid.ofRows
theorem box12133_10_gram1_right_eq : splitChild? row12133Orientation.signs box12133_10_gram0_left 0 0 1 8 (118224929257558) true = box12133_10_gram1_right := by decide +kernel

theorem box12133_10_gram2_run : box12133_10_gram1_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram1_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram1_left

def box12133_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram1_left 0 0 4 8 (100724898904024) false).map Grid.toRows)
def box12133_10_gram2_left : Option (Grid 12) := box12133_10_gram2_leftRows.map Grid.ofRows
theorem box12133_10_gram2_left_eq : splitChild? row12133Orientation.signs box12133_10_gram1_left 0 0 4 8 (100724898904024) false = box12133_10_gram2_left := by decide +kernel

def box12133_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram1_left 0 0 4 8 (100724898904024) true).map Grid.toRows)
def box12133_10_gram2_right : Option (Grid 12) := box12133_10_gram2_rightRows.map Grid.ofRows
theorem box12133_10_gram2_right_eq : splitChild? row12133Orientation.signs box12133_10_gram1_left 0 0 4 8 (100724898904024) true = box12133_10_gram2_right := by decide +kernel

def box12133_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram2_left.bind (run row12133Orientation.signs 1 0x4081))).map Grid.toRows)
def box12133_10_gram3_run0 : Option (Grid 12) := box12133_10_gram3_run0Rows.map Grid.ofRows
theorem box12133_10_gram3_run0_eq : (box12133_10_gram2_left.bind (run row12133Orientation.signs 1 0x4081)) = box12133_10_gram3_run0 := by decide +kernel

theorem box12133_10_gram3_run : box12133_10_gram2_left.bind (run row12133Orientation.signs 1 0x4081) = box12133_10_gram3_run0 :=
  box12133_10_gram3_run0_eq

def box12133_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram3_run0 0 0 1 10 (70267208676881) false).map Grid.toRows)
def box12133_10_gram3_left : Option (Grid 12) := box12133_10_gram3_leftRows.map Grid.ofRows
theorem box12133_10_gram3_left_eq : splitChild? row12133Orientation.signs box12133_10_gram3_run0 0 0 1 10 (70267208676881) false = box12133_10_gram3_left := by decide +kernel

def box12133_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram3_run0 0 0 1 10 (70267208676881) true).map Grid.toRows)
def box12133_10_gram3_right : Option (Grid 12) := box12133_10_gram3_rightRows.map Grid.ofRows
theorem box12133_10_gram3_right_eq : splitChild? row12133Orientation.signs box12133_10_gram3_run0 0 0 1 10 (70267208676881) true = box12133_10_gram3_right := by decide +kernel

theorem box12133_10_gram29_run : box12133_10_gram3_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram3_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram3_right

def box12133_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram3_right 0 0 1 8 (73411554828950) false).map Grid.toRows)
def box12133_10_gram29_left : Option (Grid 12) := box12133_10_gram29_leftRows.map Grid.ofRows
theorem box12133_10_gram29_left_eq : splitChild? row12133Orientation.signs box12133_10_gram3_right 0 0 1 8 (73411554828950) false = box12133_10_gram29_left := by decide +kernel

def box12133_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram3_right 0 0 1 8 (73411554828950) true).map Grid.toRows)
def box12133_10_gram29_right : Option (Grid 12) := box12133_10_gram29_rightRows.map Grid.ofRows
theorem box12133_10_gram29_right_eq : splitChild? row12133Orientation.signs box12133_10_gram3_right 0 0 1 8 (73411554828950) true = box12133_10_gram29_right := by decide +kernel

theorem box12133_10_gram81_run : box12133_10_gram1_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram1_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram1_right

def box12133_10_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram1_right 0 0 4 8 (100724898904024) false).map Grid.toRows)
def box12133_10_gram81_left : Option (Grid 12) := box12133_10_gram81_leftRows.map Grid.ofRows
theorem box12133_10_gram81_left_eq : splitChild? row12133Orientation.signs box12133_10_gram1_right 0 0 4 8 (100724898904024) false = box12133_10_gram81_left := by decide +kernel

def box12133_10_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram1_right 0 0 4 8 (100724898904024) true).map Grid.toRows)
def box12133_10_gram81_right : Option (Grid 12) := box12133_10_gram81_rightRows.map Grid.ofRows
theorem box12133_10_gram81_right_eq : splitChild? row12133Orientation.signs box12133_10_gram1_right 0 0 4 8 (100724898904024) true = box12133_10_gram81_right := by decide +kernel

theorem box12133_10_gram82_run : box12133_10_gram81_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram81_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram81_left

def box12133_10_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram81_left 0 0 1 10 (70267208676881) false).map Grid.toRows)
def box12133_10_gram82_left : Option (Grid 12) := box12133_10_gram82_leftRows.map Grid.ofRows
theorem box12133_10_gram82_left_eq : splitChild? row12133Orientation.signs box12133_10_gram81_left 0 0 1 10 (70267208676881) false = box12133_10_gram82_left := by decide +kernel

def box12133_10_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram81_left 0 0 1 10 (70267208676881) true).map Grid.toRows)
def box12133_10_gram82_right : Option (Grid 12) := box12133_10_gram82_rightRows.map Grid.ofRows
theorem box12133_10_gram82_right_eq : splitChild? row12133Orientation.signs box12133_10_gram81_left 0 0 1 10 (70267208676881) true = box12133_10_gram82_right := by decide +kernel

theorem box12133_10_gram83_run : box12133_10_gram82_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram82_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram82_left

def box12133_10_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram82_left 0 0 1 8 (163038303686166) false).map Grid.toRows)
def box12133_10_gram83_left : Option (Grid 12) := box12133_10_gram83_leftRows.map Grid.ofRows
theorem box12133_10_gram83_left_eq : splitChild? row12133Orientation.signs box12133_10_gram82_left 0 0 1 8 (163038303686166) false = box12133_10_gram83_left := by decide +kernel

def box12133_10_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram82_left 0 0 1 8 (163038303686166) true).map Grid.toRows)
def box12133_10_gram83_right : Option (Grid 12) := box12133_10_gram83_rightRows.map Grid.ofRows
theorem box12133_10_gram83_right_eq : splitChild? row12133Orientation.signs box12133_10_gram82_left 0 0 1 8 (163038303686166) true = box12133_10_gram83_right := by decide +kernel

theorem box12133_10_gram84_run : box12133_10_gram83_left.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram83_left :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram83_left

def box12133_10_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram83_left 0 0 4 8 (62565308884137) false).map Grid.toRows)
def box12133_10_gram84_left : Option (Grid 12) := box12133_10_gram84_leftRows.map Grid.ofRows
theorem box12133_10_gram84_left_eq : splitChild? row12133Orientation.signs box12133_10_gram83_left 0 0 4 8 (62565308884137) false = box12133_10_gram84_left := by decide +kernel

def box12133_10_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram83_left 0 0 4 8 (62565308884137) true).map Grid.toRows)
def box12133_10_gram84_right : Option (Grid 12) := box12133_10_gram84_rightRows.map Grid.ofRows
theorem box12133_10_gram84_right_eq : splitChild? row12133Orientation.signs box12133_10_gram83_left 0 0 4 8 (62565308884137) true = box12133_10_gram84_right := by decide +kernel

def box12133_10_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram83_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
def box12133_10_gram141_run0 : Option (Grid 12) := box12133_10_gram141_run0Rows.map Grid.ofRows
theorem box12133_10_gram141_run0_eq : (box12133_10_gram83_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_10_gram141_run0 := by decide +kernel

theorem box12133_10_gram141_run : box12133_10_gram83_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_10_gram141_run0 :=
  box12133_10_gram141_run0_eq

def box12133_10_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram141_run0 0 0 4 8 (66242812003210) false).map Grid.toRows)
def box12133_10_gram141_left : Option (Grid 12) := box12133_10_gram141_leftRows.map Grid.ofRows
theorem box12133_10_gram141_left_eq : splitChild? row12133Orientation.signs box12133_10_gram141_run0 0 0 4 8 (66242812003210) false = box12133_10_gram141_left := by decide +kernel

def box12133_10_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram141_run0 0 0 4 8 (66242812003210) true).map Grid.toRows)
def box12133_10_gram141_right : Option (Grid 12) := box12133_10_gram141_rightRows.map Grid.ofRows
theorem box12133_10_gram141_right_eq : splitChild? row12133Orientation.signs box12133_10_gram141_run0 0 0 4 8 (66242812003210) true = box12133_10_gram141_right := by decide +kernel

theorem box12133_10_gram178_run : box12133_10_gram82_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram82_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram82_right

def box12133_10_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram82_right 0 0 1 8 (163038303686166) false).map Grid.toRows)
def box12133_10_gram178_left : Option (Grid 12) := box12133_10_gram178_leftRows.map Grid.ofRows
theorem box12133_10_gram178_left_eq : splitChild? row12133Orientation.signs box12133_10_gram82_right 0 0 1 8 (163038303686166) false = box12133_10_gram178_left := by decide +kernel

def box12133_10_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram82_right 0 0 1 8 (163038303686166) true).map Grid.toRows)
def box12133_10_gram178_right : Option (Grid 12) := box12133_10_gram178_rightRows.map Grid.ofRows
theorem box12133_10_gram178_right_eq : splitChild? row12133Orientation.signs box12133_10_gram82_right 0 0 1 8 (163038303686166) true = box12133_10_gram178_right := by decide +kernel

def box12133_10_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4))).map Grid.toRows)
def box12133_10_gram234_run0 : Option (Grid 12) := box12133_10_gram234_run0Rows.map Grid.ofRows
theorem box12133_10_gram234_run0_eq : (box12133_10_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4)) = box12133_10_gram234_run0 := by decide +kernel

theorem box12133_10_gram234_run : box12133_10_gram0_right.bind (run row12133Orientation.signs 2 0x91a451a4) = box12133_10_gram234_run0 :=
  box12133_10_gram234_run0_eq

def box12133_10_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram234_run0 0 0 1 8 (118224929257558) false).map Grid.toRows)
def box12133_10_gram234_left : Option (Grid 12) := box12133_10_gram234_leftRows.map Grid.ofRows
theorem box12133_10_gram234_left_eq : splitChild? row12133Orientation.signs box12133_10_gram234_run0 0 0 1 8 (118224929257558) false = box12133_10_gram234_left := by decide +kernel

def box12133_10_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram234_run0 0 0 1 8 (118224929257558) true).map Grid.toRows)
def box12133_10_gram234_right : Option (Grid 12) := box12133_10_gram234_rightRows.map Grid.ofRows
theorem box12133_10_gram234_right_eq : splitChild? row12133Orientation.signs box12133_10_gram234_run0 0 0 1 8 (118224929257558) true = box12133_10_gram234_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
