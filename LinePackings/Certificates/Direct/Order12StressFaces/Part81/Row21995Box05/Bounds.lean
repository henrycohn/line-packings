module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box21995_5_start : Option (Grid 12) := box21995_5_startRows.map Grid.ofRows
theorem box21995_5_start_eq : (some (angleStart row21995Pattern row21995Cuts (205635062673177, 206004498580110))) = box21995_5_start := by decide +kernel

def box21995_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_start.bind (run row21995Orientation.signs 14 0x21303210215380515021213032107185718321537385946021303210))).map Grid.toRows)
def box21995_5_gram0_run0 : Option (Grid 12) := box21995_5_gram0_run0Rows.map Grid.ofRows
theorem box21995_5_gram0_run0_eq : (box21995_5_start.bind (run row21995Orientation.signs 14 0x21303210215380515021213032107185718321537385946021303210)) = box21995_5_gram0_run0 := by decide +kernel

theorem box21995_5_gram0_run : box21995_5_start.bind (run row21995Orientation.signs 14 0x21303210215380515021213032107185718321537385946021303210) = box21995_5_gram0_run0 :=
  box21995_5_gram0_run0_eq

def box21995_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram0_run0 0 0 1 11 (112494026408898) false).map Grid.toRows)
def box21995_5_gram0_left : Option (Grid 12) := box21995_5_gram0_leftRows.map Grid.ofRows
theorem box21995_5_gram0_left_eq : splitChild? row21995Orientation.signs box21995_5_gram0_run0 0 0 1 11 (112494026408898) false = box21995_5_gram0_left := by decide +kernel

def box21995_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram0_run0 0 0 1 11 (112494026408898) true).map Grid.toRows)
def box21995_5_gram0_right : Option (Grid 12) := box21995_5_gram0_rightRows.map Grid.ofRows
theorem box21995_5_gram0_right_eq : splitChild? row21995Orientation.signs box21995_5_gram0_run0 0 0 1 11 (112494026408898) true = box21995_5_gram0_right := by decide +kernel

def box21995_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram0_left.bind (run row21995Orientation.signs 4 0x5021213032102153))).map Grid.toRows)
def box21995_5_gram1_run0 : Option (Grid 12) := box21995_5_gram1_run0Rows.map Grid.ofRows
theorem box21995_5_gram1_run0_eq : (box21995_5_gram0_left.bind (run row21995Orientation.signs 4 0x5021213032102153)) = box21995_5_gram1_run0 := by decide +kernel

theorem box21995_5_gram1_run : box21995_5_gram0_left.bind (run row21995Orientation.signs 4 0x5021213032102153) = box21995_5_gram1_run0 :=
  box21995_5_gram1_run0_eq

def box21995_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_run0 0 0 1 11 (65738790323292) false).map Grid.toRows)
def box21995_5_gram1_left : Option (Grid 12) := box21995_5_gram1_leftRows.map Grid.ofRows
theorem box21995_5_gram1_left_eq : splitChild? row21995Orientation.signs box21995_5_gram1_run0 0 0 1 11 (65738790323292) false = box21995_5_gram1_left := by decide +kernel

def box21995_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_run0 0 0 1 11 (65738790323292) true).map Grid.toRows)
def box21995_5_gram1_right : Option (Grid 12) := box21995_5_gram1_rightRows.map Grid.ofRows
theorem box21995_5_gram1_right_eq : splitChild? row21995Orientation.signs box21995_5_gram1_run0 0 0 1 11 (65738790323292) true = box21995_5_gram1_right := by decide +kernel

theorem box21995_5_gram17_run : box21995_5_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram1_right

def box21995_5_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_right 0 0 0 5 (162939057227888) false).map Grid.toRows)
def box21995_5_gram17_left : Option (Grid 12) := box21995_5_gram17_leftRows.map Grid.ofRows
theorem box21995_5_gram17_left_eq : splitChild? row21995Orientation.signs box21995_5_gram1_right 0 0 0 5 (162939057227888) false = box21995_5_gram17_left := by decide +kernel

def box21995_5_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram1_right 0 0 0 5 (162939057227888) true).map Grid.toRows)
def box21995_5_gram17_right : Option (Grid 12) := box21995_5_gram17_rightRows.map Grid.ofRows
theorem box21995_5_gram17_right_eq : splitChild? row21995Orientation.signs box21995_5_gram1_right 0 0 0 5 (162939057227888) true = box21995_5_gram17_right := by decide +kernel

theorem box21995_5_gram19_run : box21995_5_gram17_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram17_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram17_right

def box21995_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram17_right 0 0 1 11 (89116408366095) false).map Grid.toRows)
def box21995_5_gram19_left : Option (Grid 12) := box21995_5_gram19_leftRows.map Grid.ofRows
theorem box21995_5_gram19_left_eq : splitChild? row21995Orientation.signs box21995_5_gram17_right 0 0 1 11 (89116408366095) false = box21995_5_gram19_left := by decide +kernel

def box21995_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram17_right 0 0 1 11 (89116408366095) true).map Grid.toRows)
def box21995_5_gram19_right : Option (Grid 12) := box21995_5_gram19_rightRows.map Grid.ofRows
theorem box21995_5_gram19_right_eq : splitChild? row21995Orientation.signs box21995_5_gram17_right 0 0 1 11 (89116408366095) true = box21995_5_gram19_right := by decide +kernel

theorem box21995_5_gram49_run : box21995_5_gram19_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram19_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram19_right

def box21995_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram19_right 0 0 0 5 (184471777903999) false).map Grid.toRows)
def box21995_5_gram49_left : Option (Grid 12) := box21995_5_gram49_leftRows.map Grid.ofRows
theorem box21995_5_gram49_left_eq : splitChild? row21995Orientation.signs box21995_5_gram19_right 0 0 0 5 (184471777903999) false = box21995_5_gram49_left := by decide +kernel

def box21995_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram19_right 0 0 0 5 (184471777903999) true).map Grid.toRows)
def box21995_5_gram49_right : Option (Grid 12) := box21995_5_gram49_rightRows.map Grid.ofRows
theorem box21995_5_gram49_right_eq : splitChild? row21995Orientation.signs box21995_5_gram19_right 0 0 0 5 (184471777903999) true = box21995_5_gram49_right := by decide +kernel

def box21995_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram49_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
def box21995_5_gram59_run0 : Option (Grid 12) := box21995_5_gram59_run0Rows.map Grid.ofRows
theorem box21995_5_gram59_run0_eq : (box21995_5_gram49_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_5_gram59_run0 := by decide +kernel

theorem box21995_5_gram59_run : box21995_5_gram49_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_5_gram59_run0 :=
  box21995_5_gram59_run0_eq

def box21995_5_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram59_run0 0 0 1 11 (100805217387496) false).map Grid.toRows)
def box21995_5_gram59_left : Option (Grid 12) := box21995_5_gram59_leftRows.map Grid.ofRows
theorem box21995_5_gram59_left_eq : splitChild? row21995Orientation.signs box21995_5_gram59_run0 0 0 1 11 (100805217387496) false = box21995_5_gram59_left := by decide +kernel

def box21995_5_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram59_run0 0 0 1 11 (100805217387496) true).map Grid.toRows)
def box21995_5_gram59_right : Option (Grid 12) := box21995_5_gram59_rightRows.map Grid.ofRows
theorem box21995_5_gram59_right_eq : splitChild? row21995Orientation.signs box21995_5_gram59_run0 0 0 1 11 (100805217387496) true = box21995_5_gram59_right := by decide +kernel

def box21995_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_5_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box21995_5_gram90_run0 : Option (Grid 12) := box21995_5_gram90_run0Rows.map Grid.ofRows
theorem box21995_5_gram90_run0_eq : (box21995_5_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box21995_5_gram90_run0 := by decide +kernel

theorem box21995_5_gram90_run : box21995_5_gram0_right.bind (run row21995Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box21995_5_gram90_run0 :=
  box21995_5_gram90_run0_eq

def box21995_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram90_run0 0 0 1 11 (159249262494504) false).map Grid.toRows)
def box21995_5_gram90_left : Option (Grid 12) := box21995_5_gram90_leftRows.map Grid.ofRows
theorem box21995_5_gram90_left_eq : splitChild? row21995Orientation.signs box21995_5_gram90_run0 0 0 1 11 (159249262494504) false = box21995_5_gram90_left := by decide +kernel

def box21995_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram90_run0 0 0 1 11 (159249262494504) true).map Grid.toRows)
def box21995_5_gram90_right : Option (Grid 12) := box21995_5_gram90_rightRows.map Grid.ofRows
theorem box21995_5_gram90_right_eq : splitChild? row21995Orientation.signs box21995_5_gram90_run0 0 0 1 11 (159249262494504) true = box21995_5_gram90_right := by decide +kernel

theorem box21995_5_gram91_run : box21995_5_gram90_left.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram90_left :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram90_left

def box21995_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram90_left 0 0 0 5 (162939057227888) false).map Grid.toRows)
def box21995_5_gram91_left : Option (Grid 12) := box21995_5_gram91_leftRows.map Grid.ofRows
theorem box21995_5_gram91_left_eq : splitChild? row21995Orientation.signs box21995_5_gram90_left 0 0 0 5 (162939057227888) false = box21995_5_gram91_left := by decide +kernel

def box21995_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram90_left 0 0 0 5 (162939057227888) true).map Grid.toRows)
def box21995_5_gram91_right : Option (Grid 12) := box21995_5_gram91_rightRows.map Grid.ofRows
theorem box21995_5_gram91_right_eq : splitChild? row21995Orientation.signs box21995_5_gram90_left 0 0 0 5 (162939057227888) true = box21995_5_gram91_right := by decide +kernel

theorem box21995_5_gram93_run : box21995_5_gram91_right.bind (run row21995Orientation.signs 0 0x0) = box21995_5_gram91_right :=
  run_from_zero row21995Orientation.signs 0 box21995_5_gram91_right

def box21995_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram91_right 0 0 1 11 (135871644451701) false).map Grid.toRows)
def box21995_5_gram93_left : Option (Grid 12) := box21995_5_gram93_leftRows.map Grid.ofRows
theorem box21995_5_gram93_left_eq : splitChild? row21995Orientation.signs box21995_5_gram91_right 0 0 1 11 (135871644451701) false = box21995_5_gram93_left := by decide +kernel

def box21995_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_5_gram91_right 0 0 1 11 (135871644451701) true).map Grid.toRows)
def box21995_5_gram93_right : Option (Grid 12) := box21995_5_gram93_rightRows.map Grid.ofRows
theorem box21995_5_gram93_right_eq : splitChild? row21995Orientation.signs box21995_5_gram91_right 0 0 1 11 (135871644451701) true = box21995_5_gram93_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
