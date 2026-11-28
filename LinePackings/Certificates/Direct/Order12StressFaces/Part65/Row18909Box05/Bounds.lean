module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box18909_5_start : Option (Grid 12) := box18909_5_startRows.map Grid.ofRows
theorem box18909_5_start_eq : (some (angleStart row18909Pattern row18909Cuts (205635062673177, 206004498580110))) = box18909_5_start := by decide +kernel

def box18909_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_start.bind (run row18909Orientation.signs 15 0x215321303210215321303210215321303210a17521533251953143802130))).map Grid.toRows)
def box18909_5_gram0_run0 : Option (Grid 12) := box18909_5_gram0_run0Rows.map Grid.ofRows
theorem box18909_5_gram0_run0_eq : (box18909_5_start.bind (run row18909Orientation.signs 15 0x215321303210215321303210215321303210a17521533251953143802130)) = box18909_5_gram0_run0 := by decide +kernel

theorem box18909_5_gram0_run : box18909_5_start.bind (run row18909Orientation.signs 15 0x215321303210215321303210215321303210a17521533251953143802130) = box18909_5_gram0_run0 :=
  box18909_5_gram0_run0_eq

def box18909_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram0_run0 0 0 5 9 (55545836594040) false).map Grid.toRows)
def box18909_5_gram0_left : Option (Grid 12) := box18909_5_gram0_leftRows.map Grid.ofRows
theorem box18909_5_gram0_left_eq : splitChild? row18909Orientation.signs box18909_5_gram0_run0 0 0 5 9 (55545836594040) false = box18909_5_gram0_left := by decide +kernel

def box18909_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram0_run0 0 0 5 9 (55545836594040) true).map Grid.toRows)
def box18909_5_gram0_right : Option (Grid 12) := box18909_5_gram0_rightRows.map Grid.ofRows
theorem box18909_5_gram0_right_eq : splitChild? row18909Orientation.signs box18909_5_gram0_run0 0 0 5 9 (55545836594040) true = box18909_5_gram0_right := by decide +kernel

def box18909_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram0_left.bind (run row18909Orientation.signs 16 0x6052502182302130321021532130321072532153213032102153935121303210))).map Grid.toRows)
def box18909_5_gram1_run0 : Option (Grid 12) := box18909_5_gram1_run0Rows.map Grid.ofRows
theorem box18909_5_gram1_run0_eq : (box18909_5_gram0_left.bind (run row18909Orientation.signs 16 0x6052502182302130321021532130321072532153213032102153935121303210)) = box18909_5_gram1_run0 := by decide +kernel

theorem box18909_5_gram1_run : box18909_5_gram0_left.bind (run row18909Orientation.signs 16 0x6052502182302130321021532130321072532153213032102153935121303210) = box18909_5_gram1_run0 :=
  box18909_5_gram1_run0_eq

def box18909_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram1_run0 0 0 3 9 (-97860547023036) false).map Grid.toRows)
def box18909_5_gram1_left : Option (Grid 12) := box18909_5_gram1_leftRows.map Grid.ofRows
theorem box18909_5_gram1_left_eq : splitChild? row18909Orientation.signs box18909_5_gram1_run0 0 0 3 9 (-97860547023036) false = box18909_5_gram1_left := by decide +kernel

def box18909_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram1_run0 0 0 3 9 (-97860547023036) true).map Grid.toRows)
def box18909_5_gram1_right : Option (Grid 12) := box18909_5_gram1_rightRows.map Grid.ofRows
theorem box18909_5_gram1_right_eq : splitChild? row18909Orientation.signs box18909_5_gram1_run0 0 0 3 9 (-97860547023036) true = box18909_5_gram1_right := by decide +kernel

theorem box18909_5_gram19_run : box18909_5_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram1_right

def box18909_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram1_right 0 0 1 9 (81199466508650) false).map Grid.toRows)
def box18909_5_gram19_left : Option (Grid 12) := box18909_5_gram19_leftRows.map Grid.ofRows
theorem box18909_5_gram19_left_eq : splitChild? row18909Orientation.signs box18909_5_gram1_right 0 0 1 9 (81199466508650) false = box18909_5_gram19_left := by decide +kernel

def box18909_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram1_right 0 0 1 9 (81199466508650) true).map Grid.toRows)
def box18909_5_gram19_right : Option (Grid 12) := box18909_5_gram19_rightRows.map Grid.ofRows
theorem box18909_5_gram19_right_eq : splitChild? row18909Orientation.signs box18909_5_gram1_right 0 0 1 9 (81199466508650) true = box18909_5_gram19_right := by decide +kernel

def box18909_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram19_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
def box18909_5_gram20_run0 : Option (Grid 12) := box18909_5_gram20_run0Rows.map Grid.ofRows
theorem box18909_5_gram20_run0_eq : (box18909_5_gram19_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_5_gram20_run0 := by decide +kernel

theorem box18909_5_gram20_run : box18909_5_gram19_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_5_gram20_run0 :=
  box18909_5_gram20_run0_eq

def box18909_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_run0 0 0 5 9 (-4596773658662) false).map Grid.toRows)
def box18909_5_gram20_left : Option (Grid 12) := box18909_5_gram20_leftRows.map Grid.ofRows
theorem box18909_5_gram20_left_eq : splitChild? row18909Orientation.signs box18909_5_gram20_run0 0 0 5 9 (-4596773658662) false = box18909_5_gram20_left := by decide +kernel

def box18909_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_run0 0 0 5 9 (-4596773658662) true).map Grid.toRows)
def box18909_5_gram20_right : Option (Grid 12) := box18909_5_gram20_rightRows.map Grid.ofRows
theorem box18909_5_gram20_right_eq : splitChild? row18909Orientation.signs box18909_5_gram20_run0 0 0 5 9 (-4596773658662) true = box18909_5_gram20_right := by decide +kernel

theorem box18909_5_gram40_run : box18909_5_gram20_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram20_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram20_right

def box18909_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_right 0 0 3 9 (-58422050630361) false).map Grid.toRows)
def box18909_5_gram40_left : Option (Grid 12) := box18909_5_gram40_leftRows.map Grid.ofRows
theorem box18909_5_gram40_left_eq : splitChild? row18909Orientation.signs box18909_5_gram20_right 0 0 3 9 (-58422050630361) false = box18909_5_gram40_left := by decide +kernel

def box18909_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_right 0 0 3 9 (-58422050630361) true).map Grid.toRows)
def box18909_5_gram40_right : Option (Grid 12) := box18909_5_gram40_rightRows.map Grid.ofRows
theorem box18909_5_gram40_right_eq : splitChild? row18909Orientation.signs box18909_5_gram20_right 0 0 3 9 (-58422050630361) true = box18909_5_gram40_right := by decide +kernel

def box18909_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram0_right.bind (run row18909Orientation.signs 17 0x60525021823021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box18909_5_gram94_run0 : Option (Grid 12) := box18909_5_gram94_run0Rows.map Grid.ofRows
theorem box18909_5_gram94_run0_eq : (box18909_5_gram0_right.bind (run row18909Orientation.signs 17 0x60525021823021303210215321303210215321303210215321303210215321303210)) = box18909_5_gram94_run0 := by decide +kernel

theorem box18909_5_gram94_run : box18909_5_gram0_right.bind (run row18909Orientation.signs 17 0x60525021823021303210215321303210215321303210215321303210215321303210) = box18909_5_gram94_run0 :=
  box18909_5_gram94_run0_eq

def box18909_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram94_run0 0 0 3 9 (-112494026408898) false).map Grid.toRows)
def box18909_5_gram94_left : Option (Grid 12) := box18909_5_gram94_leftRows.map Grid.ofRows
theorem box18909_5_gram94_left_eq : splitChild? row18909Orientation.signs box18909_5_gram94_run0 0 0 3 9 (-112494026408898) false = box18909_5_gram94_left := by decide +kernel

def box18909_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram94_run0 0 0 3 9 (-112494026408898) true).map Grid.toRows)
def box18909_5_gram94_right : Option (Grid 12) := box18909_5_gram94_rightRows.map Grid.ofRows
theorem box18909_5_gram94_right_eq : splitChild? row18909Orientation.signs box18909_5_gram94_run0 0 0 3 9 (-112494026408898) true = box18909_5_gram94_right := by decide +kernel

theorem box18909_5_gram126_run : box18909_5_gram94_right.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram94_right :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram94_right

def box18909_5_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram94_right 0 0 5 9 (128817432209322) false).map Grid.toRows)
def box18909_5_gram126_left : Option (Grid 12) := box18909_5_gram126_leftRows.map Grid.ofRows
theorem box18909_5_gram126_left_eq : splitChild? row18909Orientation.signs box18909_5_gram94_right 0 0 5 9 (128817432209322) false = box18909_5_gram126_left := by decide +kernel

def box18909_5_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram94_right 0 0 5 9 (128817432209322) true).map Grid.toRows)
def box18909_5_gram126_right : Option (Grid 12) := box18909_5_gram126_rightRows.map Grid.ofRows
theorem box18909_5_gram126_right_eq : splitChild? row18909Orientation.signs box18909_5_gram94_right 0 0 5 9 (128817432209322) true = box18909_5_gram126_right := by decide +kernel

theorem box18909_5_gram127_run : box18909_5_gram126_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram126_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram126_left

def box18909_5_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram126_left 0 0 1 9 (81199466508650) false).map Grid.toRows)
def box18909_5_gram127_left : Option (Grid 12) := box18909_5_gram127_leftRows.map Grid.ofRows
theorem box18909_5_gram127_left_eq : splitChild? row18909Orientation.signs box18909_5_gram126_left 0 0 1 9 (81199466508650) false = box18909_5_gram127_left := by decide +kernel

def box18909_5_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram126_left 0 0 1 9 (81199466508650) true).map Grid.toRows)
def box18909_5_gram127_right : Option (Grid 12) := box18909_5_gram127_rightRows.map Grid.ofRows
theorem box18909_5_gram127_right_eq : splitChild? row18909Orientation.signs box18909_5_gram126_left 0 0 1 9 (81199466508650) true = box18909_5_gram127_right := by decide +kernel

def box18909_5_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram127_left.bind (run row18909Orientation.signs 1 0x6194))).map Grid.toRows)
def box18909_5_gram128_run0 : Option (Grid 12) := box18909_5_gram128_run0Rows.map Grid.ofRows
theorem box18909_5_gram128_run0_eq : (box18909_5_gram127_left.bind (run row18909Orientation.signs 1 0x6194)) = box18909_5_gram128_run0 := by decide +kernel

theorem box18909_5_gram128_run : box18909_5_gram127_left.bind (run row18909Orientation.signs 1 0x6194) = box18909_5_gram128_run0 :=
  box18909_5_gram128_run0_eq

def box18909_5_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram128_run0 0 0 3 9 (-65738790323292) false).map Grid.toRows)
def box18909_5_gram128_left : Option (Grid 12) := box18909_5_gram128_leftRows.map Grid.ofRows
theorem box18909_5_gram128_left_eq : splitChild? row18909Orientation.signs box18909_5_gram128_run0 0 0 3 9 (-65738790323292) false = box18909_5_gram128_left := by decide +kernel

def box18909_5_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram128_run0 0 0 3 9 (-65738790323292) true).map Grid.toRows)
def box18909_5_gram128_right : Option (Grid 12) := box18909_5_gram128_rightRows.map Grid.ofRows
theorem box18909_5_gram128_right_eq : splitChild? row18909Orientation.signs box18909_5_gram128_run0 0 0 3 9 (-65738790323292) true = box18909_5_gram128_right := by decide +kernel

def box18909_5_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram127_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971))).map Grid.toRows)
def box18909_5_gram165_run0 : Option (Grid 12) := box18909_5_gram165_run0Rows.map Grid.ofRows
theorem box18909_5_gram165_run0_eq : (box18909_5_gram127_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971)) = box18909_5_gram165_run0 := by decide +kernel

theorem box18909_5_gram165_run : box18909_5_gram127_right.bind (run row18909Orientation.signs 5 0x9174749142519174a971) = box18909_5_gram165_run0 :=
  box18909_5_gram165_run0_eq

def box18909_5_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram165_run0 0 0 3 9 (-65738790323292) false).map Grid.toRows)
def box18909_5_gram165_left : Option (Grid 12) := box18909_5_gram165_leftRows.map Grid.ofRows
theorem box18909_5_gram165_left_eq : splitChild? row18909Orientation.signs box18909_5_gram165_run0 0 0 3 9 (-65738790323292) false = box18909_5_gram165_left := by decide +kernel

def box18909_5_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram165_run0 0 0 3 9 (-65738790323292) true).map Grid.toRows)
def box18909_5_gram165_right : Option (Grid 12) := box18909_5_gram165_rightRows.map Grid.ofRows
theorem box18909_5_gram165_right_eq : splitChild? row18909Orientation.signs box18909_5_gram165_run0 0 0 3 9 (-65738790323292) true = box18909_5_gram165_right := by decide +kernel

def box18909_5_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram126_right.bind (run row18909Orientation.signs 1 0x6593))).map Grid.toRows)
def box18909_5_gram220_run0 : Option (Grid 12) := box18909_5_gram220_run0Rows.map Grid.ofRows
theorem box18909_5_gram220_run0_eq : (box18909_5_gram126_right.bind (run row18909Orientation.signs 1 0x6593)) = box18909_5_gram220_run0 := by decide +kernel

theorem box18909_5_gram220_run : box18909_5_gram126_right.bind (run row18909Orientation.signs 1 0x6593) = box18909_5_gram220_run0 :=
  box18909_5_gram220_run0_eq

def box18909_5_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram220_run0 0 0 1 9 (81199466508650) false).map Grid.toRows)
def box18909_5_gram220_left : Option (Grid 12) := box18909_5_gram220_leftRows.map Grid.ofRows
theorem box18909_5_gram220_left_eq : splitChild? row18909Orientation.signs box18909_5_gram220_run0 0 0 1 9 (81199466508650) false = box18909_5_gram220_left := by decide +kernel

def box18909_5_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram220_run0 0 0 1 9 (81199466508650) true).map Grid.toRows)
def box18909_5_gram220_right : Option (Grid 12) := box18909_5_gram220_rightRows.map Grid.ofRows
theorem box18909_5_gram220_right_eq : splitChild? row18909Orientation.signs box18909_5_gram220_run0 0 0 1 9 (81199466508650) true = box18909_5_gram220_right := by decide +kernel

def box18909_5_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram220_right.bind (run row18909Orientation.signs 1 0x9174))).map Grid.toRows)
def box18909_5_gram226_run0 : Option (Grid 12) := box18909_5_gram226_run0Rows.map Grid.ofRows
theorem box18909_5_gram226_run0_eq : (box18909_5_gram220_right.bind (run row18909Orientation.signs 1 0x9174)) = box18909_5_gram226_run0 := by decide +kernel

theorem box18909_5_gram226_run : box18909_5_gram220_right.bind (run row18909Orientation.signs 1 0x9174) = box18909_5_gram226_run0 :=
  box18909_5_gram226_run0_eq

def box18909_5_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram226_run0 0 0 3 9 (-65738790323292) false).map Grid.toRows)
def box18909_5_gram226_left : Option (Grid 12) := box18909_5_gram226_leftRows.map Grid.ofRows
theorem box18909_5_gram226_left_eq : splitChild? row18909Orientation.signs box18909_5_gram226_run0 0 0 3 9 (-65738790323292) false = box18909_5_gram226_left := by decide +kernel

def box18909_5_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram226_run0 0 0 3 9 (-65738790323292) true).map Grid.toRows)
def box18909_5_gram226_right : Option (Grid 12) := box18909_5_gram226_rightRows.map Grid.ofRows
theorem box18909_5_gram226_right_eq : splitChild? row18909Orientation.signs box18909_5_gram226_run0 0 0 3 9 (-65738790323292) true = box18909_5_gram226_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
