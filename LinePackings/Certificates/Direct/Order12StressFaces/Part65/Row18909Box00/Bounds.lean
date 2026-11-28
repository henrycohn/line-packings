module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18909 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box18909_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18909Pattern row18909Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
def box18909_0_start : Option (Grid 12) := box18909_0_startRows.map Grid.ofRows
theorem box18909_0_start_eq : (some (angleStart row18909Pattern row18909Cuts (203787883138514, 204157319045446))) = box18909_0_start := by decide +kernel

def box18909_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_start.bind (run row18909Orientation.signs 20 0x2130321021532130321021533210215321303210215321303210a175215395713251438021303210))).map Grid.toRows)
def box18909_0_gram0_run0 : Option (Grid 12) := box18909_0_gram0_run0Rows.map Grid.ofRows
theorem box18909_0_gram0_run0_eq : (box18909_0_start.bind (run row18909Orientation.signs 20 0x2130321021532130321021533210215321303210215321303210a175215395713251438021303210)) = box18909_0_gram0_run0 := by decide +kernel

theorem box18909_0_gram0_run : box18909_0_start.bind (run row18909Orientation.signs 20 0x2130321021532130321021533210215321303210215321303210a175215395713251438021303210) = box18909_0_gram0_run0 :=
  box18909_0_gram0_run0_eq

def box18909_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram0_run0 0 0 5 9 (46789105062251) false).map Grid.toRows)
def box18909_0_gram0_left : Option (Grid 12) := box18909_0_gram0_leftRows.map Grid.ofRows
theorem box18909_0_gram0_left_eq : splitChild? row18909Orientation.signs box18909_0_gram0_run0 0 0 5 9 (46789105062251) false = box18909_0_gram0_left := by decide +kernel

def box18909_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram0_run0 0 0 5 9 (46789105062251) true).map Grid.toRows)
def box18909_0_gram0_right : Option (Grid 12) := box18909_0_gram0_rightRows.map Grid.ofRows
theorem box18909_0_gram0_right_eq : splitChild? row18909Orientation.signs box18909_0_gram0_run0 0 0 5 9 (46789105062251) true = box18909_0_gram0_right := by decide +kernel

def box18909_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram0_left.bind (run row18909Orientation.signs 19 0x3210502182302130612042103210725321532130321021536052213032102153935150213210))).map Grid.toRows)
def box18909_0_gram1_run0 : Option (Grid 12) := box18909_0_gram1_run0Rows.map Grid.ofRows
theorem box18909_0_gram1_run0_eq : (box18909_0_gram0_left.bind (run row18909Orientation.signs 19 0x3210502182302130612042103210725321532130321021536052213032102153935150213210)) = box18909_0_gram1_run0 := by decide +kernel

theorem box18909_0_gram1_run : box18909_0_gram0_left.bind (run row18909Orientation.signs 19 0x3210502182302130612042103210725321532130321021536052213032102153935150213210) = box18909_0_gram1_run0 :=
  box18909_0_gram1_run0_eq

def box18909_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram1_run0 0 0 3 9 (-95304122653226) false).map Grid.toRows)
def box18909_0_gram1_left : Option (Grid 12) := box18909_0_gram1_leftRows.map Grid.ofRows
theorem box18909_0_gram1_left_eq : splitChild? row18909Orientation.signs box18909_0_gram1_run0 0 0 3 9 (-95304122653226) false = box18909_0_gram1_left := by decide +kernel

def box18909_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram1_run0 0 0 3 9 (-95304122653226) true).map Grid.toRows)
def box18909_0_gram1_right : Option (Grid 12) := box18909_0_gram1_rightRows.map Grid.ofRows
theorem box18909_0_gram1_right_eq : splitChild? row18909Orientation.signs box18909_0_gram1_run0 0 0 3 9 (-95304122653226) true = box18909_0_gram1_right := by decide +kernel

theorem box18909_0_gram17_run : box18909_0_gram1_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram1_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram1_right

def box18909_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram1_right 0 0 1 9 (78324704610392) false).map Grid.toRows)
def box18909_0_gram17_left : Option (Grid 12) := box18909_0_gram17_leftRows.map Grid.ofRows
theorem box18909_0_gram17_left_eq : splitChild? row18909Orientation.signs box18909_0_gram1_right 0 0 1 9 (78324704610392) false = box18909_0_gram17_left := by decide +kernel

def box18909_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram1_right 0 0 1 9 (78324704610392) true).map Grid.toRows)
def box18909_0_gram17_right : Option (Grid 12) := box18909_0_gram17_rightRows.map Grid.ofRows
theorem box18909_0_gram17_right_eq : splitChild? row18909Orientation.signs box18909_0_gram1_right 0 0 1 9 (78324704610392) true = box18909_0_gram17_right := by decide +kernel

def box18909_0_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram0_right.bind (run row18909Orientation.signs 16 0x4210321060525021213032102153213032102153823021303210215321303210))).map Grid.toRows)
def box18909_0_gram52_run0 : Option (Grid 12) := box18909_0_gram52_run0Rows.map Grid.ofRows
theorem box18909_0_gram52_run0_eq : (box18909_0_gram0_right.bind (run row18909Orientation.signs 16 0x4210321060525021213032102153213032102153823021303210215321303210)) = box18909_0_gram52_run0 := by decide +kernel

theorem box18909_0_gram52_run : box18909_0_gram0_right.bind (run row18909Orientation.signs 16 0x4210321060525021213032102153213032102153823021303210215321303210) = box18909_0_gram52_run0 :=
  box18909_0_gram52_run0_eq

def box18909_0_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram52_run0 0 0 3 9 (-108883598559678) false).map Grid.toRows)
def box18909_0_gram52_left : Option (Grid 12) := box18909_0_gram52_leftRows.map Grid.ofRows
theorem box18909_0_gram52_left_eq : splitChild? row18909Orientation.signs box18909_0_gram52_run0 0 0 3 9 (-108883598559678) false = box18909_0_gram52_left := by decide +kernel

def box18909_0_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram52_run0 0 0 3 9 (-108883598559678) true).map Grid.toRows)
def box18909_0_gram52_right : Option (Grid 12) := box18909_0_gram52_rightRows.map Grid.ofRows
theorem box18909_0_gram52_right_eq : splitChild? row18909Orientation.signs box18909_0_gram52_run0 0 0 3 9 (-108883598559678) true = box18909_0_gram52_right := by decide +kernel

theorem box18909_0_gram74_run : box18909_0_gram52_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram52_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram52_right

def box18909_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram52_right 0 0 5 9 (125473212053848) false).map Grid.toRows)
def box18909_0_gram74_left : Option (Grid 12) := box18909_0_gram74_leftRows.map Grid.ofRows
theorem box18909_0_gram74_left_eq : splitChild? row18909Orientation.signs box18909_0_gram52_right 0 0 5 9 (125473212053848) false = box18909_0_gram74_left := by decide +kernel

def box18909_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram52_right 0 0 5 9 (125473212053848) true).map Grid.toRows)
def box18909_0_gram74_right : Option (Grid 12) := box18909_0_gram74_rightRows.map Grid.ofRows
theorem box18909_0_gram74_right_eq : splitChild? row18909Orientation.signs box18909_0_gram52_right 0 0 5 9 (125473212053848) true = box18909_0_gram74_right := by decide +kernel

theorem box18909_0_gram75_run : box18909_0_gram74_left.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram74_left :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram74_left

def box18909_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram74_left 0 0 1 9 (78324704610392) false).map Grid.toRows)
def box18909_0_gram75_left : Option (Grid 12) := box18909_0_gram75_leftRows.map Grid.ofRows
theorem box18909_0_gram75_left_eq : splitChild? row18909Orientation.signs box18909_0_gram74_left 0 0 1 9 (78324704610392) false = box18909_0_gram75_left := by decide +kernel

def box18909_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram74_left 0 0 1 9 (78324704610392) true).map Grid.toRows)
def box18909_0_gram75_right : Option (Grid 12) := box18909_0_gram75_rightRows.map Grid.ofRows
theorem box18909_0_gram75_right_eq : splitChild? row18909Orientation.signs box18909_0_gram74_left 0 0 1 9 (78324704610392) true = box18909_0_gram75_right := by decide +kernel

theorem box18909_0_gram144_run : box18909_0_gram74_right.bind (run row18909Orientation.signs 0 0x0) = box18909_0_gram74_right :=
  run_from_zero row18909Orientation.signs 0 box18909_0_gram74_right

def box18909_0_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram74_right 0 0 1 9 (78324704610392) false).map Grid.toRows)
def box18909_0_gram144_left : Option (Grid 12) := box18909_0_gram144_leftRows.map Grid.ofRows
theorem box18909_0_gram144_left_eq : splitChild? row18909Orientation.signs box18909_0_gram74_right 0 0 1 9 (78324704610392) false = box18909_0_gram144_left := by decide +kernel

def box18909_0_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram74_right 0 0 1 9 (78324704610392) true).map Grid.toRows)
def box18909_0_gram144_right : Option (Grid 12) := box18909_0_gram144_rightRows.map Grid.ofRows
theorem box18909_0_gram144_right_eq : splitChild? row18909Orientation.signs box18909_0_gram74_right 0 0 1 9 (78324704610392) true = box18909_0_gram144_right := by decide +kernel

def box18909_0_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_0_gram144_right.bind (run row18909Orientation.signs 5 0x91747491917474919174))).map Grid.toRows)
def box18909_0_gram148_run0 : Option (Grid 12) := box18909_0_gram148_run0Rows.map Grid.ofRows
theorem box18909_0_gram148_run0_eq : (box18909_0_gram144_right.bind (run row18909Orientation.signs 5 0x91747491917474919174)) = box18909_0_gram148_run0 := by decide +kernel

theorem box18909_0_gram148_run : box18909_0_gram144_right.bind (run row18909Orientation.signs 5 0x91747491917474919174) = box18909_0_gram148_run0 :=
  box18909_0_gram148_run0_eq

def box18909_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram148_run0 0 0 3 9 (-61246738316794) false).map Grid.toRows)
def box18909_0_gram148_left : Option (Grid 12) := box18909_0_gram148_leftRows.map Grid.ofRows
theorem box18909_0_gram148_left_eq : splitChild? row18909Orientation.signs box18909_0_gram148_run0 0 0 3 9 (-61246738316794) false = box18909_0_gram148_left := by decide +kernel

def box18909_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_0_gram148_run0 0 0 3 9 (-61246738316794) true).map Grid.toRows)
def box18909_0_gram148_right : Option (Grid 12) := box18909_0_gram148_rightRows.map Grid.ofRows
theorem box18909_0_gram148_right_eq : splitChild? row18909Orientation.signs box18909_0_gram148_run0 0 0 3 9 (-61246738316794) true = box18909_0_gram148_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
