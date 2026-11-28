module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22008 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22008_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22008Pattern row22008Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22008_13_start : Option (Grid 12) := box22008_13_startRows.map Grid.ofRows
theorem box22008_13_start_eq : (some (angleStart row22008Pattern row22008Cuts (209329421742506, 209698857649439))) = box22008_13_start := by decide +kernel

def box22008_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_start.bind (run row22008Orientation.signs 13 0x2130321021532130321080515021213032102130321073852185))).map Grid.toRows)
def box22008_13_gram0_run0 : Option (Grid 12) := box22008_13_gram0_run0Rows.map Grid.ofRows
theorem box22008_13_gram0_run0_eq : (box22008_13_start.bind (run row22008Orientation.signs 13 0x2130321021532130321080515021213032102130321073852185)) = box22008_13_gram0_run0 := by decide +kernel

theorem box22008_13_gram0_run : box22008_13_start.bind (run row22008Orientation.signs 13 0x2130321021532130321080515021213032102130321073852185) = box22008_13_gram0_run0 :=
  box22008_13_gram0_run0_eq

def box22008_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram0_run0 0 0 1 11 (111620105871831) false).map Grid.toRows)
def box22008_13_gram0_left : Option (Grid 12) := box22008_13_gram0_leftRows.map Grid.ofRows
theorem box22008_13_gram0_left_eq : splitChild? row22008Orientation.signs box22008_13_gram0_run0 0 0 1 11 (111620105871831) false = box22008_13_gram0_left := by decide +kernel

def box22008_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram0_run0 0 0 1 11 (111620105871831) true).map Grid.toRows)
def box22008_13_gram0_right : Option (Grid 12) := box22008_13_gram0_rightRows.map Grid.ofRows
theorem box22008_13_gram0_right_eq : splitChild? row22008Orientation.signs box22008_13_gram0_run0 0 0 1 11 (111620105871831) true = box22008_13_gram0_right := by decide +kernel

def box22008_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram0_left.bind (run row22008Orientation.signs 20 0x50212130321021533210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box22008_13_gram1_run0 : Option (Grid 12) := box22008_13_gram1_run0Rows.map Grid.ofRows
theorem box22008_13_gram1_run0_eq : (box22008_13_gram0_left.bind (run row22008Orientation.signs 20 0x50212130321021533210215321303210215321303210215321303210215321303210215321303210)) = box22008_13_gram1_run0 := by decide +kernel

theorem box22008_13_gram1_run : box22008_13_gram0_left.bind (run row22008Orientation.signs 20 0x50212130321021533210215321303210215321303210215321303210215321303210215321303210) = box22008_13_gram1_run0 :=
  box22008_13_gram1_run0_eq

def box22008_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram1_run0 0 0 3 11 (-133844419259797) false).map Grid.toRows)
def box22008_13_gram1_left : Option (Grid 12) := box22008_13_gram1_leftRows.map Grid.ofRows
theorem box22008_13_gram1_left_eq : splitChild? row22008Orientation.signs box22008_13_gram1_run0 0 0 3 11 (-133844419259797) false = box22008_13_gram1_left := by decide +kernel

def box22008_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram1_run0 0 0 3 11 (-133844419259797) true).map Grid.toRows)
def box22008_13_gram1_right : Option (Grid 12) := box22008_13_gram1_rightRows.map Grid.ofRows
theorem box22008_13_gram1_right_eq : splitChild? row22008Orientation.signs box22008_13_gram1_run0 0 0 3 11 (-133844419259797) true = box22008_13_gram1_right := by decide +kernel

def box22008_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_13_gram1_right.bind (run row22008Orientation.signs 5 0x7120b397703273b973b8))).map Grid.toRows)
def box22008_13_gram27_run0 : Option (Grid 12) := box22008_13_gram27_run0Rows.map Grid.ofRows
theorem box22008_13_gram27_run0_eq : (box22008_13_gram1_right.bind (run row22008Orientation.signs 5 0x7120b397703273b973b8)) = box22008_13_gram27_run0 := by decide +kernel

theorem box22008_13_gram27_run : box22008_13_gram1_right.bind (run row22008Orientation.signs 5 0x7120b397703273b973b8) = box22008_13_gram27_run0 :=
  box22008_13_gram27_run0_eq

def box22008_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_run0 0 0 1 11 (70748238912716) false).map Grid.toRows)
def box22008_13_gram27_left : Option (Grid 12) := box22008_13_gram27_leftRows.map Grid.ofRows
theorem box22008_13_gram27_left_eq : splitChild? row22008Orientation.signs box22008_13_gram27_run0 0 0 1 11 (70748238912716) false = box22008_13_gram27_left := by decide +kernel

def box22008_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_run0 0 0 1 11 (70748238912716) true).map Grid.toRows)
def box22008_13_gram27_right : Option (Grid 12) := box22008_13_gram27_rightRows.map Grid.ofRows
theorem box22008_13_gram27_right_eq : splitChild? row22008Orientation.signs box22008_13_gram27_run0 0 0 1 11 (70748238912716) true = box22008_13_gram27_right := by decide +kernel

theorem box22008_13_gram49_run : box22008_13_gram27_right.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram27_right :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram27_right

def box22008_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_right 0 0 3 11 (-101566476930783) false).map Grid.toRows)
def box22008_13_gram49_left : Option (Grid 12) := box22008_13_gram49_leftRows.map Grid.ofRows
theorem box22008_13_gram49_left_eq : splitChild? row22008Orientation.signs box22008_13_gram27_right 0 0 3 11 (-101566476930783) false = box22008_13_gram49_left := by decide +kernel

def box22008_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram27_right 0 0 3 11 (-101566476930783) true).map Grid.toRows)
def box22008_13_gram49_right : Option (Grid 12) := box22008_13_gram49_rightRows.map Grid.ofRows
theorem box22008_13_gram49_right_eq : splitChild? row22008Orientation.signs box22008_13_gram27_right 0 0 3 11 (-101566476930783) true = box22008_13_gram49_right := by decide +kernel

theorem box22008_13_gram50_run : box22008_13_gram49_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram49_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram49_left

def box22008_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram49_left 0 0 1 11 (91184172392273) false).map Grid.toRows)
def box22008_13_gram50_left : Option (Grid 12) := box22008_13_gram50_leftRows.map Grid.ofRows
theorem box22008_13_gram50_left_eq : splitChild? row22008Orientation.signs box22008_13_gram49_left 0 0 1 11 (91184172392273) false = box22008_13_gram50_left := by decide +kernel

def box22008_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram49_left 0 0 1 11 (91184172392273) true).map Grid.toRows)
def box22008_13_gram50_right : Option (Grid 12) := box22008_13_gram50_rightRows.map Grid.ofRows
theorem box22008_13_gram50_right_eq : splitChild? row22008Orientation.signs box22008_13_gram49_left 0 0 1 11 (91184172392273) true = box22008_13_gram50_right := by decide +kernel

theorem box22008_13_gram51_run : box22008_13_gram50_left.bind (run row22008Orientation.signs 0 0x0) = box22008_13_gram50_left :=
  run_from_zero row22008Orientation.signs 0 box22008_13_gram50_left

def box22008_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram50_left 0 0 3 11 (-117705448095290) false).map Grid.toRows)
def box22008_13_gram51_left : Option (Grid 12) := box22008_13_gram51_leftRows.map Grid.ofRows
theorem box22008_13_gram51_left_eq : splitChild? row22008Orientation.signs box22008_13_gram50_left 0 0 3 11 (-117705448095290) false = box22008_13_gram51_left := by decide +kernel

def box22008_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_13_gram50_left 0 0 3 11 (-117705448095290) true).map Grid.toRows)
def box22008_13_gram51_right : Option (Grid 12) := box22008_13_gram51_rightRows.map Grid.ofRows
theorem box22008_13_gram51_right_eq : splitChild? row22008Orientation.signs box22008_13_gram50_left 0 0 3 11 (-117705448095290) true = box22008_13_gram51_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
