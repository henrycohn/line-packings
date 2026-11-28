module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box21998_11_start : Option (Grid 12) := box21998_11_startRows.map Grid.ofRows
theorem box21998_11_start_eq : (some (angleStart row21998Pattern row21998Cuts (207851678114774, 208221114021707))) = box21998_11_start := by decide +kernel

def box21998_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_start.bind (run row21998Orientation.signs 20 0xb253215321303210215321303210215321303210b275b7532153213032107398b093215385312130))).map Grid.toRows)
def box21998_11_gram0_run0 : Option (Grid 12) := box21998_11_gram0_run0Rows.map Grid.ofRows
theorem box21998_11_gram0_run0_eq : (box21998_11_start.bind (run row21998Orientation.signs 20 0xb253215321303210215321303210215321303210b275b7532153213032107398b093215385312130)) = box21998_11_gram0_run0 := by decide +kernel

theorem box21998_11_gram0_run : box21998_11_start.bind (run row21998Orientation.signs 20 0xb253215321303210215321303210215321303210b275b7532153213032107398b093215385312130) = box21998_11_gram0_run0 :=
  box21998_11_gram0_run0_eq

def box21998_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram0_run0 0 0 0 8 (118922601472234) false).map Grid.toRows)
def box21998_11_gram0_left : Option (Grid 12) := box21998_11_gram0_leftRows.map Grid.ofRows
theorem box21998_11_gram0_left_eq : splitChild? row21998Orientation.signs box21998_11_gram0_run0 0 0 0 8 (118922601472234) false = box21998_11_gram0_left := by decide +kernel

def box21998_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram0_run0 0 0 0 8 (118922601472234) true).map Grid.toRows)
def box21998_11_gram0_right : Option (Grid 12) := box21998_11_gram0_rightRows.map Grid.ofRows
theorem box21998_11_gram0_right_eq : splitChild? row21998Orientation.signs box21998_11_gram0_run0 0 0 0 8 (118922601472234) true = box21998_11_gram0_right := by decide +kernel

def box21998_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram0_right.bind (run row21998Orientation.signs 10 0x2153502121303210215321303210215321303210))).map Grid.toRows)
def box21998_11_gram2_run0 : Option (Grid 12) := box21998_11_gram2_run0Rows.map Grid.ofRows
theorem box21998_11_gram2_run0_eq : (box21998_11_gram0_right.bind (run row21998Orientation.signs 10 0x2153502121303210215321303210215321303210)) = box21998_11_gram2_run0 := by decide +kernel

theorem box21998_11_gram2_run : box21998_11_gram0_right.bind (run row21998Orientation.signs 10 0x2153502121303210215321303210215321303210) = box21998_11_gram2_run0 :=
  box21998_11_gram2_run0_eq

def box21998_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_run0 0 0 2 8 (114688868261131) false).map Grid.toRows)
def box21998_11_gram2_left : Option (Grid 12) := box21998_11_gram2_leftRows.map Grid.ofRows
theorem box21998_11_gram2_left_eq : splitChild? row21998Orientation.signs box21998_11_gram2_run0 0 0 2 8 (114688868261131) false = box21998_11_gram2_left := by decide +kernel

def box21998_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_run0 0 0 2 8 (114688868261131) true).map Grid.toRows)
def box21998_11_gram2_right : Option (Grid 12) := box21998_11_gram2_rightRows.map Grid.ofRows
theorem box21998_11_gram2_right_eq : splitChild? row21998Orientation.signs box21998_11_gram2_run0 0 0 2 8 (114688868261131) true = box21998_11_gram2_right := by decide +kernel

theorem box21998_11_gram3_run : box21998_11_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram2_left

def box21998_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_left 0 0 0 8 (163571857746970) false).map Grid.toRows)
def box21998_11_gram3_left : Option (Grid 12) := box21998_11_gram3_leftRows.map Grid.ofRows
theorem box21998_11_gram3_left_eq : splitChild? row21998Orientation.signs box21998_11_gram2_left 0 0 0 8 (163571857746970) false = box21998_11_gram3_left := by decide +kernel

def box21998_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_left 0 0 0 8 (163571857746970) true).map Grid.toRows)
def box21998_11_gram3_right : Option (Grid 12) := box21998_11_gram3_rightRows.map Grid.ofRows
theorem box21998_11_gram3_right_eq : splitChild? row21998Orientation.signs box21998_11_gram2_left 0 0 0 8 (163571857746970) true = box21998_11_gram3_right := by decide +kernel

def box21998_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
def box21998_11_gram17_run0 : Option (Grid 12) := box21998_11_gram17_run0Rows.map Grid.ofRows
theorem box21998_11_gram17_run0_eq : (box21998_11_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_11_gram17_run0 := by decide +kernel

theorem box21998_11_gram17_run : box21998_11_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_11_gram17_run0 :=
  box21998_11_gram17_run0_eq

def box21998_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram17_run0 0 0 2 8 (73646817821042) false).map Grid.toRows)
def box21998_11_gram17_left : Option (Grid 12) := box21998_11_gram17_leftRows.map Grid.ofRows
theorem box21998_11_gram17_left_eq : splitChild? row21998Orientation.signs box21998_11_gram17_run0 0 0 2 8 (73646817821042) false = box21998_11_gram17_left := by decide +kernel

def box21998_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram17_run0 0 0 2 8 (73646817821042) true).map Grid.toRows)
def box21998_11_gram17_right : Option (Grid 12) := box21998_11_gram17_rightRows.map Grid.ofRows
theorem box21998_11_gram17_right_eq : splitChild? row21998Orientation.signs box21998_11_gram17_run0 0 0 2 8 (73646817821042) true = box21998_11_gram17_right := by decide +kernel

theorem box21998_11_gram48_run : box21998_11_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram2_right

def box21998_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_right 0 0 0 8 (163571857746970) false).map Grid.toRows)
def box21998_11_gram48_left : Option (Grid 12) := box21998_11_gram48_leftRows.map Grid.ofRows
theorem box21998_11_gram48_left_eq : splitChild? row21998Orientation.signs box21998_11_gram2_right 0 0 0 8 (163571857746970) false = box21998_11_gram48_left := by decide +kernel

def box21998_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram2_right 0 0 0 8 (163571857746970) true).map Grid.toRows)
def box21998_11_gram48_right : Option (Grid 12) := box21998_11_gram48_rightRows.map Grid.ofRows
theorem box21998_11_gram48_right_eq : splitChild? row21998Orientation.signs box21998_11_gram2_right 0 0 0 8 (163571857746970) true = box21998_11_gram48_right := by decide +kernel

theorem box21998_11_gram50_run : box21998_11_gram48_right.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram48_right :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram48_right

def box21998_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram48_right 0 0 2 8 (159285317189148) false).map Grid.toRows)
def box21998_11_gram50_left : Option (Grid 12) := box21998_11_gram50_leftRows.map Grid.ofRows
theorem box21998_11_gram50_left_eq : splitChild? row21998Orientation.signs box21998_11_gram48_right 0 0 2 8 (159285317189148) false = box21998_11_gram50_left := by decide +kernel

def box21998_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram48_right 0 0 2 8 (159285317189148) true).map Grid.toRows)
def box21998_11_gram50_right : Option (Grid 12) := box21998_11_gram50_rightRows.map Grid.ofRows
theorem box21998_11_gram50_right_eq : splitChild? row21998Orientation.signs box21998_11_gram48_right 0 0 2 8 (159285317189148) true = box21998_11_gram50_right := by decide +kernel

def box21998_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram50_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_11_gram51_run0 : Option (Grid 12) := box21998_11_gram51_run0Rows.map Grid.ofRows
theorem box21998_11_gram51_run0_eq : (box21998_11_gram50_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_11_gram51_run0 := by decide +kernel

theorem box21998_11_gram51_run : box21998_11_gram50_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_11_gram51_run0 :=
  box21998_11_gram51_run0_eq

def box21998_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram51_run0 0 0 0 8 (185896485884338) false).map Grid.toRows)
def box21998_11_gram51_left : Option (Grid 12) := box21998_11_gram51_leftRows.map Grid.ofRows
theorem box21998_11_gram51_left_eq : splitChild? row21998Orientation.signs box21998_11_gram51_run0 0 0 0 8 (185896485884338) false = box21998_11_gram51_left := by decide +kernel

def box21998_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram51_run0 0 0 0 8 (185896485884338) true).map Grid.toRows)
def box21998_11_gram51_right : Option (Grid 12) := box21998_11_gram51_rightRows.map Grid.ofRows
theorem box21998_11_gram51_right_eq : splitChild? row21998Orientation.signs box21998_11_gram51_run0 0 0 0 8 (185896485884338) true = box21998_11_gram51_right := by decide +kernel

def box21998_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_11_gram51_right.bind (run row21998Orientation.signs 5 0x91839083918081308410))).map Grid.toRows)
def box21998_11_gram57_run0 : Option (Grid 12) := box21998_11_gram57_run0Rows.map Grid.ofRows
theorem box21998_11_gram57_run0_eq : (box21998_11_gram51_right.bind (run row21998Orientation.signs 5 0x91839083918081308410)) = box21998_11_gram57_run0 := by decide +kernel

theorem box21998_11_gram57_run : box21998_11_gram51_right.bind (run row21998Orientation.signs 5 0x91839083918081308410) = box21998_11_gram57_run0 :=
  box21998_11_gram57_run0_eq

def box21998_11_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram57_run0 0 0 2 8 (136987092725139) false).map Grid.toRows)
def box21998_11_gram57_left : Option (Grid 12) := box21998_11_gram57_leftRows.map Grid.ofRows
theorem box21998_11_gram57_left_eq : splitChild? row21998Orientation.signs box21998_11_gram57_run0 0 0 2 8 (136987092725139) false = box21998_11_gram57_left := by decide +kernel

def box21998_11_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram57_run0 0 0 2 8 (136987092725139) true).map Grid.toRows)
def box21998_11_gram57_right : Option (Grid 12) := box21998_11_gram57_rightRows.map Grid.ofRows
theorem box21998_11_gram57_right_eq : splitChild? row21998Orientation.signs box21998_11_gram57_run0 0 0 2 8 (136987092725139) true = box21998_11_gram57_right := by decide +kernel

theorem box21998_11_gram58_run : box21998_11_gram57_left.bind (run row21998Orientation.signs 0 0x0) = box21998_11_gram57_left :=
  run_from_zero row21998Orientation.signs 0 box21998_11_gram57_left

def box21998_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram57_left 0 0 0 8 (197058799953022) false).map Grid.toRows)
def box21998_11_gram58_left : Option (Grid 12) := box21998_11_gram58_leftRows.map Grid.ofRows
theorem box21998_11_gram58_left_eq : splitChild? row21998Orientation.signs box21998_11_gram57_left 0 0 0 8 (197058799953022) false = box21998_11_gram58_left := by decide +kernel

def box21998_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_11_gram57_left 0 0 0 8 (197058799953022) true).map Grid.toRows)
def box21998_11_gram58_right : Option (Grid 12) := box21998_11_gram58_rightRows.map Grid.ofRows
theorem box21998_11_gram58_right_eq : splitChild? row21998Orientation.signs box21998_11_gram57_left 0 0 0 8 (197058799953022) true = box21998_11_gram58_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
