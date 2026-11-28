module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21998_12_start : Option (Grid 12) := box21998_12_startRows.map Grid.ofRows
theorem box21998_12_start_eq : (some (angleStart row21998Pattern row21998Cuts (208221114021707, 208590549928640))) = box21998_12_start := by decide +kernel

def box21998_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_start.bind (run row21998Orientation.signs 23 0x2130321021533210b253215321303210215321303210b275b7532153213032107398b09321533251853121303210))).map Grid.toRows)
def box21998_12_gram0_run0 : Option (Grid 12) := box21998_12_gram0_run0Rows.map Grid.ofRows
theorem box21998_12_gram0_run0_eq : (box21998_12_start.bind (run row21998Orientation.signs 23 0x2130321021533210b253215321303210215321303210b275b7532153213032107398b09321533251853121303210)) = box21998_12_gram0_run0 := by decide +kernel

theorem box21998_12_gram0_run : box21998_12_start.bind (run row21998Orientation.signs 23 0x2130321021533210b253215321303210215321303210b275b7532153213032107398b09321533251853121303210) = box21998_12_gram0_run0 :=
  box21998_12_gram0_run0_eq

def box21998_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram0_run0 0 0 0 8 (119621583717204) false).map Grid.toRows)
def box21998_12_gram0_left : Option (Grid 12) := box21998_12_gram0_leftRows.map Grid.ofRows
theorem box21998_12_gram0_left_eq : splitChild? row21998Orientation.signs box21998_12_gram0_run0 0 0 0 8 (119621583717204) false = box21998_12_gram0_left := by decide +kernel

def box21998_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram0_run0 0 0 0 8 (119621583717204) true).map Grid.toRows)
def box21998_12_gram0_right : Option (Grid 12) := box21998_12_gram0_rightRows.map Grid.ofRows
theorem box21998_12_gram0_right_eq : splitChild? row21998Orientation.signs box21998_12_gram0_run0 0 0 0 8 (119621583717204) true = box21998_12_gram0_right := by decide +kernel

def box21998_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram0_right.bind (run row21998Orientation.signs 1 0x5021))).map Grid.toRows)
def box21998_12_gram2_run0 : Option (Grid 12) := box21998_12_gram2_run0Rows.map Grid.ofRows
theorem box21998_12_gram2_run0_eq : (box21998_12_gram0_right.bind (run row21998Orientation.signs 1 0x5021)) = box21998_12_gram2_run0 := by decide +kernel

theorem box21998_12_gram2_run : box21998_12_gram0_right.bind (run row21998Orientation.signs 1 0x5021) = box21998_12_gram2_run0 :=
  box21998_12_gram2_run0_eq

def box21998_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_run0 0 0 2 8 (115540254094453) false).map Grid.toRows)
def box21998_12_gram2_left : Option (Grid 12) := box21998_12_gram2_leftRows.map Grid.ofRows
theorem box21998_12_gram2_left_eq : splitChild? row21998Orientation.signs box21998_12_gram2_run0 0 0 2 8 (115540254094453) false = box21998_12_gram2_left := by decide +kernel

def box21998_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_run0 0 0 2 8 (115540254094453) true).map Grid.toRows)
def box21998_12_gram2_right : Option (Grid 12) := box21998_12_gram2_rightRows.map Grid.ofRows
theorem box21998_12_gram2_right_eq : splitChild? row21998Orientation.signs box21998_12_gram2_run0 0 0 2 8 (115540254094453) true = box21998_12_gram2_right := by decide +kernel

theorem box21998_12_gram3_run : box21998_12_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram2_left

def box21998_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_left 0 0 0 8 (164106066822922) false).map Grid.toRows)
def box21998_12_gram3_left : Option (Grid 12) := box21998_12_gram3_leftRows.map Grid.ofRows
theorem box21998_12_gram3_left_eq : splitChild? row21998Orientation.signs box21998_12_gram2_left 0 0 0 8 (164106066822922) false = box21998_12_gram3_left := by decide +kernel

def box21998_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_left 0 0 0 8 (164106066822922) true).map Grid.toRows)
def box21998_12_gram3_right : Option (Grid 12) := box21998_12_gram3_rightRows.map Grid.ofRows
theorem box21998_12_gram3_right_eq : splitChild? row21998Orientation.signs box21998_12_gram2_left 0 0 0 8 (164106066822922) true = box21998_12_gram3_right := by decide +kernel

def box21998_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
def box21998_12_gram21_run0 : Option (Grid 12) := box21998_12_gram21_run0Rows.map Grid.ofRows
theorem box21998_12_gram21_run0_eq : (box21998_12_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_12_gram21_run0 := by decide +kernel

theorem box21998_12_gram21_run : box21998_12_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_12_gram21_run0 :=
  box21998_12_gram21_run0_eq

def box21998_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram21_run0 0 0 2 8 (74496415188510) false).map Grid.toRows)
def box21998_12_gram21_left : Option (Grid 12) := box21998_12_gram21_leftRows.map Grid.ofRows
theorem box21998_12_gram21_left_eq : splitChild? row21998Orientation.signs box21998_12_gram21_run0 0 0 2 8 (74496415188510) false = box21998_12_gram21_left := by decide +kernel

def box21998_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram21_run0 0 0 2 8 (74496415188510) true).map Grid.toRows)
def box21998_12_gram21_right : Option (Grid 12) := box21998_12_gram21_rightRows.map Grid.ofRows
theorem box21998_12_gram21_right_eq : splitChild? row21998Orientation.signs box21998_12_gram21_run0 0 0 2 8 (74496415188510) true = box21998_12_gram21_right := by decide +kernel

theorem box21998_12_gram35_run : box21998_12_gram21_right.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram21_right :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram21_right

def box21998_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram21_right 0 0 0 8 (186348308375781) false).map Grid.toRows)
def box21998_12_gram35_left : Option (Grid 12) := box21998_12_gram35_leftRows.map Grid.ofRows
theorem box21998_12_gram35_left_eq : splitChild? row21998Orientation.signs box21998_12_gram21_right 0 0 0 8 (186348308375781) false = box21998_12_gram35_left := by decide +kernel

def box21998_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram21_right 0 0 0 8 (186348308375781) true).map Grid.toRows)
def box21998_12_gram35_right : Option (Grid 12) := box21998_12_gram35_rightRows.map Grid.ofRows
theorem box21998_12_gram35_right_eq : splitChild? row21998Orientation.signs box21998_12_gram21_right 0 0 0 8 (186348308375781) true = box21998_12_gram35_right := by decide +kernel

theorem box21998_12_gram66_run : box21998_12_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram2_right

def box21998_12_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_right 0 0 0 8 (164106066822922) false).map Grid.toRows)
def box21998_12_gram66_left : Option (Grid 12) := box21998_12_gram66_leftRows.map Grid.ofRows
theorem box21998_12_gram66_left_eq : splitChild? row21998Orientation.signs box21998_12_gram2_right 0 0 0 8 (164106066822922) false = box21998_12_gram66_left := by decide +kernel

def box21998_12_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram2_right 0 0 0 8 (164106066822922) true).map Grid.toRows)
def box21998_12_gram66_right : Option (Grid 12) := box21998_12_gram66_rightRows.map Grid.ofRows
theorem box21998_12_gram66_right_eq : splitChild? row21998Orientation.signs box21998_12_gram2_right 0 0 0 8 (164106066822922) true = box21998_12_gram66_right := by decide +kernel

theorem box21998_12_gram68_run : box21998_12_gram66_right.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram66_right :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram66_right

def box21998_12_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram66_right 0 0 2 8 (160016300399451) false).map Grid.toRows)
def box21998_12_gram68_left : Option (Grid 12) := box21998_12_gram68_leftRows.map Grid.ofRows
theorem box21998_12_gram68_left_eq : splitChild? row21998Orientation.signs box21998_12_gram66_right 0 0 2 8 (160016300399451) false = box21998_12_gram68_left := by decide +kernel

def box21998_12_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram66_right 0 0 2 8 (160016300399451) true).map Grid.toRows)
def box21998_12_gram68_right : Option (Grid 12) := box21998_12_gram68_rightRows.map Grid.ofRows
theorem box21998_12_gram68_right_eq : splitChild? row21998Orientation.signs box21998_12_gram66_right 0 0 2 8 (160016300399451) true = box21998_12_gram68_right := by decide +kernel

def box21998_12_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram68_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_12_gram69_run0 : Option (Grid 12) := box21998_12_gram69_run0Rows.map Grid.ofRows
theorem box21998_12_gram69_run0_eq : (box21998_12_gram68_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_12_gram69_run0 := by decide +kernel

theorem box21998_12_gram69_run : box21998_12_gram68_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_12_gram69_run0 :=
  box21998_12_gram69_run0_eq

def box21998_12_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram69_run0 0 0 0 8 (186348308375781) false).map Grid.toRows)
def box21998_12_gram69_left : Option (Grid 12) := box21998_12_gram69_leftRows.map Grid.ofRows
theorem box21998_12_gram69_left_eq : splitChild? row21998Orientation.signs box21998_12_gram69_run0 0 0 0 8 (186348308375781) false = box21998_12_gram69_left := by decide +kernel

def box21998_12_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram69_run0 0 0 0 8 (186348308375781) true).map Grid.toRows)
def box21998_12_gram69_right : Option (Grid 12) := box21998_12_gram69_rightRows.map Grid.ofRows
theorem box21998_12_gram69_right_eq : splitChild? row21998Orientation.signs box21998_12_gram69_run0 0 0 0 8 (186348308375781) true = box21998_12_gram69_right := by decide +kernel

def box21998_12_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_12_gram69_right.bind (run row21998Orientation.signs 5 0x91309083918081308410))).map Grid.toRows)
def box21998_12_gram75_run0 : Option (Grid 12) := box21998_12_gram75_run0Rows.map Grid.ofRows
theorem box21998_12_gram75_run0_eq : (box21998_12_gram69_right.bind (run row21998Orientation.signs 5 0x91309083918081308410)) = box21998_12_gram75_run0 := by decide +kernel

theorem box21998_12_gram75_run : box21998_12_gram69_right.bind (run row21998Orientation.signs 5 0x91309083918081308410) = box21998_12_gram75_run0 :=
  box21998_12_gram75_run0_eq

def box21998_12_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram75_run0 0 0 2 8 (137778277246952) false).map Grid.toRows)
def box21998_12_gram75_left : Option (Grid 12) := box21998_12_gram75_leftRows.map Grid.ofRows
theorem box21998_12_gram75_left_eq : splitChild? row21998Orientation.signs box21998_12_gram75_run0 0 0 2 8 (137778277246952) false = box21998_12_gram75_left := by decide +kernel

def box21998_12_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram75_run0 0 0 2 8 (137778277246952) true).map Grid.toRows)
def box21998_12_gram75_right : Option (Grid 12) := box21998_12_gram75_rightRows.map Grid.ofRows
theorem box21998_12_gram75_right_eq : splitChild? row21998Orientation.signs box21998_12_gram75_run0 0 0 2 8 (137778277246952) true = box21998_12_gram75_right := by decide +kernel

theorem box21998_12_gram76_run : box21998_12_gram75_left.bind (run row21998Orientation.signs 0 0x0) = box21998_12_gram75_left :=
  run_from_zero row21998Orientation.signs 0 box21998_12_gram75_left

def box21998_12_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram75_left 0 0 0 8 (197469429152210) false).map Grid.toRows)
def box21998_12_gram76_left : Option (Grid 12) := box21998_12_gram76_leftRows.map Grid.ofRows
theorem box21998_12_gram76_left_eq : splitChild? row21998Orientation.signs box21998_12_gram75_left 0 0 0 8 (197469429152210) false = box21998_12_gram76_left := by decide +kernel

def box21998_12_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_12_gram75_left 0 0 0 8 (197469429152210) true).map Grid.toRows)
def box21998_12_gram76_right : Option (Grid 12) := box21998_12_gram76_rightRows.map Grid.ofRows
theorem box21998_12_gram76_right_eq : splitChild? row21998Orientation.signs box21998_12_gram75_left 0 0 0 8 (197469429152210) true = box21998_12_gram76_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
