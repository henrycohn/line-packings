module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21113Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21113 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21113_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21113Pattern row21113Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box21113_10_start : Option (Grid 12) := box21113_10_startRows.map Grid.ofRows
theorem box21113_10_start_eq : (some (angleStart row21113Pattern row21113Cuts (209329421742506, 209698857649439))) = box21113_10_start := by decide +kernel

def box21113_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_10_start.bind (run row21113Orientation.signs 2 0x54206310))).map Grid.toRows)
def box21113_10_gram0_run0 : Option (Grid 12) := box21113_10_gram0_run0Rows.map Grid.ofRows
theorem box21113_10_gram0_run0_eq : (box21113_10_start.bind (run row21113Orientation.signs 2 0x54206310)) = box21113_10_gram0_run0 := by decide +kernel

theorem box21113_10_gram0_run : box21113_10_start.bind (run row21113Orientation.signs 2 0x54206310) = box21113_10_gram0_run0 :=
  box21113_10_gram0_run0_eq

def box21113_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram0_run0 0 0 1 2 (88202952196456) false).map Grid.toRows)
def box21113_10_gram0_left : Option (Grid 12) := box21113_10_gram0_leftRows.map Grid.ofRows
theorem box21113_10_gram0_left_eq : splitChild? row21113Orientation.signs box21113_10_gram0_run0 0 0 1 2 (88202952196456) false = box21113_10_gram0_left := by decide +kernel

def box21113_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram0_run0 0 0 1 2 (88202952196456) true).map Grid.toRows)
def box21113_10_gram0_right : Option (Grid 12) := box21113_10_gram0_rightRows.map Grid.ofRows
theorem box21113_10_gram0_right_eq : splitChild? row21113Orientation.signs box21113_10_gram0_run0 0 0 1 2 (88202952196456) true = box21113_10_gram0_right := by decide +kernel

theorem box21113_10_gram1_run : box21113_10_gram0_left.bind (run row21113Orientation.signs 0 0x0) = box21113_10_gram0_left :=
  run_from_zero row21113Orientation.signs 0 box21113_10_gram0_left

def box21113_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram0_left 0 0 1 2 (73336792297667) false).map Grid.toRows)
def box21113_10_gram1_left : Option (Grid 12) := box21113_10_gram1_leftRows.map Grid.ofRows
theorem box21113_10_gram1_left_eq : splitChild? row21113Orientation.signs box21113_10_gram0_left 0 0 1 2 (73336792297667) false = box21113_10_gram1_left := by decide +kernel

def box21113_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram0_left 0 0 1 2 (73336792297667) true).map Grid.toRows)
def box21113_10_gram1_right : Option (Grid 12) := box21113_10_gram1_rightRows.map Grid.ofRows
theorem box21113_10_gram1_right_eq : splitChild? row21113Orientation.signs box21113_10_gram0_left 0 0 1 2 (73336792297667) true = box21113_10_gram1_right := by decide +kernel

def box21113_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21113_10_gram1_right.bind (run row21113Orientation.signs 11 0x60527032654363406052654363405410532150213210))).map Grid.toRows)
def box21113_10_gram3_run0 : Option (Grid 12) := box21113_10_gram3_run0Rows.map Grid.ofRows
theorem box21113_10_gram3_run0_eq : (box21113_10_gram1_right.bind (run row21113Orientation.signs 11 0x60527032654363406052654363405410532150213210)) = box21113_10_gram3_run0 := by decide +kernel

theorem box21113_10_gram3_run : box21113_10_gram1_right.bind (run row21113Orientation.signs 11 0x60527032654363406052654363405410532150213210) = box21113_10_gram3_run0 :=
  box21113_10_gram3_run0_eq

def box21113_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram3_run0 0 0 1 2 (80769872247061) false).map Grid.toRows)
def box21113_10_gram3_left : Option (Grid 12) := box21113_10_gram3_leftRows.map Grid.ofRows
theorem box21113_10_gram3_left_eq : splitChild? row21113Orientation.signs box21113_10_gram3_run0 0 0 1 2 (80769872247061) false = box21113_10_gram3_left := by decide +kernel

def box21113_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21113Orientation.signs box21113_10_gram3_run0 0 0 1 2 (80769872247061) true).map Grid.toRows)
def box21113_10_gram3_right : Option (Grid 12) := box21113_10_gram3_rightRows.map Grid.ofRows
theorem box21113_10_gram3_right_eq : splitChild? row21113Orientation.signs box21113_10_gram3_run0 0 0 1 2 (80769872247061) true = box21113_10_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
