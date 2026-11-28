module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box27970_6_start : Option (Grid 12) := box27970_6_startRows.map Grid.ofRows
theorem box27970_6_start_eq : (some (angleStart row27970Pattern row27970Cuts (206004498580110, 206373934487043))) = box27970_6_start := by decide +kernel

def box27970_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_start.bind (run row27970Orientation.signs 10 0x32102130321021303210a0932130321096a5a395))).map Grid.toRows)
def box27970_6_gram0_run0 : Option (Grid 12) := box27970_6_gram0_run0Rows.map Grid.ofRows
theorem box27970_6_gram0_run0_eq : (box27970_6_start.bind (run row27970Orientation.signs 10 0x32102130321021303210a0932130321096a5a395)) = box27970_6_gram0_run0 := by decide +kernel

theorem box27970_6_gram0_run : box27970_6_start.bind (run row27970Orientation.signs 10 0x32102130321021303210a0932130321096a5a395) = box27970_6_gram0_run0 :=
  box27970_6_gram0_run0_eq

def box27970_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram0_run0 0 0 3 11 (-113219021286511) false).map Grid.toRows)
def box27970_6_gram0_left : Option (Grid 12) := box27970_6_gram0_leftRows.map Grid.ofRows
theorem box27970_6_gram0_left_eq : splitChild? row27970Orientation.signs box27970_6_gram0_run0 0 0 3 11 (-113219021286511) false = box27970_6_gram0_left := by decide +kernel

def box27970_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram0_run0 0 0 3 11 (-113219021286511) true).map Grid.toRows)
def box27970_6_gram0_right : Option (Grid 12) := box27970_6_gram0_rightRows.map Grid.ofRows
theorem box27970_6_gram0_right_eq : splitChild? row27970Orientation.signs box27970_6_gram0_run0 0 0 3 11 (-113219021286511) true = box27970_6_gram0_right := by decide +kernel

theorem box27970_6_gram1_run : box27970_6_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram0_left

def box27970_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram0_left 0 0 1 11 (81550258884179) false).map Grid.toRows)
def box27970_6_gram1_left : Option (Grid 12) := box27970_6_gram1_leftRows.map Grid.ofRows
theorem box27970_6_gram1_left_eq : splitChild? row27970Orientation.signs box27970_6_gram0_left 0 0 1 11 (81550258884179) false = box27970_6_gram1_left := by decide +kernel

def box27970_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram0_left 0 0 1 11 (81550258884179) true).map Grid.toRows)
def box27970_6_gram1_right : Option (Grid 12) := box27970_6_gram1_rightRows.map Grid.ofRows
theorem box27970_6_gram1_right_eq : splitChild? row27970Orientation.signs box27970_6_gram0_left 0 0 1 11 (81550258884179) true = box27970_6_gram1_right := by decide +kernel

theorem box27970_6_gram2_run : box27970_6_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram1_left

def box27970_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram1_left 0 0 3 11 (-159796477886777) false).map Grid.toRows)
def box27970_6_gram2_left : Option (Grid 12) := box27970_6_gram2_leftRows.map Grid.ofRows
theorem box27970_6_gram2_left_eq : splitChild? row27970Orientation.signs box27970_6_gram1_left 0 0 3 11 (-159796477886777) false = box27970_6_gram2_left := by decide +kernel

def box27970_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram1_left 0 0 3 11 (-159796477886777) true).map Grid.toRows)
def box27970_6_gram2_right : Option (Grid 12) := box27970_6_gram2_rightRows.map Grid.ofRows
theorem box27970_6_gram2_right_eq : splitChild? row27970Orientation.signs box27970_6_gram1_left 0 0 3 11 (-159796477886777) true = box27970_6_gram2_right := by decide +kernel

theorem box27970_6_gram10_run : box27970_6_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram2_right

def box27970_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram2_right 0 0 1 11 (50807183485078) false).map Grid.toRows)
def box27970_6_gram10_left : Option (Grid 12) := box27970_6_gram10_leftRows.map Grid.ofRows
theorem box27970_6_gram10_left_eq : splitChild? row27970Orientation.signs box27970_6_gram2_right 0 0 1 11 (50807183485078) false = box27970_6_gram10_left := by decide +kernel

def box27970_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram2_right 0 0 1 11 (50807183485078) true).map Grid.toRows)
def box27970_6_gram10_right : Option (Grid 12) := box27970_6_gram10_rightRows.map Grid.ofRows
theorem box27970_6_gram10_right_eq : splitChild? row27970Orientation.signs box27970_6_gram2_right 0 0 1 11 (50807183485078) true = box27970_6_gram10_right := by decide +kernel

def box27970_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram0_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
def box27970_6_gram44_run0 : Option (Grid 12) := box27970_6_gram44_run0Rows.map Grid.ofRows
theorem box27970_6_gram44_run0_eq : (box27970_6_gram0_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_6_gram44_run0 := by decide +kernel

theorem box27970_6_gram44_run : box27970_6_gram0_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_6_gram44_run0 :=
  box27970_6_gram44_run0_eq

def box27970_6_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram44_run0 0 0 1 11 (113065928756824) false).map Grid.toRows)
def box27970_6_gram44_left : Option (Grid 12) := box27970_6_gram44_leftRows.map Grid.ofRows
theorem box27970_6_gram44_left_eq : splitChild? row27970Orientation.signs box27970_6_gram44_run0 0 0 1 11 (113065928756824) false = box27970_6_gram44_left := by decide +kernel

def box27970_6_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram44_run0 0 0 1 11 (113065928756824) true).map Grid.toRows)
def box27970_6_gram44_right : Option (Grid 12) := box27970_6_gram44_rightRows.map Grid.ofRows
theorem box27970_6_gram44_right_eq : splitChild? row27970Orientation.signs box27970_6_gram44_run0 0 0 1 11 (113065928756824) true = box27970_6_gram44_right := by decide +kernel

theorem box27970_6_gram45_run : box27970_6_gram44_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram44_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram44_left

def box27970_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram44_left 0 0 3 11 (-66641564686245) false).map Grid.toRows)
def box27970_6_gram45_left : Option (Grid 12) := box27970_6_gram45_leftRows.map Grid.ofRows
theorem box27970_6_gram45_left_eq : splitChild? row27970Orientation.signs box27970_6_gram44_left 0 0 3 11 (-66641564686245) false = box27970_6_gram45_left := by decide +kernel

def box27970_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram44_left 0 0 3 11 (-66641564686245) true).map Grid.toRows)
def box27970_6_gram45_right : Option (Grid 12) := box27970_6_gram45_rightRows.map Grid.ofRows
theorem box27970_6_gram45_right_eq : splitChild? row27970Orientation.signs box27970_6_gram44_left 0 0 3 11 (-66641564686245) true = box27970_6_gram45_right := by decide +kernel

theorem box27970_6_gram46_run : box27970_6_gram45_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram45_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram45_left

def box27970_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram45_left 0 0 1 11 (66565018421401) false).map Grid.toRows)
def box27970_6_gram46_left : Option (Grid 12) := box27970_6_gram46_leftRows.map Grid.ofRows
theorem box27970_6_gram46_left_eq : splitChild? row27970Orientation.signs box27970_6_gram45_left 0 0 1 11 (66565018421401) false = box27970_6_gram46_left := by decide +kernel

def box27970_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram45_left 0 0 1 11 (66565018421401) true).map Grid.toRows)
def box27970_6_gram46_right : Option (Grid 12) := box27970_6_gram46_rightRows.map Grid.ofRows
theorem box27970_6_gram46_right_eq : splitChild? row27970Orientation.signs box27970_6_gram45_left 0 0 1 11 (66565018421401) true = box27970_6_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
