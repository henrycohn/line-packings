module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box27970_9_start : Option (Grid 12) := box27970_9_startRows.map Grid.ofRows
theorem box27970_9_start_eq : (some (angleStart row27970Pattern row27970Cuts (207112806300908, 207482242207841))) = box27970_9_start := by decide +kernel

def box27970_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_start.bind (run row27970Orientation.signs 13 0x321021303210213032102130321021303210a093213096a5a395))).map Grid.toRows)
def box27970_9_gram0_run0 : Option (Grid 12) := box27970_9_gram0_run0Rows.map Grid.ofRows
theorem box27970_9_gram0_run0_eq : (box27970_9_start.bind (run row27970Orientation.signs 13 0x321021303210213032102130321021303210a093213096a5a395)) = box27970_9_gram0_run0 := by decide +kernel

theorem box27970_9_gram0_run : box27970_9_start.bind (run row27970Orientation.signs 13 0x321021303210213032102130321021303210a093213096a5a395) = box27970_9_gram0_run0 :=
  box27970_9_gram0_run0_eq

def box27970_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram0_run0 0 0 3 11 (-115399824534878) false).map Grid.toRows)
def box27970_9_gram0_left : Option (Grid 12) := box27970_9_gram0_leftRows.map Grid.ofRows
theorem box27970_9_gram0_left_eq : splitChild? row27970Orientation.signs box27970_9_gram0_run0 0 0 3 11 (-115399824534878) false = box27970_9_gram0_left := by decide +kernel

def box27970_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram0_run0 0 0 3 11 (-115399824534878) true).map Grid.toRows)
def box27970_9_gram0_right : Option (Grid 12) := box27970_9_gram0_rightRows.map Grid.ofRows
theorem box27970_9_gram0_right_eq : splitChild? row27970Orientation.signs box27970_9_gram0_run0 0 0 3 11 (-115399824534878) true = box27970_9_gram0_right := by decide +kernel

theorem box27970_9_gram1_run : box27970_9_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram0_left

def box27970_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram0_left 0 0 1 11 (81182789141418) false).map Grid.toRows)
def box27970_9_gram1_left : Option (Grid 12) := box27970_9_gram1_leftRows.map Grid.ofRows
theorem box27970_9_gram1_left_eq : splitChild? row27970Orientation.signs box27970_9_gram0_left 0 0 1 11 (81182789141418) false = box27970_9_gram1_left := by decide +kernel

def box27970_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram0_left 0 0 1 11 (81182789141418) true).map Grid.toRows)
def box27970_9_gram1_right : Option (Grid 12) := box27970_9_gram1_rightRows.map Grid.ofRows
theorem box27970_9_gram1_right_eq : splitChild? row27970Orientation.signs box27970_9_gram0_left 0 0 1 11 (81182789141418) true = box27970_9_gram1_right := by decide +kernel

theorem box27970_9_gram2_run : box27970_9_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram1_left

def box27970_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram1_left 0 0 3 11 (-161441033371360) false).map Grid.toRows)
def box27970_9_gram2_left : Option (Grid 12) := box27970_9_gram2_leftRows.map Grid.ofRows
theorem box27970_9_gram2_left_eq : splitChild? row27970Orientation.signs box27970_9_gram1_left 0 0 3 11 (-161441033371360) false = box27970_9_gram2_left := by decide +kernel

def box27970_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram1_left 0 0 3 11 (-161441033371360) true).map Grid.toRows)
def box27970_9_gram2_right : Option (Grid 12) := box27970_9_gram2_rightRows.map Grid.ofRows
theorem box27970_9_gram2_right_eq : splitChild? row27970Orientation.signs box27970_9_gram1_left 0 0 3 11 (-161441033371360) true = box27970_9_gram2_right := by decide +kernel

def box27970_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram2_right.bind (run row27970Orientation.signs 1 0x63b9))).map Grid.toRows)
def box27970_9_gram12_run0 : Option (Grid 12) := box27970_9_gram12_run0Rows.map Grid.ofRows
theorem box27970_9_gram12_run0_eq : (box27970_9_gram2_right.bind (run row27970Orientation.signs 1 0x63b9)) = box27970_9_gram12_run0 := by decide +kernel

theorem box27970_9_gram12_run : box27970_9_gram2_right.bind (run row27970Orientation.signs 1 0x63b9) = box27970_9_gram12_run0 :=
  box27970_9_gram12_run0_eq

def box27970_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram12_run0 0 0 1 11 (52250098001666) false).map Grid.toRows)
def box27970_9_gram12_left : Option (Grid 12) := box27970_9_gram12_leftRows.map Grid.ofRows
theorem box27970_9_gram12_left_eq : splitChild? row27970Orientation.signs box27970_9_gram12_run0 0 0 1 11 (52250098001666) false = box27970_9_gram12_left := by decide +kernel

def box27970_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram12_run0 0 0 1 11 (52250098001666) true).map Grid.toRows)
def box27970_9_gram12_right : Option (Grid 12) := box27970_9_gram12_rightRows.map Grid.ofRows
theorem box27970_9_gram12_right_eq : splitChild? row27970Orientation.signs box27970_9_gram12_run0 0 0 1 11 (52250098001666) true = box27970_9_gram12_right := by decide +kernel

def box27970_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_9_gram0_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
def box27970_9_gram48_run0 : Option (Grid 12) := box27970_9_gram48_run0Rows.map Grid.ofRows
theorem box27970_9_gram48_run0_eq : (box27970_9_gram0_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_9_gram48_run0 := by decide +kernel

theorem box27970_9_gram48_run : box27970_9_gram0_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_9_gram48_run0 :=
  box27970_9_gram48_run0_eq

def box27970_9_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram48_run0 0 0 1 11 (113417175218204) false).map Grid.toRows)
def box27970_9_gram48_left : Option (Grid 12) := box27970_9_gram48_leftRows.map Grid.ofRows
theorem box27970_9_gram48_left_eq : splitChild? row27970Orientation.signs box27970_9_gram48_run0 0 0 1 11 (113417175218204) false = box27970_9_gram48_left := by decide +kernel

def box27970_9_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram48_run0 0 0 1 11 (113417175218204) true).map Grid.toRows)
def box27970_9_gram48_right : Option (Grid 12) := box27970_9_gram48_rightRows.map Grid.ofRows
theorem box27970_9_gram48_right_eq : splitChild? row27970Orientation.signs box27970_9_gram48_run0 0 0 1 11 (113417175218204) true = box27970_9_gram48_right := by decide +kernel

theorem box27970_9_gram49_run : box27970_9_gram48_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram48_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram48_left

def box27970_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram48_left 0 0 3 11 (-69358615698396) false).map Grid.toRows)
def box27970_9_gram49_left : Option (Grid 12) := box27970_9_gram49_leftRows.map Grid.ofRows
theorem box27970_9_gram49_left_eq : splitChild? row27970Orientation.signs box27970_9_gram48_left 0 0 3 11 (-69358615698396) false = box27970_9_gram49_left := by decide +kernel

def box27970_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram48_left 0 0 3 11 (-69358615698396) true).map Grid.toRows)
def box27970_9_gram49_right : Option (Grid 12) := box27970_9_gram49_rightRows.map Grid.ofRows
theorem box27970_9_gram49_right_eq : splitChild? row27970Orientation.signs box27970_9_gram48_left 0 0 3 11 (-69358615698396) true = box27970_9_gram49_right := by decide +kernel

theorem box27970_9_gram50_run : box27970_9_gram49_left.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram49_left :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram49_left

def box27970_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram49_left 0 0 1 11 (68367291040059) false).map Grid.toRows)
def box27970_9_gram50_left : Option (Grid 12) := box27970_9_gram50_leftRows.map Grid.ofRows
theorem box27970_9_gram50_left_eq : splitChild? row27970Orientation.signs box27970_9_gram49_left 0 0 1 11 (68367291040059) false = box27970_9_gram50_left := by decide +kernel

def box27970_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram49_left 0 0 1 11 (68367291040059) true).map Grid.toRows)
def box27970_9_gram50_right : Option (Grid 12) := box27970_9_gram50_rightRows.map Grid.ofRows
theorem box27970_9_gram50_right_eq : splitChild? row27970Orientation.signs box27970_9_gram49_left 0 0 1 11 (68367291040059) true = box27970_9_gram50_right := by decide +kernel

theorem box27970_9_gram66_run : box27970_9_gram50_right.bind (run row27970Orientation.signs 0 0x0) = box27970_9_gram50_right :=
  run_from_zero row27970Orientation.signs 0 box27970_9_gram50_right

def box27970_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram50_right 0 0 3 11 (-92379220116637) false).map Grid.toRows)
def box27970_9_gram66_left : Option (Grid 12) := box27970_9_gram66_leftRows.map Grid.ofRows
theorem box27970_9_gram66_left_eq : splitChild? row27970Orientation.signs box27970_9_gram50_right 0 0 3 11 (-92379220116637) false = box27970_9_gram66_left := by decide +kernel

def box27970_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_9_gram50_right 0 0 3 11 (-92379220116637) true).map Grid.toRows)
def box27970_9_gram66_right : Option (Grid 12) := box27970_9_gram66_rightRows.map Grid.ofRows
theorem box27970_9_gram66_right_eq : splitChild? row27970Orientation.signs box27970_9_gram50_right 0 0 3 11 (-92379220116637) true = box27970_9_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
