module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box20987_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20987Pattern row20987Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box20987_13_start : Option (Grid 12) := box20987_13_startRows.map Grid.ofRows
theorem box20987_13_start_eq : (some (angleStart row20987Pattern row20987Cuts (208590549928640, 208959985835573))) = box20987_13_start := by decide +kernel

def box20987_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_start.bind (run row20987Orientation.signs 5 0x5471b475853163406310))).map Grid.toRows)
def box20987_13_gram0_run0 : Option (Grid 12) := box20987_13_gram0_run0Rows.map Grid.ofRows
theorem box20987_13_gram0_run0_eq : (box20987_13_start.bind (run row20987Orientation.signs 5 0x5471b475853163406310)) = box20987_13_gram0_run0 := by decide +kernel

theorem box20987_13_gram0_run : box20987_13_start.bind (run row20987Orientation.signs 5 0x5471b475853163406310) = box20987_13_gram0_run0 :=
  box20987_13_gram0_run0_eq

def box20987_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram0_run0 0 0 0 11 (73991099958199) false).map Grid.toRows)
def box20987_13_gram0_left : Option (Grid 12) := box20987_13_gram0_leftRows.map Grid.ofRows
theorem box20987_13_gram0_left_eq : splitChild? row20987Orientation.signs box20987_13_gram0_run0 0 0 0 11 (73991099958199) false = box20987_13_gram0_left := by decide +kernel

def box20987_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram0_run0 0 0 0 11 (73991099958199) true).map Grid.toRows)
def box20987_13_gram0_right : Option (Grid 12) := box20987_13_gram0_rightRows.map Grid.ofRows
theorem box20987_13_gram0_right_eq : splitChild? row20987Orientation.signs box20987_13_gram0_run0 0 0 0 11 (73991099958199) true = box20987_13_gram0_right := by decide +kernel

def box20987_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram0_right.bind (run row20987Orientation.signs 2 0x70323210))).map Grid.toRows)
def box20987_13_gram16_run0 : Option (Grid 12) := box20987_13_gram16_run0Rows.map Grid.ofRows
theorem box20987_13_gram16_run0_eq : (box20987_13_gram0_right.bind (run row20987Orientation.signs 2 0x70323210)) = box20987_13_gram16_run0 := by decide +kernel

theorem box20987_13_gram16_run : box20987_13_gram0_right.bind (run row20987Orientation.signs 2 0x70323210) = box20987_13_gram16_run0 :=
  box20987_13_gram16_run0_eq

def box20987_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram16_run0 0 0 0 11 (141475542896886) false).map Grid.toRows)
def box20987_13_gram16_left : Option (Grid 12) := box20987_13_gram16_leftRows.map Grid.ofRows
theorem box20987_13_gram16_left_eq : splitChild? row20987Orientation.signs box20987_13_gram16_run0 0 0 0 11 (141475542896886) false = box20987_13_gram16_left := by decide +kernel

def box20987_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram16_run0 0 0 0 11 (141475542896886) true).map Grid.toRows)
def box20987_13_gram16_right : Option (Grid 12) := box20987_13_gram16_rightRows.map Grid.ofRows
theorem box20987_13_gram16_right_eq : splitChild? row20987Orientation.signs box20987_13_gram16_run0 0 0 0 11 (141475542896886) true = box20987_13_gram16_right := by decide +kernel

theorem box20987_13_gram17_run : box20987_13_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_13_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_13_gram16_left

def box20987_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram16_left 0 0 0 7 (80440053941638) false).map Grid.toRows)
def box20987_13_gram17_left : Option (Grid 12) := box20987_13_gram17_leftRows.map Grid.ofRows
theorem box20987_13_gram17_left_eq : splitChild? row20987Orientation.signs box20987_13_gram16_left 0 0 0 7 (80440053941638) false = box20987_13_gram17_left := by decide +kernel

def box20987_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram16_left 0 0 0 7 (80440053941638) true).map Grid.toRows)
def box20987_13_gram17_right : Option (Grid 12) := box20987_13_gram17_rightRows.map Grid.ofRows
theorem box20987_13_gram17_right_eq : splitChild? row20987Orientation.signs box20987_13_gram16_left 0 0 0 7 (80440053941638) true = box20987_13_gram17_right := by decide +kernel

def box20987_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram17_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_13_gram19_run0 : Option (Grid 12) := box20987_13_gram19_run0Rows.map Grid.ofRows
theorem box20987_13_gram19_run0_eq : (box20987_13_gram17_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_13_gram19_run0 := by decide +kernel

theorem box20987_13_gram19_run : box20987_13_gram17_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_13_gram19_run0 :=
  box20987_13_gram19_run0_eq

def box20987_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram19_run0 0 0 0 11 (107733321427542) false).map Grid.toRows)
def box20987_13_gram19_left : Option (Grid 12) := box20987_13_gram19_leftRows.map Grid.ofRows
theorem box20987_13_gram19_left_eq : splitChild? row20987Orientation.signs box20987_13_gram19_run0 0 0 0 11 (107733321427542) false = box20987_13_gram19_left := by decide +kernel

def box20987_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram19_run0 0 0 0 11 (107733321427542) true).map Grid.toRows)
def box20987_13_gram19_right : Option (Grid 12) := box20987_13_gram19_rightRows.map Grid.ofRows
theorem box20987_13_gram19_right_eq : splitChild? row20987Orientation.signs box20987_13_gram19_run0 0 0 0 11 (107733321427542) true = box20987_13_gram19_right := by decide +kernel

def box20987_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram16_right.bind (run row20987Orientation.signs 1 0xb640))).map Grid.toRows)
def box20987_13_gram42_run0 : Option (Grid 12) := box20987_13_gram42_run0Rows.map Grid.ofRows
theorem box20987_13_gram42_run0_eq : (box20987_13_gram16_right.bind (run row20987Orientation.signs 1 0xb640)) = box20987_13_gram42_run0 := by decide +kernel

theorem box20987_13_gram42_run : box20987_13_gram16_right.bind (run row20987Orientation.signs 1 0xb640) = box20987_13_gram42_run0 :=
  box20987_13_gram42_run0_eq

def box20987_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram42_run0 0 0 0 7 (80440053941638) false).map Grid.toRows)
def box20987_13_gram42_left : Option (Grid 12) := box20987_13_gram42_leftRows.map Grid.ofRows
theorem box20987_13_gram42_left_eq : splitChild? row20987Orientation.signs box20987_13_gram42_run0 0 0 0 7 (80440053941638) false = box20987_13_gram42_left := by decide +kernel

def box20987_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram42_run0 0 0 0 7 (80440053941638) true).map Grid.toRows)
def box20987_13_gram42_right : Option (Grid 12) := box20987_13_gram42_rightRows.map Grid.ofRows
theorem box20987_13_gram42_right_eq : splitChild? row20987Orientation.signs box20987_13_gram42_run0 0 0 0 7 (80440053941638) true = box20987_13_gram42_right := by decide +kernel

def box20987_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram42_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
def box20987_13_gram44_run0 : Option (Grid 12) := box20987_13_gram44_run0Rows.map Grid.ofRows
theorem box20987_13_gram44_run0_eq : (box20987_13_gram42_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_13_gram44_run0 := by decide +kernel

theorem box20987_13_gram44_run : box20987_13_gram42_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_13_gram44_run0 :=
  box20987_13_gram44_run0_eq

def box20987_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram44_run0 0 0 0 11 (175217764366229) false).map Grid.toRows)
def box20987_13_gram44_left : Option (Grid 12) := box20987_13_gram44_leftRows.map Grid.ofRows
theorem box20987_13_gram44_left_eq : splitChild? row20987Orientation.signs box20987_13_gram44_run0 0 0 0 11 (175217764366229) false = box20987_13_gram44_left := by decide +kernel

def box20987_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram44_run0 0 0 0 11 (175217764366229) true).map Grid.toRows)
def box20987_13_gram44_right : Option (Grid 12) := box20987_13_gram44_rightRows.map Grid.ofRows
theorem box20987_13_gram44_right_eq : splitChild? row20987Orientation.signs box20987_13_gram44_run0 0 0 0 11 (175217764366229) true = box20987_13_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
