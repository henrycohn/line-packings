module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box11663_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11663Pattern row11663Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box11663_8_start : Option (Grid 12) := box11663_8_startRows.map Grid.ofRows
theorem box11663_8_start_eq : (some (angleStart row11663Pattern row11663Cuts (206743370393976, 207112806300908))) = box11663_8_start := by decide +kernel

def box11663_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_start.bind (run row11663Orientation.signs 11 0x95a4b4a99687a49595a47263b0636032904140313260))).map Grid.toRows)
def box11663_8_gram0_run0 : Option (Grid 12) := box11663_8_gram0_run0Rows.map Grid.ofRows
theorem box11663_8_gram0_run0_eq : (box11663_8_start.bind (run row11663Orientation.signs 11 0x95a4b4a99687a49595a47263b0636032904140313260)) = box11663_8_gram0_run0 := by decide +kernel

theorem box11663_8_gram0_run : box11663_8_start.bind (run row11663Orientation.signs 11 0x95a4b4a99687a49595a47263b0636032904140313260) = box11663_8_gram0_run0 :=
  box11663_8_gram0_run0_eq

def box11663_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram0_run0 0 0 0 11 (61134146884544) false).map Grid.toRows)
def box11663_8_gram0_left : Option (Grid 12) := box11663_8_gram0_leftRows.map Grid.ofRows
theorem box11663_8_gram0_left_eq : splitChild? row11663Orientation.signs box11663_8_gram0_run0 0 0 0 11 (61134146884544) false = box11663_8_gram0_left := by decide +kernel

def box11663_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram0_run0 0 0 0 11 (61134146884544) true).map Grid.toRows)
def box11663_8_gram0_right : Option (Grid 12) := box11663_8_gram0_rightRows.map Grid.ofRows
theorem box11663_8_gram0_right_eq : splitChild? row11663Orientation.signs box11663_8_gram0_run0 0 0 0 11 (61134146884544) true = box11663_8_gram0_right := by decide +kernel

theorem box11663_8_gram30_run : box11663_8_gram0_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram0_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram0_right

def box11663_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram0_right 0 0 3 11 (114671920349500) false).map Grid.toRows)
def box11663_8_gram30_left : Option (Grid 12) := box11663_8_gram30_leftRows.map Grid.ofRows
theorem box11663_8_gram30_left_eq : splitChild? row11663Orientation.signs box11663_8_gram0_right 0 0 3 11 (114671920349500) false = box11663_8_gram30_left := by decide +kernel

def box11663_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram0_right 0 0 3 11 (114671920349500) true).map Grid.toRows)
def box11663_8_gram30_right : Option (Grid 12) := box11663_8_gram30_rightRows.map Grid.ofRows
theorem box11663_8_gram30_right_eq : splitChild? row11663Orientation.signs box11663_8_gram0_right 0 0 3 11 (114671920349500) true = box11663_8_gram30_right := by decide +kernel

theorem box11663_8_gram31_run : box11663_8_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram30_left

def box11663_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram30_left 0 0 8 11 (-114671920349500) false).map Grid.toRows)
def box11663_8_gram31_left : Option (Grid 12) := box11663_8_gram31_leftRows.map Grid.ofRows
theorem box11663_8_gram31_left_eq : splitChild? row11663Orientation.signs box11663_8_gram30_left 0 0 8 11 (-114671920349500) false = box11663_8_gram31_left := by decide +kernel

def box11663_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram30_left 0 0 8 11 (-114671920349500) true).map Grid.toRows)
def box11663_8_gram31_right : Option (Grid 12) := box11663_8_gram31_rightRows.map Grid.ofRows
theorem box11663_8_gram31_right_eq : splitChild? row11663Orientation.signs box11663_8_gram30_left 0 0 8 11 (-114671920349500) true = box11663_8_gram31_right := by decide +kernel

theorem box11663_8_gram49_run : box11663_8_gram31_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram31_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram31_right

def box11663_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram31_right 0 0 0 11 (134123476592726) false).map Grid.toRows)
def box11663_8_gram49_left : Option (Grid 12) := box11663_8_gram49_leftRows.map Grid.ofRows
theorem box11663_8_gram49_left_eq : splitChild? row11663Orientation.signs box11663_8_gram31_right 0 0 0 11 (134123476592726) false = box11663_8_gram49_left := by decide +kernel

def box11663_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram31_right 0 0 0 11 (134123476592726) true).map Grid.toRows)
def box11663_8_gram49_right : Option (Grid 12) := box11663_8_gram49_rightRows.map Grid.ofRows
theorem box11663_8_gram49_right_eq : splitChild? row11663Orientation.signs box11663_8_gram31_right 0 0 0 11 (134123476592726) true = box11663_8_gram49_right := by decide +kernel

theorem box11663_8_gram50_run : box11663_8_gram49_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram49_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram49_left

def box11663_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram49_left 0 0 3 11 (68451477373796) false).map Grid.toRows)
def box11663_8_gram50_left : Option (Grid 12) := box11663_8_gram50_leftRows.map Grid.ofRows
theorem box11663_8_gram50_left_eq : splitChild? row11663Orientation.signs box11663_8_gram49_left 0 0 3 11 (68451477373796) false = box11663_8_gram50_left := by decide +kernel

def box11663_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram49_left 0 0 3 11 (68451477373796) true).map Grid.toRows)
def box11663_8_gram50_right : Option (Grid 12) := box11663_8_gram50_rightRows.map Grid.ofRows
theorem box11663_8_gram50_right_eq : splitChild? row11663Orientation.signs box11663_8_gram49_left 0 0 3 11 (68451477373796) true = box11663_8_gram50_right := by decide +kernel

def box11663_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram50_right.bind (run row11663Orientation.signs 1 0xb263))).map Grid.toRows)
def box11663_8_gram66_run0 : Option (Grid 12) := box11663_8_gram66_run0Rows.map Grid.ofRows
theorem box11663_8_gram66_run0_eq : (box11663_8_gram50_right.bind (run row11663Orientation.signs 1 0xb263)) = box11663_8_gram66_run0 := by decide +kernel

theorem box11663_8_gram66_run : box11663_8_gram50_right.bind (run row11663Orientation.signs 1 0xb263) = box11663_8_gram66_run0 :=
  box11663_8_gram66_run0_eq

def box11663_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram66_run0 0 0 8 11 (-68451477373796) false).map Grid.toRows)
def box11663_8_gram66_left : Option (Grid 12) := box11663_8_gram66_leftRows.map Grid.ofRows
theorem box11663_8_gram66_left_eq : splitChild? row11663Orientation.signs box11663_8_gram66_run0 0 0 8 11 (-68451477373796) false = box11663_8_gram66_left := by decide +kernel

def box11663_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram66_run0 0 0 8 11 (-68451477373796) true).map Grid.toRows)
def box11663_8_gram66_right : Option (Grid 12) := box11663_8_gram66_rightRows.map Grid.ofRows
theorem box11663_8_gram66_right_eq : splitChild? row11663Orientation.signs box11663_8_gram66_run0 0 0 8 11 (-68451477373796) true = box11663_8_gram66_right := by decide +kernel

def box11663_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram66_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
def box11663_8_gram67_run0 : Option (Grid 12) := box11663_8_gram67_run0Rows.map Grid.ofRows
theorem box11663_8_gram67_run0_eq : (box11663_8_gram66_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_8_gram67_run0 := by decide +kernel

theorem box11663_8_gram67_run : box11663_8_gram66_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_8_gram67_run0 :=
  box11663_8_gram67_run0_eq

def box11663_8_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram67_run0 0 0 0 11 (97628811738635) false).map Grid.toRows)
def box11663_8_gram67_left : Option (Grid 12) := box11663_8_gram67_leftRows.map Grid.ofRows
theorem box11663_8_gram67_left_eq : splitChild? row11663Orientation.signs box11663_8_gram67_run0 0 0 0 11 (97628811738635) false = box11663_8_gram67_left := by decide +kernel

def box11663_8_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram67_run0 0 0 0 11 (97628811738635) true).map Grid.toRows)
def box11663_8_gram67_right : Option (Grid 12) := box11663_8_gram67_rightRows.map Grid.ofRows
theorem box11663_8_gram67_right_eq : splitChild? row11663Orientation.signs box11663_8_gram67_run0 0 0 0 11 (97628811738635) true = box11663_8_gram67_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
