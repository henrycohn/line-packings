module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27658 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27658_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27658Pattern row27658Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box27658_2_start : Option (Grid 12) := box27658_2_startRows.map Grid.ofRows
theorem box27658_2_start_eq : (some (angleStart row27658Pattern row27658Cuts (204526754952379, 204896190859312))) = box27658_2_start := by decide +kernel

def box27658_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_start.bind (run row27658Orientation.signs 5 0xb18495637653a1526152))).map Grid.toRows)
def box27658_2_gram0_run0 : Option (Grid 12) := box27658_2_gram0_run0Rows.map Grid.ofRows
theorem box27658_2_gram0_run0_eq : (box27658_2_start.bind (run row27658Orientation.signs 5 0xb18495637653a1526152)) = box27658_2_gram0_run0 := by decide +kernel

theorem box27658_2_gram0_run : box27658_2_start.bind (run row27658Orientation.signs 5 0xb18495637653a1526152) = box27658_2_gram0_run0 :=
  box27658_2_gram0_run0_eq

def box27658_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_run0 0 0 0 7 (110324860391599) false).map Grid.toRows)
def box27658_2_gram0_left : Option (Grid 12) := box27658_2_gram0_leftRows.map Grid.ofRows
theorem box27658_2_gram0_left_eq : splitChild? row27658Orientation.signs box27658_2_gram0_run0 0 0 0 7 (110324860391599) false = box27658_2_gram0_left := by decide +kernel

def box27658_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_run0 0 0 0 7 (110324860391599) true).map Grid.toRows)
def box27658_2_gram0_right : Option (Grid 12) := box27658_2_gram0_rightRows.map Grid.ofRows
theorem box27658_2_gram0_right_eq : splitChild? row27658Orientation.signs box27658_2_gram0_run0 0 0 0 7 (110324860391599) true = box27658_2_gram0_right := by decide +kernel

theorem box27658_2_gram1_run : box27658_2_gram0_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram0_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram0_left

def box27658_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_left 0 0 1 7 (-103993731781297) false).map Grid.toRows)
def box27658_2_gram1_left : Option (Grid 12) := box27658_2_gram1_leftRows.map Grid.ofRows
theorem box27658_2_gram1_left_eq : splitChild? row27658Orientation.signs box27658_2_gram0_left 0 0 1 7 (-103993731781297) false = box27658_2_gram1_left := by decide +kernel

def box27658_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_left 0 0 1 7 (-103993731781297) true).map Grid.toRows)
def box27658_2_gram1_right : Option (Grid 12) := box27658_2_gram1_rightRows.map Grid.ofRows
theorem box27658_2_gram1_right_eq : splitChild? row27658Orientation.signs box27658_2_gram0_left 0 0 1 7 (-103993731781297) true = box27658_2_gram1_right := by decide +kernel

theorem box27658_2_gram2_run : box27658_2_gram1_left.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram1_left :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram1_left

def box27658_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram1_left 0 0 0 7 (63039195157742) false).map Grid.toRows)
def box27658_2_gram2_left : Option (Grid 12) := box27658_2_gram2_leftRows.map Grid.ofRows
theorem box27658_2_gram2_left_eq : splitChild? row27658Orientation.signs box27658_2_gram1_left 0 0 0 7 (63039195157742) false = box27658_2_gram2_left := by decide +kernel

def box27658_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram1_left 0 0 0 7 (63039195157742) true).map Grid.toRows)
def box27658_2_gram2_right : Option (Grid 12) := box27658_2_gram2_rightRows.map Grid.ofRows
theorem box27658_2_gram2_right_eq : splitChild? row27658Orientation.signs box27658_2_gram1_left 0 0 0 7 (63039195157742) true = box27658_2_gram2_right := by decide +kernel

def box27658_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram2_right.bind (run row27658Orientation.signs 2 0x80717130))).map Grid.toRows)
def box27658_2_gram16_run0 : Option (Grid 12) := box27658_2_gram16_run0Rows.map Grid.ofRows
theorem box27658_2_gram16_run0_eq : (box27658_2_gram2_right.bind (run row27658Orientation.signs 2 0x80717130)) = box27658_2_gram16_run0 := by decide +kernel

theorem box27658_2_gram16_run : box27658_2_gram2_right.bind (run row27658Orientation.signs 2 0x80717130) = box27658_2_gram16_run0 :=
  box27658_2_gram16_run0_eq

def box27658_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram16_run0 0 0 1 7 (-128830990257416) false).map Grid.toRows)
def box27658_2_gram16_left : Option (Grid 12) := box27658_2_gram16_leftRows.map Grid.ofRows
theorem box27658_2_gram16_left_eq : splitChild? row27658Orientation.signs box27658_2_gram16_run0 0 0 1 7 (-128830990257416) false = box27658_2_gram16_left := by decide +kernel

def box27658_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram16_run0 0 0 1 7 (-128830990257416) true).map Grid.toRows)
def box27658_2_gram16_right : Option (Grid 12) := box27658_2_gram16_rightRows.map Grid.ofRows
theorem box27658_2_gram16_right_eq : splitChild? row27658Orientation.signs box27658_2_gram16_run0 0 0 1 7 (-128830990257416) true = box27658_2_gram16_right := by decide +kernel

theorem box27658_2_gram47_run : box27658_2_gram1_right.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram1_right :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram1_right

def box27658_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram1_right 0 0 0 7 (63039195157742) false).map Grid.toRows)
def box27658_2_gram47_left : Option (Grid 12) := box27658_2_gram47_leftRows.map Grid.ofRows
theorem box27658_2_gram47_left_eq : splitChild? row27658Orientation.signs box27658_2_gram1_right 0 0 0 7 (63039195157742) false = box27658_2_gram47_left := by decide +kernel

def box27658_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram1_right 0 0 0 7 (63039195157742) true).map Grid.toRows)
def box27658_2_gram47_right : Option (Grid 12) := box27658_2_gram47_rightRows.map Grid.ofRows
theorem box27658_2_gram47_right_eq : splitChild? row27658Orientation.signs box27658_2_gram1_right 0 0 0 7 (63039195157742) true = box27658_2_gram47_right := by decide +kernel

theorem box27658_2_gram49_run : box27658_2_gram47_right.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram47_right :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram47_right

def box27658_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram47_right 0 0 1 7 (-59873630852592) false).map Grid.toRows)
def box27658_2_gram49_left : Option (Grid 12) := box27658_2_gram49_leftRows.map Grid.ofRows
theorem box27658_2_gram49_left_eq : splitChild? row27658Orientation.signs box27658_2_gram47_right 0 0 1 7 (-59873630852592) false = box27658_2_gram49_left := by decide +kernel

def box27658_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram47_right 0 0 1 7 (-59873630852592) true).map Grid.toRows)
def box27658_2_gram49_right : Option (Grid 12) := box27658_2_gram49_rightRows.map Grid.ofRows
theorem box27658_2_gram49_right_eq : splitChild? row27658Orientation.signs box27658_2_gram47_right 0 0 1 7 (-59873630852592) true = box27658_2_gram49_right := by decide +kernel

def box27658_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_2_gram49_left.bind (run row27658Orientation.signs 1 0x5471))).map Grid.toRows)
def box27658_2_gram50_run0 : Option (Grid 12) := box27658_2_gram50_run0Rows.map Grid.ofRows
theorem box27658_2_gram50_run0_eq : (box27658_2_gram49_left.bind (run row27658Orientation.signs 1 0x5471)) = box27658_2_gram50_run0 := by decide +kernel

theorem box27658_2_gram50_run : box27658_2_gram49_left.bind (run row27658Orientation.signs 1 0x5471) = box27658_2_gram50_run0 :=
  box27658_2_gram50_run0_eq

def box27658_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram50_run0 0 0 0 7 (86682027774670) false).map Grid.toRows)
def box27658_2_gram50_left : Option (Grid 12) := box27658_2_gram50_leftRows.map Grid.ofRows
theorem box27658_2_gram50_left_eq : splitChild? row27658Orientation.signs box27658_2_gram50_run0 0 0 0 7 (86682027774670) false = box27658_2_gram50_left := by decide +kernel

def box27658_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram50_run0 0 0 0 7 (86682027774670) true).map Grid.toRows)
def box27658_2_gram50_right : Option (Grid 12) := box27658_2_gram50_rightRows.map Grid.ofRows
theorem box27658_2_gram50_right_eq : splitChild? row27658Orientation.signs box27658_2_gram50_run0 0 0 0 7 (86682027774670) true = box27658_2_gram50_right := by decide +kernel

theorem box27658_2_gram86_run : box27658_2_gram0_right.bind (run row27658Orientation.signs 0 0x0) = box27658_2_gram0_right :=
  run_from_zero row27658Orientation.signs 0 box27658_2_gram0_right

def box27658_2_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_right 0 0 1 7 (-77352350842874) false).map Grid.toRows)
def box27658_2_gram86_left : Option (Grid 12) := box27658_2_gram86_leftRows.map Grid.ofRows
theorem box27658_2_gram86_left_eq : splitChild? row27658Orientation.signs box27658_2_gram0_right 0 0 1 7 (-77352350842874) false = box27658_2_gram86_left := by decide +kernel

def box27658_2_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_2_gram0_right 0 0 1 7 (-77352350842874) true).map Grid.toRows)
def box27658_2_gram86_right : Option (Grid 12) := box27658_2_gram86_rightRows.map Grid.ofRows
theorem box27658_2_gram86_right_eq : splitChild? row27658Orientation.signs box27658_2_gram0_right 0 0 1 7 (-77352350842874) true = box27658_2_gram86_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
