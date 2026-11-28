module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23973Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23973 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23973_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23973Pattern row23973Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23973_14_start : Option (Grid 12) := box23973_14_startRows.map Grid.ofRows
theorem box23973_14_start_eq : (some (angleStart row23973Pattern row23973Cuts (208959985835573, 209329421742506))) = box23973_14_start := by decide +kernel

def box23973_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_14_start.bind (run row23973Orientation.signs 20 0x324042534051432150213240213042534321324042534321213032104251b0418531214021303210))).map Grid.toRows)
def box23973_14_gram0_run0 : Option (Grid 12) := box23973_14_gram0_run0Rows.map Grid.ofRows
theorem box23973_14_gram0_run0_eq : (box23973_14_start.bind (run row23973Orientation.signs 20 0x324042534051432150213240213042534321324042534321213032104251b0418531214021303210)) = box23973_14_gram0_run0 := by decide +kernel

theorem box23973_14_gram0_run : box23973_14_start.bind (run row23973Orientation.signs 20 0x324042534051432150213240213042534321324042534321213032104251b0418531214021303210) = box23973_14_gram0_run0 :=
  box23973_14_gram0_run0_eq

def box23973_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram0_run0 0 0 0 7 (159284628547503) false).map Grid.toRows)
def box23973_14_gram0_left : Option (Grid 12) := box23973_14_gram0_leftRows.map Grid.ofRows
theorem box23973_14_gram0_left_eq : splitChild? row23973Orientation.signs box23973_14_gram0_run0 0 0 0 7 (159284628547503) false = box23973_14_gram0_left := by decide +kernel

def box23973_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram0_run0 0 0 0 7 (159284628547503) true).map Grid.toRows)
def box23973_14_gram0_right : Option (Grid 12) := box23973_14_gram0_rightRows.map Grid.ofRows
theorem box23973_14_gram0_right_eq : splitChild? row23973Orientation.signs box23973_14_gram0_run0 0 0 0 7 (159284628547503) true = box23973_14_gram0_right := by decide +kernel

theorem box23973_14_gram10_run : box23973_14_gram0_right.bind (run row23973Orientation.signs 0 0x0) = box23973_14_gram0_right :=
  run_from_zero row23973Orientation.signs 0 box23973_14_gram0_right

def box23973_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram0_right 0 0 0 7 (184307025145004) false).map Grid.toRows)
def box23973_14_gram10_left : Option (Grid 12) := box23973_14_gram10_leftRows.map Grid.ofRows
theorem box23973_14_gram10_left_eq : splitChild? row23973Orientation.signs box23973_14_gram0_right 0 0 0 7 (184307025145004) false = box23973_14_gram10_left := by decide +kernel

def box23973_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram0_right 0 0 0 7 (184307025145004) true).map Grid.toRows)
def box23973_14_gram10_right : Option (Grid 12) := box23973_14_gram10_rightRows.map Grid.ofRows
theorem box23973_14_gram10_right_eq : splitChild? row23973Orientation.signs box23973_14_gram0_right 0 0 0 7 (184307025145004) true = box23973_14_gram10_right := by decide +kernel

theorem box23973_14_gram11_run : box23973_14_gram10_left.bind (run row23973Orientation.signs 0 0x0) = box23973_14_gram10_left :=
  run_from_zero row23973Orientation.signs 0 box23973_14_gram10_left

def box23973_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram10_left 0 0 1 2 (83797566482693) false).map Grid.toRows)
def box23973_14_gram11_left : Option (Grid 12) := box23973_14_gram11_leftRows.map Grid.ofRows
theorem box23973_14_gram11_left_eq : splitChild? row23973Orientation.signs box23973_14_gram10_left 0 0 1 2 (83797566482693) false = box23973_14_gram11_left := by decide +kernel

def box23973_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram10_left 0 0 1 2 (83797566482693) true).map Grid.toRows)
def box23973_14_gram11_right : Option (Grid 12) := box23973_14_gram11_rightRows.map Grid.ofRows
theorem box23973_14_gram11_right_eq : splitChild? row23973Orientation.signs box23973_14_gram10_left 0 0 1 2 (83797566482693) true = box23973_14_gram11_right := by decide +kernel

def box23973_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_14_gram11_right.bind (run row23973Orientation.signs 13 0x4253324040514321502121304253324074324051432150212130))).map Grid.toRows)
def box23973_14_gram21_run0 : Option (Grid 12) := box23973_14_gram21_run0Rows.map Grid.ofRows
theorem box23973_14_gram21_run0_eq : (box23973_14_gram11_right.bind (run row23973Orientation.signs 13 0x4253324040514321502121304253324074324051432150212130)) = box23973_14_gram21_run0 := by decide +kernel

theorem box23973_14_gram21_run : box23973_14_gram11_right.bind (run row23973Orientation.signs 13 0x4253324040514321502121304253324074324051432150212130) = box23973_14_gram21_run0 :=
  box23973_14_gram21_run0_eq

def box23973_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram21_run0 0 0 0 7 (171795826846253) false).map Grid.toRows)
def box23973_14_gram21_left : Option (Grid 12) := box23973_14_gram21_leftRows.map Grid.ofRows
theorem box23973_14_gram21_left_eq : splitChild? row23973Orientation.signs box23973_14_gram21_run0 0 0 0 7 (171795826846253) false = box23973_14_gram21_left := by decide +kernel

def box23973_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram21_run0 0 0 0 7 (171795826846253) true).map Grid.toRows)
def box23973_14_gram21_right : Option (Grid 12) := box23973_14_gram21_rightRows.map Grid.ofRows
theorem box23973_14_gram21_right_eq : splitChild? row23973Orientation.signs box23973_14_gram21_run0 0 0 0 7 (171795826846253) true = box23973_14_gram21_right := by decide +kernel

theorem box23973_14_gram36_run : box23973_14_gram10_right.bind (run row23973Orientation.signs 0 0x0) = box23973_14_gram10_right :=
  run_from_zero row23973Orientation.signs 0 box23973_14_gram10_right

def box23973_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram10_right 0 0 1 2 (83797566482693) false).map Grid.toRows)
def box23973_14_gram36_left : Option (Grid 12) := box23973_14_gram36_leftRows.map Grid.ofRows
theorem box23973_14_gram36_left_eq : splitChild? row23973Orientation.signs box23973_14_gram10_right 0 0 1 2 (83797566482693) false = box23973_14_gram36_left := by decide +kernel

def box23973_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram10_right 0 0 1 2 (83797566482693) true).map Grid.toRows)
def box23973_14_gram36_right : Option (Grid 12) := box23973_14_gram36_rightRows.map Grid.ofRows
theorem box23973_14_gram36_right_eq : splitChild? row23973Orientation.signs box23973_14_gram10_right 0 0 1 2 (83797566482693) true = box23973_14_gram36_right := by decide +kernel

def box23973_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23973_14_gram36_left.bind (run row23973Orientation.signs 22 0x32402140b3544253405153214321502132402140b5714051432150212140b781405150212140b72140217120))).map Grid.toRows)
def box23973_14_gram37_run0 : Option (Grid 12) := box23973_14_gram37_run0Rows.map Grid.ofRows
theorem box23973_14_gram37_run0_eq : (box23973_14_gram36_left.bind (run row23973Orientation.signs 22 0x32402140b3544253405153214321502132402140b5714051432150212140b781405150212140b72140217120)) = box23973_14_gram37_run0 := by decide +kernel

theorem box23973_14_gram37_run : box23973_14_gram36_left.bind (run row23973Orientation.signs 22 0x32402140b3544253405153214321502132402140b5714051432150212140b781405150212140b72140217120) = box23973_14_gram37_run0 :=
  box23973_14_gram37_run0_eq

def box23973_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram37_run0 0 0 0 7 (196818223443755) false).map Grid.toRows)
def box23973_14_gram37_left : Option (Grid 12) := box23973_14_gram37_leftRows.map Grid.ofRows
theorem box23973_14_gram37_left_eq : splitChild? row23973Orientation.signs box23973_14_gram37_run0 0 0 0 7 (196818223443755) false = box23973_14_gram37_left := by decide +kernel

def box23973_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram37_run0 0 0 0 7 (196818223443755) true).map Grid.toRows)
def box23973_14_gram37_right : Option (Grid 12) := box23973_14_gram37_rightRows.map Grid.ofRows
theorem box23973_14_gram37_right_eq : splitChild? row23973Orientation.signs box23973_14_gram37_run0 0 0 0 7 (196818223443755) true = box23973_14_gram37_right := by decide +kernel

theorem box23973_14_gram46_run : box23973_14_gram36_right.bind (run row23973Orientation.signs 0 0x0) = box23973_14_gram36_right :=
  run_from_zero row23973Orientation.signs 0 box23973_14_gram36_right

def box23973_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram36_right 0 0 0 7 (196818223443755) false).map Grid.toRows)
def box23973_14_gram46_left : Option (Grid 12) := box23973_14_gram46_leftRows.map Grid.ofRows
theorem box23973_14_gram46_left_eq : splitChild? row23973Orientation.signs box23973_14_gram36_right 0 0 0 7 (196818223443755) false = box23973_14_gram46_left := by decide +kernel

def box23973_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23973Orientation.signs box23973_14_gram36_right 0 0 0 7 (196818223443755) true).map Grid.toRows)
def box23973_14_gram46_right : Option (Grid 12) := box23973_14_gram46_rightRows.map Grid.ofRows
theorem box23973_14_gram46_right_eq : splitChild? row23973Orientation.signs box23973_14_gram36_right 0 0 0 7 (196818223443755) true = box23973_14_gram46_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
