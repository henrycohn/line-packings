module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box23830_11_start : Option (Grid 12) := box23830_11_startRows.map Grid.ofRows
theorem box23830_11_start_eq : (some (angleStart row23830Pattern row23830Cuts (207851678114774, 208221114021707))) = box23830_11_start := by decide +kernel

def box23830_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343913251614021303210))).map Grid.toRows)
def box23830_11_gram0_run0 : Option (Grid 12) := box23830_11_gram0_run0Rows.map Grid.ofRows
theorem box23830_11_gram0_run0_eq : (box23830_11_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343913251614021303210)) = box23830_11_gram0_run0 := by decide +kernel

theorem box23830_11_gram0_run : box23830_11_start.bind (run row23830Orientation.signs 10 0x8051502121303210215343913251614021303210) = box23830_11_gram0_run0 :=
  box23830_11_gram0_run0_eq

def box23830_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram0_run0 0 0 1 11 (113624103092562) false).map Grid.toRows)
def box23830_11_gram0_left : Option (Grid 12) := box23830_11_gram0_leftRows.map Grid.ofRows
theorem box23830_11_gram0_left_eq : splitChild? row23830Orientation.signs box23830_11_gram0_run0 0 0 1 11 (113624103092562) false = box23830_11_gram0_left := by decide +kernel

def box23830_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram0_run0 0 0 1 11 (113624103092562) true).map Grid.toRows)
def box23830_11_gram0_right : Option (Grid 12) := box23830_11_gram0_rightRows.map Grid.ofRows
theorem box23830_11_gram0_right_eq : splitChild? row23830Orientation.signs box23830_11_gram0_run0 0 0 1 11 (113624103092562) true = box23830_11_gram0_right := by decide +kernel

def box23830_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_11_gram0_left.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215321303210))).map Grid.toRows)
def box23830_11_gram1_run0 : Option (Grid 12) := box23830_11_gram1_run0Rows.map Grid.ofRows
theorem box23830_11_gram1_run0_eq : (box23830_11_gram0_left.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215321303210)) = box23830_11_gram1_run0 := by decide +kernel

theorem box23830_11_gram1_run : box23830_11_gram0_left.bind (run row23830Orientation.signs 12 0x502121303210215321303210215321303210215321303210) = box23830_11_gram1_run0 :=
  box23830_11_gram1_run0_eq

def box23830_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram1_run0 0 0 1 11 (69560036748830) false).map Grid.toRows)
def box23830_11_gram1_left : Option (Grid 12) := box23830_11_gram1_leftRows.map Grid.ofRows
theorem box23830_11_gram1_left_eq : splitChild? row23830Orientation.signs box23830_11_gram1_run0 0 0 1 11 (69560036748830) false = box23830_11_gram1_left := by decide +kernel

def box23830_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram1_run0 0 0 1 11 (69560036748830) true).map Grid.toRows)
def box23830_11_gram1_right : Option (Grid 12) := box23830_11_gram1_rightRows.map Grid.ofRows
theorem box23830_11_gram1_right_eq : splitChild? row23830Orientation.signs box23830_11_gram1_run0 0 0 1 11 (69560036748830) true = box23830_11_gram1_right := by decide +kernel

theorem box23830_11_gram3_run : box23830_11_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram1_right

def box23830_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram1_right 0 0 0 5 (165254104200589) false).map Grid.toRows)
def box23830_11_gram3_left : Option (Grid 12) := box23830_11_gram3_leftRows.map Grid.ofRows
theorem box23830_11_gram3_left_eq : splitChild? row23830Orientation.signs box23830_11_gram1_right 0 0 0 5 (165254104200589) false = box23830_11_gram3_left := by decide +kernel

def box23830_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram1_right 0 0 0 5 (165254104200589) true).map Grid.toRows)
def box23830_11_gram3_right : Option (Grid 12) := box23830_11_gram3_rightRows.map Grid.ofRows
theorem box23830_11_gram3_right_eq : splitChild? row23830Orientation.signs box23830_11_gram1_right 0 0 0 5 (165254104200589) true = box23830_11_gram3_right := by decide +kernel

theorem box23830_11_gram5_run : box23830_11_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram3_right

def box23830_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram3_right 0 0 1 11 (91592069920696) false).map Grid.toRows)
def box23830_11_gram5_left : Option (Grid 12) := box23830_11_gram5_leftRows.map Grid.ofRows
theorem box23830_11_gram5_left_eq : splitChild? row23830Orientation.signs box23830_11_gram3_right 0 0 1 11 (91592069920696) false = box23830_11_gram5_left := by decide +kernel

def box23830_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram3_right 0 0 1 11 (91592069920696) true).map Grid.toRows)
def box23830_11_gram5_right : Option (Grid 12) := box23830_11_gram5_rightRows.map Grid.ofRows
theorem box23830_11_gram5_right_eq : splitChild? row23830Orientation.signs box23830_11_gram3_right 0 0 1 11 (91592069920696) true = box23830_11_gram5_right := by decide +kernel

theorem box23830_11_gram6_run : box23830_11_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram5_left

def box23830_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram5_left 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box23830_11_gram6_left : Option (Grid 12) := box23830_11_gram6_leftRows.map Grid.ofRows
theorem box23830_11_gram6_left_eq : splitChild? row23830Orientation.signs box23830_11_gram5_left 0 0 0 5 (186737609111148) false = box23830_11_gram6_left := by decide +kernel

def box23830_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram5_left 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box23830_11_gram6_right : Option (Grid 12) := box23830_11_gram6_rightRows.map Grid.ofRows
theorem box23830_11_gram6_right_eq : splitChild? row23830Orientation.signs box23830_11_gram5_left 0 0 0 5 (186737609111148) true = box23830_11_gram6_right := by decide +kernel

theorem box23830_11_gram35_run : box23830_11_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_11_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_11_gram5_right

def box23830_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram5_right 0 0 0 5 (186737609111148) false).map Grid.toRows)
def box23830_11_gram35_left : Option (Grid 12) := box23830_11_gram35_leftRows.map Grid.ofRows
theorem box23830_11_gram35_left_eq : splitChild? row23830Orientation.signs box23830_11_gram5_right 0 0 0 5 (186737609111148) false = box23830_11_gram35_left := by decide +kernel

def box23830_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_11_gram5_right 0 0 0 5 (186737609111148) true).map Grid.toRows)
def box23830_11_gram35_right : Option (Grid 12) := box23830_11_gram35_rightRows.map Grid.ofRows
theorem box23830_11_gram35_right_eq : splitChild? row23830Orientation.signs box23830_11_gram5_right 0 0 0 5 (186737609111148) true = box23830_11_gram35_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
