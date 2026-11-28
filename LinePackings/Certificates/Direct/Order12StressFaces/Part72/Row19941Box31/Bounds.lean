module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19941 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box19941_31_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19941Pattern row19941Cuts (209514139695972, 209698857649439)))).map Grid.toRows)
def box19941_31_start : Option (Grid 12) := box19941_31_startRows.map Grid.ofRows
theorem box19941_31_start_eq : (some (angleStart row19941Pattern row19941Cuts (209514139695972, 209698857649439))) = box19941_31_start := by decide +kernel

def box19941_31_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_start.bind (run row19941Orientation.signs 19 0x2130321021533210215321303210215321303210215321303210215343713251753121303210))).map Grid.toRows)
def box19941_31_gram0_run0 : Option (Grid 12) := box19941_31_gram0_run0Rows.map Grid.ofRows
theorem box19941_31_gram0_run0_eq : (box19941_31_start.bind (run row19941Orientation.signs 19 0x2130321021533210215321303210215321303210215321303210215343713251753121303210)) = box19941_31_gram0_run0 := by decide +kernel

theorem box19941_31_gram0_run : box19941_31_start.bind (run row19941Orientation.signs 19 0x2130321021533210215321303210215321303210215321303210215343713251753121303210) = box19941_31_gram0_run0 :=
  box19941_31_gram0_run0_eq

def box19941_31_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram0_run0 0 0 1 11 (120062480888714) false).map Grid.toRows)
def box19941_31_gram0_left : Option (Grid 12) := box19941_31_gram0_leftRows.map Grid.ofRows
theorem box19941_31_gram0_left_eq : splitChild? row19941Orientation.signs box19941_31_gram0_run0 0 0 1 11 (120062480888714) false = box19941_31_gram0_left := by decide +kernel

def box19941_31_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram0_run0 0 0 1 11 (120062480888714) true).map Grid.toRows)
def box19941_31_gram0_right : Option (Grid 12) := box19941_31_gram0_rightRows.map Grid.ofRows
theorem box19941_31_gram0_right_eq : splitChild? row19941Orientation.signs box19941_31_gram0_run0 0 0 1 11 (120062480888714) true = box19941_31_gram0_right := by decide +kernel

def box19941_31_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632032102130321021532130321021536052213032102153502121303210215321303210215321303210))).map Grid.toRows)
def box19941_31_gram1_run0 : Option (Grid 12) := box19941_31_gram1_run0Rows.map Grid.ofRows
theorem box19941_31_gram1_run0_eq : (box19941_31_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632032102130321021532130321021536052213032102153502121303210215321303210215321303210)) = box19941_31_gram1_run0 := by decide +kernel

theorem box19941_31_gram1_run : box19941_31_gram0_left.bind (run row19941Orientation.signs 25 0x6120615360328230632032102130321021532130321021536052213032102153502121303210215321303210215321303210) = box19941_31_gram1_run0 :=
  box19941_31_gram1_run0_eq

def box19941_31_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_run0 0 0 3 11 (-120062480888715) false).map Grid.toRows)
def box19941_31_gram1_left : Option (Grid 12) := box19941_31_gram1_leftRows.map Grid.ofRows
theorem box19941_31_gram1_left_eq : splitChild? row19941Orientation.signs box19941_31_gram1_run0 0 0 3 11 (-120062480888715) false = box19941_31_gram1_left := by decide +kernel

def box19941_31_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_run0 0 0 3 11 (-120062480888715) true).map Grid.toRows)
def box19941_31_gram1_right : Option (Grid 12) := box19941_31_gram1_rightRows.map Grid.ofRows
theorem box19941_31_gram1_right_eq : splitChild? row19941Orientation.signs box19941_31_gram1_run0 0 0 3 11 (-120062480888715) true = box19941_31_gram1_right := by decide +kernel

theorem box19941_31_gram2_run : box19941_31_gram1_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram1_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram1_left

def box19941_31_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_left 0 0 4 11 (120062480888714) false).map Grid.toRows)
def box19941_31_gram2_left : Option (Grid 12) := box19941_31_gram2_leftRows.map Grid.ofRows
theorem box19941_31_gram2_left_eq : splitChild? row19941Orientation.signs box19941_31_gram1_left 0 0 4 11 (120062480888714) false = box19941_31_gram2_left := by decide +kernel

def box19941_31_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_left 0 0 4 11 (120062480888714) true).map Grid.toRows)
def box19941_31_gram2_right : Option (Grid 12) := box19941_31_gram2_rightRows.map Grid.ofRows
theorem box19941_31_gram2_right_eq : splitChild? row19941Orientation.signs box19941_31_gram1_left 0 0 4 11 (120062480888714) true = box19941_31_gram2_right := by decide +kernel

theorem box19941_31_gram3_run : box19941_31_gram2_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram2_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram2_left

def box19941_31_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram2_left 0 0 1 11 (75244292508352) false).map Grid.toRows)
def box19941_31_gram3_left : Option (Grid 12) := box19941_31_gram3_leftRows.map Grid.ofRows
theorem box19941_31_gram3_left_eq : splitChild? row19941Orientation.signs box19941_31_gram2_left 0 0 1 11 (75244292508352) false = box19941_31_gram3_left := by decide +kernel

def box19941_31_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram2_left 0 0 1 11 (75244292508352) true).map Grid.toRows)
def box19941_31_gram3_right : Option (Grid 12) := box19941_31_gram3_rightRows.map Grid.ofRows
theorem box19941_31_gram3_right_eq : splitChild? row19941Orientation.signs box19941_31_gram2_left 0 0 1 11 (75244292508352) true = box19941_31_gram3_right := by decide +kernel

theorem box19941_31_gram4_run : box19941_31_gram3_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram3_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram3_left

def box19941_31_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram3_left 0 0 3 11 (-164880669269077) false).map Grid.toRows)
def box19941_31_gram4_left : Option (Grid 12) := box19941_31_gram4_leftRows.map Grid.ofRows
theorem box19941_31_gram4_left_eq : splitChild? row19941Orientation.signs box19941_31_gram3_left 0 0 3 11 (-164880669269077) false = box19941_31_gram4_left := by decide +kernel

def box19941_31_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram3_left 0 0 3 11 (-164880669269077) true).map Grid.toRows)
def box19941_31_gram4_right : Option (Grid 12) := box19941_31_gram4_rightRows.map Grid.ofRows
theorem box19941_31_gram4_right_eq : splitChild? row19941Orientation.signs box19941_31_gram3_left 0 0 3 11 (-164880669269077) true = box19941_31_gram4_right := by decide +kernel

theorem box19941_31_gram6_run : box19941_31_gram4_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram4_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram4_right

def box19941_31_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram4_right 0 0 4 11 (75244292508352) false).map Grid.toRows)
def box19941_31_gram6_left : Option (Grid 12) := box19941_31_gram6_leftRows.map Grid.ofRows
theorem box19941_31_gram6_left_eq : splitChild? row19941Orientation.signs box19941_31_gram4_right 0 0 4 11 (75244292508352) false = box19941_31_gram6_left := by decide +kernel

def box19941_31_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram4_right 0 0 4 11 (75244292508352) true).map Grid.toRows)
def box19941_31_gram6_right : Option (Grid 12) := box19941_31_gram6_rightRows.map Grid.ofRows
theorem box19941_31_gram6_right_eq : splitChild? row19941Orientation.signs box19941_31_gram4_right 0 0 4 11 (75244292508352) true = box19941_31_gram6_right := by decide +kernel

theorem box19941_31_gram7_run : box19941_31_gram6_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram6_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram6_left

def box19941_31_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram6_left 0 0 1 11 (52835198318171) false).map Grid.toRows)
def box19941_31_gram7_left : Option (Grid 12) := box19941_31_gram7_leftRows.map Grid.ofRows
theorem box19941_31_gram7_left_eq : splitChild? row19941Orientation.signs box19941_31_gram6_left 0 0 1 11 (52835198318171) false = box19941_31_gram7_left := by decide +kernel

def box19941_31_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram6_left 0 0 1 11 (52835198318171) true).map Grid.toRows)
def box19941_31_gram7_right : Option (Grid 12) := box19941_31_gram7_rightRows.map Grid.ofRows
theorem box19941_31_gram7_right_eq : splitChild? row19941Orientation.signs box19941_31_gram6_left 0 0 1 11 (52835198318171) true = box19941_31_gram7_right := by decide +kernel

def box19941_31_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram7_left.bind (run row19941Orientation.signs 2 0xb052b251))).map Grid.toRows)
def box19941_31_gram8_run0 : Option (Grid 12) := box19941_31_gram8_run0Rows.map Grid.ofRows
theorem box19941_31_gram8_run0_eq : (box19941_31_gram7_left.bind (run row19941Orientation.signs 2 0xb052b251)) = box19941_31_gram8_run0 := by decide +kernel

theorem box19941_31_gram8_run : box19941_31_gram7_left.bind (run row19941Orientation.signs 2 0xb052b251) = box19941_31_gram8_run0 :=
  box19941_31_gram8_run0_eq

def box19941_31_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram8_run0 0 0 3 11 (-142471575078896) false).map Grid.toRows)
def box19941_31_gram8_left : Option (Grid 12) := box19941_31_gram8_leftRows.map Grid.ofRows
theorem box19941_31_gram8_left_eq : splitChild? row19941Orientation.signs box19941_31_gram8_run0 0 0 3 11 (-142471575078896) false = box19941_31_gram8_left := by decide +kernel

def box19941_31_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram8_run0 0 0 3 11 (-142471575078896) true).map Grid.toRows)
def box19941_31_gram8_right : Option (Grid 12) := box19941_31_gram8_rightRows.map Grid.ofRows
theorem box19941_31_gram8_right_eq : splitChild? row19941Orientation.signs box19941_31_gram8_run0 0 0 3 11 (-142471575078896) true = box19941_31_gram8_right := by decide +kernel

theorem box19941_31_gram16_run : box19941_31_gram8_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram8_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram8_right

def box19941_31_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram8_right 0 0 4 11 (52835198318171) false).map Grid.toRows)
def box19941_31_gram16_left : Option (Grid 12) := box19941_31_gram16_leftRows.map Grid.ofRows
theorem box19941_31_gram16_left_eq : splitChild? row19941Orientation.signs box19941_31_gram8_right 0 0 4 11 (52835198318171) false = box19941_31_gram16_left := by decide +kernel

def box19941_31_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram8_right 0 0 4 11 (52835198318171) true).map Grid.toRows)
def box19941_31_gram16_right : Option (Grid 12) := box19941_31_gram16_rightRows.map Grid.ofRows
theorem box19941_31_gram16_right_eq : splitChild? row19941Orientation.signs box19941_31_gram8_right 0 0 4 11 (52835198318171) true = box19941_31_gram16_right := by decide +kernel

theorem box19941_31_gram42_run : box19941_31_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram16_right

def box19941_31_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram16_right 0 0 1 11 (41630651223080) false).map Grid.toRows)
def box19941_31_gram42_left : Option (Grid 12) := box19941_31_gram42_leftRows.map Grid.ofRows
theorem box19941_31_gram42_left_eq : splitChild? row19941Orientation.signs box19941_31_gram16_right 0 0 1 11 (41630651223080) false = box19941_31_gram42_left := by decide +kernel

def box19941_31_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram16_right 0 0 1 11 (41630651223080) true).map Grid.toRows)
def box19941_31_gram42_right : Option (Grid 12) := box19941_31_gram42_rightRows.map Grid.ofRows
theorem box19941_31_gram42_right_eq : splitChild? row19941Orientation.signs box19941_31_gram16_right 0 0 1 11 (41630651223080) true = box19941_31_gram42_right := by decide +kernel

def box19941_31_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram42_left.bind (run row19941Orientation.signs 7 0x43b081b042b5b65240b1b731b031))).map Grid.toRows)
def box19941_31_gram43_run0 : Option (Grid 12) := box19941_31_gram43_run0Rows.map Grid.ofRows
theorem box19941_31_gram43_run0_eq : (box19941_31_gram42_left.bind (run row19941Orientation.signs 7 0x43b081b042b5b65240b1b731b031)) = box19941_31_gram43_run0 := by decide +kernel

theorem box19941_31_gram43_run : box19941_31_gram42_left.bind (run row19941Orientation.signs 7 0x43b081b042b5b65240b1b731b031) = box19941_31_gram43_run0 :=
  box19941_31_gram43_run0_eq

def box19941_31_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram43_run0 0 0 3 11 (-131267027983806) false).map Grid.toRows)
def box19941_31_gram43_left : Option (Grid 12) := box19941_31_gram43_leftRows.map Grid.ofRows
theorem box19941_31_gram43_left_eq : splitChild? row19941Orientation.signs box19941_31_gram43_run0 0 0 3 11 (-131267027983806) false = box19941_31_gram43_left := by decide +kernel

def box19941_31_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram43_run0 0 0 3 11 (-131267027983806) true).map Grid.toRows)
def box19941_31_gram43_right : Option (Grid 12) := box19941_31_gram43_rightRows.map Grid.ofRows
theorem box19941_31_gram43_right_eq : splitChild? row19941Orientation.signs box19941_31_gram43_run0 0 0 3 11 (-131267027983806) true = box19941_31_gram43_right := by decide +kernel

theorem box19941_31_gram71_run : box19941_31_gram7_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram7_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram7_right

def box19941_31_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram7_right 0 0 3 11 (-142471575078896) false).map Grid.toRows)
def box19941_31_gram71_left : Option (Grid 12) := box19941_31_gram71_leftRows.map Grid.ofRows
theorem box19941_31_gram71_left_eq : splitChild? row19941Orientation.signs box19941_31_gram7_right 0 0 3 11 (-142471575078896) false = box19941_31_gram71_left := by decide +kernel

def box19941_31_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram7_right 0 0 3 11 (-142471575078896) true).map Grid.toRows)
def box19941_31_gram71_right : Option (Grid 12) := box19941_31_gram71_rightRows.map Grid.ofRows
theorem box19941_31_gram71_right_eq : splitChild? row19941Orientation.signs box19941_31_gram7_right 0 0 3 11 (-142471575078896) true = box19941_31_gram71_right := by decide +kernel

theorem box19941_31_gram73_run : box19941_31_gram71_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram71_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram71_right

def box19941_31_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram71_right 0 0 4 11 (52835198318171) false).map Grid.toRows)
def box19941_31_gram73_left : Option (Grid 12) := box19941_31_gram73_leftRows.map Grid.ofRows
theorem box19941_31_gram73_left_eq : splitChild? row19941Orientation.signs box19941_31_gram71_right 0 0 4 11 (52835198318171) false = box19941_31_gram73_left := by decide +kernel

def box19941_31_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram71_right 0 0 4 11 (52835198318171) true).map Grid.toRows)
def box19941_31_gram73_right : Option (Grid 12) := box19941_31_gram73_rightRows.map Grid.ofRows
theorem box19941_31_gram73_right_eq : splitChild? row19941Orientation.signs box19941_31_gram71_right 0 0 4 11 (52835198318171) true = box19941_31_gram73_right := by decide +kernel

theorem box19941_31_gram74_run : box19941_31_gram73_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram73_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram73_left

def box19941_31_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram73_left 0 0 1 11 (64039745413261) false).map Grid.toRows)
def box19941_31_gram74_left : Option (Grid 12) := box19941_31_gram74_leftRows.map Grid.ofRows
theorem box19941_31_gram74_left_eq : splitChild? row19941Orientation.signs box19941_31_gram73_left 0 0 1 11 (64039745413261) false = box19941_31_gram74_left := by decide +kernel

def box19941_31_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram73_left 0 0 1 11 (64039745413261) true).map Grid.toRows)
def box19941_31_gram74_right : Option (Grid 12) := box19941_31_gram74_rightRows.map Grid.ofRows
theorem box19941_31_gram74_right_eq : splitChild? row19941Orientation.signs box19941_31_gram73_left 0 0 1 11 (64039745413261) true = box19941_31_gram74_right := by decide +kernel

theorem box19941_31_gram111_run : box19941_31_gram73_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram73_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram73_right

def box19941_31_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram73_right 0 0 1 11 (64039745413261) false).map Grid.toRows)
def box19941_31_gram111_left : Option (Grid 12) := box19941_31_gram111_leftRows.map Grid.ofRows
theorem box19941_31_gram111_left_eq : splitChild? row19941Orientation.signs box19941_31_gram73_right 0 0 1 11 (64039745413261) false = box19941_31_gram111_left := by decide +kernel

def box19941_31_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram73_right 0 0 1 11 (64039745413261) true).map Grid.toRows)
def box19941_31_gram111_right : Option (Grid 12) := box19941_31_gram111_rightRows.map Grid.ofRows
theorem box19941_31_gram111_right_eq : splitChild? row19941Orientation.signs box19941_31_gram73_right 0 0 1 11 (64039745413261) true = box19941_31_gram111_right := by decide +kernel

theorem box19941_31_gram211_run : box19941_31_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram1_right

def box19941_31_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_right 0 0 4 11 (120062480888714) false).map Grid.toRows)
def box19941_31_gram211_left : Option (Grid 12) := box19941_31_gram211_leftRows.map Grid.ofRows
theorem box19941_31_gram211_left_eq : splitChild? row19941Orientation.signs box19941_31_gram1_right 0 0 4 11 (120062480888714) false = box19941_31_gram211_left := by decide +kernel

def box19941_31_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram1_right 0 0 4 11 (120062480888714) true).map Grid.toRows)
def box19941_31_gram211_right : Option (Grid 12) := box19941_31_gram211_rightRows.map Grid.ofRows
theorem box19941_31_gram211_right_eq : splitChild? row19941Orientation.signs box19941_31_gram1_right 0 0 4 11 (120062480888714) true = box19941_31_gram211_right := by decide +kernel

theorem box19941_31_gram212_run : box19941_31_gram211_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram211_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram211_left

def box19941_31_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram211_left 0 0 3 11 (-75244292508353) false).map Grid.toRows)
def box19941_31_gram212_left : Option (Grid 12) := box19941_31_gram212_leftRows.map Grid.ofRows
theorem box19941_31_gram212_left_eq : splitChild? row19941Orientation.signs box19941_31_gram211_left 0 0 3 11 (-75244292508353) false = box19941_31_gram212_left := by decide +kernel

def box19941_31_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram211_left 0 0 3 11 (-75244292508353) true).map Grid.toRows)
def box19941_31_gram212_right : Option (Grid 12) := box19941_31_gram212_rightRows.map Grid.ofRows
theorem box19941_31_gram212_right_eq : splitChild? row19941Orientation.signs box19941_31_gram211_left 0 0 3 11 (-75244292508353) true = box19941_31_gram212_right := by decide +kernel

theorem box19941_31_gram213_run : box19941_31_gram212_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram212_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram212_left

def box19941_31_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram212_left 0 0 1 11 (75244292508352) false).map Grid.toRows)
def box19941_31_gram213_left : Option (Grid 12) := box19941_31_gram213_leftRows.map Grid.ofRows
theorem box19941_31_gram213_left_eq : splitChild? row19941Orientation.signs box19941_31_gram212_left 0 0 1 11 (75244292508352) false = box19941_31_gram213_left := by decide +kernel

def box19941_31_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram212_left 0 0 1 11 (75244292508352) true).map Grid.toRows)
def box19941_31_gram213_right : Option (Grid 12) := box19941_31_gram213_rightRows.map Grid.ofRows
theorem box19941_31_gram213_right_eq : splitChild? row19941Orientation.signs box19941_31_gram212_left 0 0 1 11 (75244292508352) true = box19941_31_gram213_right := by decide +kernel

theorem box19941_31_gram214_run : box19941_31_gram213_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram213_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram213_left

def box19941_31_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram213_left 0 0 4 11 (75244292508352) false).map Grid.toRows)
def box19941_31_gram214_left : Option (Grid 12) := box19941_31_gram214_leftRows.map Grid.ofRows
theorem box19941_31_gram214_left_eq : splitChild? row19941Orientation.signs box19941_31_gram213_left 0 0 4 11 (75244292508352) false = box19941_31_gram214_left := by decide +kernel

def box19941_31_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram213_left 0 0 4 11 (75244292508352) true).map Grid.toRows)
def box19941_31_gram214_right : Option (Grid 12) := box19941_31_gram214_rightRows.map Grid.ofRows
theorem box19941_31_gram214_right_eq : splitChild? row19941Orientation.signs box19941_31_gram213_left 0 0 4 11 (75244292508352) true = box19941_31_gram214_right := by decide +kernel

theorem box19941_31_gram295_run : box19941_31_gram213_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram213_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram213_right

def box19941_31_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram213_right 0 0 4 11 (75244292508352) false).map Grid.toRows)
def box19941_31_gram295_left : Option (Grid 12) := box19941_31_gram295_leftRows.map Grid.ofRows
theorem box19941_31_gram295_left_eq : splitChild? row19941Orientation.signs box19941_31_gram213_right 0 0 4 11 (75244292508352) false = box19941_31_gram295_left := by decide +kernel

def box19941_31_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram213_right 0 0 4 11 (75244292508352) true).map Grid.toRows)
def box19941_31_gram295_right : Option (Grid 12) := box19941_31_gram295_rightRows.map Grid.ofRows
theorem box19941_31_gram295_right_eq : splitChild? row19941Orientation.signs box19941_31_gram213_right 0 0 4 11 (75244292508352) true = box19941_31_gram295_right := by decide +kernel

theorem box19941_31_gram296_run : box19941_31_gram295_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram295_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram295_left

def box19941_31_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram295_left 0 0 1 11 (97653386698533) false).map Grid.toRows)
def box19941_31_gram296_left : Option (Grid 12) := box19941_31_gram296_leftRows.map Grid.ofRows
theorem box19941_31_gram296_left_eq : splitChild? row19941Orientation.signs box19941_31_gram295_left 0 0 1 11 (97653386698533) false = box19941_31_gram296_left := by decide +kernel

def box19941_31_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram295_left 0 0 1 11 (97653386698533) true).map Grid.toRows)
def box19941_31_gram296_right : Option (Grid 12) := box19941_31_gram296_rightRows.map Grid.ofRows
theorem box19941_31_gram296_right_eq : splitChild? row19941Orientation.signs box19941_31_gram295_left 0 0 1 11 (97653386698533) true = box19941_31_gram296_right := by decide +kernel

def box19941_31_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram296_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
def box19941_31_gram297_run0 : Option (Grid 12) := box19941_31_gram297_run0Rows.map Grid.ofRows
theorem box19941_31_gram297_run0_eq : (box19941_31_gram296_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_31_gram297_run0 := by decide +kernel

theorem box19941_31_gram297_run : box19941_31_gram296_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_31_gram297_run0 :=
  box19941_31_gram297_run0_eq

def box19941_31_gram297_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
def box19941_31_gram297_left : Option (Grid 12) := box19941_31_gram297_leftRows.map Grid.ofRows
theorem box19941_31_gram297_left_eq : splitChild? row19941Orientation.signs box19941_31_gram297_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram297_left := by decide +kernel

def box19941_31_gram297_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
def box19941_31_gram297_right : Option (Grid 12) := box19941_31_gram297_rightRows.map Grid.ofRows
theorem box19941_31_gram297_right_eq : splitChild? row19941Orientation.signs box19941_31_gram297_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram297_right := by decide +kernel

theorem box19941_31_gram298_run : box19941_31_gram297_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram297_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram297_left

def box19941_31_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_left 0 0 4 11 (52835198318171) false).map Grid.toRows)
def box19941_31_gram298_left : Option (Grid 12) := box19941_31_gram298_leftRows.map Grid.ofRows
theorem box19941_31_gram298_left_eq : splitChild? row19941Orientation.signs box19941_31_gram297_left 0 0 4 11 (52835198318171) false = box19941_31_gram298_left := by decide +kernel

def box19941_31_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram297_left 0 0 4 11 (52835198318171) true).map Grid.toRows)
def box19941_31_gram298_right : Option (Grid 12) := box19941_31_gram298_rightRows.map Grid.ofRows
theorem box19941_31_gram298_right_eq : splitChild? row19941Orientation.signs box19941_31_gram297_left 0 0 4 11 (52835198318171) true = box19941_31_gram298_right := by decide +kernel

theorem box19941_31_gram312_run : box19941_31_gram298_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram298_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram298_right

def box19941_31_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram298_right 0 0 1 11 (86448839603442) false).map Grid.toRows)
def box19941_31_gram312_left : Option (Grid 12) := box19941_31_gram312_leftRows.map Grid.ofRows
theorem box19941_31_gram312_left_eq : splitChild? row19941Orientation.signs box19941_31_gram298_right 0 0 1 11 (86448839603442) false = box19941_31_gram312_left := by decide +kernel

def box19941_31_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram298_right 0 0 1 11 (86448839603442) true).map Grid.toRows)
def box19941_31_gram312_right : Option (Grid 12) := box19941_31_gram312_rightRows.map Grid.ofRows
theorem box19941_31_gram312_right_eq : splitChild? row19941Orientation.signs box19941_31_gram298_right 0 0 1 11 (86448839603442) true = box19941_31_gram312_right := by decide +kernel

theorem box19941_31_gram313_run : box19941_31_gram312_left.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram312_left :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram312_left

def box19941_31_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram312_left 0 0 3 11 (-108857933793625) false).map Grid.toRows)
def box19941_31_gram313_left : Option (Grid 12) := box19941_31_gram313_leftRows.map Grid.ofRows
theorem box19941_31_gram313_left_eq : splitChild? row19941Orientation.signs box19941_31_gram312_left 0 0 3 11 (-108857933793625) false = box19941_31_gram313_left := by decide +kernel

def box19941_31_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram312_left 0 0 3 11 (-108857933793625) true).map Grid.toRows)
def box19941_31_gram313_right : Option (Grid 12) := box19941_31_gram313_rightRows.map Grid.ofRows
theorem box19941_31_gram313_right_eq : splitChild? row19941Orientation.signs box19941_31_gram312_left 0 0 3 11 (-108857933793625) true = box19941_31_gram313_right := by decide +kernel

def box19941_31_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram313_left.bind (run row19941Orientation.signs 16 0x6532632060526571612060526520605250b165718173b073708187b381b3b731))).map Grid.toRows)
def box19941_31_gram314_run0 : Option (Grid 12) := box19941_31_gram314_run0Rows.map Grid.ofRows
theorem box19941_31_gram314_run0_eq : (box19941_31_gram313_left.bind (run row19941Orientation.signs 16 0x6532632060526571612060526520605250b165718173b073708187b381b3b731)) = box19941_31_gram314_run0 := by decide +kernel

theorem box19941_31_gram314_run : box19941_31_gram313_left.bind (run row19941Orientation.signs 16 0x6532632060526571612060526520605250b165718173b073708187b381b3b731) = box19941_31_gram314_run0 :=
  box19941_31_gram314_run0_eq

def box19941_31_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram314_run0 0 0 4 11 (64039745413261) false).map Grid.toRows)
def box19941_31_gram314_left : Option (Grid 12) := box19941_31_gram314_leftRows.map Grid.ofRows
theorem box19941_31_gram314_left_eq : splitChild? row19941Orientation.signs box19941_31_gram314_run0 0 0 4 11 (64039745413261) false = box19941_31_gram314_left := by decide +kernel

def box19941_31_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram314_run0 0 0 4 11 (64039745413261) true).map Grid.toRows)
def box19941_31_gram314_right : Option (Grid 12) := box19941_31_gram314_rightRows.map Grid.ofRows
theorem box19941_31_gram314_right_eq : splitChild? row19941Orientation.signs box19941_31_gram314_run0 0 0 4 11 (64039745413261) true = box19941_31_gram314_right := by decide +kernel

def box19941_31_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram312_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b731))).map Grid.toRows)
def box19941_31_gram348_run0 : Option (Grid 12) := box19941_31_gram348_run0Rows.map Grid.ofRows
theorem box19941_31_gram348_run0_eq : (box19941_31_gram312_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b731)) = box19941_31_gram348_run0 := by decide +kernel

theorem box19941_31_gram348_run : box19941_31_gram312_right.bind (run row19941Orientation.signs 4 0xa2b5a5b4b251b731) = box19941_31_gram348_run0 :=
  box19941_31_gram348_run0_eq

def box19941_31_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram348_run0 0 0 3 11 (-108857933793625) false).map Grid.toRows)
def box19941_31_gram348_left : Option (Grid 12) := box19941_31_gram348_leftRows.map Grid.ofRows
theorem box19941_31_gram348_left_eq : splitChild? row19941Orientation.signs box19941_31_gram348_run0 0 0 3 11 (-108857933793625) false = box19941_31_gram348_left := by decide +kernel

def box19941_31_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram348_run0 0 0 3 11 (-108857933793625) true).map Grid.toRows)
def box19941_31_gram348_right : Option (Grid 12) := box19941_31_gram348_rightRows.map Grid.ofRows
theorem box19941_31_gram348_right_eq : splitChild? row19941Orientation.signs box19941_31_gram348_run0 0 0 3 11 (-108857933793625) true = box19941_31_gram348_right := by decide +kernel

theorem box19941_31_gram391_run : box19941_31_gram295_right.bind (run row19941Orientation.signs 0 0x0) = box19941_31_gram295_right :=
  run_from_zero row19941Orientation.signs 0 box19941_31_gram295_right

def box19941_31_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram295_right 0 0 1 11 (97653386698533) false).map Grid.toRows)
def box19941_31_gram391_left : Option (Grid 12) := box19941_31_gram391_leftRows.map Grid.ofRows
theorem box19941_31_gram391_left_eq : splitChild? row19941Orientation.signs box19941_31_gram295_right 0 0 1 11 (97653386698533) false = box19941_31_gram391_left := by decide +kernel

def box19941_31_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram295_right 0 0 1 11 (97653386698533) true).map Grid.toRows)
def box19941_31_gram391_right : Option (Grid 12) := box19941_31_gram391_rightRows.map Grid.ofRows
theorem box19941_31_gram391_right_eq : splitChild? row19941Orientation.signs box19941_31_gram295_right 0 0 1 11 (97653386698533) true = box19941_31_gram391_right := by decide +kernel

def box19941_31_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram391_left.bind (run row19941Orientation.signs 3 0xb652b251b051))).map Grid.toRows)
def box19941_31_gram392_run0 : Option (Grid 12) := box19941_31_gram392_run0Rows.map Grid.ofRows
theorem box19941_31_gram392_run0_eq : (box19941_31_gram391_left.bind (run row19941Orientation.signs 3 0xb652b251b051)) = box19941_31_gram392_run0 := by decide +kernel

theorem box19941_31_gram392_run : box19941_31_gram391_left.bind (run row19941Orientation.signs 3 0xb652b251b051) = box19941_31_gram392_run0 :=
  box19941_31_gram392_run0_eq

def box19941_31_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram392_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
def box19941_31_gram392_left : Option (Grid 12) := box19941_31_gram392_leftRows.map Grid.ofRows
theorem box19941_31_gram392_left_eq : splitChild? row19941Orientation.signs box19941_31_gram392_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram392_left := by decide +kernel

def box19941_31_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram392_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
def box19941_31_gram392_right : Option (Grid 12) := box19941_31_gram392_rightRows.map Grid.ofRows
theorem box19941_31_gram392_right_eq : splitChild? row19941Orientation.signs box19941_31_gram392_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram392_right := by decide +kernel

def box19941_31_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram391_right.bind (run row19941Orientation.signs 3 0x754154b1b251))).map Grid.toRows)
def box19941_31_gram429_run0 : Option (Grid 12) := box19941_31_gram429_run0Rows.map Grid.ofRows
theorem box19941_31_gram429_run0_eq : (box19941_31_gram391_right.bind (run row19941Orientation.signs 3 0x754154b1b251)) = box19941_31_gram429_run0 := by decide +kernel

theorem box19941_31_gram429_run : box19941_31_gram391_right.bind (run row19941Orientation.signs 3 0x754154b1b251) = box19941_31_gram429_run0 :=
  box19941_31_gram429_run0_eq

def box19941_31_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram429_run0 0 0 3 11 (-97653386698534) false).map Grid.toRows)
def box19941_31_gram429_left : Option (Grid 12) := box19941_31_gram429_leftRows.map Grid.ofRows
theorem box19941_31_gram429_left_eq : splitChild? row19941Orientation.signs box19941_31_gram429_run0 0 0 3 11 (-97653386698534) false = box19941_31_gram429_left := by decide +kernel

def box19941_31_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram429_run0 0 0 3 11 (-97653386698534) true).map Grid.toRows)
def box19941_31_gram429_right : Option (Grid 12) := box19941_31_gram429_rightRows.map Grid.ofRows
theorem box19941_31_gram429_right_eq : splitChild? row19941Orientation.signs box19941_31_gram429_run0 0 0 3 11 (-97653386698534) true = box19941_31_gram429_right := by decide +kernel

def box19941_31_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_31_gram0_right.bind (run row19941Orientation.signs 25 0x61203210605260326571502121302153321021532130321021532130632061203210215360526032b351b251502121303210))).map Grid.toRows)
def box19941_31_gram506_run0 : Option (Grid 12) := box19941_31_gram506_run0Rows.map Grid.ofRows
theorem box19941_31_gram506_run0_eq : (box19941_31_gram0_right.bind (run row19941Orientation.signs 25 0x61203210605260326571502121302153321021532130321021532130632061203210215360526032b351b251502121303210)) = box19941_31_gram506_run0 := by decide +kernel

theorem box19941_31_gram506_run : box19941_31_gram0_right.bind (run row19941Orientation.signs 25 0x61203210605260326571502121302153321021532130321021532130632061203210215360526032b351b251502121303210) = box19941_31_gram506_run0 :=
  box19941_31_gram506_run0_eq

def box19941_31_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_run0 0 0 4 11 (120062480888714) false).map Grid.toRows)
def box19941_31_gram506_left : Option (Grid 12) := box19941_31_gram506_leftRows.map Grid.ofRows
theorem box19941_31_gram506_left_eq : splitChild? row19941Orientation.signs box19941_31_gram506_run0 0 0 4 11 (120062480888714) false = box19941_31_gram506_left := by decide +kernel

def box19941_31_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_31_gram506_run0 0 0 4 11 (120062480888714) true).map Grid.toRows)
def box19941_31_gram506_right : Option (Grid 12) := box19941_31_gram506_rightRows.map Grid.ofRows
theorem box19941_31_gram506_right_eq : splitChild? row19941Orientation.signs box19941_31_gram506_run0 0 0 4 11 (120062480888714) true = box19941_31_gram506_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
