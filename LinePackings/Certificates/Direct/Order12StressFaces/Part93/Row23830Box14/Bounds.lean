module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
def box23830_14_start : Option (Grid 12) := box23830_14_startRows.map Grid.ofRows
theorem box23830_14_start_eq : (some (angleStart row23830Pattern row23830Cuts (208959985835573, 209329421742506))) = box23830_14_start := by decide +kernel

def box23830_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_start.bind (run row23830Orientation.signs 8 0x80515021213032102185619443902130))).map Grid.toRows)
def box23830_14_gram0_run0 : Option (Grid 12) := box23830_14_gram0_run0Rows.map Grid.ofRows
theorem box23830_14_gram0_run0_eq : (box23830_14_start.bind (run row23830Orientation.signs 8 0x80515021213032102185619443902130)) = box23830_14_gram0_run0 := by decide +kernel

theorem box23830_14_gram0_run : box23830_14_start.bind (run row23830Orientation.signs 8 0x80515021213032102185619443902130) = box23830_14_gram0_run0 :=
  box23830_14_gram0_run0_eq

def box23830_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram0_run0 0 0 1 11 (113890835932555) false).map Grid.toRows)
def box23830_14_gram0_left : Option (Grid 12) := box23830_14_gram0_leftRows.map Grid.ofRows
theorem box23830_14_gram0_left_eq : splitChild? row23830Orientation.signs box23830_14_gram0_run0 0 0 1 11 (113890835932555) false = box23830_14_gram0_left := by decide +kernel

def box23830_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram0_run0 0 0 1 11 (113890835932555) true).map Grid.toRows)
def box23830_14_gram0_right : Option (Grid 12) := box23830_14_gram0_rightRows.map Grid.ofRows
theorem box23830_14_gram0_right_eq : splitChild? row23830Orientation.signs box23830_14_gram0_run0 0 0 1 11 (113890835932555) true = box23830_14_gram0_right := by decide +kernel

def box23830_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram0_left.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23830_14_gram1_run0 : Option (Grid 12) := box23830_14_gram1_run0Rows.map Grid.ofRows
theorem box23830_14_gram1_run0_eq : (box23830_14_gram0_left.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210)) = box23830_14_gram1_run0 := by decide +kernel

theorem box23830_14_gram1_run : box23830_14_gram0_left.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210) = box23830_14_gram1_run0 :=
  box23830_14_gram1_run0_eq

def box23830_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram1_run0 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box23830_14_gram1_left : Option (Grid 12) := box23830_14_gram1_leftRows.map Grid.ofRows
theorem box23830_14_gram1_left_eq : splitChild? row23830Orientation.signs box23830_14_gram1_run0 0 0 0 5 (166362283954900) false = box23830_14_gram1_left := by decide +kernel

def box23830_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram1_run0 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box23830_14_gram1_right : Option (Grid 12) := box23830_14_gram1_rightRows.map Grid.ofRows
theorem box23830_14_gram1_right_eq : splitChild? row23830Orientation.signs box23830_14_gram1_run0 0 0 0 5 (166362283954900) true = box23830_14_gram1_right := by decide +kernel

theorem box23830_14_gram3_run : box23830_14_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram1_right

def box23830_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram1_right 0 0 1 11 (71334599095632) false).map Grid.toRows)
def box23830_14_gram3_left : Option (Grid 12) := box23830_14_gram3_leftRows.map Grid.ofRows
theorem box23830_14_gram3_left_eq : splitChild? row23830Orientation.signs box23830_14_gram1_right 0 0 1 11 (71334599095632) false = box23830_14_gram3_left := by decide +kernel

def box23830_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram1_right 0 0 1 11 (71334599095632) true).map Grid.toRows)
def box23830_14_gram3_right : Option (Grid 12) := box23830_14_gram3_rightRows.map Grid.ofRows
theorem box23830_14_gram3_right_eq : splitChild? row23830Orientation.signs box23830_14_gram1_right 0 0 1 11 (71334599095632) true = box23830_14_gram3_right := by decide +kernel

theorem box23830_14_gram5_run : box23830_14_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram3_right

def box23830_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram3_right 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box23830_14_gram5_left : Option (Grid 12) := box23830_14_gram5_leftRows.map Grid.ofRows
theorem box23830_14_gram5_left_eq : splitChild? row23830Orientation.signs box23830_14_gram3_right 0 0 0 5 (187845852848703) false = box23830_14_gram5_left := by decide +kernel

def box23830_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram3_right 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box23830_14_gram5_right : Option (Grid 12) := box23830_14_gram5_rightRows.map Grid.ofRows
theorem box23830_14_gram5_right_eq : splitChild? row23830Orientation.signs box23830_14_gram3_right 0 0 0 5 (187845852848703) true = box23830_14_gram5_right := by decide +kernel

theorem box23830_14_gram6_run : box23830_14_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram5_left

def box23830_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram5_left 0 0 1 11 (92612717514093) false).map Grid.toRows)
def box23830_14_gram6_left : Option (Grid 12) := box23830_14_gram6_leftRows.map Grid.ofRows
theorem box23830_14_gram6_left_eq : splitChild? row23830Orientation.signs box23830_14_gram5_left 0 0 1 11 (92612717514093) false = box23830_14_gram6_left := by decide +kernel

def box23830_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram5_left 0 0 1 11 (92612717514093) true).map Grid.toRows)
def box23830_14_gram6_right : Option (Grid 12) := box23830_14_gram6_rightRows.map Grid.ofRows
theorem box23830_14_gram6_right_eq : splitChild? row23830Orientation.signs box23830_14_gram5_left 0 0 1 11 (92612717514093) true = box23830_14_gram6_right := by decide +kernel

theorem box23830_14_gram49_run : box23830_14_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram5_right

def box23830_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram5_right 0 0 1 11 (92612717514093) false).map Grid.toRows)
def box23830_14_gram49_left : Option (Grid 12) := box23830_14_gram49_leftRows.map Grid.ofRows
theorem box23830_14_gram49_left_eq : splitChild? row23830Orientation.signs box23830_14_gram5_right 0 0 1 11 (92612717514093) false = box23830_14_gram49_left := by decide +kernel

def box23830_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram5_right 0 0 1 11 (92612717514093) true).map Grid.toRows)
def box23830_14_gram49_right : Option (Grid 12) := box23830_14_gram49_rightRows.map Grid.ofRows
theorem box23830_14_gram49_right_eq : splitChild? row23830Orientation.signs box23830_14_gram5_right 0 0 1 11 (92612717514093) true = box23830_14_gram49_right := by decide +kernel

theorem box23830_14_gram50_run : box23830_14_gram49_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram49_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram49_left

def box23830_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram49_left 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box23830_14_gram50_left : Option (Grid 12) := box23830_14_gram50_leftRows.map Grid.ofRows
theorem box23830_14_gram50_left_eq : splitChild? row23830Orientation.signs box23830_14_gram49_left 0 0 0 5 (198587637295604) false = box23830_14_gram50_left := by decide +kernel

def box23830_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram49_left 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box23830_14_gram50_right : Option (Grid 12) := box23830_14_gram50_rightRows.map Grid.ofRows
theorem box23830_14_gram50_right_eq : splitChild? row23830Orientation.signs box23830_14_gram49_left 0 0 0 5 (198587637295604) true = box23830_14_gram50_right := by decide +kernel

theorem box23830_14_gram62_run : box23830_14_gram50_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram50_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram50_right

def box23830_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram50_right 0 0 1 11 (81973658304862) false).map Grid.toRows)
def box23830_14_gram62_left : Option (Grid 12) := box23830_14_gram62_leftRows.map Grid.ofRows
theorem box23830_14_gram62_left_eq : splitChild? row23830Orientation.signs box23830_14_gram50_right 0 0 1 11 (81973658304862) false = box23830_14_gram62_left := by decide +kernel

def box23830_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram50_right 0 0 1 11 (81973658304862) true).map Grid.toRows)
def box23830_14_gram62_right : Option (Grid 12) := box23830_14_gram62_rightRows.map Grid.ofRows
theorem box23830_14_gram62_right_eq : splitChild? row23830Orientation.signs box23830_14_gram50_right 0 0 1 11 (81973658304862) true = box23830_14_gram62_right := by decide +kernel

theorem box23830_14_gram77_run : box23830_14_gram49_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram49_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram49_right

def box23830_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram49_right 0 0 0 5 (198587637295604) false).map Grid.toRows)
def box23830_14_gram77_left : Option (Grid 12) := box23830_14_gram77_leftRows.map Grid.ofRows
theorem box23830_14_gram77_left_eq : splitChild? row23830Orientation.signs box23830_14_gram49_right 0 0 0 5 (198587637295604) false = box23830_14_gram77_left := by decide +kernel

def box23830_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram49_right 0 0 0 5 (198587637295604) true).map Grid.toRows)
def box23830_14_gram77_right : Option (Grid 12) := box23830_14_gram77_rightRows.map Grid.ofRows
theorem box23830_14_gram77_right_eq : splitChild? row23830Orientation.signs box23830_14_gram49_right 0 0 0 5 (198587637295604) true = box23830_14_gram77_right := by decide +kernel

def box23830_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_14_gram0_right.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23830_14_gram108_run0 : Option (Grid 12) := box23830_14_gram108_run0Rows.map Grid.ofRows
theorem box23830_14_gram108_run0_eq : (box23830_14_gram0_right.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210)) = box23830_14_gram108_run0 := by decide +kernel

theorem box23830_14_gram108_run : box23830_14_gram0_right.bind (run row23830Orientation.signs 9 0x502121303210215321303210215321303210) = box23830_14_gram108_run0 :=
  box23830_14_gram108_run0_eq

def box23830_14_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram108_run0 0 0 0 5 (166362283954900) false).map Grid.toRows)
def box23830_14_gram108_left : Option (Grid 12) := box23830_14_gram108_leftRows.map Grid.ofRows
theorem box23830_14_gram108_left_eq : splitChild? row23830Orientation.signs box23830_14_gram108_run0 0 0 0 5 (166362283954900) false = box23830_14_gram108_left := by decide +kernel

def box23830_14_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram108_run0 0 0 0 5 (166362283954900) true).map Grid.toRows)
def box23830_14_gram108_right : Option (Grid 12) := box23830_14_gram108_rightRows.map Grid.ofRows
theorem box23830_14_gram108_right_eq : splitChild? row23830Orientation.signs box23830_14_gram108_run0 0 0 0 5 (166362283954900) true = box23830_14_gram108_right := by decide +kernel

theorem box23830_14_gram110_run : box23830_14_gram108_right.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram108_right :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram108_right

def box23830_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram108_right 0 0 1 11 (156447072769477) false).map Grid.toRows)
def box23830_14_gram110_left : Option (Grid 12) := box23830_14_gram110_leftRows.map Grid.ofRows
theorem box23830_14_gram110_left_eq : splitChild? row23830Orientation.signs box23830_14_gram108_right 0 0 1 11 (156447072769477) false = box23830_14_gram110_left := by decide +kernel

def box23830_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram108_right 0 0 1 11 (156447072769477) true).map Grid.toRows)
def box23830_14_gram110_right : Option (Grid 12) := box23830_14_gram110_rightRows.map Grid.ofRows
theorem box23830_14_gram110_right_eq : splitChild? row23830Orientation.signs box23830_14_gram108_right 0 0 1 11 (156447072769477) true = box23830_14_gram110_right := by decide +kernel

theorem box23830_14_gram111_run : box23830_14_gram110_left.bind (run row23830Orientation.signs 0 0x0) = box23830_14_gram110_left :=
  run_from_zero row23830Orientation.signs 0 box23830_14_gram110_left

def box23830_14_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram110_left 0 0 0 5 (187845852848703) false).map Grid.toRows)
def box23830_14_gram111_left : Option (Grid 12) := box23830_14_gram111_leftRows.map Grid.ofRows
theorem box23830_14_gram111_left_eq : splitChild? row23830Orientation.signs box23830_14_gram110_left 0 0 0 5 (187845852848703) false = box23830_14_gram111_left := by decide +kernel

def box23830_14_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_14_gram110_left 0 0 0 5 (187845852848703) true).map Grid.toRows)
def box23830_14_gram111_right : Option (Grid 12) := box23830_14_gram111_rightRows.map Grid.ofRows
theorem box23830_14_gram111_right_eq : splitChild? row23830Orientation.signs box23830_14_gram110_left 0 0 0 5 (187845852848703) true = box23830_14_gram111_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
