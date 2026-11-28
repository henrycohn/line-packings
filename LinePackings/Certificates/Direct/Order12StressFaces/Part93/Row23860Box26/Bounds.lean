module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_26_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (208590549928640, 208775267882106)))).map Grid.toRows)
def box23860_26_start : Option (Grid 12) := box23860_26_startRows.map Grid.ofRows
theorem box23860_26_start_eq : (some (angleStart row23860Pattern row23860Cuts (208590549928640, 208775267882106))) = box23860_26_start := by decide +kernel

def box23860_26_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_start.bind (run row23860Orientation.signs 1 0x2153))).map Grid.toRows)
def box23860_26_gram0_run0 : Option (Grid 12) := box23860_26_gram0_run0Rows.map Grid.ofRows
theorem box23860_26_gram0_run0_eq : (box23860_26_start.bind (run row23860Orientation.signs 1 0x2153)) = box23860_26_gram0_run0 := by decide +kernel

theorem box23860_26_gram0_run : box23860_26_start.bind (run row23860Orientation.signs 1 0x2153) = box23860_26_gram0_run0 :=
  box23860_26_gram0_run0_eq

def box23860_26_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram0_run0 0 0 1 11 (114807360890113) false).map Grid.toRows)
def box23860_26_gram0_left : Option (Grid 12) := box23860_26_gram0_leftRows.map Grid.ofRows
theorem box23860_26_gram0_left_eq : splitChild? row23860Orientation.signs box23860_26_gram0_run0 0 0 1 11 (114807360890113) false = box23860_26_gram0_left := by decide +kernel

def box23860_26_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram0_run0 0 0 1 11 (114807360890113) true).map Grid.toRows)
def box23860_26_gram0_right : Option (Grid 12) := box23860_26_gram0_rightRows.map Grid.ofRows
theorem box23860_26_gram0_right_eq : splitChild? row23860Orientation.signs box23860_26_gram0_run0 0 0 1 11 (114807360890113) true = box23860_26_gram0_right := by decide +kernel

def box23860_26_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_26_gram1_run0 : Option (Grid 12) := box23860_26_gram1_run0Rows.map Grid.ofRows
theorem box23860_26_gram1_run0_eq : (box23860_26_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23860_26_gram1_run0 := by decide +kernel

theorem box23860_26_gram1_run : box23860_26_gram0_left.bind (run row23860Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23860_26_gram1_run0 :=
  box23860_26_gram1_run0_eq

def box23860_26_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram1_run0 0 0 1 11 (71244826496220) false).map Grid.toRows)
def box23860_26_gram1_left : Option (Grid 12) := box23860_26_gram1_leftRows.map Grid.ofRows
theorem box23860_26_gram1_left_eq : splitChild? row23860Orientation.signs box23860_26_gram1_run0 0 0 1 11 (71244826496220) false = box23860_26_gram1_left := by decide +kernel

def box23860_26_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram1_run0 0 0 1 11 (71244826496220) true).map Grid.toRows)
def box23860_26_gram1_right : Option (Grid 12) := box23860_26_gram1_rightRows.map Grid.ofRows
theorem box23860_26_gram1_right_eq : splitChild? row23860Orientation.signs box23860_26_gram1_run0 0 0 1 11 (71244826496220) true = box23860_26_gram1_right := by decide +kernel

theorem box23860_26_gram3_run : box23860_26_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram1_right

def box23860_26_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram1_right 0 0 0 5 (167881222911051) false).map Grid.toRows)
def box23860_26_gram3_left : Option (Grid 12) := box23860_26_gram3_leftRows.map Grid.ofRows
theorem box23860_26_gram3_left_eq : splitChild? row23860Orientation.signs box23860_26_gram1_right 0 0 0 5 (167881222911051) false = box23860_26_gram3_left := by decide +kernel

def box23860_26_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram1_right 0 0 0 5 (167881222911051) true).map Grid.toRows)
def box23860_26_gram3_right : Option (Grid 12) := box23860_26_gram3_rightRows.map Grid.ofRows
theorem box23860_26_gram3_right_eq : splitChild? row23860Orientation.signs box23860_26_gram1_right 0 0 0 5 (167881222911051) true = box23860_26_gram3_right := by decide +kernel

theorem box23860_26_gram5_run : box23860_26_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram3_right

def box23860_26_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram3_right 0 0 1 11 (93026093693166) false).map Grid.toRows)
def box23860_26_gram5_left : Option (Grid 12) := box23860_26_gram5_leftRows.map Grid.ofRows
theorem box23860_26_gram5_left_eq : splitChild? row23860Orientation.signs box23860_26_gram3_right 0 0 1 11 (93026093693166) false = box23860_26_gram5_left := by decide +kernel

def box23860_26_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram3_right 0 0 1 11 (93026093693166) true).map Grid.toRows)
def box23860_26_gram5_right : Option (Grid 12) := box23860_26_gram5_rightRows.map Grid.ofRows
theorem box23860_26_gram5_right_eq : splitChild? row23860Orientation.signs box23860_26_gram3_right 0 0 1 11 (93026093693166) true = box23860_26_gram5_right := by decide +kernel

def box23860_26_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_26_gram6_run0 : Option (Grid 12) := box23860_26_gram6_run0Rows.map Grid.ofRows
theorem box23860_26_gram6_run0_eq : (box23860_26_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_26_gram6_run0 := by decide +kernel

theorem box23860_26_gram6_run : box23860_26_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_26_gram6_run0 :=
  box23860_26_gram6_run0_eq

def box23860_26_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram6_run0 0 0 0 5 (188328245396578) false).map Grid.toRows)
def box23860_26_gram6_left : Option (Grid 12) := box23860_26_gram6_leftRows.map Grid.ofRows
theorem box23860_26_gram6_left_eq : splitChild? row23860Orientation.signs box23860_26_gram6_run0 0 0 0 5 (188328245396578) false = box23860_26_gram6_left := by decide +kernel

def box23860_26_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram6_run0 0 0 0 5 (188328245396578) true).map Grid.toRows)
def box23860_26_gram6_right : Option (Grid 12) := box23860_26_gram6_rightRows.map Grid.ofRows
theorem box23860_26_gram6_right_eq : splitChild? row23860Orientation.signs box23860_26_gram6_run0 0 0 0 5 (188328245396578) true = box23860_26_gram6_right := by decide +kernel

def box23860_26_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram6_left.bind (run row23860Orientation.signs 8 0xb720b251213032107385b05121505310))).map Grid.toRows)
def box23860_26_gram7_run0 : Option (Grid 12) := box23860_26_gram7_run0Rows.map Grid.ofRows
theorem box23860_26_gram7_run0_eq : (box23860_26_gram6_left.bind (run row23860Orientation.signs 8 0xb720b251213032107385b05121505310)) = box23860_26_gram7_run0 := by decide +kernel

theorem box23860_26_gram7_run : box23860_26_gram6_left.bind (run row23860Orientation.signs 8 0xb720b251213032107385b05121505310) = box23860_26_gram7_run0 :=
  box23860_26_gram7_run0_eq

def box23860_26_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram7_run0 0 0 1 11 (82135460094693) false).map Grid.toRows)
def box23860_26_gram7_left : Option (Grid 12) := box23860_26_gram7_leftRows.map Grid.ofRows
theorem box23860_26_gram7_left_eq : splitChild? row23860Orientation.signs box23860_26_gram7_run0 0 0 1 11 (82135460094693) false = box23860_26_gram7_left := by decide +kernel

def box23860_26_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram7_run0 0 0 1 11 (82135460094693) true).map Grid.toRows)
def box23860_26_gram7_right : Option (Grid 12) := box23860_26_gram7_rightRows.map Grid.ofRows
theorem box23860_26_gram7_right_eq : splitChild? row23860Orientation.signs box23860_26_gram7_run0 0 0 1 11 (82135460094693) true = box23860_26_gram7_right := by decide +kernel

def box23860_26_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram7_left.bind (run row23860Orientation.signs 10 0x6052703265404051321061b5425354b121303210))).map Grid.toRows)
def box23860_26_gram8_run0 : Option (Grid 12) := box23860_26_gram8_run0Rows.map Grid.ofRows
theorem box23860_26_gram8_run0_eq : (box23860_26_gram7_left.bind (run row23860Orientation.signs 10 0x6052703265404051321061b5425354b121303210)) = box23860_26_gram8_run0 := by decide +kernel

theorem box23860_26_gram8_run : box23860_26_gram7_left.bind (run row23860Orientation.signs 10 0x6052703265404051321061b5425354b121303210) = box23860_26_gram8_run0 :=
  box23860_26_gram8_run0_eq

def box23860_26_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram8_run0 0 0 0 5 (178104734153814) false).map Grid.toRows)
def box23860_26_gram8_left : Option (Grid 12) := box23860_26_gram8_leftRows.map Grid.ofRows
theorem box23860_26_gram8_left_eq : splitChild? row23860Orientation.signs box23860_26_gram8_run0 0 0 0 5 (178104734153814) false = box23860_26_gram8_left := by decide +kernel

def box23860_26_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram8_run0 0 0 0 5 (178104734153814) true).map Grid.toRows)
def box23860_26_gram8_right : Option (Grid 12) := box23860_26_gram8_rightRows.map Grid.ofRows
theorem box23860_26_gram8_right_eq : splitChild? row23860Orientation.signs box23860_26_gram8_run0 0 0 0 5 (178104734153814) true = box23860_26_gram8_right := by decide +kernel

def box23860_26_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051))).map Grid.toRows)
def box23860_26_gram27_run0 : Option (Grid 12) := box23860_26_gram27_run0Rows.map Grid.ofRows
theorem box23860_26_gram27_run0_eq : (box23860_26_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051)) = box23860_26_gram27_run0 := by decide +kernel

theorem box23860_26_gram27_run : box23860_26_gram7_right.bind (run row23860Orientation.signs 5 0x6052654161b061b5b051) = box23860_26_gram27_run0 :=
  box23860_26_gram27_run0_eq

def box23860_26_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram27_run0 0 0 0 5 (178104734153814) false).map Grid.toRows)
def box23860_26_gram27_left : Option (Grid 12) := box23860_26_gram27_leftRows.map Grid.ofRows
theorem box23860_26_gram27_left_eq : splitChild? row23860Orientation.signs box23860_26_gram27_run0 0 0 0 5 (178104734153814) false = box23860_26_gram27_left := by decide +kernel

def box23860_26_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram27_run0 0 0 0 5 (178104734153814) true).map Grid.toRows)
def box23860_26_gram27_right : Option (Grid 12) := box23860_26_gram27_rightRows.map Grid.ofRows
theorem box23860_26_gram27_right_eq : splitChild? row23860Orientation.signs box23860_26_gram27_run0 0 0 0 5 (178104734153814) true = box23860_26_gram27_right := by decide +kernel

theorem box23860_26_gram48_run : box23860_26_gram6_right.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram6_right :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram6_right

def box23860_26_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram6_right 0 0 1 11 (82135460094693) false).map Grid.toRows)
def box23860_26_gram48_left : Option (Grid 12) := box23860_26_gram48_leftRows.map Grid.ofRows
theorem box23860_26_gram48_left_eq : splitChild? row23860Orientation.signs box23860_26_gram6_right 0 0 1 11 (82135460094693) false = box23860_26_gram48_left := by decide +kernel

def box23860_26_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram6_right 0 0 1 11 (82135460094693) true).map Grid.toRows)
def box23860_26_gram48_right : Option (Grid 12) := box23860_26_gram48_rightRows.map Grid.ofRows
theorem box23860_26_gram48_right_eq : splitChild? row23860Orientation.signs box23860_26_gram6_right 0 0 1 11 (82135460094693) true = box23860_26_gram48_right := by decide +kernel

def box23860_26_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram48_left.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_26_gram49_run0 : Option (Grid 12) := box23860_26_gram49_run0Rows.map Grid.ofRows
theorem box23860_26_gram49_run0_eq : (box23860_26_gram48_left.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_26_gram49_run0 := by decide +kernel

theorem box23860_26_gram49_run : box23860_26_gram48_left.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_26_gram49_run0 :=
  box23860_26_gram49_run0_eq

def box23860_26_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram49_run0 0 0 0 5 (198551756639342) false).map Grid.toRows)
def box23860_26_gram49_left : Option (Grid 12) := box23860_26_gram49_leftRows.map Grid.ofRows
theorem box23860_26_gram49_left_eq : splitChild? row23860Orientation.signs box23860_26_gram49_run0 0 0 0 5 (198551756639342) false = box23860_26_gram49_left := by decide +kernel

def box23860_26_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram49_run0 0 0 0 5 (198551756639342) true).map Grid.toRows)
def box23860_26_gram49_right : Option (Grid 12) := box23860_26_gram49_rightRows.map Grid.ofRows
theorem box23860_26_gram49_right_eq : splitChild? row23860Orientation.signs box23860_26_gram49_run0 0 0 0 5 (198551756639342) true = box23860_26_gram49_right := by decide +kernel

theorem box23860_26_gram68_run : box23860_26_gram48_right.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram48_right :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram48_right

def box23860_26_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram48_right 0 0 0 5 (198551756639342) false).map Grid.toRows)
def box23860_26_gram68_left : Option (Grid 12) := box23860_26_gram68_leftRows.map Grid.ofRows
theorem box23860_26_gram68_left_eq : splitChild? row23860Orientation.signs box23860_26_gram48_right 0 0 0 5 (198551756639342) false = box23860_26_gram68_left := by decide +kernel

def box23860_26_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram48_right 0 0 0 5 (198551756639342) true).map Grid.toRows)
def box23860_26_gram68_right : Option (Grid 12) := box23860_26_gram68_rightRows.map Grid.ofRows
theorem box23860_26_gram68_right_eq : splitChild? row23860Orientation.signs box23860_26_gram48_right 0 0 0 5 (198551756639342) true = box23860_26_gram68_right := by decide +kernel

def box23860_26_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram68_left.bind (run row23860Orientation.signs 6 0xa54161b5a143435195305310))).map Grid.toRows)
def box23860_26_gram69_run0 : Option (Grid 12) := box23860_26_gram69_run0Rows.map Grid.ofRows
theorem box23860_26_gram69_run0_eq : (box23860_26_gram68_left.bind (run row23860Orientation.signs 6 0xa54161b5a143435195305310)) = box23860_26_gram69_run0 := by decide +kernel

theorem box23860_26_gram69_run : box23860_26_gram68_left.bind (run row23860Orientation.signs 6 0xa54161b5a143435195305310) = box23860_26_gram69_run0 :=
  box23860_26_gram69_run0_eq

def box23860_26_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram69_run0 0 0 1 11 (87580776893929) false).map Grid.toRows)
def box23860_26_gram69_left : Option (Grid 12) := box23860_26_gram69_leftRows.map Grid.ofRows
theorem box23860_26_gram69_left_eq : splitChild? row23860Orientation.signs box23860_26_gram69_run0 0 0 1 11 (87580776893929) false = box23860_26_gram69_left := by decide +kernel

def box23860_26_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram69_run0 0 0 1 11 (87580776893929) true).map Grid.toRows)
def box23860_26_gram69_right : Option (Grid 12) := box23860_26_gram69_rightRows.map Grid.ofRows
theorem box23860_26_gram69_right_eq : splitChild? row23860Orientation.signs box23860_26_gram69_run0 0 0 1 11 (87580776893929) true = box23860_26_gram69_right := by decide +kernel

def box23860_26_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram68_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_26_gram84_run0 : Option (Grid 12) := box23860_26_gram84_run0Rows.map Grid.ofRows
theorem box23860_26_gram84_run0_eq : (box23860_26_gram68_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_26_gram84_run0 := by decide +kernel

theorem box23860_26_gram84_run : box23860_26_gram68_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_26_gram84_run0 :=
  box23860_26_gram84_run0_eq

def box23860_26_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram84_run0 0 0 1 11 (87580776893929) false).map Grid.toRows)
def box23860_26_gram84_left : Option (Grid 12) := box23860_26_gram84_leftRows.map Grid.ofRows
theorem box23860_26_gram84_left_eq : splitChild? row23860Orientation.signs box23860_26_gram84_run0 0 0 1 11 (87580776893929) false = box23860_26_gram84_left := by decide +kernel

def box23860_26_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram84_run0 0 0 1 11 (87580776893929) true).map Grid.toRows)
def box23860_26_gram84_right : Option (Grid 12) := box23860_26_gram84_rightRows.map Grid.ofRows
theorem box23860_26_gram84_right_eq : splitChild? row23860Orientation.signs box23860_26_gram84_run0 0 0 1 11 (87580776893929) true = box23860_26_gram84_right := by decide +kernel

def box23860_26_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_26_gram95_run0 : Option (Grid 12) := box23860_26_gram95_run0Rows.map Grid.ofRows
theorem box23860_26_gram95_run0_eq : (box23860_26_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_26_gram95_run0 := by decide +kernel

theorem box23860_26_gram95_run : box23860_26_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_26_gram95_run0 :=
  box23860_26_gram95_run0_eq

def box23860_26_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram95_run0 0 0 0 5 (188328245396578) false).map Grid.toRows)
def box23860_26_gram95_left : Option (Grid 12) := box23860_26_gram95_leftRows.map Grid.ofRows
theorem box23860_26_gram95_left_eq : splitChild? row23860Orientation.signs box23860_26_gram95_run0 0 0 0 5 (188328245396578) false = box23860_26_gram95_left := by decide +kernel

def box23860_26_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram95_run0 0 0 0 5 (188328245396578) true).map Grid.toRows)
def box23860_26_gram95_right : Option (Grid 12) := box23860_26_gram95_rightRows.map Grid.ofRows
theorem box23860_26_gram95_right_eq : splitChild? row23860Orientation.signs box23860_26_gram95_run0 0 0 0 5 (188328245396578) true = box23860_26_gram95_right := by decide +kernel

def box23860_26_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram95_left.bind (run row23860Orientation.signs 10 0x21306510321043b061b061b57385b05121505310))).map Grid.toRows)
def box23860_26_gram96_run0 : Option (Grid 12) := box23860_26_gram96_run0Rows.map Grid.ofRows
theorem box23860_26_gram96_run0_eq : (box23860_26_gram95_left.bind (run row23860Orientation.signs 10 0x21306510321043b061b061b57385b05121505310)) = box23860_26_gram96_run0 := by decide +kernel

theorem box23860_26_gram96_run : box23860_26_gram95_left.bind (run row23860Orientation.signs 10 0x21306510321043b061b061b57385b05121505310) = box23860_26_gram96_run0 :=
  box23860_26_gram96_run0_eq

def box23860_26_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram96_run0 0 0 1 11 (103916727291639) false).map Grid.toRows)
def box23860_26_gram96_left : Option (Grid 12) := box23860_26_gram96_leftRows.map Grid.ofRows
theorem box23860_26_gram96_left_eq : splitChild? row23860Orientation.signs box23860_26_gram96_run0 0 0 1 11 (103916727291639) false = box23860_26_gram96_left := by decide +kernel

def box23860_26_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram96_run0 0 0 1 11 (103916727291639) true).map Grid.toRows)
def box23860_26_gram96_right : Option (Grid 12) := box23860_26_gram96_rightRows.map Grid.ofRows
theorem box23860_26_gram96_right_eq : splitChild? row23860Orientation.signs box23860_26_gram96_run0 0 0 1 11 (103916727291639) true = box23860_26_gram96_right := by decide +kernel

def box23860_26_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram96_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1))).map Grid.toRows)
def box23860_26_gram97_run0 : Option (Grid 12) := box23860_26_gram97_run0Rows.map Grid.ofRows
theorem box23860_26_gram97_run0_eq : (box23860_26_gram96_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1)) = box23860_26_gram97_run0 := by decide +kernel

theorem box23860_26_gram97_run : box23860_26_gram96_left.bind (run row23860Orientation.signs 4 0x4310405161b554b1) = box23860_26_gram97_run0 :=
  box23860_26_gram97_run0_eq

def box23860_26_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram97_run0 0 0 0 5 (178104734153814) false).map Grid.toRows)
def box23860_26_gram97_left : Option (Grid 12) := box23860_26_gram97_leftRows.map Grid.ofRows
theorem box23860_26_gram97_left_eq : splitChild? row23860Orientation.signs box23860_26_gram97_run0 0 0 0 5 (178104734153814) false = box23860_26_gram97_left := by decide +kernel

def box23860_26_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram97_run0 0 0 0 5 (178104734153814) true).map Grid.toRows)
def box23860_26_gram97_right : Option (Grid 12) := box23860_26_gram97_rightRows.map Grid.ofRows
theorem box23860_26_gram97_right_eq : splitChild? row23860Orientation.signs box23860_26_gram97_run0 0 0 0 5 (178104734153814) true = box23860_26_gram97_right := by decide +kernel

theorem box23860_26_gram121_run : box23860_26_gram95_right.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram95_right :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram95_right

def box23860_26_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram95_right 0 0 1 11 (103916727291639) false).map Grid.toRows)
def box23860_26_gram121_left : Option (Grid 12) := box23860_26_gram121_leftRows.map Grid.ofRows
theorem box23860_26_gram121_left_eq : splitChild? row23860Orientation.signs box23860_26_gram95_right 0 0 1 11 (103916727291639) false = box23860_26_gram121_left := by decide +kernel

def box23860_26_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram95_right 0 0 1 11 (103916727291639) true).map Grid.toRows)
def box23860_26_gram121_right : Option (Grid 12) := box23860_26_gram121_rightRows.map Grid.ofRows
theorem box23860_26_gram121_right_eq : splitChild? row23860Orientation.signs box23860_26_gram95_right 0 0 1 11 (103916727291639) true = box23860_26_gram121_right := by decide +kernel

def box23860_26_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram121_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
def box23860_26_gram122_run0 : Option (Grid 12) := box23860_26_gram122_run0Rows.map Grid.ofRows
theorem box23860_26_gram122_run0_eq : (box23860_26_gram121_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_26_gram122_run0 := by decide +kernel

theorem box23860_26_gram122_run : box23860_26_gram121_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_26_gram122_run0 :=
  box23860_26_gram122_run0_eq

def box23860_26_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram122_run0 0 0 0 5 (198551756639342) false).map Grid.toRows)
def box23860_26_gram122_left : Option (Grid 12) := box23860_26_gram122_leftRows.map Grid.ofRows
theorem box23860_26_gram122_left_eq : splitChild? row23860Orientation.signs box23860_26_gram122_run0 0 0 0 5 (198551756639342) false = box23860_26_gram122_left := by decide +kernel

def box23860_26_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram122_run0 0 0 0 5 (198551756639342) true).map Grid.toRows)
def box23860_26_gram122_right : Option (Grid 12) := box23860_26_gram122_rightRows.map Grid.ofRows
theorem box23860_26_gram122_right_eq : splitChild? row23860Orientation.signs box23860_26_gram122_run0 0 0 0 5 (198551756639342) true = box23860_26_gram122_right := by decide +kernel

def box23860_26_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram122_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310))).map Grid.toRows)
def box23860_26_gram123_run0 : Option (Grid 12) := box23860_26_gram123_run0Rows.map Grid.ofRows
theorem box23860_26_gram123_run0_eq : (box23860_26_gram122_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310)) = box23860_26_gram123_run0 := by decide +kernel

theorem box23860_26_gram123_run : box23860_26_gram122_left.bind (run row23860Orientation.signs 6 0xa541a1436052435165405310) = box23860_26_gram123_run0 :=
  box23860_26_gram123_run0_eq

def box23860_26_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram123_run0 0 0 1 11 (98471410492402) false).map Grid.toRows)
def box23860_26_gram123_left : Option (Grid 12) := box23860_26_gram123_leftRows.map Grid.ofRows
theorem box23860_26_gram123_left_eq : splitChild? row23860Orientation.signs box23860_26_gram123_run0 0 0 1 11 (98471410492402) false = box23860_26_gram123_left := by decide +kernel

def box23860_26_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram123_run0 0 0 1 11 (98471410492402) true).map Grid.toRows)
def box23860_26_gram123_right : Option (Grid 12) := box23860_26_gram123_rightRows.map Grid.ofRows
theorem box23860_26_gram123_right_eq : splitChild? row23860Orientation.signs box23860_26_gram123_run0 0 0 1 11 (98471410492402) true = box23860_26_gram123_right := by decide +kernel

def box23860_26_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram122_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310))).map Grid.toRows)
def box23860_26_gram136_run0 : Option (Grid 12) := box23860_26_gram136_run0Rows.map Grid.ofRows
theorem box23860_26_gram136_run0_eq : (box23860_26_gram122_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310)) = box23860_26_gram136_run0 := by decide +kernel

theorem box23860_26_gram136_run : box23860_26_gram122_right.bind (run row23860Orientation.signs 5 0xa541a143435195305310) = box23860_26_gram136_run0 :=
  box23860_26_gram136_run0_eq

def box23860_26_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram136_run0 0 0 1 11 (98471410492402) false).map Grid.toRows)
def box23860_26_gram136_left : Option (Grid 12) := box23860_26_gram136_leftRows.map Grid.ofRows
theorem box23860_26_gram136_left_eq : splitChild? row23860Orientation.signs box23860_26_gram136_run0 0 0 1 11 (98471410492402) false = box23860_26_gram136_left := by decide +kernel

def box23860_26_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram136_run0 0 0 1 11 (98471410492402) true).map Grid.toRows)
def box23860_26_gram136_right : Option (Grid 12) := box23860_26_gram136_rightRows.map Grid.ofRows
theorem box23860_26_gram136_right_eq : splitChild? row23860Orientation.signs box23860_26_gram136_run0 0 0 1 11 (98471410492402) true = box23860_26_gram136_right := by decide +kernel

def box23860_26_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram121_right.bind (run row23860Orientation.signs 2 0xa5b454b1))).map Grid.toRows)
def box23860_26_gram151_run0 : Option (Grid 12) := box23860_26_gram151_run0Rows.map Grid.ofRows
theorem box23860_26_gram151_run0_eq : (box23860_26_gram121_right.bind (run row23860Orientation.signs 2 0xa5b454b1)) = box23860_26_gram151_run0 := by decide +kernel

theorem box23860_26_gram151_run : box23860_26_gram121_right.bind (run row23860Orientation.signs 2 0xa5b454b1) = box23860_26_gram151_run0 :=
  box23860_26_gram151_run0_eq

def box23860_26_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram151_run0 0 0 0 5 (198551756639342) false).map Grid.toRows)
def box23860_26_gram151_left : Option (Grid 12) := box23860_26_gram151_leftRows.map Grid.ofRows
theorem box23860_26_gram151_left_eq : splitChild? row23860Orientation.signs box23860_26_gram151_run0 0 0 0 5 (198551756639342) false = box23860_26_gram151_left := by decide +kernel

def box23860_26_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram151_run0 0 0 0 5 (198551756639342) true).map Grid.toRows)
def box23860_26_gram151_right : Option (Grid 12) := box23860_26_gram151_rightRows.map Grid.ofRows
theorem box23860_26_gram151_right_eq : splitChild? row23860Orientation.signs box23860_26_gram151_run0 0 0 0 5 (198551756639342) true = box23860_26_gram151_right := by decide +kernel

def box23860_26_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_26_gram166_run0 : Option (Grid 12) := box23860_26_gram166_run0Rows.map Grid.ofRows
theorem box23860_26_gram166_run0_eq : (box23860_26_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210)) = box23860_26_gram166_run0 := by decide +kernel

theorem box23860_26_gram166_run : box23860_26_gram0_right.bind (run row23860Orientation.signs 15 0x502121303210215321303210215321303210215321303210215321303210) = box23860_26_gram166_run0 :=
  box23860_26_gram166_run0_eq

def box23860_26_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram166_run0 0 0 1 11 (158369895284005) false).map Grid.toRows)
def box23860_26_gram166_left : Option (Grid 12) := box23860_26_gram166_leftRows.map Grid.ofRows
theorem box23860_26_gram166_left_eq : splitChild? row23860Orientation.signs box23860_26_gram166_run0 0 0 1 11 (158369895284005) false = box23860_26_gram166_left := by decide +kernel

def box23860_26_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram166_run0 0 0 1 11 (158369895284005) true).map Grid.toRows)
def box23860_26_gram166_right : Option (Grid 12) := box23860_26_gram166_rightRows.map Grid.ofRows
theorem box23860_26_gram166_right_eq : splitChild? row23860Orientation.signs box23860_26_gram166_run0 0 0 1 11 (158369895284005) true = box23860_26_gram166_right := by decide +kernel

theorem box23860_26_gram167_run : box23860_26_gram166_left.bind (run row23860Orientation.signs 0 0x0) = box23860_26_gram166_left :=
  run_from_zero row23860Orientation.signs 0 box23860_26_gram166_left

def box23860_26_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram166_left 0 0 0 5 (167881222911051) false).map Grid.toRows)
def box23860_26_gram167_left : Option (Grid 12) := box23860_26_gram167_leftRows.map Grid.ofRows
theorem box23860_26_gram167_left_eq : splitChild? row23860Orientation.signs box23860_26_gram166_left 0 0 0 5 (167881222911051) false = box23860_26_gram167_left := by decide +kernel

def box23860_26_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram166_left 0 0 0 5 (167881222911051) true).map Grid.toRows)
def box23860_26_gram167_right : Option (Grid 12) := box23860_26_gram167_rightRows.map Grid.ofRows
theorem box23860_26_gram167_right_eq : splitChild? row23860Orientation.signs box23860_26_gram166_left 0 0 0 5 (167881222911051) true = box23860_26_gram167_right := by decide +kernel

def box23860_26_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram167_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
def box23860_26_gram169_run0 : Option (Grid 12) := box23860_26_gram169_run0Rows.map Grid.ofRows
theorem box23860_26_gram169_run0_eq : (box23860_26_gram167_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_26_gram169_run0 := by decide +kernel

theorem box23860_26_gram169_run : box23860_26_gram167_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_26_gram169_run0 :=
  box23860_26_gram169_run0_eq

def box23860_26_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram169_run0 0 0 1 11 (136588628087059) false).map Grid.toRows)
def box23860_26_gram169_left : Option (Grid 12) := box23860_26_gram169_leftRows.map Grid.ofRows
theorem box23860_26_gram169_left_eq : splitChild? row23860Orientation.signs box23860_26_gram169_run0 0 0 1 11 (136588628087059) false = box23860_26_gram169_left := by decide +kernel

def box23860_26_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram169_run0 0 0 1 11 (136588628087059) true).map Grid.toRows)
def box23860_26_gram169_right : Option (Grid 12) := box23860_26_gram169_rightRows.map Grid.ofRows
theorem box23860_26_gram169_right_eq : splitChild? row23860Orientation.signs box23860_26_gram169_run0 0 0 1 11 (136588628087059) true = box23860_26_gram169_right := by decide +kernel

def box23860_26_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram169_left.bind (run row23860Orientation.signs 3 0x61b5654054b1))).map Grid.toRows)
def box23860_26_gram170_run0 : Option (Grid 12) := box23860_26_gram170_run0Rows.map Grid.ofRows
theorem box23860_26_gram170_run0_eq : (box23860_26_gram169_left.bind (run row23860Orientation.signs 3 0x61b5654054b1)) = box23860_26_gram170_run0 := by decide +kernel

theorem box23860_26_gram170_run : box23860_26_gram169_left.bind (run row23860Orientation.signs 3 0x61b5654054b1) = box23860_26_gram170_run0 :=
  box23860_26_gram170_run0_eq

def box23860_26_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram170_run0 0 0 0 5 (188328245396578) false).map Grid.toRows)
def box23860_26_gram170_left : Option (Grid 12) := box23860_26_gram170_leftRows.map Grid.ofRows
theorem box23860_26_gram170_left_eq : splitChild? row23860Orientation.signs box23860_26_gram170_run0 0 0 0 5 (188328245396578) false = box23860_26_gram170_left := by decide +kernel

def box23860_26_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram170_run0 0 0 0 5 (188328245396578) true).map Grid.toRows)
def box23860_26_gram170_right : Option (Grid 12) := box23860_26_gram170_rightRows.map Grid.ofRows
theorem box23860_26_gram170_right_eq : splitChild? row23860Orientation.signs box23860_26_gram170_run0 0 0 0 5 (188328245396578) true = box23860_26_gram170_right := by decide +kernel

def box23860_26_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_26_gram170_right.bind (run row23860Orientation.signs 1 0x5310))).map Grid.toRows)
def box23860_26_gram178_run0 : Option (Grid 12) := box23860_26_gram178_run0Rows.map Grid.ofRows
theorem box23860_26_gram178_run0_eq : (box23860_26_gram170_right.bind (run row23860Orientation.signs 1 0x5310)) = box23860_26_gram178_run0 := by decide +kernel

theorem box23860_26_gram178_run : box23860_26_gram170_right.bind (run row23860Orientation.signs 1 0x5310) = box23860_26_gram178_run0 :=
  box23860_26_gram178_run0_eq

def box23860_26_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram178_run0 0 0 1 11 (125697994488586) false).map Grid.toRows)
def box23860_26_gram178_left : Option (Grid 12) := box23860_26_gram178_leftRows.map Grid.ofRows
theorem box23860_26_gram178_left_eq : splitChild? row23860Orientation.signs box23860_26_gram178_run0 0 0 1 11 (125697994488586) false = box23860_26_gram178_left := by decide +kernel

def box23860_26_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_26_gram178_run0 0 0 1 11 (125697994488586) true).map Grid.toRows)
def box23860_26_gram178_right : Option (Grid 12) := box23860_26_gram178_rightRows.map Grid.ofRows
theorem box23860_26_gram178_right_eq : splitChild? row23860Orientation.signs box23860_26_gram178_run0 0 0 1 11 (125697994488586) true = box23860_26_gram178_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
