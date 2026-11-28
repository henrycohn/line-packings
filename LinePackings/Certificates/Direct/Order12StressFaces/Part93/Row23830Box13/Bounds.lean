module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23830 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23830_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23830Pattern row23830Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23830_13_start : Option (Grid 12) := box23830_13_startRows.map Grid.ofRows
theorem box23830_13_start_eq : (some (angleStart row23830Pattern row23830Cuts (208590549928640, 208959985835573))) = box23830_13_start := by decide +kernel

def box23830_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_start.bind (run row23830Orientation.signs 2 0x43906140))).map Grid.toRows)
def box23830_13_gram0_run0 : Option (Grid 12) := box23830_13_gram0_run0Rows.map Grid.ofRows
theorem box23830_13_gram0_run0_eq : (box23830_13_start.bind (run row23830Orientation.signs 2 0x43906140)) = box23830_13_gram0_run0 := by decide +kernel

theorem box23830_13_gram0_run : box23830_13_start.bind (run row23830Orientation.signs 2 0x43906140) = box23830_13_gram0_run0 :=
  box23830_13_gram0_run0_eq

def box23830_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram0_run0 0 0 1 11 (113807947509048) false).map Grid.toRows)
def box23830_13_gram0_left : Option (Grid 12) := box23830_13_gram0_leftRows.map Grid.ofRows
theorem box23830_13_gram0_left_eq : splitChild? row23830Orientation.signs box23830_13_gram0_run0 0 0 1 11 (113807947509048) false = box23830_13_gram0_left := by decide +kernel

def box23830_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram0_run0 0 0 1 11 (113807947509048) true).map Grid.toRows)
def box23830_13_gram0_right : Option (Grid 12) := box23830_13_gram0_rightRows.map Grid.ofRows
theorem box23830_13_gram0_right_eq : splitChild? row23830Orientation.signs box23830_13_gram0_run0 0 0 1 11 (113807947509048) true = box23830_13_gram0_right := by decide +kernel

def box23830_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram0_left.bind (run row23830Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23830_13_gram1_run0 : Option (Grid 12) := box23830_13_gram1_run0Rows.map Grid.ofRows
theorem box23830_13_gram1_run0_eq : (box23830_13_gram0_left.bind (run row23830Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210)) = box23830_13_gram1_run0 := by decide +kernel

theorem box23830_13_gram1_run : box23830_13_gram0_left.bind (run row23830Orientation.signs 18 0x502121303210215321303210215321303210215321303210215321303210215321303210) = box23830_13_gram1_run0 :=
  box23830_13_gram1_run0_eq

def box23830_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram1_run0 0 0 1 11 (70745119805688) false).map Grid.toRows)
def box23830_13_gram1_left : Option (Grid 12) := box23830_13_gram1_leftRows.map Grid.ofRows
theorem box23830_13_gram1_left_eq : splitChild? row23830Orientation.signs box23830_13_gram1_run0 0 0 1 11 (70745119805688) false = box23830_13_gram1_left := by decide +kernel

def box23830_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram1_run0 0 0 1 11 (70745119805688) true).map Grid.toRows)
def box23830_13_gram1_right : Option (Grid 12) := box23830_13_gram1_rightRows.map Grid.ofRows
theorem box23830_13_gram1_right_eq : splitChild? row23830Orientation.signs box23830_13_gram1_run0 0 0 1 11 (70745119805688) true = box23830_13_gram1_right := by decide +kernel

theorem box23830_13_gram3_run : box23830_13_gram1_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram1_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram1_right

def box23830_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram1_right 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box23830_13_gram3_left : Option (Grid 12) := box23830_13_gram3_leftRows.map Grid.ofRows
theorem box23830_13_gram3_left_eq : splitChild? row23830Orientation.signs box23830_13_gram1_right 0 0 0 5 (165996850333630) false = box23830_13_gram3_left := by decide +kernel

def box23830_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram1_right 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box23830_13_gram3_right : Option (Grid 12) := box23830_13_gram3_rightRows.map Grid.ofRows
theorem box23830_13_gram3_right_eq : splitChild? row23830Orientation.signs box23830_13_gram1_right 0 0 0 5 (165996850333630) true = box23830_13_gram3_right := by decide +kernel

theorem box23830_13_gram5_run : box23830_13_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram3_right

def box23830_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram3_right 0 0 1 11 (92276533657368) false).map Grid.toRows)
def box23830_13_gram5_left : Option (Grid 12) := box23830_13_gram5_leftRows.map Grid.ofRows
theorem box23830_13_gram5_left_eq : splitChild? row23830Orientation.signs box23830_13_gram3_right 0 0 1 11 (92276533657368) false = box23830_13_gram5_left := by decide +kernel

def box23830_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram3_right 0 0 1 11 (92276533657368) true).map Grid.toRows)
def box23830_13_gram5_right : Option (Grid 12) := box23830_13_gram5_rightRows.map Grid.ofRows
theorem box23830_13_gram5_right_eq : splitChild? row23830Orientation.signs box23830_13_gram3_right 0 0 1 11 (92276533657368) true = box23830_13_gram5_right := by decide +kernel

theorem box23830_13_gram6_run : box23830_13_gram5_left.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram5_left :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram5_left

def box23830_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram5_left 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box23830_13_gram6_left : Option (Grid 12) := box23830_13_gram6_leftRows.map Grid.ofRows
theorem box23830_13_gram6_left_eq : splitChild? row23830Orientation.signs box23830_13_gram5_left 0 0 0 5 (187478418084601) false = box23830_13_gram6_left := by decide +kernel

def box23830_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram5_left 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box23830_13_gram6_right : Option (Grid 12) := box23830_13_gram6_rightRows.map Grid.ofRows
theorem box23830_13_gram6_right_eq : splitChild? row23830Orientation.signs box23830_13_gram5_left 0 0 0 5 (187478418084601) true = box23830_13_gram6_right := by decide +kernel

def box23830_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram6_left.bind (run row23830Orientation.signs 7 0xb720b25121303210b05121505310))).map Grid.toRows)
def box23830_13_gram7_run0 : Option (Grid 12) := box23830_13_gram7_run0Rows.map Grid.ofRows
theorem box23830_13_gram7_run0_eq : (box23830_13_gram6_left.bind (run row23830Orientation.signs 7 0xb720b25121303210b05121505310)) = box23830_13_gram7_run0 := by decide +kernel

theorem box23830_13_gram7_run : box23830_13_gram6_left.bind (run row23830Orientation.signs 7 0xb720b25121303210b05121505310) = box23830_13_gram7_run0 :=
  box23830_13_gram7_run0_eq

def box23830_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram7_run0 0 0 1 11 (81510826731528) false).map Grid.toRows)
def box23830_13_gram7_left : Option (Grid 12) := box23830_13_gram7_leftRows.map Grid.ofRows
theorem box23830_13_gram7_left_eq : splitChild? row23830Orientation.signs box23830_13_gram7_run0 0 0 1 11 (81510826731528) false = box23830_13_gram7_left := by decide +kernel

def box23830_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram7_run0 0 0 1 11 (81510826731528) true).map Grid.toRows)
def box23830_13_gram7_right : Option (Grid 12) := box23830_13_gram7_rightRows.map Grid.ofRows
theorem box23830_13_gram7_right_eq : splitChild? row23830Orientation.signs box23830_13_gram7_run0 0 0 1 11 (81510826731528) true = box23830_13_gram7_right := by decide +kernel

theorem box23830_13_gram30_run : box23830_13_gram6_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram6_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram6_right

def box23830_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram6_right 0 0 1 11 (81510826731528) false).map Grid.toRows)
def box23830_13_gram30_left : Option (Grid 12) := box23830_13_gram30_leftRows.map Grid.ofRows
theorem box23830_13_gram30_left_eq : splitChild? row23830Orientation.signs box23830_13_gram6_right 0 0 1 11 (81510826731528) false = box23830_13_gram30_left := by decide +kernel

def box23830_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram6_right 0 0 1 11 (81510826731528) true).map Grid.toRows)
def box23830_13_gram30_right : Option (Grid 12) := box23830_13_gram30_rightRows.map Grid.ofRows
theorem box23830_13_gram30_right_eq : splitChild? row23830Orientation.signs box23830_13_gram6_right 0 0 1 11 (81510826731528) true = box23830_13_gram30_right := by decide +kernel

theorem box23830_13_gram57_run : box23830_13_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram5_right

def box23830_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram5_right 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box23830_13_gram57_left : Option (Grid 12) := box23830_13_gram57_leftRows.map Grid.ofRows
theorem box23830_13_gram57_left_eq : splitChild? row23830Orientation.signs box23830_13_gram5_right 0 0 0 5 (187478418084601) false = box23830_13_gram57_left := by decide +kernel

def box23830_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram5_right 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box23830_13_gram57_right : Option (Grid 12) := box23830_13_gram57_rightRows.map Grid.ofRows
theorem box23830_13_gram57_right_eq : splitChild? row23830Orientation.signs box23830_13_gram5_right 0 0 0 5 (187478418084601) true = box23830_13_gram57_right := by decide +kernel

def box23830_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_13_gram0_right.bind (run row23830Orientation.signs 19 0x502121303210215321303210215321303210215321303210215321303210215398b121303210))).map Grid.toRows)
def box23830_13_gram108_run0 : Option (Grid 12) := box23830_13_gram108_run0Rows.map Grid.ofRows
theorem box23830_13_gram108_run0_eq : (box23830_13_gram0_right.bind (run row23830Orientation.signs 19 0x502121303210215321303210215321303210215321303210215321303210215398b121303210)) = box23830_13_gram108_run0 := by decide +kernel

theorem box23830_13_gram108_run : box23830_13_gram0_right.bind (run row23830Orientation.signs 19 0x502121303210215321303210215321303210215321303210215321303210215398b121303210) = box23830_13_gram108_run0 :=
  box23830_13_gram108_run0_eq

def box23830_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram108_run0 0 0 1 11 (156870775212408) false).map Grid.toRows)
def box23830_13_gram108_left : Option (Grid 12) := box23830_13_gram108_leftRows.map Grid.ofRows
theorem box23830_13_gram108_left_eq : splitChild? row23830Orientation.signs box23830_13_gram108_run0 0 0 1 11 (156870775212408) false = box23830_13_gram108_left := by decide +kernel

def box23830_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram108_run0 0 0 1 11 (156870775212408) true).map Grid.toRows)
def box23830_13_gram108_right : Option (Grid 12) := box23830_13_gram108_rightRows.map Grid.ofRows
theorem box23830_13_gram108_right_eq : splitChild? row23830Orientation.signs box23830_13_gram108_run0 0 0 1 11 (156870775212408) true = box23830_13_gram108_right := by decide +kernel

theorem box23830_13_gram109_run : box23830_13_gram108_left.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram108_left :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram108_left

def box23830_13_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram108_left 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box23830_13_gram109_left : Option (Grid 12) := box23830_13_gram109_leftRows.map Grid.ofRows
theorem box23830_13_gram109_left_eq : splitChild? row23830Orientation.signs box23830_13_gram108_left 0 0 0 5 (165996850333630) false = box23830_13_gram109_left := by decide +kernel

def box23830_13_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram108_left 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box23830_13_gram109_right : Option (Grid 12) := box23830_13_gram109_rightRows.map Grid.ofRows
theorem box23830_13_gram109_right_eq : splitChild? row23830Orientation.signs box23830_13_gram108_left 0 0 0 5 (165996850333630) true = box23830_13_gram109_right := by decide +kernel

theorem box23830_13_gram111_run : box23830_13_gram109_right.bind (run row23830Orientation.signs 0 0x0) = box23830_13_gram109_right :=
  run_from_zero row23830Orientation.signs 0 box23830_13_gram109_right

def box23830_13_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram109_right 0 0 1 11 (135339361360728) false).map Grid.toRows)
def box23830_13_gram111_left : Option (Grid 12) := box23830_13_gram111_leftRows.map Grid.ofRows
theorem box23830_13_gram111_left_eq : splitChild? row23830Orientation.signs box23830_13_gram109_right 0 0 1 11 (135339361360728) false = box23830_13_gram111_left := by decide +kernel

def box23830_13_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_13_gram109_right 0 0 1 11 (135339361360728) true).map Grid.toRows)
def box23830_13_gram111_right : Option (Grid 12) := box23830_13_gram111_rightRows.map Grid.ofRows
theorem box23830_13_gram111_right_eq : splitChild? row23830Orientation.signs box23830_13_gram109_right 0 0 1 11 (135339361360728) true = box23830_13_gram111_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
