module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36653 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36653_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36653Pattern row36653Cuts (198086519524310, 198516384590305)))).map Grid.toRows)
def box36653_9_start : Option (Grid 11) := box36653_9_startRows.map Grid.ofRows
theorem box36653_9_start_eq : (some (angleStart row36653Pattern row36653Cuts (198086519524310, 198516384590305))) = box36653_9_start := by decide +kernel

def box36653_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_start.bind (run row36653Orientation.signs 4 0x3260603254a13260))).map Grid.toRows)
def box36653_9_gram0_run0 : Option (Grid 11) := box36653_9_gram0_run0Rows.map Grid.ofRows
theorem box36653_9_gram0_run0_eq : (box36653_9_start.bind (run row36653Orientation.signs 4 0x3260603254a13260)) = box36653_9_gram0_run0 := by decide +kernel

theorem box36653_9_gram0_run : box36653_9_start.bind (run row36653Orientation.signs 4 0x3260603254a13260) = box36653_9_gram0_run0 :=
  box36653_9_gram0_run0_eq

def box36653_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram0_run0 0 0 0 5 (97923039720421) false).map Grid.toRows)
def box36653_9_gram0_left : Option (Grid 11) := box36653_9_gram0_leftRows.map Grid.ofRows
theorem box36653_9_gram0_left_eq : splitChild? row36653Orientation.signs box36653_9_gram0_run0 0 0 0 5 (97923039720421) false = box36653_9_gram0_left := by decide +kernel

def box36653_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram0_run0 0 0 0 5 (97923039720421) true).map Grid.toRows)
def box36653_9_gram0_right : Option (Grid 11) := box36653_9_gram0_rightRows.map Grid.ofRows
theorem box36653_9_gram0_right_eq : splitChild? row36653Orientation.signs box36653_9_gram0_run0 0 0 0 5 (97923039720421) true = box36653_9_gram0_right := by decide +kernel

def box36653_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram0_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
def box36653_9_gram1_run0 : Option (Grid 11) := box36653_9_gram1_run0Rows.map Grid.ofRows
theorem box36653_9_gram1_run0_eq : (box36653_9_gram0_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_9_gram1_run0 := by decide +kernel

theorem box36653_9_gram1_run : box36653_9_gram0_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_9_gram1_run0 :=
  box36653_9_gram1_run0_eq

def box36653_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_run0 0 0 0 8 (97923039720421) false).map Grid.toRows)
def box36653_9_gram1_left : Option (Grid 11) := box36653_9_gram1_leftRows.map Grid.ofRows
theorem box36653_9_gram1_left_eq : splitChild? row36653Orientation.signs box36653_9_gram1_run0 0 0 0 8 (97923039720421) false = box36653_9_gram1_left := by decide +kernel

def box36653_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram1_run0 0 0 0 8 (97923039720421) true).map Grid.toRows)
def box36653_9_gram1_right : Option (Grid 11) := box36653_9_gram1_rightRows.map Grid.ofRows
theorem box36653_9_gram1_right_eq : splitChild? row36653Orientation.signs box36653_9_gram1_run0 0 0 0 8 (97923039720421) true = box36653_9_gram1_right := by decide +kernel

def box36653_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram0_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_9_gram140_run0 : Option (Grid 11) := box36653_9_gram140_run0Rows.map Grid.ofRows
theorem box36653_9_gram140_run0_eq : (box36653_9_gram0_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram140_run0 := by decide +kernel

theorem box36653_9_gram140_run : box36653_9_gram0_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_9_gram140_run0 :=
  box36653_9_gram140_run0_eq

def box36653_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_run0 0 0 0 8 (97923039720421) false).map Grid.toRows)
def box36653_9_gram140_left : Option (Grid 11) := box36653_9_gram140_leftRows.map Grid.ofRows
theorem box36653_9_gram140_left_eq : splitChild? row36653Orientation.signs box36653_9_gram140_run0 0 0 0 8 (97923039720421) false = box36653_9_gram140_left := by decide +kernel

def box36653_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_run0 0 0 0 8 (97923039720421) true).map Grid.toRows)
def box36653_9_gram140_right : Option (Grid 11) := box36653_9_gram140_rightRows.map Grid.ofRows
theorem box36653_9_gram140_right_eq : splitChild? row36653Orientation.signs box36653_9_gram140_run0 0 0 0 8 (97923039720421) true = box36653_9_gram140_right := by decide +kernel

theorem box36653_9_gram141_run : box36653_9_gram140_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram140_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram140_left

def box36653_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_left 0 0 5 8 (-97923039720422) false).map Grid.toRows)
def box36653_9_gram141_left : Option (Grid 11) := box36653_9_gram141_leftRows.map Grid.ofRows
theorem box36653_9_gram141_left_eq : splitChild? row36653Orientation.signs box36653_9_gram140_left 0 0 5 8 (-97923039720422) false = box36653_9_gram141_left := by decide +kernel

def box36653_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_left 0 0 5 8 (-97923039720422) true).map Grid.toRows)
def box36653_9_gram141_right : Option (Grid 11) := box36653_9_gram141_rightRows.map Grid.ofRows
theorem box36653_9_gram141_right_eq : splitChild? row36653Orientation.signs box36653_9_gram140_left 0 0 5 8 (-97923039720422) true = box36653_9_gram141_right := by decide +kernel

theorem box36653_9_gram142_run : box36653_9_gram141_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram141_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram141_left

def box36653_9_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram141_left 0 0 0 5 (148219712155363) false).map Grid.toRows)
def box36653_9_gram142_left : Option (Grid 11) := box36653_9_gram142_leftRows.map Grid.ofRows
theorem box36653_9_gram142_left_eq : splitChild? row36653Orientation.signs box36653_9_gram141_left 0 0 0 5 (148219712155363) false = box36653_9_gram142_left := by decide +kernel

def box36653_9_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram141_left 0 0 0 5 (148219712155363) true).map Grid.toRows)
def box36653_9_gram142_right : Option (Grid 11) := box36653_9_gram142_rightRows.map Grid.ofRows
theorem box36653_9_gram142_right_eq : splitChild? row36653Orientation.signs box36653_9_gram141_left 0 0 0 5 (148219712155363) true = box36653_9_gram142_right := by decide +kernel

def box36653_9_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram142_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_9_gram182_run0 : Option (Grid 11) := box36653_9_gram182_run0Rows.map Grid.ofRows
theorem box36653_9_gram182_run0_eq : (box36653_9_gram142_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram182_run0 := by decide +kernel

theorem box36653_9_gram182_run : box36653_9_gram142_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_9_gram182_run0 :=
  box36653_9_gram182_run0_eq

def box36653_9_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram182_run0 0 0 0 8 (47626367285479) false).map Grid.toRows)
def box36653_9_gram182_left : Option (Grid 11) := box36653_9_gram182_leftRows.map Grid.ofRows
theorem box36653_9_gram182_left_eq : splitChild? row36653Orientation.signs box36653_9_gram182_run0 0 0 0 8 (47626367285479) false = box36653_9_gram182_left := by decide +kernel

def box36653_9_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram182_run0 0 0 0 8 (47626367285479) true).map Grid.toRows)
def box36653_9_gram182_right : Option (Grid 11) := box36653_9_gram182_rightRows.map Grid.ofRows
theorem box36653_9_gram182_right_eq : splitChild? row36653Orientation.signs box36653_9_gram182_run0 0 0 0 8 (47626367285479) true = box36653_9_gram182_right := by decide +kernel

def box36653_9_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram182_right.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
def box36653_9_gram206_run0 : Option (Grid 11) := box36653_9_gram206_run0Rows.map Grid.ofRows
theorem box36653_9_gram206_run0_eq : (box36653_9_gram182_right.bind (run row36653Orientation.signs 1 0xa083)) = box36653_9_gram206_run0 := by decide +kernel

theorem box36653_9_gram206_run : box36653_9_gram182_right.bind (run row36653Orientation.signs 1 0xa083) = box36653_9_gram206_run0 :=
  box36653_9_gram206_run0_eq

def box36653_9_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram206_run0 0 0 5 8 (-148219712155364) false).map Grid.toRows)
def box36653_9_gram206_left : Option (Grid 11) := box36653_9_gram206_leftRows.map Grid.ofRows
theorem box36653_9_gram206_left_eq : splitChild? row36653Orientation.signs box36653_9_gram206_run0 0 0 5 8 (-148219712155364) false = box36653_9_gram206_left := by decide +kernel

def box36653_9_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram206_run0 0 0 5 8 (-148219712155364) true).map Grid.toRows)
def box36653_9_gram206_right : Option (Grid 11) := box36653_9_gram206_rightRows.map Grid.ofRows
theorem box36653_9_gram206_right_eq : splitChild? row36653Orientation.signs box36653_9_gram206_run0 0 0 5 8 (-148219712155364) true = box36653_9_gram206_right := by decide +kernel

theorem box36653_9_gram212_run : box36653_9_gram206_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram206_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram206_right

def box36653_9_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram206_right 0 0 0 5 (173368048372834) false).map Grid.toRows)
def box36653_9_gram212_left : Option (Grid 11) := box36653_9_gram212_leftRows.map Grid.ofRows
theorem box36653_9_gram212_left_eq : splitChild? row36653Orientation.signs box36653_9_gram206_right 0 0 0 5 (173368048372834) false = box36653_9_gram212_left := by decide +kernel

def box36653_9_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram206_right 0 0 0 5 (173368048372834) true).map Grid.toRows)
def box36653_9_gram212_right : Option (Grid 11) := box36653_9_gram212_rightRows.map Grid.ofRows
theorem box36653_9_gram212_right_eq : splitChild? row36653Orientation.signs box36653_9_gram206_right 0 0 0 5 (173368048372834) true = box36653_9_gram212_right := by decide +kernel

theorem box36653_9_gram257_run : box36653_9_gram141_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram141_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram141_right

def box36653_9_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram141_right 0 0 0 5 (148219712155363) false).map Grid.toRows)
def box36653_9_gram257_left : Option (Grid 11) := box36653_9_gram257_leftRows.map Grid.ofRows
theorem box36653_9_gram257_left_eq : splitChild? row36653Orientation.signs box36653_9_gram141_right 0 0 0 5 (148219712155363) false = box36653_9_gram257_left := by decide +kernel

def box36653_9_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram141_right 0 0 0 5 (148219712155363) true).map Grid.toRows)
def box36653_9_gram257_right : Option (Grid 11) := box36653_9_gram257_rightRows.map Grid.ofRows
theorem box36653_9_gram257_right_eq : splitChild? row36653Orientation.signs box36653_9_gram141_right 0 0 0 5 (148219712155363) true = box36653_9_gram257_right := by decide +kernel

def box36653_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram257_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_9_gram281_run0 : Option (Grid 11) := box36653_9_gram281_run0Rows.map Grid.ofRows
theorem box36653_9_gram281_run0_eq : (box36653_9_gram257_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram281_run0 := by decide +kernel

theorem box36653_9_gram281_run : box36653_9_gram257_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_9_gram281_run0 :=
  box36653_9_gram281_run0_eq

def box36653_9_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_run0 0 0 5 8 (-47626367285480) false).map Grid.toRows)
def box36653_9_gram281_left : Option (Grid 11) := box36653_9_gram281_leftRows.map Grid.ofRows
theorem box36653_9_gram281_left_eq : splitChild? row36653Orientation.signs box36653_9_gram281_run0 0 0 5 8 (-47626367285480) false = box36653_9_gram281_left := by decide +kernel

def box36653_9_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram281_run0 0 0 5 8 (-47626367285480) true).map Grid.toRows)
def box36653_9_gram281_right : Option (Grid 11) := box36653_9_gram281_rightRows.map Grid.ofRows
theorem box36653_9_gram281_right_eq : splitChild? row36653Orientation.signs box36653_9_gram281_run0 0 0 5 8 (-47626367285480) true = box36653_9_gram281_right := by decide +kernel

theorem box36653_9_gram350_run : box36653_9_gram140_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram140_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram140_right

def box36653_9_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_right 0 0 5 8 (-97923039720422) false).map Grid.toRows)
def box36653_9_gram350_left : Option (Grid 11) := box36653_9_gram350_leftRows.map Grid.ofRows
theorem box36653_9_gram350_left_eq : splitChild? row36653Orientation.signs box36653_9_gram140_right 0 0 5 8 (-97923039720422) false = box36653_9_gram350_left := by decide +kernel

def box36653_9_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram140_right 0 0 5 8 (-97923039720422) true).map Grid.toRows)
def box36653_9_gram350_right : Option (Grid 11) := box36653_9_gram350_rightRows.map Grid.ofRows
theorem box36653_9_gram350_right_eq : splitChild? row36653Orientation.signs box36653_9_gram140_right 0 0 5 8 (-97923039720422) true = box36653_9_gram350_right := by decide +kernel

theorem box36653_9_gram351_run : box36653_9_gram350_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram350_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram350_left

def box36653_9_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram350_left 0 0 0 5 (148219712155363) false).map Grid.toRows)
def box36653_9_gram351_left : Option (Grid 11) := box36653_9_gram351_leftRows.map Grid.ofRows
theorem box36653_9_gram351_left_eq : splitChild? row36653Orientation.signs box36653_9_gram350_left 0 0 0 5 (148219712155363) false = box36653_9_gram351_left := by decide +kernel

def box36653_9_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram350_left 0 0 0 5 (148219712155363) true).map Grid.toRows)
def box36653_9_gram351_right : Option (Grid 11) := box36653_9_gram351_rightRows.map Grid.ofRows
theorem box36653_9_gram351_right_eq : splitChild? row36653Orientation.signs box36653_9_gram350_left 0 0 0 5 (148219712155363) true = box36653_9_gram351_right := by decide +kernel

theorem box36653_9_gram414_run : box36653_9_gram350_right.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram350_right :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram350_right

def box36653_9_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram350_right 0 0 0 5 (148219712155363) false).map Grid.toRows)
def box36653_9_gram414_left : Option (Grid 11) := box36653_9_gram414_leftRows.map Grid.ofRows
theorem box36653_9_gram414_left_eq : splitChild? row36653Orientation.signs box36653_9_gram350_right 0 0 0 5 (148219712155363) false = box36653_9_gram414_left := by decide +kernel

def box36653_9_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram350_right 0 0 0 5 (148219712155363) true).map Grid.toRows)
def box36653_9_gram414_right : Option (Grid 11) := box36653_9_gram414_rightRows.map Grid.ofRows
theorem box36653_9_gram414_right_eq : splitChild? row36653Orientation.signs box36653_9_gram350_right 0 0 0 5 (148219712155363) true = box36653_9_gram414_right := by decide +kernel

def box36653_9_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_9_gram414_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
def box36653_9_gram460_run0 : Option (Grid 11) := box36653_9_gram460_run0Rows.map Grid.ofRows
theorem box36653_9_gram460_run0_eq : (box36653_9_gram414_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_9_gram460_run0 := by decide +kernel

theorem box36653_9_gram460_run : box36653_9_gram414_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_9_gram460_run0 :=
  box36653_9_gram460_run0_eq

def box36653_9_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram460_run0 0 0 0 8 (148219712155363) false).map Grid.toRows)
def box36653_9_gram460_left : Option (Grid 11) := box36653_9_gram460_leftRows.map Grid.ofRows
theorem box36653_9_gram460_left_eq : splitChild? row36653Orientation.signs box36653_9_gram460_run0 0 0 0 8 (148219712155363) false = box36653_9_gram460_left := by decide +kernel

def box36653_9_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram460_run0 0 0 0 8 (148219712155363) true).map Grid.toRows)
def box36653_9_gram460_right : Option (Grid 11) := box36653_9_gram460_rightRows.map Grid.ofRows
theorem box36653_9_gram460_right_eq : splitChild? row36653Orientation.signs box36653_9_gram460_run0 0 0 0 8 (148219712155363) true = box36653_9_gram460_right := by decide +kernel

theorem box36653_9_gram461_run : box36653_9_gram460_left.bind (run row36653Orientation.signs 0 0x0) = box36653_9_gram460_left :=
  run_from_zero row36653Orientation.signs 0 box36653_9_gram460_left

def box36653_9_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram460_left 0 0 5 8 (-47626367285480) false).map Grid.toRows)
def box36653_9_gram461_left : Option (Grid 11) := box36653_9_gram461_leftRows.map Grid.ofRows
theorem box36653_9_gram461_left_eq : splitChild? row36653Orientation.signs box36653_9_gram460_left 0 0 5 8 (-47626367285480) false = box36653_9_gram461_left := by decide +kernel

def box36653_9_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_9_gram460_left 0 0 5 8 (-47626367285480) true).map Grid.toRows)
def box36653_9_gram461_right : Option (Grid 11) := box36653_9_gram461_rightRows.map Grid.ofRows
theorem box36653_9_gram461_right_eq : splitChild? row36653Orientation.signs box36653_9_gram460_left 0 0 5 8 (-47626367285480) true = box36653_9_gram461_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
