module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30328 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30328_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30328Pattern row30328Cuts (204896190859312, 205080908812778)))).map Grid.toRows)
def box30328_6_start : Option (Grid 12) := box30328_6_startRows.map Grid.ofRows
theorem box30328_6_start_eq : (some (angleStart row30328Pattern row30328Cuts (204896190859312, 205080908812778))) = box30328_6_start := by decide +kernel

theorem box30328_6_gram0_run : box30328_6_start.bind (run row30328Orientation.signs 0 0x0) = box30328_6_start :=
  run_from_zero row30328Orientation.signs 0 box30328_6_start

def box30328_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_start 0 0 0 5 (110954586984710) false).map Grid.toRows)
def box30328_6_gram0_left : Option (Grid 12) := box30328_6_gram0_leftRows.map Grid.ofRows
theorem box30328_6_gram0_left_eq : splitChild? row30328Orientation.signs box30328_6_start 0 0 0 5 (110954586984710) false = box30328_6_gram0_left := by decide +kernel

def box30328_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_start 0 0 0 5 (110954586984710) true).map Grid.toRows)
def box30328_6_gram0_right : Option (Grid 12) := box30328_6_gram0_rightRows.map Grid.ofRows
theorem box30328_6_gram0_right_eq : splitChild? row30328Orientation.signs box30328_6_start 0 0 0 5 (110954586984710) true = box30328_6_gram0_right := by decide +kernel

def box30328_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051))).map Grid.toRows)
def box30328_6_gram1_run0 : Option (Grid 12) := box30328_6_gram1_run0Rows.map Grid.ofRows
theorem box30328_6_gram1_run0_eq : (box30328_6_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051)) = box30328_6_gram1_run0 := by decide +kernel

theorem box30328_6_gram1_run : box30328_6_gram0_left.bind (run row30328Orientation.signs 2 0xa052b051) = box30328_6_gram1_run0 :=
  box30328_6_gram1_run0_eq

def box30328_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram1_run0 0 0 0 7 (110954586984710) false).map Grid.toRows)
def box30328_6_gram1_left : Option (Grid 12) := box30328_6_gram1_leftRows.map Grid.ofRows
theorem box30328_6_gram1_left_eq : splitChild? row30328Orientation.signs box30328_6_gram1_run0 0 0 0 7 (110954586984710) false = box30328_6_gram1_left := by decide +kernel

def box30328_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram1_run0 0 0 0 7 (110954586984710) true).map Grid.toRows)
def box30328_6_gram1_right : Option (Grid 12) := box30328_6_gram1_rightRows.map Grid.ofRows
theorem box30328_6_gram1_right_eq : splitChild? row30328Orientation.signs box30328_6_gram1_run0 0 0 0 7 (110954586984710) true = box30328_6_gram1_right := by decide +kernel

theorem box30328_6_gram78_run : box30328_6_gram0_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram0_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram0_right

def box30328_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram0_right 0 0 0 7 (110954586984710) false).map Grid.toRows)
def box30328_6_gram78_left : Option (Grid 12) := box30328_6_gram78_leftRows.map Grid.ofRows
theorem box30328_6_gram78_left_eq : splitChild? row30328Orientation.signs box30328_6_gram0_right 0 0 0 7 (110954586984710) false = box30328_6_gram78_left := by decide +kernel

def box30328_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram0_right 0 0 0 7 (110954586984710) true).map Grid.toRows)
def box30328_6_gram78_right : Option (Grid 12) := box30328_6_gram78_rightRows.map Grid.ofRows
theorem box30328_6_gram78_right_eq : splitChild? row30328Orientation.signs box30328_6_gram0_right 0 0 0 7 (110954586984710) true = box30328_6_gram78_right := by decide +kernel

theorem box30328_6_gram79_run : box30328_6_gram78_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram78_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram78_left

def box30328_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram78_left 0 0 5 7 (-114472601795383) false).map Grid.toRows)
def box30328_6_gram79_left : Option (Grid 12) := box30328_6_gram79_leftRows.map Grid.ofRows
theorem box30328_6_gram79_left_eq : splitChild? row30328Orientation.signs box30328_6_gram78_left 0 0 5 7 (-114472601795383) false = box30328_6_gram79_left := by decide +kernel

def box30328_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram78_left 0 0 5 7 (-114472601795383) true).map Grid.toRows)
def box30328_6_gram79_right : Option (Grid 12) := box30328_6_gram79_rightRows.map Grid.ofRows
theorem box30328_6_gram79_right_eq : splitChild? row30328Orientation.signs box30328_6_gram78_left 0 0 5 7 (-114472601795383) true = box30328_6_gram79_right := by decide +kernel

theorem box30328_6_gram80_run : box30328_6_gram79_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram79_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram79_left

def box30328_6_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram79_left 0 0 0 5 (158017747898744) false).map Grid.toRows)
def box30328_6_gram80_left : Option (Grid 12) := box30328_6_gram80_leftRows.map Grid.ofRows
theorem box30328_6_gram80_left_eq : splitChild? row30328Orientation.signs box30328_6_gram79_left 0 0 0 5 (158017747898744) false = box30328_6_gram80_left := by decide +kernel

def box30328_6_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram79_left 0 0 0 5 (158017747898744) true).map Grid.toRows)
def box30328_6_gram80_right : Option (Grid 12) := box30328_6_gram80_rightRows.map Grid.ofRows
theorem box30328_6_gram80_right_eq : splitChild? row30328Orientation.signs box30328_6_gram79_left 0 0 0 5 (158017747898744) true = box30328_6_gram80_right := by decide +kernel

def box30328_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram80_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
def box30328_6_gram81_run0 : Option (Grid 12) := box30328_6_gram81_run0Rows.map Grid.ofRows
theorem box30328_6_gram81_run0_eq : (box30328_6_gram80_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_6_gram81_run0 := by decide +kernel

theorem box30328_6_gram81_run : box30328_6_gram80_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_6_gram81_run0 :=
  box30328_6_gram81_run0_eq

def box30328_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_run0 0 0 0 7 (63891426070676) false).map Grid.toRows)
def box30328_6_gram81_left : Option (Grid 12) := box30328_6_gram81_leftRows.map Grid.ofRows
theorem box30328_6_gram81_left_eq : splitChild? row30328Orientation.signs box30328_6_gram81_run0 0 0 0 7 (63891426070676) false = box30328_6_gram81_left := by decide +kernel

def box30328_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_run0 0 0 0 7 (63891426070676) true).map Grid.toRows)
def box30328_6_gram81_right : Option (Grid 12) := box30328_6_gram81_rightRows.map Grid.ofRows
theorem box30328_6_gram81_right_eq : splitChild? row30328Orientation.signs box30328_6_gram81_run0 0 0 0 7 (63891426070676) true = box30328_6_gram81_right := by decide +kernel

theorem box30328_6_gram87_run : box30328_6_gram81_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram81_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram81_right

def box30328_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_right 0 0 5 7 (-159776755304081) false).map Grid.toRows)
def box30328_6_gram87_left : Option (Grid 12) := box30328_6_gram87_leftRows.map Grid.ofRows
theorem box30328_6_gram87_left_eq : splitChild? row30328Orientation.signs box30328_6_gram81_right 0 0 5 7 (-159776755304081) false = box30328_6_gram87_left := by decide +kernel

def box30328_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram81_right 0 0 5 7 (-159776755304081) true).map Grid.toRows)
def box30328_6_gram87_right : Option (Grid 12) := box30328_6_gram87_rightRows.map Grid.ofRows
theorem box30328_6_gram87_right_eq : splitChild? row30328Orientation.signs box30328_6_gram81_right 0 0 5 7 (-159776755304081) true = box30328_6_gram87_right := by decide +kernel

def box30328_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram87_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
def box30328_6_gram88_run0 : Option (Grid 12) := box30328_6_gram88_run0Rows.map Grid.ofRows
theorem box30328_6_gram88_run0_eq : (box30328_6_gram87_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_6_gram88_run0 := by decide +kernel

theorem box30328_6_gram88_run : box30328_6_gram87_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_6_gram88_run0 :=
  box30328_6_gram88_run0_eq

def box30328_6_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram88_run0 0 0 0 5 (134486167441727) false).map Grid.toRows)
def box30328_6_gram88_left : Option (Grid 12) := box30328_6_gram88_leftRows.map Grid.ofRows
theorem box30328_6_gram88_left_eq : splitChild? row30328Orientation.signs box30328_6_gram88_run0 0 0 0 5 (134486167441727) false = box30328_6_gram88_left := by decide +kernel

def box30328_6_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram88_run0 0 0 0 5 (134486167441727) true).map Grid.toRows)
def box30328_6_gram88_right : Option (Grid 12) := box30328_6_gram88_rightRows.map Grid.ofRows
theorem box30328_6_gram88_right_eq : splitChild? row30328Orientation.signs box30328_6_gram88_run0 0 0 0 5 (134486167441727) true = box30328_6_gram88_right := by decide +kernel

theorem box30328_6_gram132_run : box30328_6_gram80_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram80_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram80_right

def box30328_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram80_right 0 0 0 7 (63891426070676) false).map Grid.toRows)
def box30328_6_gram132_left : Option (Grid 12) := box30328_6_gram132_leftRows.map Grid.ofRows
theorem box30328_6_gram132_left_eq : splitChild? row30328Orientation.signs box30328_6_gram80_right 0 0 0 7 (63891426070676) false = box30328_6_gram132_left := by decide +kernel

def box30328_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram80_right 0 0 0 7 (63891426070676) true).map Grid.toRows)
def box30328_6_gram132_right : Option (Grid 12) := box30328_6_gram132_rightRows.map Grid.ofRows
theorem box30328_6_gram132_right_eq : splitChild? row30328Orientation.signs box30328_6_gram80_right 0 0 0 7 (63891426070676) true = box30328_6_gram132_right := by decide +kernel

def box30328_6_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram132_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
def box30328_6_gram154_run0 : Option (Grid 12) := box30328_6_gram154_run0Rows.map Grid.ofRows
theorem box30328_6_gram154_run0_eq : (box30328_6_gram132_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_6_gram154_run0 := by decide +kernel

theorem box30328_6_gram154_run : box30328_6_gram132_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_6_gram154_run0 :=
  box30328_6_gram154_run0_eq

def box30328_6_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
def box30328_6_gram154_left : Option (Grid 12) := box30328_6_gram154_leftRows.map Grid.ofRows
theorem box30328_6_gram154_left_eq : splitChild? row30328Orientation.signs box30328_6_gram154_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram154_left := by decide +kernel

def box30328_6_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
def box30328_6_gram154_right : Option (Grid 12) := box30328_6_gram154_rightRows.map Grid.ofRows
theorem box30328_6_gram154_right_eq : splitChild? row30328Orientation.signs box30328_6_gram154_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram154_right := by decide +kernel

theorem box30328_6_gram174_run : box30328_6_gram154_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram154_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram154_right

def box30328_6_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_right 0 0 0 5 (181549328355761) false).map Grid.toRows)
def box30328_6_gram174_left : Option (Grid 12) := box30328_6_gram174_leftRows.map Grid.ofRows
theorem box30328_6_gram174_left_eq : splitChild? row30328Orientation.signs box30328_6_gram154_right 0 0 0 5 (181549328355761) false = box30328_6_gram174_left := by decide +kernel

def box30328_6_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram154_right 0 0 0 5 (181549328355761) true).map Grid.toRows)
def box30328_6_gram174_right : Option (Grid 12) := box30328_6_gram174_rightRows.map Grid.ofRows
theorem box30328_6_gram174_right_eq : splitChild? row30328Orientation.signs box30328_6_gram154_right 0 0 0 5 (181549328355761) true = box30328_6_gram174_right := by decide +kernel

def box30328_6_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230))).map Grid.toRows)
def box30328_6_gram220_run0 : Option (Grid 12) := box30328_6_gram220_run0Rows.map Grid.ofRows
theorem box30328_6_gram220_run0_eq : (box30328_6_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230)) = box30328_6_gram220_run0 := by decide +kernel

theorem box30328_6_gram220_run : box30328_6_gram78_right.bind (run row30328Orientation.signs 2 0xa0737230) = box30328_6_gram220_run0 :=
  box30328_6_gram220_run0_eq

def box30328_6_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram220_run0 0 0 5 7 (-114472601795383) false).map Grid.toRows)
def box30328_6_gram220_left : Option (Grid 12) := box30328_6_gram220_leftRows.map Grid.ofRows
theorem box30328_6_gram220_left_eq : splitChild? row30328Orientation.signs box30328_6_gram220_run0 0 0 5 7 (-114472601795383) false = box30328_6_gram220_left := by decide +kernel

def box30328_6_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram220_run0 0 0 5 7 (-114472601795383) true).map Grid.toRows)
def box30328_6_gram220_right : Option (Grid 12) := box30328_6_gram220_rightRows.map Grid.ofRows
theorem box30328_6_gram220_right_eq : splitChild? row30328Orientation.signs box30328_6_gram220_run0 0 0 5 7 (-114472601795383) true = box30328_6_gram220_right := by decide +kernel

def box30328_6_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram220_left.bind (run row30328Orientation.signs 1 0x72a5))).map Grid.toRows)
def box30328_6_gram221_run0 : Option (Grid 12) := box30328_6_gram221_run0Rows.map Grid.ofRows
theorem box30328_6_gram221_run0_eq : (box30328_6_gram220_left.bind (run row30328Orientation.signs 1 0x72a5)) = box30328_6_gram221_run0 := by decide +kernel

theorem box30328_6_gram221_run : box30328_6_gram220_left.bind (run row30328Orientation.signs 1 0x72a5) = box30328_6_gram221_run0 :=
  box30328_6_gram221_run0_eq

def box30328_6_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram221_run0 0 0 0 5 (158017747898744) false).map Grid.toRows)
def box30328_6_gram221_left : Option (Grid 12) := box30328_6_gram221_leftRows.map Grid.ofRows
theorem box30328_6_gram221_left_eq : splitChild? row30328Orientation.signs box30328_6_gram221_run0 0 0 0 5 (158017747898744) false = box30328_6_gram221_left := by decide +kernel

def box30328_6_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram221_run0 0 0 0 5 (158017747898744) true).map Grid.toRows)
def box30328_6_gram221_right : Option (Grid 12) := box30328_6_gram221_rightRows.map Grid.ofRows
theorem box30328_6_gram221_right_eq : splitChild? row30328Orientation.signs box30328_6_gram221_run0 0 0 0 5 (158017747898744) true = box30328_6_gram221_right := by decide +kernel

theorem box30328_6_gram222_run : box30328_6_gram221_left.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram221_left :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram221_left

def box30328_6_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram221_left 0 0 0 7 (158017747898744) false).map Grid.toRows)
def box30328_6_gram222_left : Option (Grid 12) := box30328_6_gram222_leftRows.map Grid.ofRows
theorem box30328_6_gram222_left_eq : splitChild? row30328Orientation.signs box30328_6_gram221_left 0 0 0 7 (158017747898744) false = box30328_6_gram222_left := by decide +kernel

def box30328_6_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram221_left 0 0 0 7 (158017747898744) true).map Grid.toRows)
def box30328_6_gram222_right : Option (Grid 12) := box30328_6_gram222_rightRows.map Grid.ofRows
theorem box30328_6_gram222_right_eq : splitChild? row30328Orientation.signs box30328_6_gram221_left 0 0 0 7 (158017747898744) true = box30328_6_gram222_right := by decide +kernel

def box30328_6_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_6_gram222_left.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
def box30328_6_gram223_run0 : Option (Grid 12) := box30328_6_gram223_run0Rows.map Grid.ofRows
theorem box30328_6_gram223_run0_eq : (box30328_6_gram222_left.bind (run row30328Orientation.signs 1 0x8073)) = box30328_6_gram223_run0 := by decide +kernel

theorem box30328_6_gram223_run : box30328_6_gram222_left.bind (run row30328Orientation.signs 1 0x8073) = box30328_6_gram223_run0 :=
  box30328_6_gram223_run0_eq

def box30328_6_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram223_run0 0 0 5 7 (-159776755304081) false).map Grid.toRows)
def box30328_6_gram223_left : Option (Grid 12) := box30328_6_gram223_leftRows.map Grid.ofRows
theorem box30328_6_gram223_left_eq : splitChild? row30328Orientation.signs box30328_6_gram223_run0 0 0 5 7 (-159776755304081) false = box30328_6_gram223_left := by decide +kernel

def box30328_6_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram223_run0 0 0 5 7 (-159776755304081) true).map Grid.toRows)
def box30328_6_gram223_right : Option (Grid 12) := box30328_6_gram223_rightRows.map Grid.ofRows
theorem box30328_6_gram223_right_eq : splitChild? row30328Orientation.signs box30328_6_gram223_run0 0 0 5 7 (-159776755304081) true = box30328_6_gram223_right := by decide +kernel

theorem box30328_6_gram239_run : box30328_6_gram223_right.bind (run row30328Orientation.signs 0 0x0) = box30328_6_gram223_right :=
  run_from_zero row30328Orientation.signs 0 box30328_6_gram223_right

def box30328_6_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram223_right 0 0 0 5 (134486167441727) false).map Grid.toRows)
def box30328_6_gram239_left : Option (Grid 12) := box30328_6_gram239_leftRows.map Grid.ofRows
theorem box30328_6_gram239_left_eq : splitChild? row30328Orientation.signs box30328_6_gram223_right 0 0 0 5 (134486167441727) false = box30328_6_gram239_left := by decide +kernel

def box30328_6_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_6_gram223_right 0 0 0 5 (134486167441727) true).map Grid.toRows)
def box30328_6_gram239_right : Option (Grid 12) := box30328_6_gram239_rightRows.map Grid.ofRows
theorem box30328_6_gram239_right_eq : splitChild? row30328Orientation.signs box30328_6_gram223_right 0 0 0 5 (134486167441727) true = box30328_6_gram239_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
