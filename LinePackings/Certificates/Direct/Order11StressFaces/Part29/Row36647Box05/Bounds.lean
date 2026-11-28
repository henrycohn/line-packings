module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box36647_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36647Pattern row36647Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
def box36647_5_start : Option (Grid 11) := box36647_5_startRows.map Grid.ofRows
theorem box36647_5_start_eq : (some (angleStart row36647Pattern row36647Cuts (196367059260328, 196796924326324))) = box36647_5_start := by decide +kernel

def box36647_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_start.bind (run row36647Orientation.signs 2 0x92763270))).map Grid.toRows)
def box36647_5_gram0_run0 : Option (Grid 11) := box36647_5_gram0_run0Rows.map Grid.ofRows
theorem box36647_5_gram0_run0_eq : (box36647_5_start.bind (run row36647Orientation.signs 2 0x92763270)) = box36647_5_gram0_run0 := by decide +kernel

theorem box36647_5_gram0_run : box36647_5_start.bind (run row36647Orientation.signs 2 0x92763270) = box36647_5_gram0_run0 :=
  box36647_5_gram0_run0_eq

def box36647_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram0_run0 0 0 4 5 (94653691289030) false).map Grid.toRows)
def box36647_5_gram0_left : Option (Grid 11) := box36647_5_gram0_leftRows.map Grid.ofRows
theorem box36647_5_gram0_left_eq : splitChild? row36647Orientation.signs box36647_5_gram0_run0 0 0 4 5 (94653691289030) false = box36647_5_gram0_left := by decide +kernel

def box36647_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram0_run0 0 0 4 5 (94653691289030) true).map Grid.toRows)
def box36647_5_gram0_right : Option (Grid 11) := box36647_5_gram0_rightRows.map Grid.ofRows
theorem box36647_5_gram0_right_eq : splitChild? row36647Orientation.signs box36647_5_gram0_run0 0 0 4 5 (94653691289030) true = box36647_5_gram0_right := by decide +kernel

theorem box36647_5_gram1_run : box36647_5_gram0_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram0_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram0_left

def box36647_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram0_left 0 0 4 6 (-94653691289030) false).map Grid.toRows)
def box36647_5_gram1_left : Option (Grid 11) := box36647_5_gram1_leftRows.map Grid.ofRows
theorem box36647_5_gram1_left_eq : splitChild? row36647Orientation.signs box36647_5_gram0_left 0 0 4 6 (-94653691289030) false = box36647_5_gram1_left := by decide +kernel

def box36647_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram0_left 0 0 4 6 (-94653691289030) true).map Grid.toRows)
def box36647_5_gram1_right : Option (Grid 11) := box36647_5_gram1_rightRows.map Grid.ofRows
theorem box36647_5_gram1_right_eq : splitChild? row36647Orientation.signs box36647_5_gram0_left 0 0 4 6 (-94653691289030) true = box36647_5_gram1_right := by decide +kernel

theorem box36647_5_gram2_run : box36647_5_gram1_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram1_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram1_left

def box36647_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram1_left 0 0 5 6 (94653691289030) false).map Grid.toRows)
def box36647_5_gram2_left : Option (Grid 11) := box36647_5_gram2_leftRows.map Grid.ofRows
theorem box36647_5_gram2_left_eq : splitChild? row36647Orientation.signs box36647_5_gram1_left 0 0 5 6 (94653691289030) false = box36647_5_gram2_left := by decide +kernel

def box36647_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram1_left 0 0 5 6 (94653691289030) true).map Grid.toRows)
def box36647_5_gram2_right : Option (Grid 11) := box36647_5_gram2_rightRows.map Grid.ofRows
theorem box36647_5_gram2_right_eq : splitChild? row36647Orientation.signs box36647_5_gram1_left 0 0 5 6 (94653691289030) true = box36647_5_gram2_right := by decide +kernel

def box36647_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
def box36647_5_gram3_run0 : Option (Grid 11) := box36647_5_gram3_run0Rows.map Grid.ofRows
theorem box36647_5_gram3_run0_eq : (box36647_5_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_5_gram3_run0 := by decide +kernel

theorem box36647_5_gram3_run : box36647_5_gram2_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_5_gram3_run0 :=
  box36647_5_gram3_run0_eq

def box36647_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_run0 0 0 4 5 (43582074770383) false).map Grid.toRows)
def box36647_5_gram3_left : Option (Grid 11) := box36647_5_gram3_leftRows.map Grid.ofRows
theorem box36647_5_gram3_left_eq : splitChild? row36647Orientation.signs box36647_5_gram3_run0 0 0 4 5 (43582074770383) false = box36647_5_gram3_left := by decide +kernel

def box36647_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_run0 0 0 4 5 (43582074770383) true).map Grid.toRows)
def box36647_5_gram3_right : Option (Grid 11) := box36647_5_gram3_rightRows.map Grid.ofRows
theorem box36647_5_gram3_right_eq : splitChild? row36647Orientation.signs box36647_5_gram3_run0 0 0 4 5 (43582074770383) true = box36647_5_gram3_right := by decide +kernel

theorem box36647_5_gram4_run : box36647_5_gram3_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram3_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram3_left

def box36647_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_left 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram4_left : Option (Grid 11) := box36647_5_gram4_leftRows.map Grid.ofRows
theorem box36647_5_gram4_left_eq : splitChild? row36647Orientation.signs box36647_5_gram3_left 0 0 4 6 (-145725307807677) false = box36647_5_gram4_left := by decide +kernel

def box36647_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_left 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram4_right : Option (Grid 11) := box36647_5_gram4_rightRows.map Grid.ofRows
theorem box36647_5_gram4_right_eq : splitChild? row36647Orientation.signs box36647_5_gram3_left 0 0 4 6 (-145725307807677) true = box36647_5_gram4_right := by decide +kernel

def box36647_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564))).map Grid.toRows)
def box36647_5_gram5_run0 : Option (Grid 11) := box36647_5_gram5_run0Rows.map Grid.ofRows
theorem box36647_5_gram5_run0_eq : (box36647_5_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564)) = box36647_5_gram5_run0 := by decide +kernel

theorem box36647_5_gram5_run : box36647_5_gram4_left.bind (run row36647Orientation.signs 7 0x21a66194915442a6a49686949564) = box36647_5_gram5_run0 :=
  box36647_5_gram5_run0_eq

def box36647_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram5_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
def box36647_5_gram5_left : Option (Grid 11) := box36647_5_gram5_leftRows.map Grid.ofRows
theorem box36647_5_gram5_left_eq : splitChild? row36647Orientation.signs box36647_5_gram5_run0 0 0 5 6 (43582074770383) false = box36647_5_gram5_left := by decide +kernel

def box36647_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram5_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
def box36647_5_gram5_right : Option (Grid 11) := box36647_5_gram5_rightRows.map Grid.ofRows
theorem box36647_5_gram5_right_eq : splitChild? row36647Orientation.signs box36647_5_gram5_run0 0 0 5 6 (43582074770383) true = box36647_5_gram5_right := by decide +kernel

theorem box36647_5_gram47_run : box36647_5_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram3_right

def box36647_5_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_right 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram47_left : Option (Grid 11) := box36647_5_gram47_leftRows.map Grid.ofRows
theorem box36647_5_gram47_left_eq : splitChild? row36647Orientation.signs box36647_5_gram3_right 0 0 4 6 (-145725307807677) false = box36647_5_gram47_left := by decide +kernel

def box36647_5_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram3_right 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram47_right : Option (Grid 11) := box36647_5_gram47_rightRows.map Grid.ofRows
theorem box36647_5_gram47_right_eq : splitChild? row36647Orientation.signs box36647_5_gram3_right 0 0 4 6 (-145725307807677) true = box36647_5_gram47_right := by decide +kernel

theorem box36647_5_gram92_run : box36647_5_gram2_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram2_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram2_right

def box36647_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram2_right 0 0 4 5 (43582074770383) false).map Grid.toRows)
def box36647_5_gram92_left : Option (Grid 11) := box36647_5_gram92_leftRows.map Grid.ofRows
theorem box36647_5_gram92_left_eq : splitChild? row36647Orientation.signs box36647_5_gram2_right 0 0 4 5 (43582074770383) false = box36647_5_gram92_left := by decide +kernel

def box36647_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram2_right 0 0 4 5 (43582074770383) true).map Grid.toRows)
def box36647_5_gram92_right : Option (Grid 11) := box36647_5_gram92_rightRows.map Grid.ofRows
theorem box36647_5_gram92_right_eq : splitChild? row36647Orientation.signs box36647_5_gram2_right 0 0 4 5 (43582074770383) true = box36647_5_gram92_right := by decide +kernel

theorem box36647_5_gram93_run : box36647_5_gram92_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram92_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram92_left

def box36647_5_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram92_left 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram93_left : Option (Grid 11) := box36647_5_gram93_leftRows.map Grid.ofRows
theorem box36647_5_gram93_left_eq : splitChild? row36647Orientation.signs box36647_5_gram92_left 0 0 4 6 (-145725307807677) false = box36647_5_gram93_left := by decide +kernel

def box36647_5_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram92_left 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram93_right : Option (Grid 11) := box36647_5_gram93_rightRows.map Grid.ofRows
theorem box36647_5_gram93_right_eq : splitChild? row36647Orientation.signs box36647_5_gram92_left 0 0 4 6 (-145725307807677) true = box36647_5_gram93_right := by decide +kernel

def box36647_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram93_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_5_gram94_run0 : Option (Grid 11) := box36647_5_gram94_run0Rows.map Grid.ofRows
theorem box36647_5_gram94_run0_eq : (box36647_5_gram93_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_5_gram94_run0 := by decide +kernel

theorem box36647_5_gram94_run : box36647_5_gram93_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_5_gram94_run0 :=
  box36647_5_gram94_run0_eq

def box36647_5_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram94_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
def box36647_5_gram94_left : Option (Grid 11) := box36647_5_gram94_leftRows.map Grid.ofRows
theorem box36647_5_gram94_left_eq : splitChild? row36647Orientation.signs box36647_5_gram94_run0 0 0 5 6 (145725307807677) false = box36647_5_gram94_left := by decide +kernel

def box36647_5_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram94_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
def box36647_5_gram94_right : Option (Grid 11) := box36647_5_gram94_rightRows.map Grid.ofRows
theorem box36647_5_gram94_right_eq : splitChild? row36647Orientation.signs box36647_5_gram94_run0 0 0 5 6 (145725307807677) true = box36647_5_gram94_right := by decide +kernel

def box36647_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram94_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652))).map Grid.toRows)
def box36647_5_gram130_run0 : Option (Grid 11) := box36647_5_gram130_run0Rows.map Grid.ofRows
theorem box36647_5_gram130_run0_eq : (box36647_5_gram94_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652)) = box36647_5_gram130_run0 := by decide +kernel

theorem box36647_5_gram130_run : box36647_5_gram94_right.bind (run row36647Orientation.signs 7 0x5062605250626052927650627652) = box36647_5_gram130_run0 :=
  box36647_5_gram130_run0_eq

def box36647_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram130_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
def box36647_5_gram130_left : Option (Grid 11) := box36647_5_gram130_leftRows.map Grid.ofRows
theorem box36647_5_gram130_left_eq : splitChild? row36647Orientation.signs box36647_5_gram130_run0 0 0 4 5 (18046266511059) false = box36647_5_gram130_left := by decide +kernel

def box36647_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram130_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
def box36647_5_gram130_right : Option (Grid 11) := box36647_5_gram130_rightRows.map Grid.ofRows
theorem box36647_5_gram130_right_eq : splitChild? row36647Orientation.signs box36647_5_gram130_run0 0 0 4 5 (18046266511059) true = box36647_5_gram130_right := by decide +kernel

def box36647_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram130_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041))).map Grid.toRows)
def box36647_5_gram131_run0 : Option (Grid 11) := box36647_5_gram131_run0Rows.map Grid.ofRows
theorem box36647_5_gram131_run0_eq : (box36647_5_gram130_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041)) = box36647_5_gram131_run0 := by decide +kernel

theorem box36647_5_gram131_run : box36647_5_gram130_left.bind (run row36647Orientation.signs 5 0x90419154a45140515041) = box36647_5_gram131_run0 :=
  box36647_5_gram131_run0_eq

def box36647_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram131_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
def box36647_5_gram131_left : Option (Grid 11) := box36647_5_gram131_leftRows.map Grid.ofRows
theorem box36647_5_gram131_left_eq : splitChild? row36647Orientation.signs box36647_5_gram131_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram131_left := by decide +kernel

def box36647_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram131_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
def box36647_5_gram131_right : Option (Grid 11) := box36647_5_gram131_rightRows.map Grid.ofRows
theorem box36647_5_gram131_right_eq : splitChild? row36647Orientation.signs box36647_5_gram131_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram131_right := by decide +kernel

theorem box36647_5_gram230_run : box36647_5_gram92_right.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram92_right :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram92_right

def box36647_5_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram92_right 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram230_left : Option (Grid 11) := box36647_5_gram230_leftRows.map Grid.ofRows
theorem box36647_5_gram230_left_eq : splitChild? row36647Orientation.signs box36647_5_gram92_right 0 0 4 6 (-145725307807677) false = box36647_5_gram230_left := by decide +kernel

def box36647_5_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram92_right 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram230_right : Option (Grid 11) := box36647_5_gram230_rightRows.map Grid.ofRows
theorem box36647_5_gram230_right_eq : splitChild? row36647Orientation.signs box36647_5_gram92_right 0 0 4 6 (-145725307807677) true = box36647_5_gram230_right := by decide +kernel

def box36647_5_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram230_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_5_gram231_run0 : Option (Grid 11) := box36647_5_gram231_run0Rows.map Grid.ofRows
theorem box36647_5_gram231_run0_eq : (box36647_5_gram230_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_5_gram231_run0 := by decide +kernel

theorem box36647_5_gram231_run : box36647_5_gram230_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_5_gram231_run0 :=
  box36647_5_gram231_run0_eq

def box36647_5_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram231_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
def box36647_5_gram231_left : Option (Grid 11) := box36647_5_gram231_leftRows.map Grid.ofRows
theorem box36647_5_gram231_left_eq : splitChild? row36647Orientation.signs box36647_5_gram231_run0 0 0 5 6 (145725307807677) false = box36647_5_gram231_left := by decide +kernel

def box36647_5_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram231_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
def box36647_5_gram231_right : Option (Grid 11) := box36647_5_gram231_rightRows.map Grid.ofRows
theorem box36647_5_gram231_right_eq : splitChild? row36647Orientation.signs box36647_5_gram231_run0 0 0 5 6 (145725307807677) true = box36647_5_gram231_right := by decide +kernel

theorem box36647_5_gram232_run : box36647_5_gram231_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram231_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram231_left

def box36647_5_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram231_left 0 0 4 5 (69117883029706) false).map Grid.toRows)
def box36647_5_gram232_left : Option (Grid 11) := box36647_5_gram232_leftRows.map Grid.ofRows
theorem box36647_5_gram232_left_eq : splitChild? row36647Orientation.signs box36647_5_gram231_left 0 0 4 5 (69117883029706) false = box36647_5_gram232_left := by decide +kernel

def box36647_5_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram231_left 0 0 4 5 (69117883029706) true).map Grid.toRows)
def box36647_5_gram232_right : Option (Grid 11) := box36647_5_gram232_rightRows.map Grid.ofRows
theorem box36647_5_gram232_right_eq : splitChild? row36647Orientation.signs box36647_5_gram231_left 0 0 4 5 (69117883029706) true = box36647_5_gram232_right := by decide +kernel

def box36647_5_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram0_right.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
def box36647_5_gram336_run0 : Option (Grid 11) := box36647_5_gram336_run0Rows.map Grid.ofRows
theorem box36647_5_gram336_run0_eq : (box36647_5_gram0_right.bind (run row36647Orientation.signs 1 0xa451)) = box36647_5_gram336_run0 := by decide +kernel

theorem box36647_5_gram336_run : box36647_5_gram0_right.bind (run row36647Orientation.signs 1 0xa451) = box36647_5_gram336_run0 :=
  box36647_5_gram336_run0_eq

def box36647_5_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_run0 0 0 4 6 (-94653691289030) false).map Grid.toRows)
def box36647_5_gram336_left : Option (Grid 11) := box36647_5_gram336_leftRows.map Grid.ofRows
theorem box36647_5_gram336_left_eq : splitChild? row36647Orientation.signs box36647_5_gram336_run0 0 0 4 6 (-94653691289030) false = box36647_5_gram336_left := by decide +kernel

def box36647_5_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_run0 0 0 4 6 (-94653691289030) true).map Grid.toRows)
def box36647_5_gram336_right : Option (Grid 11) := box36647_5_gram336_rightRows.map Grid.ofRows
theorem box36647_5_gram336_right_eq : splitChild? row36647Orientation.signs box36647_5_gram336_run0 0 0 4 6 (-94653691289030) true = box36647_5_gram336_right := by decide +kernel

theorem box36647_5_gram337_run : box36647_5_gram336_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram336_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram336_left

def box36647_5_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_left 0 0 5 6 (94653691289030) false).map Grid.toRows)
def box36647_5_gram337_left : Option (Grid 11) := box36647_5_gram337_leftRows.map Grid.ofRows
theorem box36647_5_gram337_left_eq : splitChild? row36647Orientation.signs box36647_5_gram336_left 0 0 5 6 (94653691289030) false = box36647_5_gram337_left := by decide +kernel

def box36647_5_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram336_left 0 0 5 6 (94653691289030) true).map Grid.toRows)
def box36647_5_gram337_right : Option (Grid 11) := box36647_5_gram337_rightRows.map Grid.ofRows
theorem box36647_5_gram337_right_eq : splitChild? row36647Orientation.signs box36647_5_gram336_left 0 0 5 6 (94653691289030) true = box36647_5_gram337_right := by decide +kernel

def box36647_5_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram337_left.bind (run row36647Orientation.signs 1 0x61a5))).map Grid.toRows)
def box36647_5_gram338_run0 : Option (Grid 11) := box36647_5_gram338_run0Rows.map Grid.ofRows
theorem box36647_5_gram338_run0_eq : (box36647_5_gram337_left.bind (run row36647Orientation.signs 1 0x61a5)) = box36647_5_gram338_run0 := by decide +kernel

theorem box36647_5_gram338_run : box36647_5_gram337_left.bind (run row36647Orientation.signs 1 0x61a5) = box36647_5_gram338_run0 :=
  box36647_5_gram338_run0_eq

def box36647_5_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram338_run0 0 0 4 5 (145725307807677) false).map Grid.toRows)
def box36647_5_gram338_left : Option (Grid 11) := box36647_5_gram338_leftRows.map Grid.ofRows
theorem box36647_5_gram338_left_eq : splitChild? row36647Orientation.signs box36647_5_gram338_run0 0 0 4 5 (145725307807677) false = box36647_5_gram338_left := by decide +kernel

def box36647_5_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram338_run0 0 0 4 5 (145725307807677) true).map Grid.toRows)
def box36647_5_gram338_right : Option (Grid 11) := box36647_5_gram338_rightRows.map Grid.ofRows
theorem box36647_5_gram338_right_eq : splitChild? row36647Orientation.signs box36647_5_gram338_run0 0 0 4 5 (145725307807677) true = box36647_5_gram338_right := by decide +kernel

def box36647_5_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram338_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
def box36647_5_gram339_run0 : Option (Grid 11) := box36647_5_gram339_run0Rows.map Grid.ofRows
theorem box36647_5_gram339_run0_eq : (box36647_5_gram338_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_5_gram339_run0 := by decide +kernel

theorem box36647_5_gram339_run : box36647_5_gram338_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_5_gram339_run0 :=
  box36647_5_gram339_run0_eq

def box36647_5_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram339_run0 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram339_left : Option (Grid 11) := box36647_5_gram339_leftRows.map Grid.ofRows
theorem box36647_5_gram339_left_eq : splitChild? row36647Orientation.signs box36647_5_gram339_run0 0 0 4 6 (-145725307807677) false = box36647_5_gram339_left := by decide +kernel

def box36647_5_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram339_run0 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram339_right : Option (Grid 11) := box36647_5_gram339_rightRows.map Grid.ofRows
theorem box36647_5_gram339_right_eq : splitChild? row36647Orientation.signs box36647_5_gram339_run0 0 0 4 6 (-145725307807677) true = box36647_5_gram339_right := by decide +kernel

def box36647_5_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram339_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
def box36647_5_gram340_run0 : Option (Grid 11) := box36647_5_gram340_run0Rows.map Grid.ofRows
theorem box36647_5_gram340_run0_eq : (box36647_5_gram339_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_5_gram340_run0 := by decide +kernel

theorem box36647_5_gram340_run : box36647_5_gram339_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_5_gram340_run0 :=
  box36647_5_gram340_run0_eq

def box36647_5_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram340_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
def box36647_5_gram340_left : Option (Grid 11) := box36647_5_gram340_leftRows.map Grid.ofRows
theorem box36647_5_gram340_left_eq : splitChild? row36647Orientation.signs box36647_5_gram340_run0 0 0 5 6 (43582074770383) false = box36647_5_gram340_left := by decide +kernel

def box36647_5_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram340_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
def box36647_5_gram340_right : Option (Grid 11) := box36647_5_gram340_rightRows.map Grid.ofRows
theorem box36647_5_gram340_right_eq : splitChild? row36647Orientation.signs box36647_5_gram340_run0 0 0 5 6 (43582074770383) true = box36647_5_gram340_right := by decide +kernel

def box36647_5_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram340_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
def box36647_5_gram348_run0 : Option (Grid 11) := box36647_5_gram348_run0Rows.map Grid.ofRows
theorem box36647_5_gram348_run0_eq : (box36647_5_gram340_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_5_gram348_run0 := by decide +kernel

theorem box36647_5_gram348_run : box36647_5_gram340_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_5_gram348_run0 :=
  box36647_5_gram348_run0_eq

def box36647_5_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram348_run0 0 0 4 5 (120189499548353) false).map Grid.toRows)
def box36647_5_gram348_left : Option (Grid 11) := box36647_5_gram348_leftRows.map Grid.ofRows
theorem box36647_5_gram348_left_eq : splitChild? row36647Orientation.signs box36647_5_gram348_run0 0 0 4 5 (120189499548353) false = box36647_5_gram348_left := by decide +kernel

def box36647_5_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram348_run0 0 0 4 5 (120189499548353) true).map Grid.toRows)
def box36647_5_gram348_right : Option (Grid 11) := box36647_5_gram348_rightRows.map Grid.ofRows
theorem box36647_5_gram348_right_eq : splitChild? row36647Orientation.signs box36647_5_gram348_run0 0 0 4 5 (120189499548353) true = box36647_5_gram348_right := by decide +kernel

def box36647_5_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram338_right.bind (run row36647Orientation.signs 8 0x954121509154715495415041745140515041a45140515041))).map Grid.toRows)
def box36647_5_gram390_run0 : Option (Grid 11) := box36647_5_gram390_run0Rows.map Grid.ofRows
theorem box36647_5_gram390_run0_eq : (box36647_5_gram338_right.bind (run row36647Orientation.signs 8 0x954121509154715495415041745140515041a45140515041)) = box36647_5_gram390_run0 := by decide +kernel

def box36647_5_gram390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram390_run0.bind (run row36647Orientation.signs 4 0x9541215091547154))).map Grid.toRows)
def box36647_5_gram390_run8 : Option (Grid 11) := box36647_5_gram390_run8Rows.map Grid.ofRows
theorem box36647_5_gram390_run8_eq : (box36647_5_gram390_run0.bind (run row36647Orientation.signs 4 0x9541215091547154)) = box36647_5_gram390_run8 := by decide +kernel

theorem box36647_5_gram390_run : box36647_5_gram338_right.bind (run row36647Orientation.signs 12 0x954121509154715495415041745140515041a45140515041) = box36647_5_gram390_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x954121509154715495415041745140515041a45140515041 box36647_5_gram390_run0_eq (box36647_5_gram390_run8_eq)

def box36647_5_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram390_run8 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram390_left : Option (Grid 11) := box36647_5_gram390_leftRows.map Grid.ofRows
theorem box36647_5_gram390_left_eq : splitChild? row36647Orientation.signs box36647_5_gram390_run8 0 0 4 6 (-145725307807677) false = box36647_5_gram390_left := by decide +kernel

def box36647_5_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram390_run8 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram390_right : Option (Grid 11) := box36647_5_gram390_rightRows.map Grid.ofRows
theorem box36647_5_gram390_right_eq : splitChild? row36647Orientation.signs box36647_5_gram390_run8 0 0 4 6 (-145725307807677) true = box36647_5_gram390_right := by decide +kernel

def box36647_5_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram337_right.bind (run row36647Orientation.signs 2 0x92767652))).map Grid.toRows)
def box36647_5_gram419_run0 : Option (Grid 11) := box36647_5_gram419_run0Rows.map Grid.ofRows
theorem box36647_5_gram419_run0_eq : (box36647_5_gram337_right.bind (run row36647Orientation.signs 2 0x92767652)) = box36647_5_gram419_run0 := by decide +kernel

theorem box36647_5_gram419_run : box36647_5_gram337_right.bind (run row36647Orientation.signs 2 0x92767652) = box36647_5_gram419_run0 :=
  box36647_5_gram419_run0_eq

def box36647_5_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram419_run0 0 0 4 5 (145725307807677) false).map Grid.toRows)
def box36647_5_gram419_left : Option (Grid 11) := box36647_5_gram419_leftRows.map Grid.ofRows
theorem box36647_5_gram419_left_eq : splitChild? row36647Orientation.signs box36647_5_gram419_run0 0 0 4 5 (145725307807677) false = box36647_5_gram419_left := by decide +kernel

def box36647_5_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram419_run0 0 0 4 5 (145725307807677) true).map Grid.toRows)
def box36647_5_gram419_right : Option (Grid 11) := box36647_5_gram419_rightRows.map Grid.ofRows
theorem box36647_5_gram419_right_eq : splitChild? row36647Orientation.signs box36647_5_gram419_run0 0 0 4 5 (145725307807677) true = box36647_5_gram419_right := by decide +kernel

theorem box36647_5_gram420_run : box36647_5_gram419_left.bind (run row36647Orientation.signs 0 0x0) = box36647_5_gram419_left :=
  run_from_zero row36647Orientation.signs 0 box36647_5_gram419_left

def box36647_5_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram419_left 0 0 4 6 (-145725307807677) false).map Grid.toRows)
def box36647_5_gram420_left : Option (Grid 11) := box36647_5_gram420_leftRows.map Grid.ofRows
theorem box36647_5_gram420_left_eq : splitChild? row36647Orientation.signs box36647_5_gram419_left 0 0 4 6 (-145725307807677) false = box36647_5_gram420_left := by decide +kernel

def box36647_5_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram419_left 0 0 4 6 (-145725307807677) true).map Grid.toRows)
def box36647_5_gram420_right : Option (Grid 11) := box36647_5_gram420_rightRows.map Grid.ofRows
theorem box36647_5_gram420_right_eq : splitChild? row36647Orientation.signs box36647_5_gram419_left 0 0 4 6 (-145725307807677) true = box36647_5_gram420_right := by decide +kernel

def box36647_5_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram420_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
def box36647_5_gram421_run0 : Option (Grid 11) := box36647_5_gram421_run0Rows.map Grid.ofRows
theorem box36647_5_gram421_run0_eq : (box36647_5_gram420_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_5_gram421_run0 := by decide +kernel

theorem box36647_5_gram421_run : box36647_5_gram420_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_5_gram421_run0 :=
  box36647_5_gram421_run0_eq

def box36647_5_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram421_run0 0 0 5 6 (145725307807677) false).map Grid.toRows)
def box36647_5_gram421_left : Option (Grid 11) := box36647_5_gram421_leftRows.map Grid.ofRows
theorem box36647_5_gram421_left_eq : splitChild? row36647Orientation.signs box36647_5_gram421_run0 0 0 5 6 (145725307807677) false = box36647_5_gram421_left := by decide +kernel

def box36647_5_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram421_run0 0 0 5 6 (145725307807677) true).map Grid.toRows)
def box36647_5_gram421_right : Option (Grid 11) := box36647_5_gram421_rightRows.map Grid.ofRows
theorem box36647_5_gram421_right_eq : splitChild? row36647Orientation.signs box36647_5_gram421_run0 0 0 5 6 (145725307807677) true = box36647_5_gram421_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order11StressFaces
