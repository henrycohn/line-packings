module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
def box30493_11_start : Option (Grid 12) := box30493_11_startRows.map Grid.ofRows
theorem box30493_11_start_eq : (some (angleStart row30493Pattern row30493Cuts (207851678114774, 208221114021707))) = box30493_11_start := by decide +kernel

def box30493_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_11_gram0_run0 : Option (Grid 12) := box30493_11_gram0_run0Rows.map Grid.ofRows
theorem box30493_11_gram0_run0_eq : (box30493_11_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_11_gram0_run0 := by decide +kernel

theorem box30493_11_gram0_run : box30493_11_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_11_gram0_run0 :=
  box30493_11_gram0_run0_eq

def box30493_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram0_run0 0 0 3 5 (-116858542213403) false).map Grid.toRows)
def box30493_11_gram0_left : Option (Grid 12) := box30493_11_gram0_leftRows.map Grid.ofRows
theorem box30493_11_gram0_left_eq : splitChild? row30493Orientation.signs box30493_11_gram0_run0 0 0 3 5 (-116858542213403) false = box30493_11_gram0_left := by decide +kernel

def box30493_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram0_run0 0 0 3 5 (-116858542213403) true).map Grid.toRows)
def box30493_11_gram0_right : Option (Grid 12) := box30493_11_gram0_rightRows.map Grid.ofRows
theorem box30493_11_gram0_right_eq : splitChild? row30493Orientation.signs box30493_11_gram0_run0 0 0 3 5 (-116858542213403) true = box30493_11_gram0_right := by decide +kernel

theorem box30493_11_gram14_run : box30493_11_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram0_right

def box30493_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram0_right 0 0 2 3 (102540643550480) false).map Grid.toRows)
def box30493_11_gram14_left : Option (Grid 12) := box30493_11_gram14_leftRows.map Grid.ofRows
theorem box30493_11_gram14_left_eq : splitChild? row30493Orientation.signs box30493_11_gram0_right 0 0 2 3 (102540643550480) false = box30493_11_gram14_left := by decide +kernel

def box30493_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram0_right 0 0 2 3 (102540643550480) true).map Grid.toRows)
def box30493_11_gram14_right : Option (Grid 12) := box30493_11_gram14_rightRows.map Grid.ofRows
theorem box30493_11_gram14_right_eq : splitChild? row30493Orientation.signs box30493_11_gram0_right 0 0 2 3 (102540643550480) true = box30493_11_gram14_right := by decide +kernel

theorem box30493_11_gram15_run : box30493_11_gram14_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram14_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram14_left

def box30493_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram14_left 0 0 3 5 (-71177256309251) false).map Grid.toRows)
def box30493_11_gram15_left : Option (Grid 12) := box30493_11_gram15_leftRows.map Grid.ofRows
theorem box30493_11_gram15_left_eq : splitChild? row30493Orientation.signs box30493_11_gram14_left 0 0 3 5 (-71177256309251) false = box30493_11_gram15_left := by decide +kernel

def box30493_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram14_left 0 0 3 5 (-71177256309251) true).map Grid.toRows)
def box30493_11_gram15_right : Option (Grid 12) := box30493_11_gram15_rightRows.map Grid.ofRows
theorem box30493_11_gram15_right_eq : splitChild? row30493Orientation.signs box30493_11_gram14_left 0 0 3 5 (-71177256309251) true = box30493_11_gram15_right := by decide +kernel

theorem box30493_11_gram16_run : box30493_11_gram15_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram15_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram15_left

def box30493_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram15_left 0 0 2 3 (64018306977789) false).map Grid.toRows)
def box30493_11_gram16_left : Option (Grid 12) := box30493_11_gram16_leftRows.map Grid.ofRows
theorem box30493_11_gram16_left_eq : splitChild? row30493Orientation.signs box30493_11_gram15_left 0 0 2 3 (64018306977789) false = box30493_11_gram16_left := by decide +kernel

def box30493_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram15_left 0 0 2 3 (64018306977789) true).map Grid.toRows)
def box30493_11_gram16_right : Option (Grid 12) := box30493_11_gram16_rightRows.map Grid.ofRows
theorem box30493_11_gram16_right_eq : splitChild? row30493Orientation.signs box30493_11_gram15_left 0 0 2 3 (64018306977789) true = box30493_11_gram16_right := by decide +kernel

theorem box30493_11_gram18_run : box30493_11_gram16_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram16_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram16_right

def box30493_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram16_right 0 0 3 5 (-94017899261327) false).map Grid.toRows)
def box30493_11_gram18_left : Option (Grid 12) := box30493_11_gram18_leftRows.map Grid.ofRows
theorem box30493_11_gram18_left_eq : splitChild? row30493Orientation.signs box30493_11_gram16_right 0 0 3 5 (-94017899261327) false = box30493_11_gram18_left := by decide +kernel

def box30493_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram16_right 0 0 3 5 (-94017899261327) true).map Grid.toRows)
def box30493_11_gram18_right : Option (Grid 12) := box30493_11_gram18_rightRows.map Grid.ofRows
theorem box30493_11_gram18_right_eq : splitChild? row30493Orientation.signs box30493_11_gram16_right 0 0 3 5 (-94017899261327) true = box30493_11_gram18_right := by decide +kernel

theorem box30493_11_gram19_run : box30493_11_gram18_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram18_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram18_left

def box30493_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram18_left 0 0 2 3 (83279475264134) false).map Grid.toRows)
def box30493_11_gram19_left : Option (Grid 12) := box30493_11_gram19_leftRows.map Grid.ofRows
theorem box30493_11_gram19_left_eq : splitChild? row30493Orientation.signs box30493_11_gram18_left 0 0 2 3 (83279475264134) false = box30493_11_gram19_left := by decide +kernel

def box30493_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram18_left 0 0 2 3 (83279475264134) true).map Grid.toRows)
def box30493_11_gram19_right : Option (Grid 12) := box30493_11_gram19_rightRows.map Grid.ofRows
theorem box30493_11_gram19_right_eq : splitChild? row30493Orientation.signs box30493_11_gram18_left 0 0 2 3 (83279475264134) true = box30493_11_gram19_right := by decide +kernel

def box30493_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram19_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_11_gram20_run0 : Option (Grid 12) := box30493_11_gram20_run0Rows.map Grid.ofRows
theorem box30493_11_gram20_run0_eq : (box30493_11_gram19_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_11_gram20_run0 := by decide +kernel

theorem box30493_11_gram20_run : box30493_11_gram19_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_11_gram20_run0 :=
  box30493_11_gram20_run0_eq

def box30493_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram20_run0 0 0 3 5 (-105438220737365) false).map Grid.toRows)
def box30493_11_gram20_left : Option (Grid 12) := box30493_11_gram20_leftRows.map Grid.ofRows
theorem box30493_11_gram20_left_eq : splitChild? row30493Orientation.signs box30493_11_gram20_run0 0 0 3 5 (-105438220737365) false = box30493_11_gram20_left := by decide +kernel

def box30493_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram20_run0 0 0 3 5 (-105438220737365) true).map Grid.toRows)
def box30493_11_gram20_right : Option (Grid 12) := box30493_11_gram20_rightRows.map Grid.ofRows
theorem box30493_11_gram20_right_eq : splitChild? row30493Orientation.signs box30493_11_gram20_run0 0 0 3 5 (-105438220737365) true = box30493_11_gram20_right := by decide +kernel

theorem box30493_11_gram72_run : box30493_11_gram18_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram18_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram18_right

def box30493_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram18_right 0 0 2 3 (83279475264134) false).map Grid.toRows)
def box30493_11_gram72_left : Option (Grid 12) := box30493_11_gram72_leftRows.map Grid.ofRows
theorem box30493_11_gram72_left_eq : splitChild? row30493Orientation.signs box30493_11_gram18_right 0 0 2 3 (83279475264134) false = box30493_11_gram72_left := by decide +kernel

def box30493_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram18_right 0 0 2 3 (83279475264134) true).map Grid.toRows)
def box30493_11_gram72_right : Option (Grid 12) := box30493_11_gram72_rightRows.map Grid.ofRows
theorem box30493_11_gram72_right_eq : splitChild? row30493Orientation.signs box30493_11_gram18_right 0 0 2 3 (83279475264134) true = box30493_11_gram72_right := by decide +kernel

def box30493_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram72_left.bind (run row30493Orientation.signs 2 0x87207032))).map Grid.toRows)
def box30493_11_gram73_run0 : Option (Grid 12) := box30493_11_gram73_run0Rows.map Grid.ofRows
theorem box30493_11_gram73_run0_eq : (box30493_11_gram72_left.bind (run row30493Orientation.signs 2 0x87207032)) = box30493_11_gram73_run0 := by decide +kernel

theorem box30493_11_gram73_run : box30493_11_gram72_left.bind (run row30493Orientation.signs 2 0x87207032) = box30493_11_gram73_run0 :=
  box30493_11_gram73_run0_eq

def box30493_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_run0 0 0 3 5 (-82597577785289) false).map Grid.toRows)
def box30493_11_gram73_left : Option (Grid 12) := box30493_11_gram73_leftRows.map Grid.ofRows
theorem box30493_11_gram73_left_eq : splitChild? row30493Orientation.signs box30493_11_gram73_run0 0 0 3 5 (-82597577785289) false = box30493_11_gram73_left := by decide +kernel

def box30493_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram73_run0 0 0 3 5 (-82597577785289) true).map Grid.toRows)
def box30493_11_gram73_right : Option (Grid 12) := box30493_11_gram73_rightRows.map Grid.ofRows
theorem box30493_11_gram73_right_eq : splitChild? row30493Orientation.signs box30493_11_gram73_run0 0 0 3 5 (-82597577785289) true = box30493_11_gram73_right := by decide +kernel

def box30493_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram72_right.bind (run row30493Orientation.signs 2 0x95327032))).map Grid.toRows)
def box30493_11_gram96_run0 : Option (Grid 12) := box30493_11_gram96_run0Rows.map Grid.ofRows
theorem box30493_11_gram96_run0_eq : (box30493_11_gram72_right.bind (run row30493Orientation.signs 2 0x95327032)) = box30493_11_gram96_run0 := by decide +kernel

theorem box30493_11_gram96_run : box30493_11_gram72_right.bind (run row30493Orientation.signs 2 0x95327032) = box30493_11_gram96_run0 :=
  box30493_11_gram96_run0_eq

def box30493_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram96_run0 0 0 3 5 (-82597577785289) false).map Grid.toRows)
def box30493_11_gram96_left : Option (Grid 12) := box30493_11_gram96_leftRows.map Grid.ofRows
theorem box30493_11_gram96_left_eq : splitChild? row30493Orientation.signs box30493_11_gram96_run0 0 0 3 5 (-82597577785289) false = box30493_11_gram96_left := by decide +kernel

def box30493_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram96_run0 0 0 3 5 (-82597577785289) true).map Grid.toRows)
def box30493_11_gram96_right : Option (Grid 12) := box30493_11_gram96_rightRows.map Grid.ofRows
theorem box30493_11_gram96_right_eq : splitChild? row30493Orientation.signs box30493_11_gram96_run0 0 0 3 5 (-82597577785289) true = box30493_11_gram96_right := by decide +kernel

theorem box30493_11_gram127_run : box30493_11_gram15_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram15_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram15_right

def box30493_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram15_right 0 0 2 3 (64018306977789) false).map Grid.toRows)
def box30493_11_gram127_left : Option (Grid 12) := box30493_11_gram127_leftRows.map Grid.ofRows
theorem box30493_11_gram127_left_eq : splitChild? row30493Orientation.signs box30493_11_gram15_right 0 0 2 3 (64018306977789) false = box30493_11_gram127_left := by decide +kernel

def box30493_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram15_right 0 0 2 3 (64018306977789) true).map Grid.toRows)
def box30493_11_gram127_right : Option (Grid 12) := box30493_11_gram127_rightRows.map Grid.ofRows
theorem box30493_11_gram127_right_eq : splitChild? row30493Orientation.signs box30493_11_gram15_right 0 0 2 3 (64018306977789) true = box30493_11_gram127_right := by decide +kernel

def box30493_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram127_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_11_gram129_run0 : Option (Grid 12) := box30493_11_gram129_run0Rows.map Grid.ofRows
theorem box30493_11_gram129_run0_eq : (box30493_11_gram127_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_11_gram129_run0 := by decide +kernel

theorem box30493_11_gram129_run : box30493_11_gram127_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_11_gram129_run0 :=
  box30493_11_gram129_run0_eq

def box30493_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram129_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
def box30493_11_gram129_left : Option (Grid 12) := box30493_11_gram129_leftRows.map Grid.ofRows
theorem box30493_11_gram129_left_eq : splitChild? row30493Orientation.signs box30493_11_gram129_run0 0 0 3 5 (-48336613357175) false = box30493_11_gram129_left := by decide +kernel

def box30493_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram129_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
def box30493_11_gram129_right : Option (Grid 12) := box30493_11_gram129_rightRows.map Grid.ofRows
theorem box30493_11_gram129_right_eq : splitChild? row30493Orientation.signs box30493_11_gram129_run0 0 0 3 5 (-48336613357175) true = box30493_11_gram129_right := by decide +kernel

theorem box30493_11_gram130_run : box30493_11_gram129_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram129_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram129_left

def box30493_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram129_left 0 0 2 3 (83279475264134) false).map Grid.toRows)
def box30493_11_gram130_left : Option (Grid 12) := box30493_11_gram130_leftRows.map Grid.ofRows
theorem box30493_11_gram130_left_eq : splitChild? row30493Orientation.signs box30493_11_gram129_left 0 0 2 3 (83279475264134) false = box30493_11_gram130_left := by decide +kernel

def box30493_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram129_left 0 0 2 3 (83279475264134) true).map Grid.toRows)
def box30493_11_gram130_right : Option (Grid 12) := box30493_11_gram130_rightRows.map Grid.ofRows
theorem box30493_11_gram130_right_eq : splitChild? row30493Orientation.signs box30493_11_gram129_left 0 0 2 3 (83279475264134) true = box30493_11_gram130_right := by decide +kernel

theorem box30493_11_gram144_run : box30493_11_gram130_right.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram130_right :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram130_right

def box30493_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram130_right 0 0 3 5 (-59756934833213) false).map Grid.toRows)
def box30493_11_gram144_left : Option (Grid 12) := box30493_11_gram144_leftRows.map Grid.ofRows
theorem box30493_11_gram144_left_eq : splitChild? row30493Orientation.signs box30493_11_gram130_right 0 0 3 5 (-59756934833213) false = box30493_11_gram144_left := by decide +kernel

def box30493_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram130_right 0 0 3 5 (-59756934833213) true).map Grid.toRows)
def box30493_11_gram144_right : Option (Grid 12) := box30493_11_gram144_rightRows.map Grid.ofRows
theorem box30493_11_gram144_right_eq : splitChild? row30493Orientation.signs box30493_11_gram130_right 0 0 3 5 (-59756934833213) true = box30493_11_gram144_right := by decide +kernel

def box30493_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram129_right.bind (run row30493Orientation.signs 3 0xb37550739853))).map Grid.toRows)
def box30493_11_gram165_run0 : Option (Grid 12) := box30493_11_gram165_run0Rows.map Grid.ofRows
theorem box30493_11_gram165_run0_eq : (box30493_11_gram129_right.bind (run row30493Orientation.signs 3 0xb37550739853)) = box30493_11_gram165_run0 := by decide +kernel

theorem box30493_11_gram165_run : box30493_11_gram129_right.bind (run row30493Orientation.signs 3 0xb37550739853) = box30493_11_gram165_run0 :=
  box30493_11_gram165_run0_eq

def box30493_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram165_run0 0 0 2 3 (83279475264134) false).map Grid.toRows)
def box30493_11_gram165_left : Option (Grid 12) := box30493_11_gram165_leftRows.map Grid.ofRows
theorem box30493_11_gram165_left_eq : splitChild? row30493Orientation.signs box30493_11_gram165_run0 0 0 2 3 (83279475264134) false = box30493_11_gram165_left := by decide +kernel

def box30493_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram165_run0 0 0 2 3 (83279475264134) true).map Grid.toRows)
def box30493_11_gram165_right : Option (Grid 12) := box30493_11_gram165_rightRows.map Grid.ofRows
theorem box30493_11_gram165_right_eq : splitChild? row30493Orientation.signs box30493_11_gram165_run0 0 0 2 3 (83279475264134) true = box30493_11_gram165_right := by decide +kernel

def box30493_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram14_right.bind (run row30493Orientation.signs 2 0x98322130))).map Grid.toRows)
def box30493_11_gram176_run0 : Option (Grid 12) := box30493_11_gram176_run0Rows.map Grid.ofRows
theorem box30493_11_gram176_run0_eq : (box30493_11_gram14_right.bind (run row30493Orientation.signs 2 0x98322130)) = box30493_11_gram176_run0 := by decide +kernel

theorem box30493_11_gram176_run : box30493_11_gram14_right.bind (run row30493Orientation.signs 2 0x98322130) = box30493_11_gram176_run0 :=
  box30493_11_gram176_run0_eq

def box30493_11_gram176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram176_run0 0 0 3 5 (-71177256309251) false).map Grid.toRows)
def box30493_11_gram176_left : Option (Grid 12) := box30493_11_gram176_leftRows.map Grid.ofRows
theorem box30493_11_gram176_left_eq : splitChild? row30493Orientation.signs box30493_11_gram176_run0 0 0 3 5 (-71177256309251) false = box30493_11_gram176_left := by decide +kernel

def box30493_11_gram176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram176_run0 0 0 3 5 (-71177256309251) true).map Grid.toRows)
def box30493_11_gram176_right : Option (Grid 12) := box30493_11_gram176_rightRows.map Grid.ofRows
theorem box30493_11_gram176_right_eq : splitChild? row30493Orientation.signs box30493_11_gram176_run0 0 0 3 5 (-71177256309251) true = box30493_11_gram176_right := by decide +kernel

def box30493_11_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram176_right.bind (run row30493Orientation.signs 3 0xb375b3653265))).map Grid.toRows)
def box30493_11_gram192_run0 : Option (Grid 12) := box30493_11_gram192_run0Rows.map Grid.ofRows
theorem box30493_11_gram192_run0_eq : (box30493_11_gram176_right.bind (run row30493Orientation.signs 3 0xb375b3653265)) = box30493_11_gram192_run0 := by decide +kernel

theorem box30493_11_gram192_run : box30493_11_gram176_right.bind (run row30493Orientation.signs 3 0xb375b3653265) = box30493_11_gram192_run0 :=
  box30493_11_gram192_run0_eq

def box30493_11_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram192_run0 0 0 2 3 (133806163852711) false).map Grid.toRows)
def box30493_11_gram192_left : Option (Grid 12) := box30493_11_gram192_leftRows.map Grid.ofRows
theorem box30493_11_gram192_left_eq : splitChild? row30493Orientation.signs box30493_11_gram192_run0 0 0 2 3 (133806163852711) false = box30493_11_gram192_left := by decide +kernel

def box30493_11_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram192_run0 0 0 2 3 (133806163852711) true).map Grid.toRows)
def box30493_11_gram192_right : Option (Grid 12) := box30493_11_gram192_rightRows.map Grid.ofRows
theorem box30493_11_gram192_right_eq : splitChild? row30493Orientation.signs box30493_11_gram192_run0 0 0 2 3 (133806163852711) true = box30493_11_gram192_right := by decide +kernel

def box30493_11_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_11_gram192_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_11_gram193_run0 : Option (Grid 12) := box30493_11_gram193_run0Rows.map Grid.ofRows
theorem box30493_11_gram193_run0_eq : (box30493_11_gram192_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_11_gram193_run0 := by decide +kernel

theorem box30493_11_gram193_run : box30493_11_gram192_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_11_gram193_run0 :=
  box30493_11_gram193_run0_eq

def box30493_11_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram193_run0 0 0 3 5 (-48336613357175) false).map Grid.toRows)
def box30493_11_gram193_left : Option (Grid 12) := box30493_11_gram193_leftRows.map Grid.ofRows
theorem box30493_11_gram193_left_eq : splitChild? row30493Orientation.signs box30493_11_gram193_run0 0 0 3 5 (-48336613357175) false = box30493_11_gram193_left := by decide +kernel

def box30493_11_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram193_run0 0 0 3 5 (-48336613357175) true).map Grid.toRows)
def box30493_11_gram193_right : Option (Grid 12) := box30493_11_gram193_rightRows.map Grid.ofRows
theorem box30493_11_gram193_right_eq : splitChild? row30493Orientation.signs box30493_11_gram193_run0 0 0 3 5 (-48336613357175) true = box30493_11_gram193_right := by decide +kernel

theorem box30493_11_gram194_run : box30493_11_gram193_left.bind (run row30493Orientation.signs 0 0x0) = box30493_11_gram193_left :=
  run_from_zero row30493Orientation.signs 0 box30493_11_gram193_left

def box30493_11_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram193_left 0 0 2 3 (118173403701595) false).map Grid.toRows)
def box30493_11_gram194_left : Option (Grid 12) := box30493_11_gram194_leftRows.map Grid.ofRows
theorem box30493_11_gram194_left_eq : splitChild? row30493Orientation.signs box30493_11_gram193_left 0 0 2 3 (118173403701595) false = box30493_11_gram194_left := by decide +kernel

def box30493_11_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_11_gram193_left 0 0 2 3 (118173403701595) true).map Grid.toRows)
def box30493_11_gram194_right : Option (Grid 12) := box30493_11_gram194_rightRows.map Grid.ofRows
theorem box30493_11_gram194_right_eq : splitChild? row30493Orientation.signs box30493_11_gram193_left 0 0 2 3 (118173403701595) true = box30493_11_gram194_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
