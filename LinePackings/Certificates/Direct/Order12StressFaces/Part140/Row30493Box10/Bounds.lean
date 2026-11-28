module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30493 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30493_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30493Pattern row30493Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box30493_10_start : Option (Grid 12) := box30493_10_startRows.map Grid.ofRows
theorem box30493_10_start_eq : (some (angleStart row30493Pattern row30493Cuts (207482242207841, 207851678114774))) = box30493_10_start := by decide +kernel

def box30493_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_start.bind (run row30493Orientation.signs 2 0xb1655061))).map Grid.toRows)
def box30493_10_gram0_run0 : Option (Grid 12) := box30493_10_gram0_run0Rows.map Grid.ofRows
theorem box30493_10_gram0_run0_eq : (box30493_10_start.bind (run row30493Orientation.signs 2 0xb1655061)) = box30493_10_gram0_run0 := by decide +kernel

theorem box30493_10_gram0_run : box30493_10_start.bind (run row30493Orientation.signs 2 0xb1655061) = box30493_10_gram0_run0 :=
  box30493_10_gram0_run0_eq

def box30493_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram0_run0 0 0 3 5 (-116128698489512) false).map Grid.toRows)
def box30493_10_gram0_left : Option (Grid 12) := box30493_10_gram0_leftRows.map Grid.ofRows
theorem box30493_10_gram0_left_eq : splitChild? row30493Orientation.signs box30493_10_gram0_run0 0 0 3 5 (-116128698489512) false = box30493_10_gram0_left := by decide +kernel

def box30493_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram0_run0 0 0 3 5 (-116128698489512) true).map Grid.toRows)
def box30493_10_gram0_right : Option (Grid 12) := box30493_10_gram0_rightRows.map Grid.ofRows
theorem box30493_10_gram0_right_eq : splitChild? row30493Orientation.signs box30493_10_gram0_run0 0 0 3 5 (-116128698489512) true = box30493_10_gram0_right := by decide +kernel

theorem box30493_10_gram16_run : box30493_10_gram0_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram0_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram0_right

def box30493_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram0_right 0 0 2 3 (102714295925801) false).map Grid.toRows)
def box30493_10_gram16_left : Option (Grid 12) := box30493_10_gram16_leftRows.map Grid.ofRows
theorem box30493_10_gram16_left_eq : splitChild? row30493Orientation.signs box30493_10_gram0_right 0 0 2 3 (102714295925801) false = box30493_10_gram16_left := by decide +kernel

def box30493_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram0_right 0 0 2 3 (102714295925801) true).map Grid.toRows)
def box30493_10_gram16_right : Option (Grid 12) := box30493_10_gram16_rightRows.map Grid.ofRows
theorem box30493_10_gram16_right_eq : splitChild? row30493Orientation.signs box30493_10_gram0_right 0 0 2 3 (102714295925801) true = box30493_10_gram16_right := by decide +kernel

theorem box30493_10_gram17_run : box30493_10_gram16_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram16_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram16_left

def box30493_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram16_left 0 0 3 5 (-70267208676881) false).map Grid.toRows)
def box30493_10_gram17_left : Option (Grid 12) := box30493_10_gram17_leftRows.map Grid.ofRows
theorem box30493_10_gram17_left_eq : splitChild? row30493Orientation.signs box30493_10_gram16_left 0 0 3 5 (-70267208676881) false = box30493_10_gram17_left := by decide +kernel

def box30493_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram16_left 0 0 3 5 (-70267208676881) true).map Grid.toRows)
def box30493_10_gram17_right : Option (Grid 12) := box30493_10_gram17_rightRows.map Grid.ofRows
theorem box30493_10_gram17_right_eq : splitChild? row30493Orientation.signs box30493_10_gram16_left 0 0 3 5 (-70267208676881) true = box30493_10_gram17_right := by decide +kernel

theorem box30493_10_gram18_run : box30493_10_gram17_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram17_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram17_left

def box30493_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram17_left 0 0 2 3 (63560007395025) false).map Grid.toRows)
def box30493_10_gram18_left : Option (Grid 12) := box30493_10_gram18_leftRows.map Grid.ofRows
theorem box30493_10_gram18_left_eq : splitChild? row30493Orientation.signs box30493_10_gram17_left 0 0 2 3 (63560007395025) false = box30493_10_gram18_left := by decide +kernel

def box30493_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram17_left 0 0 2 3 (63560007395025) true).map Grid.toRows)
def box30493_10_gram18_right : Option (Grid 12) := box30493_10_gram18_rightRows.map Grid.ofRows
theorem box30493_10_gram18_right_eq : splitChild? row30493Orientation.signs box30493_10_gram17_left 0 0 2 3 (63560007395025) true = box30493_10_gram18_right := by decide +kernel

theorem box30493_10_gram20_run : box30493_10_gram18_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram18_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram18_right

def box30493_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram18_right 0 0 3 5 (-93197953583197) false).map Grid.toRows)
def box30493_10_gram20_left : Option (Grid 12) := box30493_10_gram20_leftRows.map Grid.ofRows
theorem box30493_10_gram20_left_eq : splitChild? row30493Orientation.signs box30493_10_gram18_right 0 0 3 5 (-93197953583197) false = box30493_10_gram20_left := by decide +kernel

def box30493_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram18_right 0 0 3 5 (-93197953583197) true).map Grid.toRows)
def box30493_10_gram20_right : Option (Grid 12) := box30493_10_gram20_rightRows.map Grid.ofRows
theorem box30493_10_gram20_right_eq : splitChild? row30493Orientation.signs box30493_10_gram18_right 0 0 3 5 (-93197953583197) true = box30493_10_gram20_right := by decide +kernel

def box30493_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram20_left.bind (run row30493Orientation.signs 1 0xb361))).map Grid.toRows)
def box30493_10_gram21_run0 : Option (Grid 12) := box30493_10_gram21_run0Rows.map Grid.ofRows
theorem box30493_10_gram21_run0_eq : (box30493_10_gram20_left.bind (run row30493Orientation.signs 1 0xb361)) = box30493_10_gram21_run0 := by decide +kernel

theorem box30493_10_gram21_run : box30493_10_gram20_left.bind (run row30493Orientation.signs 1 0xb361) = box30493_10_gram21_run0 :=
  box30493_10_gram21_run0_eq

def box30493_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram21_run0 0 0 2 3 (83137151660413) false).map Grid.toRows)
def box30493_10_gram21_left : Option (Grid 12) := box30493_10_gram21_leftRows.map Grid.ofRows
theorem box30493_10_gram21_left_eq : splitChild? row30493Orientation.signs box30493_10_gram21_run0 0 0 2 3 (83137151660413) false = box30493_10_gram21_left := by decide +kernel

def box30493_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram21_run0 0 0 2 3 (83137151660413) true).map Grid.toRows)
def box30493_10_gram21_right : Option (Grid 12) := box30493_10_gram21_rightRows.map Grid.ofRows
theorem box30493_10_gram21_right_eq : splitChild? row30493Orientation.signs box30493_10_gram21_run0 0 0 2 3 (83137151660413) true = box30493_10_gram21_right := by decide +kernel

theorem box30493_10_gram72_run : box30493_10_gram20_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram20_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram20_right

def box30493_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram20_right 0 0 2 3 (83137151660413) false).map Grid.toRows)
def box30493_10_gram72_left : Option (Grid 12) := box30493_10_gram72_leftRows.map Grid.ofRows
theorem box30493_10_gram72_left_eq : splitChild? row30493Orientation.signs box30493_10_gram20_right 0 0 2 3 (83137151660413) false = box30493_10_gram72_left := by decide +kernel

def box30493_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram20_right 0 0 2 3 (83137151660413) true).map Grid.toRows)
def box30493_10_gram72_right : Option (Grid 12) := box30493_10_gram72_rightRows.map Grid.ofRows
theorem box30493_10_gram72_right_eq : splitChild? row30493Orientation.signs box30493_10_gram20_right 0 0 2 3 (83137151660413) true = box30493_10_gram72_right := by decide +kernel

def box30493_10_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram72_right.bind (run row30493Orientation.signs 3 0x872095327032))).map Grid.toRows)
def box30493_10_gram96_run0 : Option (Grid 12) := box30493_10_gram96_run0Rows.map Grid.ofRows
theorem box30493_10_gram96_run0_eq : (box30493_10_gram72_right.bind (run row30493Orientation.signs 3 0x872095327032)) = box30493_10_gram96_run0 := by decide +kernel

theorem box30493_10_gram96_run : box30493_10_gram72_right.bind (run row30493Orientation.signs 3 0x872095327032) = box30493_10_gram96_run0 :=
  box30493_10_gram96_run0_eq

def box30493_10_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram96_run0 0 0 3 5 (-81732581130039) false).map Grid.toRows)
def box30493_10_gram96_left : Option (Grid 12) := box30493_10_gram96_leftRows.map Grid.ofRows
theorem box30493_10_gram96_left_eq : splitChild? row30493Orientation.signs box30493_10_gram96_run0 0 0 3 5 (-81732581130039) false = box30493_10_gram96_left := by decide +kernel

def box30493_10_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram96_run0 0 0 3 5 (-81732581130039) true).map Grid.toRows)
def box30493_10_gram96_right : Option (Grid 12) := box30493_10_gram96_rightRows.map Grid.ofRows
theorem box30493_10_gram96_right_eq : splitChild? row30493Orientation.signs box30493_10_gram96_run0 0 0 3 5 (-81732581130039) true = box30493_10_gram96_right := by decide +kernel

theorem box30493_10_gram127_run : box30493_10_gram17_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram17_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram17_right

def box30493_10_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram17_right 0 0 2 3 (63560007395025) false).map Grid.toRows)
def box30493_10_gram127_left : Option (Grid 12) := box30493_10_gram127_leftRows.map Grid.ofRows
theorem box30493_10_gram127_left_eq : splitChild? row30493Orientation.signs box30493_10_gram17_right 0 0 2 3 (63560007395025) false = box30493_10_gram127_left := by decide +kernel

def box30493_10_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram17_right 0 0 2 3 (63560007395025) true).map Grid.toRows)
def box30493_10_gram127_right : Option (Grid 12) := box30493_10_gram127_rightRows.map Grid.ofRows
theorem box30493_10_gram127_right_eq : splitChild? row30493Orientation.signs box30493_10_gram17_right 0 0 2 3 (63560007395025) true = box30493_10_gram127_right := by decide +kernel

def box30493_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram127_right.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_10_gram129_run0 : Option (Grid 12) := box30493_10_gram129_run0Rows.map Grid.ofRows
theorem box30493_10_gram129_run0_eq : (box30493_10_gram127_right.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram129_run0 := by decide +kernel

theorem box30493_10_gram129_run : box30493_10_gram127_right.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram129_run0 :=
  box30493_10_gram129_run0_eq

def box30493_10_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram129_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
def box30493_10_gram129_left : Option (Grid 12) := box30493_10_gram129_leftRows.map Grid.ofRows
theorem box30493_10_gram129_left_eq : splitChild? row30493Orientation.signs box30493_10_gram129_run0 0 0 3 5 (-47336463770566) false = box30493_10_gram129_left := by decide +kernel

def box30493_10_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram129_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
def box30493_10_gram129_right : Option (Grid 12) := box30493_10_gram129_rightRows.map Grid.ofRows
theorem box30493_10_gram129_right_eq : splitChild? row30493Orientation.signs box30493_10_gram129_run0 0 0 3 5 (-47336463770566) true = box30493_10_gram129_right := by decide +kernel

theorem box30493_10_gram130_run : box30493_10_gram129_left.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram129_left :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram129_left

def box30493_10_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram129_left 0 0 2 3 (83137151660413) false).map Grid.toRows)
def box30493_10_gram130_left : Option (Grid 12) := box30493_10_gram130_leftRows.map Grid.ofRows
theorem box30493_10_gram130_left_eq : splitChild? row30493Orientation.signs box30493_10_gram129_left 0 0 2 3 (83137151660413) false = box30493_10_gram130_left := by decide +kernel

def box30493_10_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram129_left 0 0 2 3 (83137151660413) true).map Grid.toRows)
def box30493_10_gram130_right : Option (Grid 12) := box30493_10_gram130_rightRows.map Grid.ofRows
theorem box30493_10_gram130_right_eq : splitChild? row30493Orientation.signs box30493_10_gram129_left 0 0 2 3 (83137151660413) true = box30493_10_gram130_right := by decide +kernel

theorem box30493_10_gram140_run : box30493_10_gram130_right.bind (run row30493Orientation.signs 0 0x0) = box30493_10_gram130_right :=
  run_from_zero row30493Orientation.signs 0 box30493_10_gram130_right

def box30493_10_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram130_right 0 0 3 5 (-58801836223724) false).map Grid.toRows)
def box30493_10_gram140_left : Option (Grid 12) := box30493_10_gram140_leftRows.map Grid.ofRows
theorem box30493_10_gram140_left_eq : splitChild? row30493Orientation.signs box30493_10_gram130_right 0 0 3 5 (-58801836223724) false = box30493_10_gram140_left := by decide +kernel

def box30493_10_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram130_right 0 0 3 5 (-58801836223724) true).map Grid.toRows)
def box30493_10_gram140_right : Option (Grid 12) := box30493_10_gram140_rightRows.map Grid.ofRows
theorem box30493_10_gram140_right_eq : splitChild? row30493Orientation.signs box30493_10_gram130_right 0 0 3 5 (-58801836223724) true = box30493_10_gram140_right := by decide +kernel

def box30493_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram16_right.bind (run row30493Orientation.signs 2 0x98322130))).map Grid.toRows)
def box30493_10_gram168_run0 : Option (Grid 12) := box30493_10_gram168_run0Rows.map Grid.ofRows
theorem box30493_10_gram168_run0_eq : (box30493_10_gram16_right.bind (run row30493Orientation.signs 2 0x98322130)) = box30493_10_gram168_run0 := by decide +kernel

theorem box30493_10_gram168_run : box30493_10_gram16_right.bind (run row30493Orientation.signs 2 0x98322130) = box30493_10_gram168_run0 :=
  box30493_10_gram168_run0_eq

def box30493_10_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram168_run0 0 0 3 5 (-70267208676881) false).map Grid.toRows)
def box30493_10_gram168_left : Option (Grid 12) := box30493_10_gram168_leftRows.map Grid.ofRows
theorem box30493_10_gram168_left_eq : splitChild? row30493Orientation.signs box30493_10_gram168_run0 0 0 3 5 (-70267208676881) false = box30493_10_gram168_left := by decide +kernel

def box30493_10_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram168_run0 0 0 3 5 (-70267208676881) true).map Grid.toRows)
def box30493_10_gram168_right : Option (Grid 12) := box30493_10_gram168_rightRows.map Grid.ofRows
theorem box30493_10_gram168_right_eq : splitChild? row30493Orientation.signs box30493_10_gram168_run0 0 0 3 5 (-70267208676881) true = box30493_10_gram168_right := by decide +kernel

def box30493_10_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram168_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
def box30493_10_gram186_run0 : Option (Grid 12) := box30493_10_gram186_run0Rows.map Grid.ofRows
theorem box30493_10_gram186_run0_eq : (box30493_10_gram168_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_10_gram186_run0 := by decide +kernel

theorem box30493_10_gram186_run : box30493_10_gram168_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_10_gram186_run0 :=
  box30493_10_gram186_run0_eq

def box30493_10_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram186_run0 0 0 2 3 (134603853777524) false).map Grid.toRows)
def box30493_10_gram186_left : Option (Grid 12) := box30493_10_gram186_leftRows.map Grid.ofRows
theorem box30493_10_gram186_left_eq : splitChild? row30493Orientation.signs box30493_10_gram186_run0 0 0 2 3 (134603853777524) false = box30493_10_gram186_left := by decide +kernel

def box30493_10_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram186_run0 0 0 2 3 (134603853777524) true).map Grid.toRows)
def box30493_10_gram186_right : Option (Grid 12) := box30493_10_gram186_rightRows.map Grid.ofRows
theorem box30493_10_gram186_right_eq : splitChild? row30493Orientation.signs box30493_10_gram186_run0 0 0 2 3 (134603853777524) true = box30493_10_gram186_right := by decide +kernel

def box30493_10_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_10_gram186_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
def box30493_10_gram187_run0 : Option (Grid 12) := box30493_10_gram187_run0Rows.map Grid.ofRows
theorem box30493_10_gram187_run0_eq : (box30493_10_gram186_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_10_gram187_run0 := by decide +kernel

theorem box30493_10_gram187_run : box30493_10_gram186_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_10_gram187_run0 :=
  box30493_10_gram187_run0_eq

def box30493_10_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram187_run0 0 0 3 5 (-47336463770566) false).map Grid.toRows)
def box30493_10_gram187_left : Option (Grid 12) := box30493_10_gram187_leftRows.map Grid.ofRows
theorem box30493_10_gram187_left_eq : splitChild? row30493Orientation.signs box30493_10_gram187_run0 0 0 3 5 (-47336463770566) false = box30493_10_gram187_left := by decide +kernel

def box30493_10_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_10_gram187_run0 0 0 3 5 (-47336463770566) true).map Grid.toRows)
def box30493_10_gram187_right : Option (Grid 12) := box30493_10_gram187_rightRows.map Grid.ofRows
theorem box30493_10_gram187_right_eq : splitChild? row30493Orientation.signs box30493_10_gram187_run0 0 0 3 5 (-47336463770566) true = box30493_10_gram187_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
