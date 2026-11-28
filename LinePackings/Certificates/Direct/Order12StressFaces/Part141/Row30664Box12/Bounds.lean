module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30664Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30664 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box30664_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30664Pattern row30664Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box30664_12_start : Option (Grid 12) := box30664_12_startRows.map Grid.ofRows
theorem box30664_12_start_eq : (some (angleStart row30664Pattern row30664Cuts (209329421742506, 209698857649439))) = box30664_12_start := by decide +kernel

def box30664_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_start.bind (run row30664Orientation.signs 4 0x7042a6b853a8b963))).map Grid.toRows)
def box30664_12_gram0_run0 : Option (Grid 12) := box30664_12_gram0_run0Rows.map Grid.ofRows
theorem box30664_12_gram0_run0_eq : (box30664_12_start.bind (run row30664Orientation.signs 4 0x7042a6b853a8b963)) = box30664_12_gram0_run0 := by decide +kernel

theorem box30664_12_gram0_run : box30664_12_start.bind (run row30664Orientation.signs 4 0x7042a6b853a8b963) = box30664_12_gram0_run0 :=
  box30664_12_gram0_run0_eq

def box30664_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram0_run0 0 0 6 7 (119787614801520) false).map Grid.toRows)
def box30664_12_gram0_left : Option (Grid 12) := box30664_12_gram0_leftRows.map Grid.ofRows
theorem box30664_12_gram0_left_eq : splitChild? row30664Orientation.signs box30664_12_gram0_run0 0 0 6 7 (119787614801520) false = box30664_12_gram0_left := by decide +kernel

def box30664_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram0_run0 0 0 6 7 (119787614801520) true).map Grid.toRows)
def box30664_12_gram0_right : Option (Grid 12) := box30664_12_gram0_rightRows.map Grid.ofRows
theorem box30664_12_gram0_right_eq : splitChild? row30664Orientation.signs box30664_12_gram0_run0 0 0 6 7 (119787614801520) true = box30664_12_gram0_right := by decide +kernel

theorem box30664_12_gram1_run : box30664_12_gram0_left.bind (run row30664Orientation.signs 0 0x0) = box30664_12_gram0_left :=
  run_from_zero row30664Orientation.signs 0 box30664_12_gram0_left

def box30664_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram0_left 0 0 9 11 (-130934955505240) false).map Grid.toRows)
def box30664_12_gram1_left : Option (Grid 12) := box30664_12_gram1_leftRows.map Grid.ofRows
theorem box30664_12_gram1_left_eq : splitChild? row30664Orientation.signs box30664_12_gram0_left 0 0 9 11 (-130934955505240) false = box30664_12_gram1_left := by decide +kernel

def box30664_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram0_left 0 0 9 11 (-130934955505240) true).map Grid.toRows)
def box30664_12_gram1_right : Option (Grid 12) := box30664_12_gram1_rightRows.map Grid.ofRows
theorem box30664_12_gram1_right_eq : splitChild? row30664Orientation.signs box30664_12_gram0_left 0 0 9 11 (-130934955505240) true = box30664_12_gram1_right := by decide +kernel

theorem box30664_12_gram2_run : box30664_12_gram1_left.bind (run row30664Orientation.signs 0 0x0) = box30664_12_gram1_left :=
  run_from_zero row30664Orientation.signs 0 box30664_12_gram1_left

def box30664_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram1_left 0 0 6 7 (74831993377561) false).map Grid.toRows)
def box30664_12_gram2_left : Option (Grid 12) := box30664_12_gram2_leftRows.map Grid.ofRows
theorem box30664_12_gram2_left_eq : splitChild? row30664Orientation.signs box30664_12_gram1_left 0 0 6 7 (74831993377561) false = box30664_12_gram2_left := by decide +kernel

def box30664_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram1_left 0 0 6 7 (74831993377561) true).map Grid.toRows)
def box30664_12_gram2_right : Option (Grid 12) := box30664_12_gram2_rightRows.map Grid.ofRows
theorem box30664_12_gram2_right_eq : splitChild? row30664Orientation.signs box30664_12_gram1_left 0 0 6 7 (74831993377561) true = box30664_12_gram2_right := by decide +kernel

def box30664_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram2_right.bind (run row30664Orientation.signs 1 0xb276))).map Grid.toRows)
def box30664_12_gram4_run0 : Option (Grid 12) := box30664_12_gram4_run0Rows.map Grid.ofRows
theorem box30664_12_gram4_run0_eq : (box30664_12_gram2_right.bind (run row30664Orientation.signs 1 0xb276)) = box30664_12_gram4_run0 := by decide +kernel

theorem box30664_12_gram4_run : box30664_12_gram2_right.bind (run row30664Orientation.signs 1 0xb276) = box30664_12_gram4_run0 :=
  box30664_12_gram4_run0_eq

def box30664_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram4_run0 0 0 9 11 (-170316906577340) false).map Grid.toRows)
def box30664_12_gram4_left : Option (Grid 12) := box30664_12_gram4_leftRows.map Grid.ofRows
theorem box30664_12_gram4_left_eq : splitChild? row30664Orientation.signs box30664_12_gram4_run0 0 0 9 11 (-170316906577340) false = box30664_12_gram4_left := by decide +kernel

def box30664_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram4_run0 0 0 9 11 (-170316906577340) true).map Grid.toRows)
def box30664_12_gram4_right : Option (Grid 12) := box30664_12_gram4_rightRows.map Grid.ofRows
theorem box30664_12_gram4_right_eq : splitChild? row30664Orientation.signs box30664_12_gram4_run0 0 0 9 11 (-170316906577340) true = box30664_12_gram4_right := by decide +kernel

def box30664_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram4_left.bind (run row30664Orientation.signs 1 0x97b6))).map Grid.toRows)
def box30664_12_gram5_run0 : Option (Grid 12) := box30664_12_gram5_run0Rows.map Grid.ofRows
theorem box30664_12_gram5_run0_eq : (box30664_12_gram4_left.bind (run row30664Orientation.signs 1 0x97b6)) = box30664_12_gram5_run0 := by decide +kernel

theorem box30664_12_gram5_run : box30664_12_gram4_left.bind (run row30664Orientation.signs 1 0x97b6) = box30664_12_gram5_run0 :=
  box30664_12_gram5_run0_eq

def box30664_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram5_run0 0 0 6 7 (97309804089540) false).map Grid.toRows)
def box30664_12_gram5_left : Option (Grid 12) := box30664_12_gram5_leftRows.map Grid.ofRows
theorem box30664_12_gram5_left_eq : splitChild? row30664Orientation.signs box30664_12_gram5_run0 0 0 6 7 (97309804089540) false = box30664_12_gram5_left := by decide +kernel

def box30664_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram5_run0 0 0 6 7 (97309804089540) true).map Grid.toRows)
def box30664_12_gram5_right : Option (Grid 12) := box30664_12_gram5_rightRows.map Grid.ofRows
theorem box30664_12_gram5_right_eq : splitChild? row30664Orientation.signs box30664_12_gram5_run0 0 0 6 7 (97309804089540) true = box30664_12_gram5_right := by decide +kernel

def box30664_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram0_right.bind (run row30664Orientation.signs 1 0x73b6))).map Grid.toRows)
def box30664_12_gram52_run0 : Option (Grid 12) := box30664_12_gram52_run0Rows.map Grid.ofRows
theorem box30664_12_gram52_run0_eq : (box30664_12_gram0_right.bind (run row30664Orientation.signs 1 0x73b6)) = box30664_12_gram52_run0 := by decide +kernel

theorem box30664_12_gram52_run : box30664_12_gram0_right.bind (run row30664Orientation.signs 1 0x73b6) = box30664_12_gram52_run0 :=
  box30664_12_gram52_run0_eq

def box30664_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram52_run0 0 0 9 11 (-130934955505240) false).map Grid.toRows)
def box30664_12_gram52_left : Option (Grid 12) := box30664_12_gram52_leftRows.map Grid.ofRows
theorem box30664_12_gram52_left_eq : splitChild? row30664Orientation.signs box30664_12_gram52_run0 0 0 9 11 (-130934955505240) false = box30664_12_gram52_left := by decide +kernel

def box30664_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram52_run0 0 0 9 11 (-130934955505240) true).map Grid.toRows)
def box30664_12_gram52_right : Option (Grid 12) := box30664_12_gram52_rightRows.map Grid.ofRows
theorem box30664_12_gram52_right_eq : splitChild? row30664Orientation.signs box30664_12_gram52_run0 0 0 9 11 (-130934955505240) true = box30664_12_gram52_right := by decide +kernel

theorem box30664_12_gram53_run : box30664_12_gram52_left.bind (run row30664Orientation.signs 0 0x0) = box30664_12_gram52_left :=
  run_from_zero row30664Orientation.signs 0 box30664_12_gram52_left

def box30664_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram52_left 0 0 6 7 (164743236225479) false).map Grid.toRows)
def box30664_12_gram53_left : Option (Grid 12) := box30664_12_gram53_leftRows.map Grid.ofRows
theorem box30664_12_gram53_left_eq : splitChild? row30664Orientation.signs box30664_12_gram52_left 0 0 6 7 (164743236225479) false = box30664_12_gram53_left := by decide +kernel

def box30664_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram52_left 0 0 6 7 (164743236225479) true).map Grid.toRows)
def box30664_12_gram53_right : Option (Grid 12) := box30664_12_gram53_rightRows.map Grid.ofRows
theorem box30664_12_gram53_right_eq : splitChild? row30664Orientation.signs box30664_12_gram52_left 0 0 6 7 (164743236225479) true = box30664_12_gram53_right := by decide +kernel

def box30664_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram53_left.bind (run row30664Orientation.signs 2 0x73b6b276))).map Grid.toRows)
def box30664_12_gram54_run0 : Option (Grid 12) := box30664_12_gram54_run0Rows.map Grid.ofRows
theorem box30664_12_gram54_run0_eq : (box30664_12_gram53_left.bind (run row30664Orientation.signs 2 0x73b6b276)) = box30664_12_gram54_run0 := by decide +kernel

theorem box30664_12_gram54_run : box30664_12_gram53_left.bind (run row30664Orientation.signs 2 0x73b6b276) = box30664_12_gram54_run0 :=
  box30664_12_gram54_run0_eq

def box30664_12_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram54_run0 0 0 9 11 (-170316906577340) false).map Grid.toRows)
def box30664_12_gram54_left : Option (Grid 12) := box30664_12_gram54_leftRows.map Grid.ofRows
theorem box30664_12_gram54_left_eq : splitChild? row30664Orientation.signs box30664_12_gram54_run0 0 0 9 11 (-170316906577340) false = box30664_12_gram54_left := by decide +kernel

def box30664_12_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram54_run0 0 0 9 11 (-170316906577340) true).map Grid.toRows)
def box30664_12_gram54_right : Option (Grid 12) := box30664_12_gram54_rightRows.map Grid.ofRows
theorem box30664_12_gram54_right_eq : splitChild? row30664Orientation.signs box30664_12_gram54_run0 0 0 9 11 (-170316906577340) true = box30664_12_gram54_right := by decide +kernel

def box30664_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30664_12_gram54_left.bind (run row30664Orientation.signs 7 0xb07264b7b4737092a6b997b6b596))).map Grid.toRows)
def box30664_12_gram55_run0 : Option (Grid 12) := box30664_12_gram55_run0Rows.map Grid.ofRows
theorem box30664_12_gram55_run0_eq : (box30664_12_gram54_left.bind (run row30664Orientation.signs 7 0xb07264b7b4737092a6b997b6b596)) = box30664_12_gram55_run0 := by decide +kernel

theorem box30664_12_gram55_run : box30664_12_gram54_left.bind (run row30664Orientation.signs 7 0xb07264b7b4737092a6b997b6b596) = box30664_12_gram55_run0 :=
  box30664_12_gram55_run0_eq

def box30664_12_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram55_run0 0 0 6 7 (142265425513499) false).map Grid.toRows)
def box30664_12_gram55_left : Option (Grid 12) := box30664_12_gram55_leftRows.map Grid.ofRows
theorem box30664_12_gram55_left_eq : splitChild? row30664Orientation.signs box30664_12_gram55_run0 0 0 6 7 (142265425513499) false = box30664_12_gram55_left := by decide +kernel

def box30664_12_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30664Orientation.signs box30664_12_gram55_run0 0 0 6 7 (142265425513499) true).map Grid.toRows)
def box30664_12_gram55_right : Option (Grid 12) := box30664_12_gram55_rightRows.map Grid.ofRows
theorem box30664_12_gram55_right_eq : splitChild? row30664Orientation.signs box30664_12_gram55_run0 0 0 6 7 (142265425513499) true = box30664_12_gram55_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
