module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27970 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box27970_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27970Pattern row27970Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box27970_10_start : Option (Grid 12) := box27970_10_startRows.map Grid.ofRows
theorem box27970_10_start_eq : (some (angleStart row27970Pattern row27970Cuts (207482242207841, 207851678114774))) = box27970_10_start := by decide +kernel

def box27970_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_start.bind (run row27970Orientation.signs 11 0x32102130321021303210a09321303210b286a3958271))).map Grid.toRows)
def box27970_10_gram0_run0 : Option (Grid 12) := box27970_10_gram0_run0Rows.map Grid.ofRows
theorem box27970_10_gram0_run0_eq : (box27970_10_start.bind (run row27970Orientation.signs 11 0x32102130321021303210a09321303210b286a3958271)) = box27970_10_gram0_run0 := by decide +kernel

theorem box27970_10_gram0_run : box27970_10_start.bind (run row27970Orientation.signs 11 0x32102130321021303210a09321303210b286a3958271) = box27970_10_gram0_run0 :=
  box27970_10_gram0_run0_eq

def box27970_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram0_run0 0 0 3 11 (-116128698489512) false).map Grid.toRows)
def box27970_10_gram0_left : Option (Grid 12) := box27970_10_gram0_leftRows.map Grid.ofRows
theorem box27970_10_gram0_left_eq : splitChild? row27970Orientation.signs box27970_10_gram0_run0 0 0 3 11 (-116128698489512) false = box27970_10_gram0_left := by decide +kernel

def box27970_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram0_run0 0 0 3 11 (-116128698489512) true).map Grid.toRows)
def box27970_10_gram0_right : Option (Grid 12) := box27970_10_gram0_rightRows.map Grid.ofRows
theorem box27970_10_gram0_right_eq : splitChild? row27970Orientation.signs box27970_10_gram0_run0 0 0 3 11 (-116128698489512) true = box27970_10_gram0_right := by decide +kernel

theorem box27970_10_gram1_run : box27970_10_gram0_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram0_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram0_left

def box27970_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram0_left 0 0 1 11 (81055390458147) false).map Grid.toRows)
def box27970_10_gram1_left : Option (Grid 12) := box27970_10_gram1_leftRows.map Grid.ofRows
theorem box27970_10_gram1_left_eq : splitChild? row27970Orientation.signs box27970_10_gram0_left 0 0 1 11 (81055390458147) false = box27970_10_gram1_left := by decide +kernel

def box27970_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram0_left 0 0 1 11 (81055390458147) true).map Grid.toRows)
def box27970_10_gram1_right : Option (Grid 12) := box27970_10_gram1_rightRows.map Grid.ofRows
theorem box27970_10_gram1_right_eq : splitChild? row27970Orientation.signs box27970_10_gram0_left 0 0 1 11 (81055390458147) true = box27970_10_gram1_right := by decide +kernel

theorem box27970_10_gram2_run : box27970_10_gram1_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram1_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram1_left

def box27970_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram1_left 0 0 3 11 (-161990188302143) false).map Grid.toRows)
def box27970_10_gram2_left : Option (Grid 12) := box27970_10_gram2_leftRows.map Grid.ofRows
theorem box27970_10_gram2_left_eq : splitChild? row27970Orientation.signs box27970_10_gram1_left 0 0 3 11 (-161990188302143) false = box27970_10_gram2_left := by decide +kernel

def box27970_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram1_left 0 0 3 11 (-161990188302143) true).map Grid.toRows)
def box27970_10_gram2_right : Option (Grid 12) := box27970_10_gram2_rightRows.map Grid.ofRows
theorem box27970_10_gram2_right_eq : splitChild? row27970Orientation.signs box27970_10_gram1_left 0 0 3 11 (-161990188302143) true = box27970_10_gram2_right := by decide +kernel

theorem box27970_10_gram12_run : box27970_10_gram2_right.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram2_right :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram2_right

def box27970_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram2_right 0 0 1 11 (52730554661198) false).map Grid.toRows)
def box27970_10_gram12_left : Option (Grid 12) := box27970_10_gram12_leftRows.map Grid.ofRows
theorem box27970_10_gram12_left_eq : splitChild? row27970Orientation.signs box27970_10_gram2_right 0 0 1 11 (52730554661198) false = box27970_10_gram12_left := by decide +kernel

def box27970_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram2_right 0 0 1 11 (52730554661198) true).map Grid.toRows)
def box27970_10_gram12_right : Option (Grid 12) := box27970_10_gram12_rightRows.map Grid.ofRows
theorem box27970_10_gram12_right_eq : splitChild? row27970Orientation.signs box27970_10_gram2_right 0 0 1 11 (52730554661198) true = box27970_10_gram12_right := by decide +kernel

def box27970_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram0_right.bind (run row27970Orientation.signs 1 0xb093))).map Grid.toRows)
def box27970_10_gram52_run0 : Option (Grid 12) := box27970_10_gram52_run0Rows.map Grid.ofRows
theorem box27970_10_gram52_run0_eq : (box27970_10_gram0_right.bind (run row27970Orientation.signs 1 0xb093)) = box27970_10_gram52_run0 := by decide +kernel

theorem box27970_10_gram52_run : box27970_10_gram0_right.bind (run row27970Orientation.signs 1 0xb093) = box27970_10_gram52_run0 :=
  box27970_10_gram52_run0_eq

def box27970_10_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram52_run0 0 0 1 11 (113523452323222) false).map Grid.toRows)
def box27970_10_gram52_left : Option (Grid 12) := box27970_10_gram52_leftRows.map Grid.ofRows
theorem box27970_10_gram52_left_eq : splitChild? row27970Orientation.signs box27970_10_gram52_run0 0 0 1 11 (113523452323222) false = box27970_10_gram52_left := by decide +kernel

def box27970_10_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram52_run0 0 0 1 11 (113523452323222) true).map Grid.toRows)
def box27970_10_gram52_right : Option (Grid 12) := box27970_10_gram52_rightRows.map Grid.ofRows
theorem box27970_10_gram52_right_eq : splitChild? row27970Orientation.signs box27970_10_gram52_run0 0 0 1 11 (113523452323222) true = box27970_10_gram52_right := by decide +kernel

theorem box27970_10_gram53_run : box27970_10_gram52_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram52_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram52_left

def box27970_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram52_left 0 0 3 11 (-70267208676881) false).map Grid.toRows)
def box27970_10_gram53_left : Option (Grid 12) := box27970_10_gram53_leftRows.map Grid.ofRows
theorem box27970_10_gram53_left_eq : splitChild? row27970Orientation.signs box27970_10_gram52_left 0 0 3 11 (-70267208676881) false = box27970_10_gram53_left := by decide +kernel

def box27970_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram52_left 0 0 3 11 (-70267208676881) true).map Grid.toRows)
def box27970_10_gram53_right : Option (Grid 12) := box27970_10_gram53_rightRows.map Grid.ofRows
theorem box27970_10_gram53_right_eq : splitChild? row27970Orientation.signs box27970_10_gram52_left 0 0 3 11 (-70267208676881) true = box27970_10_gram53_right := by decide +kernel

theorem box27970_10_gram54_run : box27970_10_gram53_left.bind (run row27970Orientation.signs 0 0x0) = box27970_10_gram53_left :=
  run_from_zero row27970Orientation.signs 0 box27970_10_gram53_left

def box27970_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram53_left 0 0 1 11 (68964585593736) false).map Grid.toRows)
def box27970_10_gram54_left : Option (Grid 12) := box27970_10_gram54_leftRows.map Grid.ofRows
theorem box27970_10_gram54_left_eq : splitChild? row27970Orientation.signs box27970_10_gram53_left 0 0 1 11 (68964585593736) false = box27970_10_gram54_left := by decide +kernel

def box27970_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram53_left 0 0 1 11 (68964585593736) true).map Grid.toRows)
def box27970_10_gram54_right : Option (Grid 12) := box27970_10_gram54_rightRows.map Grid.ofRows
theorem box27970_10_gram54_right_eq : splitChild? row27970Orientation.signs box27970_10_gram53_left 0 0 1 11 (68964585593736) true = box27970_10_gram54_right := by decide +kernel

def box27970_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_10_gram54_right.bind (run row27970Orientation.signs 1 0xb451))).map Grid.toRows)
def box27970_10_gram72_run0 : Option (Grid 12) := box27970_10_gram72_run0Rows.map Grid.ofRows
theorem box27970_10_gram72_run0_eq : (box27970_10_gram54_right.bind (run row27970Orientation.signs 1 0xb451)) = box27970_10_gram72_run0 := by decide +kernel

theorem box27970_10_gram72_run : box27970_10_gram54_right.bind (run row27970Orientation.signs 1 0xb451) = box27970_10_gram72_run0 :=
  box27970_10_gram72_run0_eq

def box27970_10_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram72_run0 0 0 3 11 (-93197953583197) false).map Grid.toRows)
def box27970_10_gram72_left : Option (Grid 12) := box27970_10_gram72_leftRows.map Grid.ofRows
theorem box27970_10_gram72_left_eq : splitChild? row27970Orientation.signs box27970_10_gram72_run0 0 0 3 11 (-93197953583197) false = box27970_10_gram72_left := by decide +kernel

def box27970_10_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_10_gram72_run0 0 0 3 11 (-93197953583197) true).map Grid.toRows)
def box27970_10_gram72_right : Option (Grid 12) := box27970_10_gram72_rightRows.map Grid.ofRows
theorem box27970_10_gram72_right_eq : splitChild? row27970Orientation.signs box27970_10_gram72_run0 0 0 3 11 (-93197953583197) true = box27970_10_gram72_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
