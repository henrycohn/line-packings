module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21110Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21110 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21110_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21110Pattern row21110Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
def box21110_10_start : Option (Grid 12) := box21110_10_startRows.map Grid.ofRows
theorem box21110_10_start_eq : (some (angleStart row21110Pattern row21110Cuts (207482242207841, 207851678114774))) = box21110_10_start := by decide +kernel

def box21110_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_10_start.bind (run row21110Orientation.signs 5 0x90438531634054206310))).map Grid.toRows)
def box21110_10_gram0_run0 : Option (Grid 12) := box21110_10_gram0_run0Rows.map Grid.ofRows
theorem box21110_10_gram0_run0_eq : (box21110_10_start.bind (run row21110Orientation.signs 5 0x90438531634054206310)) = box21110_10_gram0_run0 := by decide +kernel

theorem box21110_10_gram0_run : box21110_10_start.bind (run row21110Orientation.signs 5 0x90438531634054206310) = box21110_10_gram0_run0 :=
  box21110_10_gram0_run0_eq

def box21110_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram0_run0 0 0 0 7 (128225606570011) false).map Grid.toRows)
def box21110_10_gram0_left : Option (Grid 12) := box21110_10_gram0_leftRows.map Grid.ofRows
theorem box21110_10_gram0_left_eq : splitChild? row21110Orientation.signs box21110_10_gram0_run0 0 0 0 7 (128225606570011) false = box21110_10_gram0_left := by decide +kernel

def box21110_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram0_run0 0 0 0 7 (128225606570011) true).map Grid.toRows)
def box21110_10_gram0_right : Option (Grid 12) := box21110_10_gram0_rightRows.map Grid.ofRows
theorem box21110_10_gram0_right_eq : splitChild? row21110Orientation.signs box21110_10_gram0_run0 0 0 0 7 (128225606570011) true = box21110_10_gram0_right := by decide +kernel

def box21110_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_10_gram0_right.bind (run row21110Orientation.signs 8 0x21303210215321303210215321303210))).map Grid.toRows)
def box21110_10_gram4_run0 : Option (Grid 12) := box21110_10_gram4_run0Rows.map Grid.ofRows
theorem box21110_10_gram4_run0_eq : (box21110_10_gram0_right.bind (run row21110Orientation.signs 8 0x21303210215321303210215321303210)) = box21110_10_gram4_run0 := by decide +kernel

theorem box21110_10_gram4_run : box21110_10_gram0_right.bind (run row21110Orientation.signs 8 0x21303210215321303210215321303210) = box21110_10_gram4_run0 :=
  box21110_10_gram4_run0_eq

def box21110_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_run0 0 0 0 7 (168038642342392) false).map Grid.toRows)
def box21110_10_gram4_left : Option (Grid 12) := box21110_10_gram4_leftRows.map Grid.ofRows
theorem box21110_10_gram4_left_eq : splitChild? row21110Orientation.signs box21110_10_gram4_run0 0 0 0 7 (168038642342392) false = box21110_10_gram4_left := by decide +kernel

def box21110_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_run0 0 0 0 7 (168038642342392) true).map Grid.toRows)
def box21110_10_gram4_right : Option (Grid 12) := box21110_10_gram4_rightRows.map Grid.ofRows
theorem box21110_10_gram4_right_eq : splitChild? row21110Orientation.signs box21110_10_gram4_run0 0 0 0 7 (168038642342392) true = box21110_10_gram4_right := by decide +kernel

theorem box21110_10_gram5_run : box21110_10_gram4_left.bind (run row21110Orientation.signs 0 0x0) = box21110_10_gram4_left :=
  run_from_zero row21110Orientation.signs 0 box21110_10_gram4_left

def box21110_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_left 0 0 1 2 (84284520515654) false).map Grid.toRows)
def box21110_10_gram5_left : Option (Grid 12) := box21110_10_gram5_leftRows.map Grid.ofRows
theorem box21110_10_gram5_left_eq : splitChild? row21110Orientation.signs box21110_10_gram4_left 0 0 1 2 (84284520515654) false = box21110_10_gram5_left := by decide +kernel

def box21110_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_left 0 0 1 2 (84284520515654) true).map Grid.toRows)
def box21110_10_gram5_right : Option (Grid 12) := box21110_10_gram5_rightRows.map Grid.ofRows
theorem box21110_10_gram5_right_eq : splitChild? row21110Orientation.signs box21110_10_gram4_left 0 0 1 2 (84284520515654) true = box21110_10_gram5_right := by decide +kernel

theorem box21110_10_gram24_run : box21110_10_gram4_right.bind (run row21110Orientation.signs 0 0x0) = box21110_10_gram4_right :=
  run_from_zero row21110Orientation.signs 0 box21110_10_gram4_right

def box21110_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_right 0 0 1 2 (84284520515654) false).map Grid.toRows)
def box21110_10_gram24_left : Option (Grid 12) := box21110_10_gram24_leftRows.map Grid.ofRows
theorem box21110_10_gram24_left_eq : splitChild? row21110Orientation.signs box21110_10_gram4_right 0 0 1 2 (84284520515654) false = box21110_10_gram24_left := by decide +kernel

def box21110_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram4_right 0 0 1 2 (84284520515654) true).map Grid.toRows)
def box21110_10_gram24_right : Option (Grid 12) := box21110_10_gram24_rightRows.map Grid.ofRows
theorem box21110_10_gram24_right_eq : splitChild? row21110Orientation.signs box21110_10_gram4_right 0 0 1 2 (84284520515654) true = box21110_10_gram24_right := by decide +kernel

def box21110_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_10_gram24_left.bind (run row21110Orientation.signs 2 0x92535321))).map Grid.toRows)
def box21110_10_gram25_run0 : Option (Grid 12) := box21110_10_gram25_run0Rows.map Grid.ofRows
theorem box21110_10_gram25_run0_eq : (box21110_10_gram24_left.bind (run row21110Orientation.signs 2 0x92535321)) = box21110_10_gram25_run0 := by decide +kernel

theorem box21110_10_gram25_run : box21110_10_gram24_left.bind (run row21110Orientation.signs 2 0x92535321) = box21110_10_gram25_run0 :=
  box21110_10_gram25_run0_eq

def box21110_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram25_run0 0 0 0 7 (187945160228583) false).map Grid.toRows)
def box21110_10_gram25_left : Option (Grid 12) := box21110_10_gram25_leftRows.map Grid.ofRows
theorem box21110_10_gram25_left_eq : splitChild? row21110Orientation.signs box21110_10_gram25_run0 0 0 0 7 (187945160228583) false = box21110_10_gram25_left := by decide +kernel

def box21110_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram25_run0 0 0 0 7 (187945160228583) true).map Grid.toRows)
def box21110_10_gram25_right : Option (Grid 12) := box21110_10_gram25_rightRows.map Grid.ofRows
theorem box21110_10_gram25_right_eq : splitChild? row21110Orientation.signs box21110_10_gram25_run0 0 0 0 7 (187945160228583) true = box21110_10_gram25_right := by decide +kernel

def box21110_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21110_10_gram24_right.bind (run row21110Orientation.signs 12 0x213032106540213054103210502121303210846321303210))).map Grid.toRows)
def box21110_10_gram44_run0 : Option (Grid 12) := box21110_10_gram44_run0Rows.map Grid.ofRows
theorem box21110_10_gram44_run0_eq : (box21110_10_gram24_right.bind (run row21110Orientation.signs 12 0x213032106540213054103210502121303210846321303210)) = box21110_10_gram44_run0 := by decide +kernel

theorem box21110_10_gram44_run : box21110_10_gram24_right.bind (run row21110Orientation.signs 12 0x213032106540213054103210502121303210846321303210) = box21110_10_gram44_run0 :=
  box21110_10_gram44_run0_eq

def box21110_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram44_run0 0 0 0 7 (187945160228583) false).map Grid.toRows)
def box21110_10_gram44_left : Option (Grid 12) := box21110_10_gram44_leftRows.map Grid.ofRows
theorem box21110_10_gram44_left_eq : splitChild? row21110Orientation.signs box21110_10_gram44_run0 0 0 0 7 (187945160228583) false = box21110_10_gram44_left := by decide +kernel

def box21110_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21110Orientation.signs box21110_10_gram44_run0 0 0 0 7 (187945160228583) true).map Grid.toRows)
def box21110_10_gram44_right : Option (Grid 12) := box21110_10_gram44_rightRows.map Grid.ofRows
theorem box21110_10_gram44_right_eq : splitChild? row21110Orientation.signs box21110_10_gram44_run0 0 0 0 7 (187945160228583) true = box21110_10_gram44_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
