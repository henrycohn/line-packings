module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23860 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23860_20_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23860Pattern row23860Cuts (207482242207841, 207666960161307)))).map Grid.toRows)
def box23860_20_start : Option (Grid 12) := box23860_20_startRows.map Grid.ofRows
theorem box23860_20_start_eq : (some (angleStart row23860Pattern row23860Cuts (207482242207841, 207666960161307))) = box23860_20_start := by decide +kernel

def box23860_20_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_start.bind (run row23860Orientation.signs 3 0x215321303210))).map Grid.toRows)
def box23860_20_gram0_run0 : Option (Grid 12) := box23860_20_gram0_run0Rows.map Grid.ofRows
theorem box23860_20_gram0_run0_eq : (box23860_20_start.bind (run row23860Orientation.signs 3 0x215321303210)) = box23860_20_gram0_run0 := by decide +kernel

theorem box23860_20_gram0_run : box23860_20_start.bind (run row23860Orientation.signs 3 0x215321303210) = box23860_20_gram0_run0 :=
  box23860_20_gram0_run0_eq

def box23860_20_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram0_run0 0 0 1 11 (114566717241984) false).map Grid.toRows)
def box23860_20_gram0_left : Option (Grid 12) := box23860_20_gram0_leftRows.map Grid.ofRows
theorem box23860_20_gram0_left_eq : splitChild? row23860Orientation.signs box23860_20_gram0_run0 0 0 1 11 (114566717241984) false = box23860_20_gram0_left := by decide +kernel

def box23860_20_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram0_run0 0 0 1 11 (114566717241984) true).map Grid.toRows)
def box23860_20_gram0_right : Option (Grid 12) := box23860_20_gram0_rightRows.map Grid.ofRows
theorem box23860_20_gram0_right_eq : splitChild? row23860Orientation.signs box23860_20_gram0_run0 0 0 1 11 (114566717241984) true = box23860_20_gram0_right := by decide +kernel

def box23860_20_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210))).map Grid.toRows)
def box23860_20_gram1_run0 : Option (Grid 12) := box23860_20_gram1_run0Rows.map Grid.ofRows
theorem box23860_20_gram1_run0_eq : (box23860_20_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210)) = box23860_20_gram1_run0 := by decide +kernel

theorem box23860_20_gram1_run : box23860_20_gram0_left.bind (run row23860Orientation.signs 9 0x502121303210215321303210215321303210) = box23860_20_gram1_run0 :=
  box23860_20_gram1_run0_eq

def box23860_20_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram1_run0 0 0 1 11 (69486218053117) false).map Grid.toRows)
def box23860_20_gram1_left : Option (Grid 12) := box23860_20_gram1_leftRows.map Grid.ofRows
theorem box23860_20_gram1_left_eq : splitChild? row23860Orientation.signs box23860_20_gram1_run0 0 0 1 11 (69486218053117) false = box23860_20_gram1_left := by decide +kernel

def box23860_20_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram1_run0 0 0 1 11 (69486218053117) true).map Grid.toRows)
def box23860_20_gram1_right : Option (Grid 12) := box23860_20_gram1_rightRows.map Grid.ofRows
theorem box23860_20_gram1_right_eq : splitChild? row23860Orientation.signs box23860_20_gram1_run0 0 0 1 11 (69486218053117) true = box23860_20_gram1_right := by decide +kernel

theorem box23860_20_gram3_run : box23860_20_gram1_right.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram1_right :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram1_right

def box23860_20_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram1_right 0 0 0 5 (166681907905754) false).map Grid.toRows)
def box23860_20_gram3_left : Option (Grid 12) := box23860_20_gram3_leftRows.map Grid.ofRows
theorem box23860_20_gram3_left_eq : splitChild? row23860Orientation.signs box23860_20_gram1_right 0 0 0 5 (166681907905754) false = box23860_20_gram3_left := by decide +kernel

def box23860_20_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram1_right 0 0 0 5 (166681907905754) true).map Grid.toRows)
def box23860_20_gram3_right : Option (Grid 12) := box23860_20_gram3_rightRows.map Grid.ofRows
theorem box23860_20_gram3_right_eq : splitChild? row23860Orientation.signs box23860_20_gram1_right 0 0 0 5 (166681907905754) true = box23860_20_gram3_right := by decide +kernel

theorem box23860_20_gram5_run : box23860_20_gram3_right.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram3_right :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram3_right

def box23860_20_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram3_right 0 0 1 11 (92026467647550) false).map Grid.toRows)
def box23860_20_gram5_left : Option (Grid 12) := box23860_20_gram5_leftRows.map Grid.ofRows
theorem box23860_20_gram5_left_eq : splitChild? row23860Orientation.signs box23860_20_gram3_right 0 0 1 11 (92026467647550) false = box23860_20_gram5_left := by decide +kernel

def box23860_20_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram3_right 0 0 1 11 (92026467647550) true).map Grid.toRows)
def box23860_20_gram5_right : Option (Grid 12) := box23860_20_gram5_rightRows.map Grid.ofRows
theorem box23860_20_gram5_right_eq : splitChild? row23860Orientation.signs box23860_20_gram3_right 0 0 1 11 (92026467647550) true = box23860_20_gram5_right := by decide +kernel

def box23860_20_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1))).map Grid.toRows)
def box23860_20_gram6_run0 : Option (Grid 12) := box23860_20_gram6_run0Rows.map Grid.ofRows
theorem box23860_20_gram6_run0_eq : (box23860_20_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1)) = box23860_20_gram6_run0 := by decide +kernel

theorem box23860_20_gram6_run : box23860_20_gram5_left.bind (run row23860Orientation.signs 3 0x4381845154b1) = box23860_20_gram6_run0 :=
  box23860_20_gram6_run0_eq

def box23860_20_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram6_run0 0 0 0 5 (187174434033530) false).map Grid.toRows)
def box23860_20_gram6_left : Option (Grid 12) := box23860_20_gram6_leftRows.map Grid.ofRows
theorem box23860_20_gram6_left_eq : splitChild? row23860Orientation.signs box23860_20_gram6_run0 0 0 0 5 (187174434033530) false = box23860_20_gram6_left := by decide +kernel

def box23860_20_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram6_run0 0 0 0 5 (187174434033530) true).map Grid.toRows)
def box23860_20_gram6_right : Option (Grid 12) := box23860_20_gram6_rightRows.map Grid.ofRows
theorem box23860_20_gram6_right_eq : splitChild? row23860Orientation.signs box23860_20_gram6_run0 0 0 0 5 (187174434033530) true = box23860_20_gram6_right := by decide +kernel

theorem box23860_20_gram7_run : box23860_20_gram6_left.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram6_left :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram6_left

def box23860_20_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram6_left 0 0 1 11 (80756342850333) false).map Grid.toRows)
def box23860_20_gram7_left : Option (Grid 12) := box23860_20_gram7_leftRows.map Grid.ofRows
theorem box23860_20_gram7_left_eq : splitChild? row23860Orientation.signs box23860_20_gram6_left 0 0 1 11 (80756342850333) false = box23860_20_gram7_left := by decide +kernel

def box23860_20_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram6_left 0 0 1 11 (80756342850333) true).map Grid.toRows)
def box23860_20_gram7_right : Option (Grid 12) := box23860_20_gram7_rightRows.map Grid.ofRows
theorem box23860_20_gram7_right_eq : splitChild? row23860Orientation.signs box23860_20_gram6_left 0 0 1 11 (80756342850333) true = box23860_20_gram7_right := by decide +kernel

def box23860_20_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram6_right.bind (run row23860Orientation.signs 2 0x95305310))).map Grid.toRows)
def box23860_20_gram26_run0 : Option (Grid 12) := box23860_20_gram26_run0Rows.map Grid.ofRows
theorem box23860_20_gram26_run0_eq : (box23860_20_gram6_right.bind (run row23860Orientation.signs 2 0x95305310)) = box23860_20_gram26_run0 := by decide +kernel

theorem box23860_20_gram26_run : box23860_20_gram6_right.bind (run row23860Orientation.signs 2 0x95305310) = box23860_20_gram26_run0 :=
  box23860_20_gram26_run0_eq

def box23860_20_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram26_run0 0 0 1 11 (80756342850333) false).map Grid.toRows)
def box23860_20_gram26_left : Option (Grid 12) := box23860_20_gram26_leftRows.map Grid.ofRows
theorem box23860_20_gram26_left_eq : splitChild? row23860Orientation.signs box23860_20_gram26_run0 0 0 1 11 (80756342850333) false = box23860_20_gram26_left := by decide +kernel

def box23860_20_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram26_run0 0 0 1 11 (80756342850333) true).map Grid.toRows)
def box23860_20_gram26_right : Option (Grid 12) := box23860_20_gram26_rightRows.map Grid.ofRows
theorem box23860_20_gram26_right_eq : splitChild? row23860Orientation.signs box23860_20_gram26_run0 0 0 1 11 (80756342850333) true = box23860_20_gram26_right := by decide +kernel

def box23860_20_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram5_right.bind (run row23860Orientation.signs 1 0x4381))).map Grid.toRows)
def box23860_20_gram47_run0 : Option (Grid 12) := box23860_20_gram47_run0Rows.map Grid.ofRows
theorem box23860_20_gram47_run0_eq : (box23860_20_gram5_right.bind (run row23860Orientation.signs 1 0x4381)) = box23860_20_gram47_run0 := by decide +kernel

theorem box23860_20_gram47_run : box23860_20_gram5_right.bind (run row23860Orientation.signs 1 0x4381) = box23860_20_gram47_run0 :=
  box23860_20_gram47_run0_eq

def box23860_20_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram47_run0 0 0 0 5 (187174434033530) false).map Grid.toRows)
def box23860_20_gram47_left : Option (Grid 12) := box23860_20_gram47_leftRows.map Grid.ofRows
theorem box23860_20_gram47_left_eq : splitChild? row23860Orientation.signs box23860_20_gram47_run0 0 0 0 5 (187174434033530) false = box23860_20_gram47_left := by decide +kernel

def box23860_20_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram47_run0 0 0 0 5 (187174434033530) true).map Grid.toRows)
def box23860_20_gram47_right : Option (Grid 12) := box23860_20_gram47_rightRows.map Grid.ofRows
theorem box23860_20_gram47_right_eq : splitChild? row23860Orientation.signs box23860_20_gram47_run0 0 0 0 5 (187174434033530) true = box23860_20_gram47_right := by decide +kernel

def box23860_20_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_20_gram0_right.bind (run row23860Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
def box23860_20_gram76_run0 : Option (Grid 12) := box23860_20_gram76_run0Rows.map Grid.ofRows
theorem box23860_20_gram76_run0_eq : (box23860_20_gram0_right.bind (run row23860Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210)) = box23860_20_gram76_run0 := by decide +kernel

theorem box23860_20_gram76_run : box23860_20_gram0_right.bind (run row23860Orientation.signs 19 0x5021213032102153321021303210215321303210215321303210215321303210215321303210) = box23860_20_gram76_run0 :=
  box23860_20_gram76_run0_eq

def box23860_20_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram76_run0 0 0 1 11 (159647216430851) false).map Grid.toRows)
def box23860_20_gram76_left : Option (Grid 12) := box23860_20_gram76_leftRows.map Grid.ofRows
theorem box23860_20_gram76_left_eq : splitChild? row23860Orientation.signs box23860_20_gram76_run0 0 0 1 11 (159647216430851) false = box23860_20_gram76_left := by decide +kernel

def box23860_20_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram76_run0 0 0 1 11 (159647216430851) true).map Grid.toRows)
def box23860_20_gram76_right : Option (Grid 12) := box23860_20_gram76_rightRows.map Grid.ofRows
theorem box23860_20_gram76_right_eq : splitChild? row23860Orientation.signs box23860_20_gram76_run0 0 0 1 11 (159647216430851) true = box23860_20_gram76_right := by decide +kernel

theorem box23860_20_gram77_run : box23860_20_gram76_left.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram76_left :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram76_left

def box23860_20_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram76_left 0 0 0 5 (166681907905754) false).map Grid.toRows)
def box23860_20_gram77_left : Option (Grid 12) := box23860_20_gram77_leftRows.map Grid.ofRows
theorem box23860_20_gram77_left_eq : splitChild? row23860Orientation.signs box23860_20_gram76_left 0 0 0 5 (166681907905754) false = box23860_20_gram77_left := by decide +kernel

def box23860_20_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram76_left 0 0 0 5 (166681907905754) true).map Grid.toRows)
def box23860_20_gram77_right : Option (Grid 12) := box23860_20_gram77_rightRows.map Grid.ofRows
theorem box23860_20_gram77_right_eq : splitChild? row23860Orientation.signs box23860_20_gram76_left 0 0 0 5 (166681907905754) true = box23860_20_gram77_right := by decide +kernel

theorem box23860_20_gram79_run : box23860_20_gram77_right.bind (run row23860Orientation.signs 0 0x0) = box23860_20_gram77_right :=
  run_from_zero row23860Orientation.signs 0 box23860_20_gram77_right

def box23860_20_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram77_right 0 0 1 11 (137106966836417) false).map Grid.toRows)
def box23860_20_gram79_left : Option (Grid 12) := box23860_20_gram79_leftRows.map Grid.ofRows
theorem box23860_20_gram79_left_eq : splitChild? row23860Orientation.signs box23860_20_gram77_right 0 0 1 11 (137106966836417) false = box23860_20_gram79_left := by decide +kernel

def box23860_20_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_20_gram77_right 0 0 1 11 (137106966836417) true).map Grid.toRows)
def box23860_20_gram79_right : Option (Grid 12) := box23860_20_gram79_rightRows.map Grid.ofRows
theorem box23860_20_gram79_right_eq : splitChild? row23860Orientation.signs box23860_20_gram77_right 0 0 1 11 (137106966836417) true = box23860_20_gram79_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
