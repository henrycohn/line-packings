module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23068 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23068_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23068Pattern row23068Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
def box23068_9_start : Option (Grid 12) := box23068_9_startRows.map Grid.ofRows
theorem box23068_9_start_eq : (some (angleStart row23068Pattern row23068Cuts (207112806300908, 207482242207841))) = box23068_9_start := by decide +kernel

def box23068_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_start.bind (run row23068Orientation.signs 3 0xa581b4814390))).map Grid.toRows)
def box23068_9_gram0_run0 : Option (Grid 12) := box23068_9_gram0_run0Rows.map Grid.ofRows
theorem box23068_9_gram0_run0_eq : (box23068_9_start.bind (run row23068Orientation.signs 3 0xa581b4814390)) = box23068_9_gram0_run0 := by decide +kernel

theorem box23068_9_gram0_run : box23068_9_start.bind (run row23068Orientation.signs 3 0xa581b4814390) = box23068_9_gram0_run0 :=
  box23068_9_gram0_run0_eq

def box23068_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram0_run0 0 0 1 11 (82468015116110) false).map Grid.toRows)
def box23068_9_gram0_left : Option (Grid 12) := box23068_9_gram0_leftRows.map Grid.ofRows
theorem box23068_9_gram0_left_eq : splitChild? row23068Orientation.signs box23068_9_gram0_run0 0 0 1 11 (82468015116110) false = box23068_9_gram0_left := by decide +kernel

def box23068_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram0_run0 0 0 1 11 (82468015116110) true).map Grid.toRows)
def box23068_9_gram0_right : Option (Grid 12) := box23068_9_gram0_rightRows.map Grid.ofRows
theorem box23068_9_gram0_right_eq : splitChild? row23068Orientation.signs box23068_9_gram0_run0 0 0 1 11 (82468015116110) true = box23068_9_gram0_right := by decide +kernel

def box23068_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23068_9_gram1_run0 : Option (Grid 12) := box23068_9_gram1_run0Rows.map Grid.ofRows
theorem box23068_9_gram1_run0_eq : (box23068_9_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23068_9_gram1_run0 := by decide +kernel

theorem box23068_9_gram1_run : box23068_9_gram0_left.bind (run row23068Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23068_9_gram1_run0 :=
  box23068_9_gram1_run0_eq

def box23068_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram1_run0 0 0 0 5 (164496331078376) false).map Grid.toRows)
def box23068_9_gram1_left : Option (Grid 12) := box23068_9_gram1_leftRows.map Grid.ofRows
theorem box23068_9_gram1_left_eq : splitChild? row23068Orientation.signs box23068_9_gram1_run0 0 0 0 5 (164496331078376) false = box23068_9_gram1_left := by decide +kernel

def box23068_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram1_run0 0 0 0 5 (164496331078376) true).map Grid.toRows)
def box23068_9_gram1_right : Option (Grid 12) := box23068_9_gram1_rightRows.map Grid.ofRows
theorem box23068_9_gram1_right_eq : splitChild? row23068Orientation.signs box23068_9_gram1_run0 0 0 0 5 (164496331078376) true = box23068_9_gram1_right := by decide +kernel

theorem box23068_9_gram3_run : box23068_9_gram1_right.bind (run row23068Orientation.signs 0 0x0) = box23068_9_gram1_right :=
  run_from_zero row23068Orientation.signs 0 box23068_9_gram1_right

def box23068_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram1_right 0 0 1 11 (52892710989012) false).map Grid.toRows)
def box23068_9_gram3_left : Option (Grid 12) := box23068_9_gram3_leftRows.map Grid.ofRows
theorem box23068_9_gram3_left_eq : splitChild? row23068Orientation.signs box23068_9_gram1_right 0 0 1 11 (52892710989012) false = box23068_9_gram3_left := by decide +kernel

def box23068_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram1_right 0 0 1 11 (52892710989012) true).map Grid.toRows)
def box23068_9_gram3_right : Option (Grid 12) := box23068_9_gram3_rightRows.map Grid.ofRows
theorem box23068_9_gram3_right_eq : splitChild? row23068Orientation.signs box23068_9_gram1_right 0 0 1 11 (52892710989012) true = box23068_9_gram3_right := by decide +kernel

def box23068_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram3_right.bind (run row23068Orientation.signs 4 0x712061b5703285b1))).map Grid.toRows)
def box23068_9_gram17_run0 : Option (Grid 12) := box23068_9_gram17_run0Rows.map Grid.ofRows
theorem box23068_9_gram17_run0_eq : (box23068_9_gram3_right.bind (run row23068Orientation.signs 4 0x712061b5703285b1)) = box23068_9_gram17_run0 := by decide +kernel

theorem box23068_9_gram17_run : box23068_9_gram3_right.bind (run row23068Orientation.signs 4 0x712061b5703285b1) = box23068_9_gram17_run0 :=
  box23068_9_gram17_run0_eq

def box23068_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram17_run0 0 0 0 5 (185989286643108) false).map Grid.toRows)
def box23068_9_gram17_left : Option (Grid 12) := box23068_9_gram17_leftRows.map Grid.ofRows
theorem box23068_9_gram17_left_eq : splitChild? row23068Orientation.signs box23068_9_gram17_run0 0 0 0 5 (185989286643108) false = box23068_9_gram17_left := by decide +kernel

def box23068_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram17_run0 0 0 0 5 (185989286643108) true).map Grid.toRows)
def box23068_9_gram17_right : Option (Grid 12) := box23068_9_gram17_rightRows.map Grid.ofRows
theorem box23068_9_gram17_right_eq : splitChild? row23068Orientation.signs box23068_9_gram17_run0 0 0 0 5 (185989286643108) true = box23068_9_gram17_right := by decide +kernel

def box23068_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram0_right.bind (run row23068Orientation.signs 14 0x502121303210b1852153321021303210215321303210215321303210))).map Grid.toRows)
def box23068_9_gram40_run0 : Option (Grid 12) := box23068_9_gram40_run0Rows.map Grid.ofRows
theorem box23068_9_gram40_run0_eq : (box23068_9_gram0_right.bind (run row23068Orientation.signs 14 0x502121303210b1852153321021303210215321303210215321303210)) = box23068_9_gram40_run0 := by decide +kernel

theorem box23068_9_gram40_run : box23068_9_gram0_right.bind (run row23068Orientation.signs 14 0x502121303210b1852153321021303210215321303210215321303210) = box23068_9_gram40_run0 :=
  box23068_9_gram40_run0_eq

def box23068_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram40_run0 0 0 0 5 (164496331078376) false).map Grid.toRows)
def box23068_9_gram40_left : Option (Grid 12) := box23068_9_gram40_leftRows.map Grid.ofRows
theorem box23068_9_gram40_left_eq : splitChild? row23068Orientation.signs box23068_9_gram40_run0 0 0 0 5 (164496331078376) false = box23068_9_gram40_left := by decide +kernel

def box23068_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram40_run0 0 0 0 5 (164496331078376) true).map Grid.toRows)
def box23068_9_gram40_right : Option (Grid 12) := box23068_9_gram40_rightRows.map Grid.ofRows
theorem box23068_9_gram40_right_eq : splitChild? row23068Orientation.signs box23068_9_gram40_run0 0 0 0 5 (164496331078376) true = box23068_9_gram40_right := by decide +kernel

def box23068_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram40_right.bind (run row23068Orientation.signs 7 0x2153213032102153213032102153))).map Grid.toRows)
def box23068_9_gram42_run0 : Option (Grid 12) := box23068_9_gram42_run0Rows.map Grid.ofRows
theorem box23068_9_gram42_run0_eq : (box23068_9_gram40_right.bind (run row23068Orientation.signs 7 0x2153213032102153213032102153)) = box23068_9_gram42_run0 := by decide +kernel

theorem box23068_9_gram42_run : box23068_9_gram40_right.bind (run row23068Orientation.signs 7 0x2153213032102153213032102153) = box23068_9_gram42_run0 :=
  box23068_9_gram42_run0_eq

def box23068_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram42_run0 0 0 1 11 (110714753509728) false).map Grid.toRows)
def box23068_9_gram42_left : Option (Grid 12) := box23068_9_gram42_leftRows.map Grid.ofRows
theorem box23068_9_gram42_left_eq : splitChild? row23068Orientation.signs box23068_9_gram42_run0 0 0 1 11 (110714753509728) false = box23068_9_gram42_left := by decide +kernel

def box23068_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram42_run0 0 0 1 11 (110714753509728) true).map Grid.toRows)
def box23068_9_gram42_right : Option (Grid 12) := box23068_9_gram42_rightRows.map Grid.ofRows
theorem box23068_9_gram42_right_eq : splitChild? row23068Orientation.signs box23068_9_gram42_run0 0 0 1 11 (110714753509728) true = box23068_9_gram42_right := by decide +kernel

def box23068_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_9_gram42_left.bind (run row23068Orientation.signs 3 0x7120703285b1))).map Grid.toRows)
def box23068_9_gram43_run0 : Option (Grid 12) := box23068_9_gram43_run0Rows.map Grid.ofRows
theorem box23068_9_gram43_run0_eq : (box23068_9_gram42_left.bind (run row23068Orientation.signs 3 0x7120703285b1)) = box23068_9_gram43_run0 := by decide +kernel

theorem box23068_9_gram43_run : box23068_9_gram42_left.bind (run row23068Orientation.signs 3 0x7120703285b1) = box23068_9_gram43_run0 :=
  box23068_9_gram43_run0_eq

def box23068_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram43_run0 0 0 0 5 (185989286643108) false).map Grid.toRows)
def box23068_9_gram43_left : Option (Grid 12) := box23068_9_gram43_leftRows.map Grid.ofRows
theorem box23068_9_gram43_left_eq : splitChild? row23068Orientation.signs box23068_9_gram43_run0 0 0 0 5 (185989286643108) false = box23068_9_gram43_left := by decide +kernel

def box23068_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_9_gram43_run0 0 0 0 5 (185989286643108) true).map Grid.toRows)
def box23068_9_gram43_right : Option (Grid 12) := box23068_9_gram43_rightRows.map Grid.ofRows
theorem box23068_9_gram43_right_eq : splitChild? row23068Orientation.signs box23068_9_gram43_run0 0 0 0 5 (185989286643108) true = box23068_9_gram43_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
