module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22006Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22006 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box22006_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22006Pattern row22006Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box22006_13_start : Option (Grid 12) := box22006_13_startRows.map Grid.ofRows
theorem box22006_13_start_eq : (some (angleStart row22006Pattern row22006Cuts (209329421742506, 209698857649439))) = box22006_13_start := by decide +kernel

def box22006_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_start.bind (run row22006Orientation.signs 22 0x2153213032102153213032102153213032102153b7628051502121303210a3977385b2852185a64265812130))).map Grid.toRows)
def box22006_13_gram0_run0 : Option (Grid 12) := box22006_13_gram0_run0Rows.map Grid.ofRows
theorem box22006_13_gram0_run0_eq : (box22006_13_start.bind (run row22006Orientation.signs 22 0x2153213032102153213032102153213032102153b7628051502121303210a3977385b2852185a64265812130)) = box22006_13_gram0_run0 := by decide +kernel

theorem box22006_13_gram0_run : box22006_13_start.bind (run row22006Orientation.signs 22 0x2153213032102153213032102153213032102153b7628051502121303210a3977385b2852185a64265812130) = box22006_13_gram0_run0 :=
  box22006_13_gram0_run0_eq

def box22006_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram0_run0 0 0 7 11 (-114391044435157) false).map Grid.toRows)
def box22006_13_gram0_left : Option (Grid 12) := box22006_13_gram0_leftRows.map Grid.ofRows
theorem box22006_13_gram0_left_eq : splitChild? row22006Orientation.signs box22006_13_gram0_run0 0 0 7 11 (-114391044435157) false = box22006_13_gram0_left := by decide +kernel

def box22006_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram0_run0 0 0 7 11 (-114391044435157) true).map Grid.toRows)
def box22006_13_gram0_right : Option (Grid 12) := box22006_13_gram0_rightRows.map Grid.ofRows
theorem box22006_13_gram0_right_eq : splitChild? row22006Orientation.signs box22006_13_gram0_run0 0 0 7 11 (-114391044435157) true = box22006_13_gram0_right := by decide +kernel

def box22006_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram0_right.bind (run row22006Orientation.signs 11 0x32108253215321303210215321303210215321303210))).map Grid.toRows)
def box22006_13_gram2_run0 : Option (Grid 12) := box22006_13_gram2_run0Rows.map Grid.ofRows
theorem box22006_13_gram2_run0_eq : (box22006_13_gram0_right.bind (run row22006Orientation.signs 11 0x32108253215321303210215321303210215321303210)) = box22006_13_gram2_run0 := by decide +kernel

theorem box22006_13_gram2_run : box22006_13_gram0_right.bind (run row22006Orientation.signs 11 0x32108253215321303210215321303210215321303210) = box22006_13_gram2_run0 :=
  box22006_13_gram2_run0_eq

def box22006_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram2_run0 0 0 6 11 (95157150744308) false).map Grid.toRows)
def box22006_13_gram2_left : Option (Grid 12) := box22006_13_gram2_leftRows.map Grid.ofRows
theorem box22006_13_gram2_left_eq : splitChild? row22006Orientation.signs box22006_13_gram2_run0 0 0 6 11 (95157150744308) false = box22006_13_gram2_left := by decide +kernel

def box22006_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram2_run0 0 0 6 11 (95157150744308) true).map Grid.toRows)
def box22006_13_gram2_right : Option (Grid 12) := box22006_13_gram2_rightRows.map Grid.ofRows
theorem box22006_13_gram2_right_eq : splitChild? row22006Orientation.signs box22006_13_gram2_run0 0 0 6 11 (95157150744308) true = box22006_13_gram2_right := by decide +kernel

theorem box22006_13_gram3_run : box22006_13_gram2_left.bind (run row22006Orientation.signs 0 0x0) = box22006_13_gram2_left :=
  run_from_zero row22006Orientation.signs 0 box22006_13_gram2_left

def box22006_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram2_left 0 0 7 11 (-72133708194380) false).map Grid.toRows)
def box22006_13_gram3_left : Option (Grid 12) := box22006_13_gram3_leftRows.map Grid.ofRows
theorem box22006_13_gram3_left_eq : splitChild? row22006Orientation.signs box22006_13_gram2_left 0 0 7 11 (-72133708194380) false = box22006_13_gram3_left := by decide +kernel

def box22006_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram2_left 0 0 7 11 (-72133708194380) true).map Grid.toRows)
def box22006_13_gram3_right : Option (Grid 12) := box22006_13_gram3_rightRows.map Grid.ofRows
theorem box22006_13_gram3_right_eq : splitChild? row22006Orientation.signs box22006_13_gram2_left 0 0 7 11 (-72133708194380) true = box22006_13_gram3_right := by decide +kernel

def box22006_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22006_13_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397))).map Grid.toRows)
def box22006_13_gram4_run0 : Option (Grid 12) := box22006_13_gram4_run0Rows.map Grid.ofRows
theorem box22006_13_gram4_run0_eq : (box22006_13_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397)) = box22006_13_gram4_run0 := by decide +kernel

theorem box22006_13_gram4_run : box22006_13_gram3_left.bind (run row22006Orientation.signs 2 0x73b8b397) = box22006_13_gram4_run0 :=
  box22006_13_gram4_run0_eq

def box22006_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram4_run0 0 0 6 11 (62516761348955) false).map Grid.toRows)
def box22006_13_gram4_left : Option (Grid 12) := box22006_13_gram4_leftRows.map Grid.ofRows
theorem box22006_13_gram4_left_eq : splitChild? row22006Orientation.signs box22006_13_gram4_run0 0 0 6 11 (62516761348955) false = box22006_13_gram4_left := by decide +kernel

def box22006_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22006Orientation.signs box22006_13_gram4_run0 0 0 6 11 (62516761348955) true).map Grid.toRows)
def box22006_13_gram4_right : Option (Grid 12) := box22006_13_gram4_rightRows.map Grid.ofRows
theorem box22006_13_gram4_right_eq : splitChild? row22006Orientation.signs box22006_13_gram4_run0 0 0 6 11 (62516761348955) true = box22006_13_gram4_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
