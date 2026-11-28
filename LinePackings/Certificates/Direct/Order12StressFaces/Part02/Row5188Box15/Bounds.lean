module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5188_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
def box5188_15_start : Option (Grid 12) := box5188_15_startRows.map Grid.ofRows
theorem box5188_15_start_eq : (some (angleStart row5188Pattern row5188Cuts (209329421742506, 209698857649439))) = box5188_15_start := by decide +kernel

def box5188_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_start.bind (run row5188Orientation.signs 8 0x3261403121303210437175a48374714365b243713261))).map Grid.toRows)
def box5188_15_gram0_run0 : Option (Grid 12) := box5188_15_gram0_run0Rows.map Grid.ofRows
theorem box5188_15_gram0_run0_eq : (box5188_15_start.bind (run row5188Orientation.signs 8 0x3261403121303210437175a48374714365b243713261)) = box5188_15_gram0_run0 := by decide +kernel

def box5188_15_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram0_run0.bind (run row5188Orientation.signs 3 0x326140312130))).map Grid.toRows)
def box5188_15_gram0_run8 : Option (Grid 12) := box5188_15_gram0_run8Rows.map Grid.ofRows
theorem box5188_15_gram0_run8_eq : (box5188_15_gram0_run0.bind (run row5188Orientation.signs 3 0x326140312130)) = box5188_15_gram0_run8 := by decide +kernel

theorem box5188_15_gram0_run : box5188_15_start.bind (run row5188Orientation.signs 11 0x3261403121303210437175a48374714365b243713261) = box5188_15_gram0_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x3261403121303210437175a48374714365b243713261 box5188_15_gram0_run0_eq (box5188_15_gram0_run8_eq)

def box5188_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram0_run8 0 0 2 9 (115344141586572) false).map Grid.toRows)
def box5188_15_gram0_left : Option (Grid 12) := box5188_15_gram0_leftRows.map Grid.ofRows
theorem box5188_15_gram0_left_eq : splitChild? row5188Orientation.signs box5188_15_gram0_run8 0 0 2 9 (115344141586572) false = box5188_15_gram0_left := by decide +kernel

def box5188_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram0_run8 0 0 2 9 (115344141586572) true).map Grid.toRows)
def box5188_15_gram0_right : Option (Grid 12) := box5188_15_gram0_rightRows.map Grid.ofRows
theorem box5188_15_gram0_right_eq : splitChild? row5188Orientation.signs box5188_15_gram0_run8 0 0 2 9 (115344141586572) true = box5188_15_gram0_right := by decide +kernel

def box5188_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram0_left.bind (run row5188Orientation.signs 8 0x42102130321032612130321032612130))).map Grid.toRows)
def box5188_15_gram1_run0 : Option (Grid 12) := box5188_15_gram1_run0Rows.map Grid.ofRows
theorem box5188_15_gram1_run0_eq : (box5188_15_gram0_left.bind (run row5188Orientation.signs 8 0x42102130321032612130321032612130)) = box5188_15_gram1_run0 := by decide +kernel

theorem box5188_15_gram1_run : box5188_15_gram0_left.bind (run row5188Orientation.signs 8 0x42102130321032612130321032612130) = box5188_15_gram1_run0 :=
  box5188_15_gram1_run0_eq

def box5188_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram1_run0 0 0 3 9 (-110331083674027) false).map Grid.toRows)
def box5188_15_gram1_left : Option (Grid 12) := box5188_15_gram1_leftRows.map Grid.ofRows
theorem box5188_15_gram1_left_eq : splitChild? row5188Orientation.signs box5188_15_gram1_run0 0 0 3 9 (-110331083674027) false = box5188_15_gram1_left := by decide +kernel

def box5188_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram1_run0 0 0 3 9 (-110331083674027) true).map Grid.toRows)
def box5188_15_gram1_right : Option (Grid 12) := box5188_15_gram1_rightRows.map Grid.ofRows
theorem box5188_15_gram1_right_eq : splitChild? row5188Orientation.signs box5188_15_gram1_run0 0 0 3 9 (-110331083674027) true = box5188_15_gram1_right := by decide +kernel

theorem box5188_15_gram11_run : box5188_15_gram1_right.bind (run row5188Orientation.signs 0 0x0) = box5188_15_gram1_right :=
  run_from_zero row5188Orientation.signs 0 box5188_15_gram1_right

def box5188_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram1_right 0 0 2 9 (72610256770087) false).map Grid.toRows)
def box5188_15_gram11_left : Option (Grid 12) := box5188_15_gram11_leftRows.map Grid.ofRows
theorem box5188_15_gram11_left_eq : splitChild? row5188Orientation.signs box5188_15_gram1_right 0 0 2 9 (72610256770087) false = box5188_15_gram11_left := by decide +kernel

def box5188_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram1_right 0 0 2 9 (72610256770087) true).map Grid.toRows)
def box5188_15_gram11_right : Option (Grid 12) := box5188_15_gram11_rightRows.map Grid.ofRows
theorem box5188_15_gram11_right_eq : splitChild? row5188Orientation.signs box5188_15_gram1_right 0 0 2 9 (72610256770087) true = box5188_15_gram11_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
