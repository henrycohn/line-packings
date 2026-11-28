module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23817 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23817_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23817Pattern row23817Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
def box23817_1_start : Option (Grid 12) := box23817_1_startRows.map Grid.ofRows
theorem box23817_1_start_eq : (some (angleStart row23817Pattern row23817Cuts (204157319045446, 204526754952379))) = box23817_1_start := by decide +kernel

def box23817_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_start.bind (run row23817Orientation.signs 2 0xb0622160))).map Grid.toRows)
def box23817_1_gram0_run0 : Option (Grid 12) := box23817_1_gram0_run0Rows.map Grid.ofRows
theorem box23817_1_gram0_run0_eq : (box23817_1_start.bind (run row23817Orientation.signs 2 0xb0622160)) = box23817_1_gram0_run0 := by decide +kernel

theorem box23817_1_gram0_run : box23817_1_start.bind (run row23817Orientation.signs 2 0xb0622160) = box23817_1_gram0_run0 :=
  box23817_1_gram0_run0_eq

def box23817_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram0_run0 0 0 0 7 (128633830714927) false).map Grid.toRows)
def box23817_1_gram0_left : Option (Grid 12) := box23817_1_gram0_leftRows.map Grid.ofRows
theorem box23817_1_gram0_left_eq : splitChild? row23817Orientation.signs box23817_1_gram0_run0 0 0 0 7 (128633830714927) false = box23817_1_gram0_left := by decide +kernel

def box23817_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram0_run0 0 0 0 7 (128633830714927) true).map Grid.toRows)
def box23817_1_gram0_right : Option (Grid 12) := box23817_1_gram0_rightRows.map Grid.ofRows
theorem box23817_1_gram0_right_eq : splitChild? row23817Orientation.signs box23817_1_gram0_run0 0 0 0 7 (128633830714927) true = box23817_1_gram0_right := by decide +kernel

def box23817_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_1_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210))).map Grid.toRows)
def box23817_1_gram6_run0 : Option (Grid 12) := box23817_1_gram6_run0Rows.map Grid.ofRows
theorem box23817_1_gram6_run0_eq : (box23817_1_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210)) = box23817_1_gram6_run0 := by decide +kernel

theorem box23817_1_gram6_run : box23817_1_gram0_right.bind (run row23817Orientation.signs 4 0x2130321021303210) = box23817_1_gram6_run0 :=
  box23817_1_gram6_run0_eq

def box23817_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram6_run0 0 0 0 7 (166580292833653) false).map Grid.toRows)
def box23817_1_gram6_left : Option (Grid 12) := box23817_1_gram6_leftRows.map Grid.ofRows
theorem box23817_1_gram6_left_eq : splitChild? row23817Orientation.signs box23817_1_gram6_run0 0 0 0 7 (166580292833653) false = box23817_1_gram6_left := by decide +kernel

def box23817_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_1_gram6_run0 0 0 0 7 (166580292833653) true).map Grid.toRows)
def box23817_1_gram6_right : Option (Grid 12) := box23817_1_gram6_rightRows.map Grid.ofRows
theorem box23817_1_gram6_right_eq : splitChild? row23817Orientation.signs box23817_1_gram6_run0 0 0 0 7 (166580292833653) true = box23817_1_gram6_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
