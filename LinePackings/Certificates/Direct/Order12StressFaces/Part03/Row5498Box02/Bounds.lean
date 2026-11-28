module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5498Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5498 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5498_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5498Pattern row5498Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box5498_2_start : Option (Grid 12) := box5498_2_startRows.map Grid.ofRows
theorem box5498_2_start_eq : (some (angleStart row5498Pattern row5498Cuts (204526754952379, 204896190859312))) = box5498_2_start := by decide +kernel

def box5498_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b332612130326121303210b37676b3326121303210b37675a4326140312130))).map Grid.toRows)
def box5498_2_gram0_run0 : Option (Grid 12) := box5498_2_gram0_run0Rows.map Grid.ofRows
theorem box5498_2_gram0_run0_eq : (box5498_2_start.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b332612130326121303210b37676b3326121303210b37675a4326140312130)) = box5498_2_gram0_run0 := by decide +kernel

def box5498_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b332612130326121303210b37676b3))).map Grid.toRows)
def box5498_2_gram0_run8 : Option (Grid 12) := box5498_2_gram0_run8Rows.map Grid.ofRows
theorem box5498_2_gram0_run8_eq : (box5498_2_gram0_run0.bind (run row5498Orientation.signs 8 0x21303210b163716332612130321076b332612130326121303210b37676b3)) = box5498_2_gram0_run8 := by decide +kernel

def box5498_2_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5498_2_gram0_run8.bind (run row5498Orientation.signs 7 0x21303210b1637163326121303210))).map Grid.toRows)
def box5498_2_gram0_run16 : Option (Grid 12) := box5498_2_gram0_run16Rows.map Grid.ofRows
theorem box5498_2_gram0_run16_eq : (box5498_2_gram0_run8.bind (run row5498Orientation.signs 7 0x21303210b1637163326121303210)) = box5498_2_gram0_run16 := by decide +kernel

theorem box5498_2_gram0_run : box5498_2_start.bind (run row5498Orientation.signs 23 0x21303210b163716332612130321076b332612130326121303210b37676b3326121303210b37675a4326140312130) = box5498_2_gram0_run16 :=
  run_from_eq row5498Orientation.signs 8 15 0x21303210b163716332612130321076b332612130326121303210b37676b3326121303210b37675a4326140312130 box5498_2_gram0_run0_eq (run_from_eq row5498Orientation.signs 8 7 0x21303210b163716332612130321076b332612130326121303210b37676b3 box5498_2_gram0_run8_eq (box5498_2_gram0_run16_eq))

def box5498_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram0_run16 0 0 2 8 (-110324860391599) false).map Grid.toRows)
def box5498_2_gram0_left : Option (Grid 12) := box5498_2_gram0_leftRows.map Grid.ofRows
theorem box5498_2_gram0_left_eq : splitChild? row5498Orientation.signs box5498_2_gram0_run16 0 0 2 8 (-110324860391599) false = box5498_2_gram0_left := by decide +kernel

def box5498_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5498Orientation.signs box5498_2_gram0_run16 0 0 2 8 (-110324860391599) true).map Grid.toRows)
def box5498_2_gram0_right : Option (Grid 12) := box5498_2_gram0_rightRows.map Grid.ofRows
theorem box5498_2_gram0_right_eq : splitChild? row5498Orientation.signs box5498_2_gram0_run16 0 0 2 8 (-110324860391599) true = box5498_2_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
