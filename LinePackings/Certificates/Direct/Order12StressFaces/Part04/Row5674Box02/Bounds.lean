module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
def box5674_2_start : Option (Grid 12) := box5674_2_startRows.map Grid.ofRows
theorem box5674_2_start_eq : (some (angleStart row5674Pattern row5674Cuts (204526754952379, 204896190859312))) = box5674_2_start := by decide +kernel

def box5674_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_start.bind (run row5674Orientation.signs 8 0x326121303210326121303210326121303210a295b16332612130))).map Grid.toRows)
def box5674_2_gram0_run0 : Option (Grid 12) := box5674_2_gram0_run0Rows.map Grid.ofRows
theorem box5674_2_gram0_run0_eq : (box5674_2_start.bind (run row5674Orientation.signs 8 0x326121303210326121303210326121303210a295b16332612130)) = box5674_2_gram0_run0 := by decide +kernel

def box5674_2_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram0_run0.bind (run row5674Orientation.signs 5 0x32612130321032612130))).map Grid.toRows)
def box5674_2_gram0_run8 : Option (Grid 12) := box5674_2_gram0_run8Rows.map Grid.ofRows
theorem box5674_2_gram0_run8_eq : (box5674_2_gram0_run0.bind (run row5674Orientation.signs 5 0x32612130321032612130)) = box5674_2_gram0_run8 := by decide +kernel

theorem box5674_2_gram0_run : box5674_2_start.bind (run row5674Orientation.signs 13 0x326121303210326121303210326121303210a295b16332612130) = box5674_2_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x326121303210326121303210326121303210a295b16332612130 box5674_2_gram0_run0_eq (box5674_2_gram0_run8_eq)

def box5674_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram0_run8 0 0 7 9 (-110324860391599) false).map Grid.toRows)
def box5674_2_gram0_left : Option (Grid 12) := box5674_2_gram0_leftRows.map Grid.ofRows
theorem box5674_2_gram0_left_eq : splitChild? row5674Orientation.signs box5674_2_gram0_run8 0 0 7 9 (-110324860391599) false = box5674_2_gram0_left := by decide +kernel

def box5674_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram0_run8 0 0 7 9 (-110324860391599) true).map Grid.toRows)
def box5674_2_gram0_right : Option (Grid 12) := box5674_2_gram0_rightRows.map Grid.ofRows
theorem box5674_2_gram0_right_eq : splitChild? row5674Orientation.signs box5674_2_gram0_run8 0 0 7 9 (-110324860391599) true = box5674_2_gram0_right := by decide +kernel

def box5674_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram0_left.bind (run row5674Orientation.signs 8 0x532050626032321072302130321032612130321032612130321074a9326121303210))).map Grid.toRows)
def box5674_2_gram1_run0 : Option (Grid 12) := box5674_2_gram1_run0Rows.map Grid.ofRows
theorem box5674_2_gram1_run0_eq : (box5674_2_gram0_left.bind (run row5674Orientation.signs 8 0x532050626032321072302130321032612130321032612130321074a9326121303210)) = box5674_2_gram1_run0 := by decide +kernel

def box5674_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram1_run0.bind (run row5674Orientation.signs 8 0x532050626032321072302130321032612130))).map Grid.toRows)
def box5674_2_gram1_run8 : Option (Grid 12) := box5674_2_gram1_run8Rows.map Grid.ofRows
theorem box5674_2_gram1_run8_eq : (box5674_2_gram1_run0.bind (run row5674Orientation.signs 8 0x532050626032321072302130321032612130)) = box5674_2_gram1_run8 := by decide +kernel

def box5674_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram1_run8.bind (run row5674Orientation.signs 1 0x5320))).map Grid.toRows)
def box5674_2_gram1_run16 : Option (Grid 12) := box5674_2_gram1_run16Rows.map Grid.ofRows
theorem box5674_2_gram1_run16_eq : (box5674_2_gram1_run8.bind (run row5674Orientation.signs 1 0x5320)) = box5674_2_gram1_run16 := by decide +kernel

theorem box5674_2_gram1_run : box5674_2_gram0_left.bind (run row5674Orientation.signs 17 0x532050626032321072302130321032612130321032612130321074a9326121303210) = box5674_2_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x532050626032321072302130321032612130321032612130321074a9326121303210 box5674_2_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x532050626032321072302130321032612130 box5674_2_gram1_run8_eq (box5674_2_gram1_run16_eq))

def box5674_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram1_run16 0 0 1 9 (104912655279292) false).map Grid.toRows)
def box5674_2_gram1_left : Option (Grid 12) := box5674_2_gram1_leftRows.map Grid.ofRows
theorem box5674_2_gram1_left_eq : splitChild? row5674Orientation.signs box5674_2_gram1_run16 0 0 1 9 (104912655279292) false = box5674_2_gram1_left := by decide +kernel

def box5674_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram1_run16 0 0 1 9 (104912655279292) true).map Grid.toRows)
def box5674_2_gram1_right : Option (Grid 12) := box5674_2_gram1_rightRows.map Grid.ofRows
theorem box5674_2_gram1_right_eq : splitChild? row5674Orientation.signs box5674_2_gram1_run16 0 0 1 9 (104912655279292) true = box5674_2_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
