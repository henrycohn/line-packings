module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box5674_3_start : Option (Grid 12) := box5674_3_startRows.map Grid.ofRows
theorem box5674_3_start_eq : (some (angleStart row5674Pattern row5674Cuts (204896190859312, 205265626766245))) = box5674_3_start := by decide +kernel

def box5674_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_start.bind (run row5674Orientation.signs 8 0x21303210326121303210326121303210326121303210326121303210a295b1633261213042103210))).map Grid.toRows)
def box5674_3_gram0_run0 : Option (Grid 12) := box5674_3_gram0_run0Rows.map Grid.ofRows
theorem box5674_3_gram0_run0_eq : (box5674_3_start.bind (run row5674Orientation.signs 8 0x21303210326121303210326121303210326121303210326121303210a295b1633261213042103210)) = box5674_3_gram0_run0 := by decide +kernel

def box5674_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram0_run0.bind (run row5674Orientation.signs 8 0x213032103261213032103261213032103261213032103261))).map Grid.toRows)
def box5674_3_gram0_run8 : Option (Grid 12) := box5674_3_gram0_run8Rows.map Grid.ofRows
theorem box5674_3_gram0_run8_eq : (box5674_3_gram0_run0.bind (run row5674Orientation.signs 8 0x213032103261213032103261213032103261213032103261)) = box5674_3_gram0_run8 := by decide +kernel

def box5674_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram0_run8.bind (run row5674Orientation.signs 4 0x2130321032612130))).map Grid.toRows)
def box5674_3_gram0_run16 : Option (Grid 12) := box5674_3_gram0_run16Rows.map Grid.ofRows
theorem box5674_3_gram0_run16_eq : (box5674_3_gram0_run8.bind (run row5674Orientation.signs 4 0x2130321032612130)) = box5674_3_gram0_run16 := by decide +kernel

theorem box5674_3_gram0_run : box5674_3_start.bind (run row5674Orientation.signs 20 0x21303210326121303210326121303210326121303210326121303210a295b1633261213042103210) = box5674_3_gram0_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x21303210326121303210326121303210326121303210326121303210a295b1633261213042103210 box5674_3_gram0_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x213032103261213032103261213032103261213032103261 box5674_3_gram0_run8_eq (box5674_3_gram0_run16_eq))

def box5674_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram0_run16 0 0 7 9 (-111046945961444) false).map Grid.toRows)
def box5674_3_gram0_left : Option (Grid 12) := box5674_3_gram0_leftRows.map Grid.ofRows
theorem box5674_3_gram0_left_eq : splitChild? row5674Orientation.signs box5674_3_gram0_run16 0 0 7 9 (-111046945961444) false = box5674_3_gram0_left := by decide +kernel

def box5674_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram0_run16 0 0 7 9 (-111046945961444) true).map Grid.toRows)
def box5674_3_gram0_right : Option (Grid 12) := box5674_3_gram0_rightRows.map Grid.ofRows
theorem box5674_3_gram0_right_eq : splitChild? row5674Orientation.signs box5674_3_gram0_run16 0 0 7 9 (-111046945961444) true = box5674_3_gram0_right := by decide +kernel

def box5674_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram0_left.bind (run row5674Orientation.signs 8 0x53205062b1326032321072302130321032612130321032612130321074a9326121303210))).map Grid.toRows)
def box5674_3_gram1_run0 : Option (Grid 12) := box5674_3_gram1_run0Rows.map Grid.ofRows
theorem box5674_3_gram1_run0_eq : (box5674_3_gram0_left.bind (run row5674Orientation.signs 8 0x53205062b1326032321072302130321032612130321032612130321074a9326121303210)) = box5674_3_gram1_run0 := by decide +kernel

def box5674_3_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram1_run0.bind (run row5674Orientation.signs 8 0x53205062b1326032321072302130321032612130))).map Grid.toRows)
def box5674_3_gram1_run8 : Option (Grid 12) := box5674_3_gram1_run8Rows.map Grid.ofRows
theorem box5674_3_gram1_run8_eq : (box5674_3_gram1_run0.bind (run row5674Orientation.signs 8 0x53205062b1326032321072302130321032612130)) = box5674_3_gram1_run8 := by decide +kernel

def box5674_3_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram1_run8.bind (run row5674Orientation.signs 2 0x53205062))).map Grid.toRows)
def box5674_3_gram1_run16 : Option (Grid 12) := box5674_3_gram1_run16Rows.map Grid.ofRows
theorem box5674_3_gram1_run16_eq : (box5674_3_gram1_run8.bind (run row5674Orientation.signs 2 0x53205062)) = box5674_3_gram1_run16 := by decide +kernel

theorem box5674_3_gram1_run : box5674_3_gram0_left.bind (run row5674Orientation.signs 18 0x53205062b1326032321072302130321032612130321032612130321074a9326121303210) = box5674_3_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x53205062b1326032321072302130321032612130321032612130321074a9326121303210 box5674_3_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x53205062b1326032321072302130321032612130 box5674_3_gram1_run8_eq (box5674_3_gram1_run16_eq))

def box5674_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram1_run16 0 0 1 9 (105279960021136) false).map Grid.toRows)
def box5674_3_gram1_left : Option (Grid 12) := box5674_3_gram1_leftRows.map Grid.ofRows
theorem box5674_3_gram1_left_eq : splitChild? row5674Orientation.signs box5674_3_gram1_run16 0 0 1 9 (105279960021136) false = box5674_3_gram1_left := by decide +kernel

def box5674_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram1_run16 0 0 1 9 (105279960021136) true).map Grid.toRows)
def box5674_3_gram1_right : Option (Grid 12) := box5674_3_gram1_rightRows.map Grid.ofRows
theorem box5674_3_gram1_right_eq : splitChild? row5674Orientation.signs box5674_3_gram1_run16 0 0 1 9 (105279960021136) true = box5674_3_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
