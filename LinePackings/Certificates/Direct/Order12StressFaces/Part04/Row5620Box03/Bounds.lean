module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
def box5620_3_start : Option (Grid 12) := box5620_3_startRows.map Grid.ofRows
theorem box5620_3_start_eq : (some (angleStart row5620Pattern row5620Cuts (204896190859312, 205265626766245))) = box5620_3_start := by decide +kernel

def box5620_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_start.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321032612130326121303210326121303210a295326121303210))).map Grid.toRows)
def box5620_3_gram0_run0 : Option (Grid 12) := box5620_3_gram0_run0Rows.map Grid.ofRows
theorem box5620_3_gram0_run0_eq : (box5620_3_start.bind (run row5620Orientation.signs 8 0x32612130321032612130321032612130321032612130326121303210326121303210a295326121303210)) = box5620_3_gram0_run0 := by decide +kernel

def box5620_3_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram0_run0.bind (run row5620Orientation.signs 8 0x3261213032103261213032103261213032103261213032612130))).map Grid.toRows)
def box5620_3_gram0_run8 : Option (Grid 12) := box5620_3_gram0_run8Rows.map Grid.ofRows
theorem box5620_3_gram0_run8_eq : (box5620_3_gram0_run0.bind (run row5620Orientation.signs 8 0x3261213032103261213032103261213032103261213032612130)) = box5620_3_gram0_run8 := by decide +kernel

def box5620_3_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_3_gram0_run8.bind (run row5620Orientation.signs 5 0x32612130321032612130))).map Grid.toRows)
def box5620_3_gram0_run16 : Option (Grid 12) := box5620_3_gram0_run16Rows.map Grid.ofRows
theorem box5620_3_gram0_run16_eq : (box5620_3_gram0_run8.bind (run row5620Orientation.signs 5 0x32612130321032612130)) = box5620_3_gram0_run16 := by decide +kernel

theorem box5620_3_gram0_run : box5620_3_start.bind (run row5620Orientation.signs 21 0x32612130321032612130321032612130321032612130326121303210326121303210a295326121303210) = box5620_3_gram0_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x32612130321032612130321032612130321032612130326121303210326121303210a295326121303210 box5620_3_gram0_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x3261213032103261213032103261213032103261213032612130 box5620_3_gram0_run8_eq (box5620_3_gram0_run16_eq))

def box5620_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram0_run16 0 0 7 9 (-111046945961444) false).map Grid.toRows)
def box5620_3_gram0_left : Option (Grid 12) := box5620_3_gram0_leftRows.map Grid.ofRows
theorem box5620_3_gram0_left_eq : splitChild? row5620Orientation.signs box5620_3_gram0_run16 0 0 7 9 (-111046945961444) false = box5620_3_gram0_left := by decide +kernel

def box5620_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_3_gram0_run16 0 0 7 9 (-111046945961444) true).map Grid.toRows)
def box5620_3_gram0_right : Option (Grid 12) := box5620_3_gram0_rightRows.map Grid.ofRows
theorem box5620_3_gram0_right_eq : splitChild? row5620Orientation.signs box5620_3_gram0_run16 0 0 7 9 (-111046945961444) true = box5620_3_gram0_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
