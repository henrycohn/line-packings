module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5188 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5188_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5188Pattern row5188Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box5188_7_start : Option (Grid 12) := box5188_7_startRows.map Grid.ofRows
theorem box5188_7_start_eq : (some (angleStart row5188Pattern row5188Cuts (206373934487043, 206743370393976))) = box5188_7_start := by decide +kernel

def box5188_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_start.bind (run row5188Orientation.signs 8 0x213032103261403121303210714343713261213032107143326121303210326121303210b48575a465b2))).map Grid.toRows)
def box5188_7_gram0_run0 : Option (Grid 12) := box5188_7_gram0_run0Rows.map Grid.ofRows
theorem box5188_7_gram0_run0_eq : (box5188_7_start.bind (run row5188Orientation.signs 8 0x213032103261403121303210714343713261213032107143326121303210326121303210b48575a465b2)) = box5188_7_gram0_run0 := by decide +kernel

def box5188_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram0_run0.bind (run row5188Orientation.signs 8 0x2130321032614031213032107143437132612130321071433261))).map Grid.toRows)
def box5188_7_gram0_run8 : Option (Grid 12) := box5188_7_gram0_run8Rows.map Grid.ofRows
theorem box5188_7_gram0_run8_eq : (box5188_7_gram0_run0.bind (run row5188Orientation.signs 8 0x2130321032614031213032107143437132612130321071433261)) = box5188_7_gram0_run8 := by decide +kernel

def box5188_7_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram0_run8.bind (run row5188Orientation.signs 5 0x21303210326140312130))).map Grid.toRows)
def box5188_7_gram0_run16 : Option (Grid 12) := box5188_7_gram0_run16Rows.map Grid.ofRows
theorem box5188_7_gram0_run16_eq : (box5188_7_gram0_run8.bind (run row5188Orientation.signs 5 0x21303210326140312130)) = box5188_7_gram0_run16 := by decide +kernel

theorem box5188_7_gram0_run : box5188_7_start.bind (run row5188Orientation.signs 21 0x213032103261403121303210714343713261213032107143326121303210326121303210b48575a465b2) = box5188_7_gram0_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x213032103261403121303210714343713261213032107143326121303210326121303210b48575a465b2 box5188_7_gram0_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x2130321032614031213032107143437132612130321071433261 box5188_7_gram0_run8_eq (box5188_7_gram0_run16_eq))

def box5188_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram0_run16 0 0 2 9 (113944985933378) false).map Grid.toRows)
def box5188_7_gram0_left : Option (Grid 12) := box5188_7_gram0_leftRows.map Grid.ofRows
theorem box5188_7_gram0_left_eq : splitChild? row5188Orientation.signs box5188_7_gram0_run16 0 0 2 9 (113944985933378) false = box5188_7_gram0_left := by decide +kernel

def box5188_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram0_run16 0 0 2 9 (113944985933378) true).map Grid.toRows)
def box5188_7_gram0_right : Option (Grid 12) := box5188_7_gram0_rightRows.map Grid.ofRows
theorem box5188_7_gram0_right_eq : splitChild? row5188Orientation.signs box5188_7_gram0_run16 0 0 2 9 (113944985933378) true = box5188_7_gram0_right := by decide +kernel

def box5188_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram0_left.bind (run row5188Orientation.signs 8 0x21303210603232617230213032103261213032103261))).map Grid.toRows)
def box5188_7_gram1_run0 : Option (Grid 12) := box5188_7_gram1_run0Rows.map Grid.ofRows
theorem box5188_7_gram1_run0_eq : (box5188_7_gram0_left.bind (run row5188Orientation.signs 8 0x21303210603232617230213032103261213032103261)) = box5188_7_gram1_run0 := by decide +kernel

def box5188_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_7_gram1_run0.bind (run row5188Orientation.signs 3 0x213032106032))).map Grid.toRows)
def box5188_7_gram1_run8 : Option (Grid 12) := box5188_7_gram1_run8Rows.map Grid.ofRows
theorem box5188_7_gram1_run8_eq : (box5188_7_gram1_run0.bind (run row5188Orientation.signs 3 0x213032106032)) = box5188_7_gram1_run8 := by decide +kernel

theorem box5188_7_gram1_run : box5188_7_gram0_left.bind (run row5188Orientation.signs 11 0x21303210603232617230213032103261213032103261) = box5188_7_gram1_run8 :=
  run_from_eq row5188Orientation.signs 8 3 0x21303210603232617230213032103261213032103261 box5188_7_gram1_run0_eq (box5188_7_gram1_run8_eq)

def box5188_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_run8 0 0 3 9 (-110144582056350) false).map Grid.toRows)
def box5188_7_gram1_left : Option (Grid 12) := box5188_7_gram1_leftRows.map Grid.ofRows
theorem box5188_7_gram1_left_eq : splitChild? row5188Orientation.signs box5188_7_gram1_run8 0 0 3 9 (-110144582056350) false = box5188_7_gram1_left := by decide +kernel

def box5188_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_7_gram1_run8 0 0 3 9 (-110144582056350) true).map Grid.toRows)
def box5188_7_gram1_right : Option (Grid 12) := box5188_7_gram1_rightRows.map Grid.ofRows
theorem box5188_7_gram1_right_eq : splitChild? row5188Orientation.signs box5188_7_gram1_run8 0 0 3 9 (-110144582056350) true = box5188_7_gram1_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
