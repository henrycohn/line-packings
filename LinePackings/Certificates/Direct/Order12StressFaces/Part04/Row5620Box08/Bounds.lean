module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box5620_8_start : Option (Grid 12) := box5620_8_startRows.map Grid.ofRows
theorem box5620_8_start_eq : (some (angleStart row5620Pattern row5620Cuts (206743370393976, 207112806300908))) = box5620_8_start := by decide +kernel

def box5620_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_start.bind (run row5620Orientation.signs 8 0x3261213032102130321032612130321072a5a295326121303210))).map Grid.toRows)
def box5620_8_gram0_run0 : Option (Grid 12) := box5620_8_gram0_run0Rows.map Grid.ofRows
theorem box5620_8_gram0_run0_eq : (box5620_8_start.bind (run row5620Orientation.signs 8 0x3261213032102130321032612130321072a5a295326121303210)) = box5620_8_gram0_run0 := by decide +kernel

def box5620_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram0_run0.bind (run row5620Orientation.signs 5 0x32612130321021303210))).map Grid.toRows)
def box5620_8_gram0_run8 : Option (Grid 12) := box5620_8_gram0_run8Rows.map Grid.ofRows
theorem box5620_8_gram0_run8_eq : (box5620_8_gram0_run0.bind (run row5620Orientation.signs 5 0x32612130321021303210)) = box5620_8_gram0_run8 := by decide +kernel

theorem box5620_8_gram0_run : box5620_8_start.bind (run row5620Orientation.signs 13 0x3261213032102130321032612130321072a5a295326121303210) = box5620_8_gram0_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0x3261213032102130321032612130321072a5a295326121303210 box5620_8_gram0_run0_eq (box5620_8_gram0_run8_eq)

def box5620_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram0_run8 0 0 7 9 (-114671920349500) false).map Grid.toRows)
def box5620_8_gram0_left : Option (Grid 12) := box5620_8_gram0_leftRows.map Grid.ofRows
theorem box5620_8_gram0_left_eq : splitChild? row5620Orientation.signs box5620_8_gram0_run8 0 0 7 9 (-114671920349500) false = box5620_8_gram0_left := by decide +kernel

def box5620_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram0_run8 0 0 7 9 (-114671920349500) true).map Grid.toRows)
def box5620_8_gram0_right : Option (Grid 12) := box5620_8_gram0_rightRows.map Grid.ofRows
theorem box5620_8_gram0_right_eq : splitChild? row5620Orientation.signs box5620_8_gram0_run8 0 0 7 9 (-114671920349500) true = box5620_8_gram0_right := by decide +kernel

def box5620_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram0_left.bind (run row5620Orientation.signs 8 0x321060322130321093629162326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_8_gram1_run0 : Option (Grid 12) := box5620_8_gram1_run0Rows.map Grid.ofRows
theorem box5620_8_gram1_run0_eq : (box5620_8_gram0_left.bind (run row5620Orientation.signs 8 0x321060322130321093629162326121303210326121303210326121303210326121303210)) = box5620_8_gram1_run0 := by decide +kernel

def box5620_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram1_run0.bind (run row5620Orientation.signs 8 0x3210603221303210936291623261213032103261))).map Grid.toRows)
def box5620_8_gram1_run8 : Option (Grid 12) := box5620_8_gram1_run8Rows.map Grid.ofRows
theorem box5620_8_gram1_run8_eq : (box5620_8_gram1_run0.bind (run row5620Orientation.signs 8 0x3210603221303210936291623261213032103261)) = box5620_8_gram1_run8 := by decide +kernel

def box5620_8_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram1_run8.bind (run row5620Orientation.signs 2 0x32106032))).map Grid.toRows)
def box5620_8_gram1_run16 : Option (Grid 12) := box5620_8_gram1_run16Rows.map Grid.ofRows
theorem box5620_8_gram1_run16_eq : (box5620_8_gram1_run8.bind (run row5620Orientation.signs 2 0x32106032)) = box5620_8_gram1_run16 := by decide +kernel

theorem box5620_8_gram1_run : box5620_8_gram0_left.bind (run row5620Orientation.signs 18 0x321060322130321093629162326121303210326121303210326121303210326121303210) = box5620_8_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x321060322130321093629162326121303210326121303210326121303210326121303210 box5620_8_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x3210603221303210936291623261213032103261 box5620_8_gram1_run8_eq (box5620_8_gram1_run16_eq))

def box5620_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram1_run16 0 0 1 9 (107101279005143) false).map Grid.toRows)
def box5620_8_gram1_left : Option (Grid 12) := box5620_8_gram1_leftRows.map Grid.ofRows
theorem box5620_8_gram1_left_eq : splitChild? row5620Orientation.signs box5620_8_gram1_run16 0 0 1 9 (107101279005143) false = box5620_8_gram1_left := by decide +kernel

def box5620_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram1_run16 0 0 1 9 (107101279005143) true).map Grid.toRows)
def box5620_8_gram1_right : Option (Grid 12) := box5620_8_gram1_rightRows.map Grid.ofRows
theorem box5620_8_gram1_right_eq : splitChild? row5620Orientation.signs box5620_8_gram1_run16 0 0 1 9 (107101279005143) true = box5620_8_gram1_right := by decide +kernel

theorem box5620_8_gram2_run : box5620_8_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram1_left

def box5620_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram1_left 0 0 3 9 (-128326820666607) false).map Grid.toRows)
def box5620_8_gram2_left : Option (Grid 12) := box5620_8_gram2_leftRows.map Grid.ofRows
theorem box5620_8_gram2_left_eq : splitChild? row5620Orientation.signs box5620_8_gram1_left 0 0 3 9 (-128326820666607) false = box5620_8_gram2_left := by decide +kernel

def box5620_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram1_left 0 0 3 9 (-128326820666607) true).map Grid.toRows)
def box5620_8_gram2_right : Option (Grid 12) := box5620_8_gram2_rightRows.map Grid.ofRows
theorem box5620_8_gram2_right_eq : splitChild? row5620Orientation.signs box5620_8_gram1_left 0 0 3 9 (-128326820666607) true = box5620_8_gram2_right := by decide +kernel

def box5620_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_8_gram3_run0 : Option (Grid 12) := box5620_8_gram3_run0Rows.map Grid.ofRows
theorem box5620_8_gram3_run0_eq : (box5620_8_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_8_gram3_run0 := by decide +kernel

theorem box5620_8_gram3_run : box5620_8_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_8_gram3_run0 :=
  box5620_8_gram3_run0_eq

def box5620_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_run0 0 0 7 9 (-160892363325204) false).map Grid.toRows)
def box5620_8_gram3_left : Option (Grid 12) := box5620_8_gram3_leftRows.map Grid.ofRows
theorem box5620_8_gram3_left_eq : splitChild? row5620Orientation.signs box5620_8_gram3_run0 0 0 7 9 (-160892363325204) false = box5620_8_gram3_left := by decide +kernel

def box5620_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram3_run0 0 0 7 9 (-160892363325204) true).map Grid.toRows)
def box5620_8_gram3_right : Option (Grid 12) := box5620_8_gram3_rightRows.map Grid.ofRows
theorem box5620_8_gram3_right_eq : splitChild? row5620Orientation.signs box5620_8_gram3_run0 0 0 7 9 (-160892363325204) true = box5620_8_gram3_right := by decide +kernel

def box5620_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram0_right.bind (run row5620Orientation.signs 8 0x321093629162213032106032326121303210326121303210326121303210))).map Grid.toRows)
def box5620_8_gram60_run0 : Option (Grid 12) := box5620_8_gram60_run0Rows.map Grid.ofRows
theorem box5620_8_gram60_run0_eq : (box5620_8_gram0_right.bind (run row5620Orientation.signs 8 0x321093629162213032106032326121303210326121303210326121303210)) = box5620_8_gram60_run0 := by decide +kernel

def box5620_8_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram60_run0.bind (run row5620Orientation.signs 7 0x3210936291622130321060323261))).map Grid.toRows)
def box5620_8_gram60_run8 : Option (Grid 12) := box5620_8_gram60_run8Rows.map Grid.ofRows
theorem box5620_8_gram60_run8_eq : (box5620_8_gram60_run0.bind (run row5620Orientation.signs 7 0x3210936291622130321060323261)) = box5620_8_gram60_run8 := by decide +kernel

theorem box5620_8_gram60_run : box5620_8_gram0_right.bind (run row5620Orientation.signs 15 0x321093629162213032106032326121303210326121303210326121303210) = box5620_8_gram60_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x321093629162213032106032326121303210326121303210326121303210 box5620_8_gram60_run0_eq (box5620_8_gram60_run8_eq)

def box5620_8_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram60_run8 0 0 1 9 (107101279005143) false).map Grid.toRows)
def box5620_8_gram60_left : Option (Grid 12) := box5620_8_gram60_leftRows.map Grid.ofRows
theorem box5620_8_gram60_left_eq : splitChild? row5620Orientation.signs box5620_8_gram60_run8 0 0 1 9 (107101279005143) false = box5620_8_gram60_left := by decide +kernel

def box5620_8_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram60_run8 0 0 1 9 (107101279005143) true).map Grid.toRows)
def box5620_8_gram60_right : Option (Grid 12) := box5620_8_gram60_rightRows.map Grid.ofRows
theorem box5620_8_gram60_right_eq : splitChild? row5620Orientation.signs box5620_8_gram60_run8 0 0 1 9 (107101279005143) true = box5620_8_gram60_right := by decide +kernel

theorem box5620_8_gram61_run : box5620_8_gram60_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram60_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram60_left

def box5620_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram60_left 0 0 3 9 (-128326820666607) false).map Grid.toRows)
def box5620_8_gram61_left : Option (Grid 12) := box5620_8_gram61_leftRows.map Grid.ofRows
theorem box5620_8_gram61_left_eq : splitChild? row5620Orientation.signs box5620_8_gram60_left 0 0 3 9 (-128326820666607) false = box5620_8_gram61_left := by decide +kernel

def box5620_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram60_left 0 0 3 9 (-128326820666607) true).map Grid.toRows)
def box5620_8_gram61_right : Option (Grid 12) := box5620_8_gram61_rightRows.map Grid.ofRows
theorem box5620_8_gram61_right_eq : splitChild? row5620Orientation.signs box5620_8_gram60_left 0 0 3 9 (-128326820666607) true = box5620_8_gram61_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
