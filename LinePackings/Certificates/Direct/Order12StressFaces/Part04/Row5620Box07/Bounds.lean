module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5620_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5620Pattern row5620Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
def box5620_7_start : Option (Grid 12) := box5620_7_startRows.map Grid.ofRows
theorem box5620_7_start_eq : (some (angleStart row5620Pattern row5620Cuts (206373934487043, 206743370393976))) = box5620_7_start := by decide +kernel

def box5620_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_start.bind (run row5620Orientation.signs 8 0x32612130321032612130321072a5a29532612130))).map Grid.toRows)
def box5620_7_gram0_run0 : Option (Grid 12) := box5620_7_gram0_run0Rows.map Grid.ofRows
theorem box5620_7_gram0_run0_eq : (box5620_7_start.bind (run row5620Orientation.signs 8 0x32612130321032612130321072a5a29532612130)) = box5620_7_gram0_run0 := by decide +kernel

def box5620_7_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram0_run0.bind (run row5620Orientation.signs 2 0x32612130))).map Grid.toRows)
def box5620_7_gram0_run8 : Option (Grid 12) := box5620_7_gram0_run8Rows.map Grid.ofRows
theorem box5620_7_gram0_run8_eq : (box5620_7_gram0_run0.bind (run row5620Orientation.signs 2 0x32612130)) = box5620_7_gram0_run8 := by decide +kernel

theorem box5620_7_gram0_run : box5620_7_start.bind (run row5620Orientation.signs 10 0x32612130321032612130321072a5a29532612130) = box5620_7_gram0_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x32612130321032612130321072a5a29532612130 box5620_7_gram0_run0_eq (box5620_7_gram0_run8_eq)

def box5620_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram0_run8 0 0 7 9 (-113944985933378) false).map Grid.toRows)
def box5620_7_gram0_left : Option (Grid 12) := box5620_7_gram0_leftRows.map Grid.ofRows
theorem box5620_7_gram0_left_eq : splitChild? row5620Orientation.signs box5620_7_gram0_run8 0 0 7 9 (-113944985933378) false = box5620_7_gram0_left := by decide +kernel

def box5620_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram0_run8 0 0 7 9 (-113944985933378) true).map Grid.toRows)
def box5620_7_gram0_right : Option (Grid 12) := box5620_7_gram0_rightRows.map Grid.ofRows
theorem box5620_7_gram0_right_eq : splitChild? row5620Orientation.signs box5620_7_gram0_run8 0 0 7 9 (-113944985933378) true = box5620_7_gram0_right := by decide +kernel

def box5620_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram0_left.bind (run row5620Orientation.signs 8 0x603221303210826393629162326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5620_7_gram1_run0 : Option (Grid 12) := box5620_7_gram1_run0Rows.map Grid.ofRows
theorem box5620_7_gram1_run0_eq : (box5620_7_gram0_left.bind (run row5620Orientation.signs 8 0x603221303210826393629162326121303210326121303210326121303210326121303210)) = box5620_7_gram1_run0 := by decide +kernel

def box5620_7_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram1_run0.bind (run row5620Orientation.signs 8 0x6032213032108263936291623261213032103261))).map Grid.toRows)
def box5620_7_gram1_run8 : Option (Grid 12) := box5620_7_gram1_run8Rows.map Grid.ofRows
theorem box5620_7_gram1_run8_eq : (box5620_7_gram1_run0.bind (run row5620Orientation.signs 8 0x6032213032108263936291623261213032103261)) = box5620_7_gram1_run8 := by decide +kernel

def box5620_7_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram1_run8.bind (run row5620Orientation.signs 2 0x60322130))).map Grid.toRows)
def box5620_7_gram1_run16 : Option (Grid 12) := box5620_7_gram1_run16Rows.map Grid.ofRows
theorem box5620_7_gram1_run16_eq : (box5620_7_gram1_run8.bind (run row5620Orientation.signs 2 0x60322130)) = box5620_7_gram1_run16 := by decide +kernel

theorem box5620_7_gram1_run : box5620_7_gram0_left.bind (run row5620Orientation.signs 18 0x603221303210826393629162326121303210326121303210326121303210326121303210) = box5620_7_gram1_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x603221303210826393629162326121303210326121303210326121303210326121303210 box5620_7_gram1_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x6032213032108263936291623261213032103261 box5620_7_gram1_run8_eq (box5620_7_gram1_run16_eq))

def box5620_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram1_run16 0 0 1 9 (106738709684075) false).map Grid.toRows)
def box5620_7_gram1_left : Option (Grid 12) := box5620_7_gram1_leftRows.map Grid.ofRows
theorem box5620_7_gram1_left_eq : splitChild? row5620Orientation.signs box5620_7_gram1_run16 0 0 1 9 (106738709684075) false = box5620_7_gram1_left := by decide +kernel

def box5620_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram1_run16 0 0 1 9 (106738709684075) true).map Grid.toRows)
def box5620_7_gram1_right : Option (Grid 12) := box5620_7_gram1_rightRows.map Grid.ofRows
theorem box5620_7_gram1_right_eq : splitChild? row5620Orientation.signs box5620_7_gram1_run16 0 0 1 9 (106738709684075) true = box5620_7_gram1_right := by decide +kernel

theorem box5620_7_gram2_run : box5620_7_gram1_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram1_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram1_left

def box5620_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram1_left 0 0 3 9 (-128022280355604) false).map Grid.toRows)
def box5620_7_gram2_left : Option (Grid 12) := box5620_7_gram2_leftRows.map Grid.ofRows
theorem box5620_7_gram2_left_eq : splitChild? row5620Orientation.signs box5620_7_gram1_left 0 0 3 9 (-128022280355604) false = box5620_7_gram2_left := by decide +kernel

def box5620_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram1_left 0 0 3 9 (-128022280355604) true).map Grid.toRows)
def box5620_7_gram2_right : Option (Grid 12) := box5620_7_gram2_rightRows.map Grid.ofRows
theorem box5620_7_gram2_right_eq : splitChild? row5620Orientation.signs box5620_7_gram1_left 0 0 3 9 (-128022280355604) true = box5620_7_gram2_right := by decide +kernel

def box5620_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram2_left.bind (run row5620Orientation.signs 1 0x9843))).map Grid.toRows)
def box5620_7_gram3_run0 : Option (Grid 12) := box5620_7_gram3_run0Rows.map Grid.ofRows
theorem box5620_7_gram3_run0_eq : (box5620_7_gram2_left.bind (run row5620Orientation.signs 1 0x9843)) = box5620_7_gram3_run0 := by decide +kernel

theorem box5620_7_gram3_run : box5620_7_gram2_left.bind (run row5620Orientation.signs 1 0x9843) = box5620_7_gram3_run0 :=
  box5620_7_gram3_run0_eq

def box5620_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_run0 0 0 7 9 (-160344178163677) false).map Grid.toRows)
def box5620_7_gram3_left : Option (Grid 12) := box5620_7_gram3_leftRows.map Grid.ofRows
theorem box5620_7_gram3_left_eq : splitChild? row5620Orientation.signs box5620_7_gram3_run0 0 0 7 9 (-160344178163677) false = box5620_7_gram3_left := by decide +kernel

def box5620_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram3_run0 0 0 7 9 (-160344178163677) true).map Grid.toRows)
def box5620_7_gram3_right : Option (Grid 12) := box5620_7_gram3_rightRows.map Grid.ofRows
theorem box5620_7_gram3_right_eq : splitChild? row5620Orientation.signs box5620_7_gram3_run0 0 0 7 9 (-160344178163677) true = box5620_7_gram3_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
