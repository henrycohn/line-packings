module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
def box5674_5_start : Option (Grid 12) := box5674_5_startRows.map Grid.ofRows
theorem box5674_5_start_eq : (some (angleStart row5674Pattern row5674Cuts (205635062673177, 206004498580110))) = box5674_5_start := by decide +kernel

def box5674_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_start.bind (run row5674Orientation.signs 8 0x32612130321032612130321032612130321072a5a295b16332612130))).map Grid.toRows)
def box5674_5_gram0_run0 : Option (Grid 12) := box5674_5_gram0_run0Rows.map Grid.ofRows
theorem box5674_5_gram0_run0_eq : (box5674_5_start.bind (run row5674Orientation.signs 8 0x32612130321032612130321032612130321072a5a295b16332612130)) = box5674_5_gram0_run0 := by decide +kernel

def box5674_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram0_run0.bind (run row5674Orientation.signs 6 0x326121303210326121303210))).map Grid.toRows)
def box5674_5_gram0_run8 : Option (Grid 12) := box5674_5_gram0_run8Rows.map Grid.ofRows
theorem box5674_5_gram0_run8_eq : (box5674_5_gram0_run0.bind (run row5674Orientation.signs 6 0x326121303210326121303210)) = box5674_5_gram0_run8 := by decide +kernel

theorem box5674_5_gram0_run : box5674_5_start.bind (run row5674Orientation.signs 14 0x32612130321032612130321032612130321072a5a295b16332612130) = box5674_5_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x32612130321032612130321032612130321072a5a295b16332612130 box5674_5_gram0_run0_eq (box5674_5_gram0_run8_eq)

def box5674_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram0_run8 0 0 7 9 (-112494026408898) false).map Grid.toRows)
def box5674_5_gram0_left : Option (Grid 12) := box5674_5_gram0_leftRows.map Grid.ofRows
theorem box5674_5_gram0_left_eq : splitChild? row5674Orientation.signs box5674_5_gram0_run8 0 0 7 9 (-112494026408898) false = box5674_5_gram0_left := by decide +kernel

def box5674_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram0_run8 0 0 7 9 (-112494026408898) true).map Grid.toRows)
def box5674_5_gram0_right : Option (Grid 12) := box5674_5_gram0_rightRows.map Grid.ofRows
theorem box5674_5_gram0_right_eq : splitChild? row5674Orientation.signs box5674_5_gram0_run8 0 0 7 9 (-112494026408898) true = box5674_5_gram0_right := by decide +kernel

def box5674_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram0_left.bind (run row5674Orientation.signs 8 0x60327230321021305320506260323261321021303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_5_gram1_run0 : Option (Grid 12) := box5674_5_gram1_run0Rows.map Grid.ofRows
theorem box5674_5_gram1_run0_eq : (box5674_5_gram0_left.bind (run row5674Orientation.signs 8 0x60327230321021305320506260323261321021303210326121303210326121303210326121303210)) = box5674_5_gram1_run0 := by decide +kernel

def box5674_5_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram1_run0.bind (run row5674Orientation.signs 8 0x603272303210213053205062603232613210213032103261))).map Grid.toRows)
def box5674_5_gram1_run8 : Option (Grid 12) := box5674_5_gram1_run8Rows.map Grid.ofRows
theorem box5674_5_gram1_run8_eq : (box5674_5_gram1_run0.bind (run row5674Orientation.signs 8 0x603272303210213053205062603232613210213032103261)) = box5674_5_gram1_run8 := by decide +kernel

def box5674_5_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram1_run8.bind (run row5674Orientation.signs 4 0x6032723032102130))).map Grid.toRows)
def box5674_5_gram1_run16 : Option (Grid 12) := box5674_5_gram1_run16Rows.map Grid.ofRows
theorem box5674_5_gram1_run16_eq : (box5674_5_gram1_run8.bind (run row5674Orientation.signs 4 0x6032723032102130)) = box5674_5_gram1_run16 := by decide +kernel

theorem box5674_5_gram1_run : box5674_5_gram0_left.bind (run row5674Orientation.signs 20 0x60327230321021305320506260323261321021303210326121303210326121303210326121303210) = box5674_5_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x60327230321021305320506260323261321021303210326121303210326121303210326121303210 box5674_5_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x603272303210213053205062603232613210213032103261 box5674_5_gram1_run8_eq (box5674_5_gram1_run16_eq))

def box5674_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram1_run16 0 0 1 9 (106011237598633) false).map Grid.toRows)
def box5674_5_gram1_left : Option (Grid 12) := box5674_5_gram1_leftRows.map Grid.ofRows
theorem box5674_5_gram1_left_eq : splitChild? row5674Orientation.signs box5674_5_gram1_run16 0 0 1 9 (106011237598633) false = box5674_5_gram1_left := by decide +kernel

def box5674_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram1_run16 0 0 1 9 (106011237598633) true).map Grid.toRows)
def box5674_5_gram1_right : Option (Grid 12) := box5674_5_gram1_rightRows.map Grid.ofRows
theorem box5674_5_gram1_right_eq : splitChild? row5674Orientation.signs box5674_5_gram1_run16 0 0 1 9 (106011237598633) true = box5674_5_gram1_right := by decide +kernel

theorem box5674_5_gram2_run : box5674_5_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_5_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_5_gram1_left

def box5674_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram1_left 0 0 3 9 (-128408576941585) false).map Grid.toRows)
def box5674_5_gram2_left : Option (Grid 12) := box5674_5_gram2_leftRows.map Grid.ofRows
theorem box5674_5_gram2_left_eq : splitChild? row5674Orientation.signs box5674_5_gram1_left 0 0 3 9 (-128408576941585) false = box5674_5_gram2_left := by decide +kernel

def box5674_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram1_left 0 0 3 9 (-128408576941585) true).map Grid.toRows)
def box5674_5_gram2_right : Option (Grid 12) := box5674_5_gram2_rightRows.map Grid.ofRows
theorem box5674_5_gram2_right_eq : splitChild? row5674Orientation.signs box5674_5_gram1_left 0 0 3 9 (-128408576941585) true = box5674_5_gram2_right := by decide +kernel

def box5674_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram0_right.bind (run row5674Orientation.signs 8 0x723032102130603232612130321021303210b26332612130326121303210326121303210))).map Grid.toRows)
def box5674_5_gram66_run0 : Option (Grid 12) := box5674_5_gram66_run0Rows.map Grid.ofRows
theorem box5674_5_gram66_run0_eq : (box5674_5_gram0_right.bind (run row5674Orientation.signs 8 0x723032102130603232612130321021303210b26332612130326121303210326121303210)) = box5674_5_gram66_run0 := by decide +kernel

def box5674_5_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram66_run0.bind (run row5674Orientation.signs 8 0x723032102130603232612130321021303210b263))).map Grid.toRows)
def box5674_5_gram66_run8 : Option (Grid 12) := box5674_5_gram66_run8Rows.map Grid.ofRows
theorem box5674_5_gram66_run8_eq : (box5674_5_gram66_run0.bind (run row5674Orientation.signs 8 0x723032102130603232612130321021303210b263)) = box5674_5_gram66_run8 := by decide +kernel

def box5674_5_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_5_gram66_run8.bind (run row5674Orientation.signs 2 0x72303210))).map Grid.toRows)
def box5674_5_gram66_run16 : Option (Grid 12) := box5674_5_gram66_run16Rows.map Grid.ofRows
theorem box5674_5_gram66_run16_eq : (box5674_5_gram66_run8.bind (run row5674Orientation.signs 2 0x72303210)) = box5674_5_gram66_run16 := by decide +kernel

theorem box5674_5_gram66_run : box5674_5_gram0_right.bind (run row5674Orientation.signs 18 0x723032102130603232612130321021303210b26332612130326121303210326121303210) = box5674_5_gram66_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x723032102130603232612130321021303210b26332612130326121303210326121303210 box5674_5_gram66_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x723032102130603232612130321021303210b263 box5674_5_gram66_run8_eq (box5674_5_gram66_run16_eq))

def box5674_5_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram66_run16 0 0 1 9 (106011237598633) false).map Grid.toRows)
def box5674_5_gram66_left : Option (Grid 12) := box5674_5_gram66_leftRows.map Grid.ofRows
theorem box5674_5_gram66_left_eq : splitChild? row5674Orientation.signs box5674_5_gram66_run16 0 0 1 9 (106011237598633) false = box5674_5_gram66_left := by decide +kernel

def box5674_5_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_5_gram66_run16 0 0 1 9 (106011237598633) true).map Grid.toRows)
def box5674_5_gram66_right : Option (Grid 12) := box5674_5_gram66_rightRows.map Grid.ofRows
theorem box5674_5_gram66_right_eq : splitChild? row5674Orientation.signs box5674_5_gram66_run16 0 0 1 9 (106011237598633) true = box5674_5_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
