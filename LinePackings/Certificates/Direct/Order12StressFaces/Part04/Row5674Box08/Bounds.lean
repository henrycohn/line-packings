module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
def box5674_8_start : Option (Grid 12) := box5674_8_startRows.map Grid.ofRows
theorem box5674_8_start_eq : (some (angleStart row5674Pattern row5674Cuts (206743370393976, 207112806300908))) = box5674_8_start := by decide +kernel

def box5674_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_start.bind (run row5674Orientation.signs 8 0x3261213032102130321032612130321072a5a295b163326121303210))).map Grid.toRows)
def box5674_8_gram0_run0 : Option (Grid 12) := box5674_8_gram0_run0Rows.map Grid.ofRows
theorem box5674_8_gram0_run0_eq : (box5674_8_start.bind (run row5674Orientation.signs 8 0x3261213032102130321032612130321072a5a295b163326121303210)) = box5674_8_gram0_run0 := by decide +kernel

def box5674_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram0_run0.bind (run row5674Orientation.signs 6 0x326121303210213032103261))).map Grid.toRows)
def box5674_8_gram0_run8 : Option (Grid 12) := box5674_8_gram0_run8Rows.map Grid.ofRows
theorem box5674_8_gram0_run8_eq : (box5674_8_gram0_run0.bind (run row5674Orientation.signs 6 0x326121303210213032103261)) = box5674_8_gram0_run8 := by decide +kernel

theorem box5674_8_gram0_run : box5674_8_start.bind (run row5674Orientation.signs 14 0x3261213032102130321032612130321072a5a295b163326121303210) = box5674_8_gram0_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x3261213032102130321032612130321072a5a295b163326121303210 box5674_8_gram0_run0_eq (box5674_8_gram0_run8_eq)

def box5674_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram0_run8 0 0 7 9 (-114671920349500) false).map Grid.toRows)
def box5674_8_gram0_left : Option (Grid 12) := box5674_8_gram0_leftRows.map Grid.ofRows
theorem box5674_8_gram0_left_eq : splitChild? row5674Orientation.signs box5674_8_gram0_run8 0 0 7 9 (-114671920349500) false = box5674_8_gram0_left := by decide +kernel

def box5674_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram0_run8 0 0 7 9 (-114671920349500) true).map Grid.toRows)
def box5674_8_gram0_right : Option (Grid 12) := box5674_8_gram0_rightRows.map Grid.ofRows
theorem box5674_8_gram0_right_eq : splitChild? row5674Orientation.signs box5674_8_gram0_run8 0 0 7 9 (-114671920349500) true = box5674_8_gram0_right := by decide +kernel

def box5674_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram0_left.bind (run row5674Orientation.signs 8 0x5320506260327230321021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_8_gram1_run0 : Option (Grid 12) := box5674_8_gram1_run0Rows.map Grid.ofRows
theorem box5674_8_gram1_run0_eq : (box5674_8_gram0_left.bind (run row5674Orientation.signs 8 0x5320506260327230321021303210326121303210326121303210326121303210326121303210)) = box5674_8_gram1_run0 := by decide +kernel

def box5674_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram1_run0.bind (run row5674Orientation.signs 8 0x53205062603272303210213032103261213032103261))).map Grid.toRows)
def box5674_8_gram1_run8 : Option (Grid 12) := box5674_8_gram1_run8Rows.map Grid.ofRows
theorem box5674_8_gram1_run8_eq : (box5674_8_gram1_run0.bind (run row5674Orientation.signs 8 0x53205062603272303210213032103261213032103261)) = box5674_8_gram1_run8 := by decide +kernel

def box5674_8_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram1_run8.bind (run row5674Orientation.signs 3 0x532050626032))).map Grid.toRows)
def box5674_8_gram1_run16 : Option (Grid 12) := box5674_8_gram1_run16Rows.map Grid.ofRows
theorem box5674_8_gram1_run16_eq : (box5674_8_gram1_run8.bind (run row5674Orientation.signs 3 0x532050626032)) = box5674_8_gram1_run16 := by decide +kernel

theorem box5674_8_gram1_run : box5674_8_gram0_left.bind (run row5674Orientation.signs 19 0x5320506260327230321021303210326121303210326121303210326121303210326121303210) = box5674_8_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x5320506260327230321021303210326121303210326121303210326121303210326121303210 box5674_8_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x53205062603272303210213032103261213032103261 box5674_8_gram1_run8_eq (box5674_8_gram1_run16_eq))

def box5674_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram1_run16 0 0 1 9 (107101279005143) false).map Grid.toRows)
def box5674_8_gram1_left : Option (Grid 12) := box5674_8_gram1_leftRows.map Grid.ofRows
theorem box5674_8_gram1_left_eq : splitChild? row5674Orientation.signs box5674_8_gram1_run16 0 0 1 9 (107101279005143) false = box5674_8_gram1_left := by decide +kernel

def box5674_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram1_run16 0 0 1 9 (107101279005143) true).map Grid.toRows)
def box5674_8_gram1_right : Option (Grid 12) := box5674_8_gram1_rightRows.map Grid.ofRows
theorem box5674_8_gram1_right_eq : splitChild? row5674Orientation.signs box5674_8_gram1_run16 0 0 1 9 (107101279005143) true = box5674_8_gram1_right := by decide +kernel

theorem box5674_8_gram2_run : box5674_8_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram1_left

def box5674_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram1_left 0 0 3 9 (-128326820666607) false).map Grid.toRows)
def box5674_8_gram2_left : Option (Grid 12) := box5674_8_gram2_leftRows.map Grid.ofRows
theorem box5674_8_gram2_left_eq : splitChild? row5674Orientation.signs box5674_8_gram1_left 0 0 3 9 (-128326820666607) false = box5674_8_gram2_left := by decide +kernel

def box5674_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram1_left 0 0 3 9 (-128326820666607) true).map Grid.toRows)
def box5674_8_gram2_right : Option (Grid 12) := box5674_8_gram2_rightRows.map Grid.ofRows
theorem box5674_8_gram2_right_eq : splitChild? row5674Orientation.signs box5674_8_gram1_left 0 0 3 9 (-128326820666607) true = box5674_8_gram2_right := by decide +kernel

theorem box5674_8_gram3_run : box5674_8_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram2_left

def box5674_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram2_left 0 0 7 9 (-160892363325204) false).map Grid.toRows)
def box5674_8_gram3_left : Option (Grid 12) := box5674_8_gram3_leftRows.map Grid.ofRows
theorem box5674_8_gram3_left_eq : splitChild? row5674Orientation.signs box5674_8_gram2_left 0 0 7 9 (-160892363325204) false = box5674_8_gram3_left := by decide +kernel

def box5674_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram2_left 0 0 7 9 (-160892363325204) true).map Grid.toRows)
def box5674_8_gram3_right : Option (Grid 12) := box5674_8_gram3_rightRows.map Grid.ofRows
theorem box5674_8_gram3_right_eq : splitChild? row5674Orientation.signs box5674_8_gram2_left 0 0 7 9 (-160892363325204) true = box5674_8_gram3_right := by decide +kernel

def box5674_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram0_right.bind (run row5674Orientation.signs 8 0x3210723021303210603232612130326121303210326121303210))).map Grid.toRows)
def box5674_8_gram72_run0 : Option (Grid 12) := box5674_8_gram72_run0Rows.map Grid.ofRows
theorem box5674_8_gram72_run0_eq : (box5674_8_gram0_right.bind (run row5674Orientation.signs 8 0x3210723021303210603232612130326121303210326121303210)) = box5674_8_gram72_run0 := by decide +kernel

def box5674_8_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram72_run0.bind (run row5674Orientation.signs 5 0x32107230213032106032))).map Grid.toRows)
def box5674_8_gram72_run8 : Option (Grid 12) := box5674_8_gram72_run8Rows.map Grid.ofRows
theorem box5674_8_gram72_run8_eq : (box5674_8_gram72_run0.bind (run row5674Orientation.signs 5 0x32107230213032106032)) = box5674_8_gram72_run8 := by decide +kernel

theorem box5674_8_gram72_run : box5674_8_gram0_right.bind (run row5674Orientation.signs 13 0x3210723021303210603232612130326121303210326121303210) = box5674_8_gram72_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x3210723021303210603232612130326121303210326121303210 box5674_8_gram72_run0_eq (box5674_8_gram72_run8_eq)

def box5674_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram72_run8 0 0 1 9 (107101279005143) false).map Grid.toRows)
def box5674_8_gram72_left : Option (Grid 12) := box5674_8_gram72_leftRows.map Grid.ofRows
theorem box5674_8_gram72_left_eq : splitChild? row5674Orientation.signs box5674_8_gram72_run8 0 0 1 9 (107101279005143) false = box5674_8_gram72_left := by decide +kernel

def box5674_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram72_run8 0 0 1 9 (107101279005143) true).map Grid.toRows)
def box5674_8_gram72_right : Option (Grid 12) := box5674_8_gram72_rightRows.map Grid.ofRows
theorem box5674_8_gram72_right_eq : splitChild? row5674Orientation.signs box5674_8_gram72_run8 0 0 1 9 (107101279005143) true = box5674_8_gram72_right := by decide +kernel

theorem box5674_8_gram73_run : box5674_8_gram72_left.bind (run row5674Orientation.signs 0 0x0) = box5674_8_gram72_left :=
  run_from_zero row5674Orientation.signs 0 box5674_8_gram72_left

def box5674_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram72_left 0 0 3 9 (-128326820666607) false).map Grid.toRows)
def box5674_8_gram73_left : Option (Grid 12) := box5674_8_gram73_leftRows.map Grid.ofRows
theorem box5674_8_gram73_left_eq : splitChild? row5674Orientation.signs box5674_8_gram72_left 0 0 3 9 (-128326820666607) false = box5674_8_gram73_left := by decide +kernel

def box5674_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram72_left 0 0 3 9 (-128326820666607) true).map Grid.toRows)
def box5674_8_gram73_right : Option (Grid 12) := box5674_8_gram73_rightRows.map Grid.ofRows
theorem box5674_8_gram73_right_eq : splitChild? row5674Orientation.signs box5674_8_gram72_left 0 0 3 9 (-128326820666607) true = box5674_8_gram73_right := by decide +kernel

def box5674_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_8_gram73_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
def box5674_8_gram74_run0 : Option (Grid 12) := box5674_8_gram74_run0Rows.map Grid.ofRows
theorem box5674_8_gram74_run0_eq : (box5674_8_gram73_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_8_gram74_run0 := by decide +kernel

theorem box5674_8_gram74_run : box5674_8_gram73_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_8_gram74_run0 :=
  box5674_8_gram74_run0_eq

def box5674_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram74_run0 0 0 7 9 (-68451477373796) false).map Grid.toRows)
def box5674_8_gram74_left : Option (Grid 12) := box5674_8_gram74_leftRows.map Grid.ofRows
theorem box5674_8_gram74_left_eq : splitChild? row5674Orientation.signs box5674_8_gram74_run0 0 0 7 9 (-68451477373796) false = box5674_8_gram74_left := by decide +kernel

def box5674_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_8_gram74_run0 0 0 7 9 (-68451477373796) true).map Grid.toRows)
def box5674_8_gram74_right : Option (Grid 12) := box5674_8_gram74_rightRows.map Grid.ofRows
theorem box5674_8_gram74_right_eq : splitChild? row5674Orientation.signs box5674_8_gram74_run0 0 0 7 9 (-68451477373796) true = box5674_8_gram74_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
