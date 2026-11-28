module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box5674_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5674Pattern row5674Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
def box5674_6_start : Option (Grid 12) := box5674_6_startRows.map Grid.ofRows
theorem box5674_6_start_eq : (some (angleStart row5674Pattern row5674Cuts (206004498580110, 206373934487043))) = box5674_6_start := by decide +kernel

def box5674_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_start.bind (run row5674Orientation.signs 8 0x2130321032612130321032612130321032612130321072a5a295b163326121303210))).map Grid.toRows)
def box5674_6_gram0_run0 : Option (Grid 12) := box5674_6_gram0_run0Rows.map Grid.ofRows
theorem box5674_6_gram0_run0_eq : (box5674_6_start.bind (run row5674Orientation.signs 8 0x2130321032612130321032612130321032612130321072a5a295b163326121303210)) = box5674_6_gram0_run0 := by decide +kernel

def box5674_6_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram0_run0.bind (run row5674Orientation.signs 8 0x213032103261213032103261213032103261))).map Grid.toRows)
def box5674_6_gram0_run8 : Option (Grid 12) := box5674_6_gram0_run8Rows.map Grid.ofRows
theorem box5674_6_gram0_run8_eq : (box5674_6_gram0_run0.bind (run row5674Orientation.signs 8 0x213032103261213032103261213032103261)) = box5674_6_gram0_run8 := by decide +kernel

def box5674_6_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram0_run8.bind (run row5674Orientation.signs 1 0x2130))).map Grid.toRows)
def box5674_6_gram0_run16 : Option (Grid 12) := box5674_6_gram0_run16Rows.map Grid.ofRows
theorem box5674_6_gram0_run16_eq : (box5674_6_gram0_run8.bind (run row5674Orientation.signs 1 0x2130)) = box5674_6_gram0_run16 := by decide +kernel

theorem box5674_6_gram0_run : box5674_6_start.bind (run row5674Orientation.signs 17 0x2130321032612130321032612130321032612130321072a5a295b163326121303210) = box5674_6_gram0_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0x2130321032612130321032612130321032612130321072a5a295b163326121303210 box5674_6_gram0_run0_eq (run_from_eq row5674Orientation.signs 8 1 0x213032103261213032103261213032103261 box5674_6_gram0_run8_eq (box5674_6_gram0_run16_eq))

def box5674_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram0_run16 0 0 7 9 (-113219021286511) false).map Grid.toRows)
def box5674_6_gram0_left : Option (Grid 12) := box5674_6_gram0_leftRows.map Grid.ofRows
theorem box5674_6_gram0_left_eq : splitChild? row5674Orientation.signs box5674_6_gram0_run16 0 0 7 9 (-113219021286511) false = box5674_6_gram0_left := by decide +kernel

def box5674_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram0_run16 0 0 7 9 (-113219021286511) true).map Grid.toRows)
def box5674_6_gram0_right : Option (Grid 12) := box5674_6_gram0_rightRows.map Grid.ofRows
theorem box5674_6_gram0_right_eq : splitChild? row5674Orientation.signs box5674_6_gram0_run16 0 0 7 9 (-113219021286511) true = box5674_6_gram0_right := by decide +kernel

def box5674_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram0_left.bind (run row5674Orientation.signs 8 0x5320321050626032723021303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
def box5674_6_gram1_run0 : Option (Grid 12) := box5674_6_gram1_run0Rows.map Grid.ofRows
theorem box5674_6_gram1_run0_eq : (box5674_6_gram0_left.bind (run row5674Orientation.signs 8 0x5320321050626032723021303210326121303210326121303210326121303210326121303210)) = box5674_6_gram1_run0 := by decide +kernel

def box5674_6_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram1_run0.bind (run row5674Orientation.signs 8 0x53203210506260327230213032103261213032103261))).map Grid.toRows)
def box5674_6_gram1_run8 : Option (Grid 12) := box5674_6_gram1_run8Rows.map Grid.ofRows
theorem box5674_6_gram1_run8_eq : (box5674_6_gram1_run0.bind (run row5674Orientation.signs 8 0x53203210506260327230213032103261213032103261)) = box5674_6_gram1_run8 := by decide +kernel

def box5674_6_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram1_run8.bind (run row5674Orientation.signs 3 0x532032105062))).map Grid.toRows)
def box5674_6_gram1_run16 : Option (Grid 12) := box5674_6_gram1_run16Rows.map Grid.ofRows
theorem box5674_6_gram1_run16_eq : (box5674_6_gram1_run8.bind (run row5674Orientation.signs 3 0x532032105062)) = box5674_6_gram1_run16 := by decide +kernel

theorem box5674_6_gram1_run : box5674_6_gram0_left.bind (run row5674Orientation.signs 19 0x5320321050626032723021303210326121303210326121303210326121303210326121303210) = box5674_6_gram1_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x5320321050626032723021303210326121303210326121303210326121303210326121303210 box5674_6_gram1_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x53203210506260327230213032103261213032103261 box5674_6_gram1_run8_eq (box5674_6_gram1_run16_eq))

def box5674_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram1_run16 0 0 1 9 (106375399239183) false).map Grid.toRows)
def box5674_6_gram1_left : Option (Grid 12) := box5674_6_gram1_leftRows.map Grid.ofRows
theorem box5674_6_gram1_left_eq : splitChild? row5674Orientation.signs box5674_6_gram1_run16 0 0 1 9 (106375399239183) false = box5674_6_gram1_left := by decide +kernel

def box5674_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram1_run16 0 0 1 9 (106375399239183) true).map Grid.toRows)
def box5674_6_gram1_right : Option (Grid 12) := box5674_6_gram1_rightRows.map Grid.ofRows
theorem box5674_6_gram1_right_eq : splitChild? row5674Orientation.signs box5674_6_gram1_run16 0 0 1 9 (106375399239183) true = box5674_6_gram1_right := by decide +kernel

theorem box5674_6_gram2_run : box5674_6_gram1_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram1_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram1_left

def box5674_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram1_left 0 0 3 9 (-127742550074850) false).map Grid.toRows)
def box5674_6_gram2_left : Option (Grid 12) := box5674_6_gram2_leftRows.map Grid.ofRows
theorem box5674_6_gram2_left_eq : splitChild? row5674Orientation.signs box5674_6_gram1_left 0 0 3 9 (-127742550074850) false = box5674_6_gram2_left := by decide +kernel

def box5674_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram1_left 0 0 3 9 (-127742550074850) true).map Grid.toRows)
def box5674_6_gram2_right : Option (Grid 12) := box5674_6_gram2_rightRows.map Grid.ofRows
theorem box5674_6_gram2_right_eq : splitChild? row5674Orientation.signs box5674_6_gram1_left 0 0 3 9 (-127742550074850) true = box5674_6_gram2_right := by decide +kernel

theorem box5674_6_gram3_run : box5674_6_gram2_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram2_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram2_left

def box5674_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram2_left 0 0 7 9 (-159796477886777) false).map Grid.toRows)
def box5674_6_gram3_left : Option (Grid 12) := box5674_6_gram3_leftRows.map Grid.ofRows
theorem box5674_6_gram3_left_eq : splitChild? row5674Orientation.signs box5674_6_gram2_left 0 0 7 9 (-159796477886777) false = box5674_6_gram3_left := by decide +kernel

def box5674_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram2_left 0 0 7 9 (-159796477886777) true).map Grid.toRows)
def box5674_6_gram3_right : Option (Grid 12) := box5674_6_gram3_rightRows.map Grid.ofRows
theorem box5674_6_gram3_right_eq : splitChild? row5674Orientation.signs box5674_6_gram2_left 0 0 7 9 (-159796477886777) true = box5674_6_gram3_right := by decide +kernel

def box5674_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram0_right.bind (run row5674Orientation.signs 7 0x3210506260323261723021303210))).map Grid.toRows)
def box5674_6_gram66_run0 : Option (Grid 12) := box5674_6_gram66_run0Rows.map Grid.ofRows
theorem box5674_6_gram66_run0_eq : (box5674_6_gram0_right.bind (run row5674Orientation.signs 7 0x3210506260323261723021303210)) = box5674_6_gram66_run0 := by decide +kernel

theorem box5674_6_gram66_run : box5674_6_gram0_right.bind (run row5674Orientation.signs 7 0x3210506260323261723021303210) = box5674_6_gram66_run0 :=
  box5674_6_gram66_run0_eq

def box5674_6_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram66_run0 0 0 1 9 (106375399239183) false).map Grid.toRows)
def box5674_6_gram66_left : Option (Grid 12) := box5674_6_gram66_leftRows.map Grid.ofRows
theorem box5674_6_gram66_left_eq : splitChild? row5674Orientation.signs box5674_6_gram66_run0 0 0 1 9 (106375399239183) false = box5674_6_gram66_left := by decide +kernel

def box5674_6_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram66_run0 0 0 1 9 (106375399239183) true).map Grid.toRows)
def box5674_6_gram66_right : Option (Grid 12) := box5674_6_gram66_rightRows.map Grid.ofRows
theorem box5674_6_gram66_right_eq : splitChild? row5674Orientation.signs box5674_6_gram66_run0 0 0 1 9 (106375399239183) true = box5674_6_gram66_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
