module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23072 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box23072_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23072Pattern row23072Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box23072_13_start : Option (Grid 12) := box23072_13_startRows.map Grid.ofRows
theorem box23072_13_start_eq : (some (angleStart row23072Pattern row23072Cuts (208590549928640, 208959985835573))) = box23072_13_start := by decide +kernel

def box23072_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_start.bind (run row23072Orientation.signs 12 0x8051502164902130321064a9b18571852185a964a0622130))).map Grid.toRows)
def box23072_13_gram0_run0 : Option (Grid 12) := box23072_13_gram0_run0Rows.map Grid.ofRows
theorem box23072_13_gram0_run0_eq : (box23072_13_start.bind (run row23072Orientation.signs 12 0x8051502164902130321064a9b18571852185a964a0622130)) = box23072_13_gram0_run0 := by decide +kernel

theorem box23072_13_gram0_run : box23072_13_start.bind (run row23072Orientation.signs 12 0x8051502164902130321064a9b18571852185a964a0622130) = box23072_13_gram0_run0 :=
  box23072_13_gram0_run0_eq

def box23072_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram0_run0 0 0 1 11 (115210183657349) false).map Grid.toRows)
def box23072_13_gram0_left : Option (Grid 12) := box23072_13_gram0_leftRows.map Grid.ofRows
theorem box23072_13_gram0_left_eq : splitChild? row23072Orientation.signs box23072_13_gram0_run0 0 0 1 11 (115210183657349) false = box23072_13_gram0_left := by decide +kernel

def box23072_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram0_run0 0 0 1 11 (115210183657349) true).map Grid.toRows)
def box23072_13_gram0_right : Option (Grid 12) := box23072_13_gram0_rightRows.map Grid.ofRows
theorem box23072_13_gram0_right_eq : splitChild? row23072Orientation.signs box23072_13_gram0_run0 0 0 1 11 (115210183657349) true = box23072_13_gram0_right := by decide +kernel

def box23072_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23072_13_gram1_run0 : Option (Grid 12) := box23072_13_gram1_run0Rows.map Grid.ofRows
theorem box23072_13_gram1_run0_eq : (box23072_13_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23072_13_gram1_run0 := by decide +kernel

theorem box23072_13_gram1_run : box23072_13_gram0_left.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23072_13_gram1_run0 :=
  box23072_13_gram1_run0_eq

def box23072_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_run0 0 0 1 11 (71446237879838) false).map Grid.toRows)
def box23072_13_gram1_left : Option (Grid 12) := box23072_13_gram1_leftRows.map Grid.ofRows
theorem box23072_13_gram1_left_eq : splitChild? row23072Orientation.signs box23072_13_gram1_run0 0 0 1 11 (71446237879838) false = box23072_13_gram1_left := by decide +kernel

def box23072_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_run0 0 0 1 11 (71446237879838) true).map Grid.toRows)
def box23072_13_gram1_right : Option (Grid 12) := box23072_13_gram1_rightRows.map Grid.ofRows
theorem box23072_13_gram1_right_eq : splitChild? row23072Orientation.signs box23072_13_gram1_run0 0 0 1 11 (71446237879838) true = box23072_13_gram1_right := by decide +kernel

theorem box23072_13_gram15_run : box23072_13_gram1_right.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram1_right :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram1_right

def box23072_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_right 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box23072_13_gram15_left : Option (Grid 12) := box23072_13_gram15_leftRows.map Grid.ofRows
theorem box23072_13_gram15_left_eq : splitChild? row23072Orientation.signs box23072_13_gram1_right 0 0 0 5 (165996850333630) false = box23072_13_gram15_left := by decide +kernel

def box23072_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram1_right 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box23072_13_gram15_right : Option (Grid 12) := box23072_13_gram15_rightRows.map Grid.ofRows
theorem box23072_13_gram15_right_eq : splitChild? row23072Orientation.signs box23072_13_gram1_right 0 0 0 5 (165996850333630) true = box23072_13_gram15_right := by decide +kernel

theorem box23072_13_gram17_run : box23072_13_gram15_right.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram15_right :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram15_right

def box23072_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram15_right 0 0 1 11 (93328210768593) false).map Grid.toRows)
def box23072_13_gram17_left : Option (Grid 12) := box23072_13_gram17_leftRows.map Grid.ofRows
theorem box23072_13_gram17_left_eq : splitChild? row23072Orientation.signs box23072_13_gram15_right 0 0 1 11 (93328210768593) false = box23072_13_gram17_left := by decide +kernel

def box23072_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram15_right 0 0 1 11 (93328210768593) true).map Grid.toRows)
def box23072_13_gram17_right : Option (Grid 12) := box23072_13_gram17_rightRows.map Grid.ofRows
theorem box23072_13_gram17_right_eq : splitChild? row23072Orientation.signs box23072_13_gram15_right 0 0 1 11 (93328210768593) true = box23072_13_gram17_right := by decide +kernel

theorem box23072_13_gram33_run : box23072_13_gram17_right.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram17_right :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram17_right

def box23072_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram17_right 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box23072_13_gram33_left : Option (Grid 12) := box23072_13_gram33_leftRows.map Grid.ofRows
theorem box23072_13_gram33_left_eq : splitChild? row23072Orientation.signs box23072_13_gram17_right 0 0 0 5 (187478418084601) false = box23072_13_gram33_left := by decide +kernel

def box23072_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram17_right 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box23072_13_gram33_right : Option (Grid 12) := box23072_13_gram33_rightRows.map Grid.ofRows
theorem box23072_13_gram33_right_eq : splitChild? row23072Orientation.signs box23072_13_gram17_right 0 0 0 5 (187478418084601) true = box23072_13_gram33_right := by decide +kernel

def box23072_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram33_right.bind (run row23072Orientation.signs 2 0x73855310))).map Grid.toRows)
def box23072_13_gram45_run0 : Option (Grid 12) := box23072_13_gram45_run0Rows.map Grid.ofRows
theorem box23072_13_gram45_run0_eq : (box23072_13_gram33_right.bind (run row23072Orientation.signs 2 0x73855310)) = box23072_13_gram45_run0 := by decide +kernel

theorem box23072_13_gram45_run : box23072_13_gram33_right.bind (run row23072Orientation.signs 2 0x73855310) = box23072_13_gram45_run0 :=
  box23072_13_gram45_run0_eq

def box23072_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram45_run0 0 0 1 11 (104269197212971) false).map Grid.toRows)
def box23072_13_gram45_left : Option (Grid 12) := box23072_13_gram45_leftRows.map Grid.ofRows
theorem box23072_13_gram45_left_eq : splitChild? row23072Orientation.signs box23072_13_gram45_run0 0 0 1 11 (104269197212971) false = box23072_13_gram45_left := by decide +kernel

def box23072_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram45_run0 0 0 1 11 (104269197212971) true).map Grid.toRows)
def box23072_13_gram45_right : Option (Grid 12) := box23072_13_gram45_rightRows.map Grid.ofRows
theorem box23072_13_gram45_right_eq : splitChild? row23072Orientation.signs box23072_13_gram45_run0 0 0 1 11 (104269197212971) true = box23072_13_gram45_right := by decide +kernel

def box23072_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram45_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051))).map Grid.toRows)
def box23072_13_gram59_run0 : Option (Grid 12) := box23072_13_gram59_run0Rows.map Grid.ofRows
theorem box23072_13_gram59_run0_eq : (box23072_13_gram45_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051)) = box23072_13_gram59_run0 := by decide +kernel

theorem box23072_13_gram59_run : box23072_13_gram45_right.bind (run row23072Orientation.signs 4 0x651061b561b0b051) = box23072_13_gram59_run0 :=
  box23072_13_gram59_run0_eq

def box23072_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram59_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box23072_13_gram59_left : Option (Grid 12) := box23072_13_gram59_leftRows.map Grid.ofRows
theorem box23072_13_gram59_left_eq : splitChild? row23072Orientation.signs box23072_13_gram59_run0 0 0 0 5 (198219201960087) false = box23072_13_gram59_left := by decide +kernel

def box23072_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram59_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box23072_13_gram59_right : Option (Grid 12) := box23072_13_gram59_rightRows.map Grid.ofRows
theorem box23072_13_gram59_right_eq : splitChild? row23072Orientation.signs box23072_13_gram59_run0 0 0 0 5 (198219201960087) true = box23072_13_gram59_right := by decide +kernel

def box23072_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram0_right.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box23072_13_gram74_run0 : Option (Grid 12) := box23072_13_gram74_run0Rows.map Grid.ofRows
theorem box23072_13_gram74_run0_eq : (box23072_13_gram0_right.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box23072_13_gram74_run0 := by decide +kernel

theorem box23072_13_gram74_run : box23072_13_gram0_right.bind (run row23072Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box23072_13_gram74_run0 :=
  box23072_13_gram74_run0_eq

def box23072_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram74_run0 0 0 1 11 (158974129434860) false).map Grid.toRows)
def box23072_13_gram74_left : Option (Grid 12) := box23072_13_gram74_leftRows.map Grid.ofRows
theorem box23072_13_gram74_left_eq : splitChild? row23072Orientation.signs box23072_13_gram74_run0 0 0 1 11 (158974129434860) false = box23072_13_gram74_left := by decide +kernel

def box23072_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram74_run0 0 0 1 11 (158974129434860) true).map Grid.toRows)
def box23072_13_gram74_right : Option (Grid 12) := box23072_13_gram74_rightRows.map Grid.ofRows
theorem box23072_13_gram74_right_eq : splitChild? row23072Orientation.signs box23072_13_gram74_run0 0 0 1 11 (158974129434860) true = box23072_13_gram74_right := by decide +kernel

theorem box23072_13_gram75_run : box23072_13_gram74_left.bind (run row23072Orientation.signs 0 0x0) = box23072_13_gram74_left :=
  run_from_zero row23072Orientation.signs 0 box23072_13_gram74_left

def box23072_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram74_left 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box23072_13_gram75_left : Option (Grid 12) := box23072_13_gram75_leftRows.map Grid.ofRows
theorem box23072_13_gram75_left_eq : splitChild? row23072Orientation.signs box23072_13_gram74_left 0 0 0 5 (165996850333630) false = box23072_13_gram75_left := by decide +kernel

def box23072_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram74_left 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box23072_13_gram75_right : Option (Grid 12) := box23072_13_gram75_rightRows.map Grid.ofRows
theorem box23072_13_gram75_right_eq : splitChild? row23072Orientation.signs box23072_13_gram74_left 0 0 0 5 (165996850333630) true = box23072_13_gram75_right := by decide +kernel

def box23072_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram75_right.bind (run row23072Orientation.signs 1 0x5310))).map Grid.toRows)
def box23072_13_gram77_run0 : Option (Grid 12) := box23072_13_gram77_run0Rows.map Grid.ofRows
theorem box23072_13_gram77_run0_eq : (box23072_13_gram75_right.bind (run row23072Orientation.signs 1 0x5310)) = box23072_13_gram77_run0 := by decide +kernel

theorem box23072_13_gram77_run : box23072_13_gram75_right.bind (run row23072Orientation.signs 1 0x5310) = box23072_13_gram77_run0 :=
  box23072_13_gram77_run0_eq

def box23072_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram77_run0 0 0 1 11 (137092156546104) false).map Grid.toRows)
def box23072_13_gram77_left : Option (Grid 12) := box23072_13_gram77_leftRows.map Grid.ofRows
theorem box23072_13_gram77_left_eq : splitChild? row23072Orientation.signs box23072_13_gram77_run0 0 0 1 11 (137092156546104) false = box23072_13_gram77_left := by decide +kernel

def box23072_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram77_run0 0 0 1 11 (137092156546104) true).map Grid.toRows)
def box23072_13_gram77_right : Option (Grid 12) := box23072_13_gram77_rightRows.map Grid.ofRows
theorem box23072_13_gram77_right_eq : splitChild? row23072Orientation.signs box23072_13_gram77_run0 0 0 1 11 (137092156546104) true = box23072_13_gram77_right := by decide +kernel

def box23072_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram77_left.bind (run row23072Orientation.signs 3 0x61b061b5b051))).map Grid.toRows)
def box23072_13_gram78_run0 : Option (Grid 12) := box23072_13_gram78_run0Rows.map Grid.ofRows
theorem box23072_13_gram78_run0_eq : (box23072_13_gram77_left.bind (run row23072Orientation.signs 3 0x61b061b5b051)) = box23072_13_gram78_run0 := by decide +kernel

theorem box23072_13_gram78_run : box23072_13_gram77_left.bind (run row23072Orientation.signs 3 0x61b061b5b051) = box23072_13_gram78_run0 :=
  box23072_13_gram78_run0_eq

def box23072_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram78_run0 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box23072_13_gram78_left : Option (Grid 12) := box23072_13_gram78_leftRows.map Grid.ofRows
theorem box23072_13_gram78_left_eq : splitChild? row23072Orientation.signs box23072_13_gram78_run0 0 0 0 5 (187478418084601) false = box23072_13_gram78_left := by decide +kernel

def box23072_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram78_run0 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box23072_13_gram78_right : Option (Grid 12) := box23072_13_gram78_rightRows.map Grid.ofRows
theorem box23072_13_gram78_right_eq : splitChild? row23072Orientation.signs box23072_13_gram78_run0 0 0 0 5 (187478418084601) true = box23072_13_gram78_right := by decide +kernel

def box23072_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_13_gram78_right.bind (run row23072Orientation.signs 3 0x738565105310))).map Grid.toRows)
def box23072_13_gram84_run0 : Option (Grid 12) := box23072_13_gram84_run0Rows.map Grid.ofRows
theorem box23072_13_gram84_run0_eq : (box23072_13_gram78_right.bind (run row23072Orientation.signs 3 0x738565105310)) = box23072_13_gram84_run0 := by decide +kernel

theorem box23072_13_gram84_run : box23072_13_gram78_right.bind (run row23072Orientation.signs 3 0x738565105310) = box23072_13_gram84_run0 :=
  box23072_13_gram84_run0_eq

def box23072_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram84_run0 0 0 1 11 (126151170101726) false).map Grid.toRows)
def box23072_13_gram84_left : Option (Grid 12) := box23072_13_gram84_leftRows.map Grid.ofRows
theorem box23072_13_gram84_left_eq : splitChild? row23072Orientation.signs box23072_13_gram84_run0 0 0 1 11 (126151170101726) false = box23072_13_gram84_left := by decide +kernel

def box23072_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_13_gram84_run0 0 0 1 11 (126151170101726) true).map Grid.toRows)
def box23072_13_gram84_right : Option (Grid 12) := box23072_13_gram84_rightRows.map Grid.ofRows
theorem box23072_13_gram84_right_eq : splitChild? row23072Orientation.signs box23072_13_gram84_run0 0 0 1 11 (126151170101726) true = box23072_13_gram84_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
