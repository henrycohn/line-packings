module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21995_13_start : Option (Grid 12) := box21995_13_startRows.map Grid.ofRows
theorem box21995_13_start_eq : (some (angleStart row21995Pattern row21995Cuts (208590549928640, 208959985835573))) = box21995_13_start := by decide +kernel

def box21995_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_start.bind (run row21995Orientation.signs 6 0x805150212130321021852130))).map Grid.toRows)
def box21995_13_gram0_run0 : Option (Grid 12) := box21995_13_gram0_run0Rows.map Grid.ofRows
theorem box21995_13_gram0_run0_eq : (box21995_13_start.bind (run row21995Orientation.signs 6 0x805150212130321021852130)) = box21995_13_gram0_run0 := by decide +kernel

theorem box21995_13_gram0_run : box21995_13_start.bind (run row21995Orientation.signs 6 0x805150212130321021852130) = box21995_13_gram0_run0 :=
  box21995_13_gram0_run0_eq

def box21995_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram0_run0 0 0 1 11 (115210183657349) false).map Grid.toRows)
def box21995_13_gram0_left : Option (Grid 12) := box21995_13_gram0_leftRows.map Grid.ofRows
theorem box21995_13_gram0_left_eq : splitChild? row21995Orientation.signs box21995_13_gram0_run0 0 0 1 11 (115210183657349) false = box21995_13_gram0_left := by decide +kernel

def box21995_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram0_run0 0 0 1 11 (115210183657349) true).map Grid.toRows)
def box21995_13_gram0_right : Option (Grid 12) := box21995_13_gram0_rightRows.map Grid.ofRows
theorem box21995_13_gram0_right_eq : splitChild? row21995Orientation.signs box21995_13_gram0_run0 0 0 1 11 (115210183657349) true = box21995_13_gram0_right := by decide +kernel

def box21995_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram0_left.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box21995_13_gram1_run0 : Option (Grid 12) := box21995_13_gram1_run0Rows.map Grid.ofRows
theorem box21995_13_gram1_run0_eq : (box21995_13_gram0_left.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box21995_13_gram1_run0 := by decide +kernel

theorem box21995_13_gram1_run : box21995_13_gram0_left.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box21995_13_gram1_run0 :=
  box21995_13_gram1_run0_eq

def box21995_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_run0 0 0 1 11 (71446237879838) false).map Grid.toRows)
def box21995_13_gram1_left : Option (Grid 12) := box21995_13_gram1_leftRows.map Grid.ofRows
theorem box21995_13_gram1_left_eq : splitChild? row21995Orientation.signs box21995_13_gram1_run0 0 0 1 11 (71446237879838) false = box21995_13_gram1_left := by decide +kernel

def box21995_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_run0 0 0 1 11 (71446237879838) true).map Grid.toRows)
def box21995_13_gram1_right : Option (Grid 12) := box21995_13_gram1_rightRows.map Grid.ofRows
theorem box21995_13_gram1_right_eq : splitChild? row21995Orientation.signs box21995_13_gram1_run0 0 0 1 11 (71446237879838) true = box21995_13_gram1_right := by decide +kernel

theorem box21995_13_gram2_run : box21995_13_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram1_left

def box21995_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_left 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box21995_13_gram2_left : Option (Grid 12) := box21995_13_gram2_leftRows.map Grid.ofRows
theorem box21995_13_gram2_left_eq : splitChild? row21995Orientation.signs box21995_13_gram1_left 0 0 0 5 (165996850333630) false = box21995_13_gram2_left := by decide +kernel

def box21995_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_left 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box21995_13_gram2_right : Option (Grid 12) := box21995_13_gram2_rightRows.map Grid.ofRows
theorem box21995_13_gram2_right_eq : splitChild? row21995Orientation.signs box21995_13_gram1_left 0 0 0 5 (165996850333630) true = box21995_13_gram2_right := by decide +kernel

theorem box21995_13_gram4_run : box21995_13_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram2_right

def box21995_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram2_right 0 0 1 11 (49564264991083) false).map Grid.toRows)
def box21995_13_gram4_left : Option (Grid 12) := box21995_13_gram4_leftRows.map Grid.ofRows
theorem box21995_13_gram4_left_eq : splitChild? row21995Orientation.signs box21995_13_gram2_right 0 0 1 11 (49564264991083) false = box21995_13_gram4_left := by decide +kernel

def box21995_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram2_right 0 0 1 11 (49564264991083) true).map Grid.toRows)
def box21995_13_gram4_right : Option (Grid 12) := box21995_13_gram4_rightRows.map Grid.ofRows
theorem box21995_13_gram4_right_eq : splitChild? row21995Orientation.signs box21995_13_gram2_right 0 0 1 11 (49564264991083) true = box21995_13_gram4_right := by decide +kernel

theorem box21995_13_gram12_run : box21995_13_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram4_right

def box21995_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram4_right 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box21995_13_gram12_left : Option (Grid 12) := box21995_13_gram12_leftRows.map Grid.ofRows
theorem box21995_13_gram12_left_eq : splitChild? row21995Orientation.signs box21995_13_gram4_right 0 0 0 5 (187478418084601) false = box21995_13_gram12_left := by decide +kernel

def box21995_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram4_right 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box21995_13_gram12_right : Option (Grid 12) := box21995_13_gram12_rightRows.map Grid.ofRows
theorem box21995_13_gram12_right_eq : splitChild? row21995Orientation.signs box21995_13_gram4_right 0 0 0 5 (187478418084601) true = box21995_13_gram12_right := by decide +kernel

def box21995_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05121505310))).map Grid.toRows)
def box21995_13_gram13_run0 : Option (Grid 12) := box21995_13_gram13_run0Rows.map Grid.ofRows
theorem box21995_13_gram13_run0_eq : (box21995_13_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05121505310)) = box21995_13_gram13_run0 := by decide +kernel

theorem box21995_13_gram13_run : box21995_13_gram12_left.bind (run row21995Orientation.signs 7 0x2130b7203210b251b05121505310) = box21995_13_gram13_run0 :=
  box21995_13_gram13_run0_eq

def box21995_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram13_run0 0 0 1 11 (60505251435460) false).map Grid.toRows)
def box21995_13_gram13_left : Option (Grid 12) := box21995_13_gram13_leftRows.map Grid.ofRows
theorem box21995_13_gram13_left_eq : splitChild? row21995Orientation.signs box21995_13_gram13_run0 0 0 1 11 (60505251435460) false = box21995_13_gram13_left := by decide +kernel

def box21995_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram13_run0 0 0 1 11 (60505251435460) true).map Grid.toRows)
def box21995_13_gram13_right : Option (Grid 12) := box21995_13_gram13_rightRows.map Grid.ofRows
theorem box21995_13_gram13_right_eq : splitChild? row21995Orientation.signs box21995_13_gram13_run0 0 0 1 11 (60505251435460) true = box21995_13_gram13_right := by decide +kernel

theorem box21995_13_gram51_run : box21995_13_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram1_right

def box21995_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_right 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box21995_13_gram51_left : Option (Grid 12) := box21995_13_gram51_leftRows.map Grid.ofRows
theorem box21995_13_gram51_left_eq : splitChild? row21995Orientation.signs box21995_13_gram1_right 0 0 0 5 (165996850333630) false = box21995_13_gram51_left := by decide +kernel

def box21995_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram1_right 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box21995_13_gram51_right : Option (Grid 12) := box21995_13_gram51_rightRows.map Grid.ofRows
theorem box21995_13_gram51_right_eq : splitChild? row21995Orientation.signs box21995_13_gram1_right 0 0 0 5 (165996850333630) true = box21995_13_gram51_right := by decide +kernel

theorem box21995_13_gram53_run : box21995_13_gram51_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram51_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram51_right

def box21995_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram51_right 0 0 1 11 (93328210768593) false).map Grid.toRows)
def box21995_13_gram53_left : Option (Grid 12) := box21995_13_gram53_leftRows.map Grid.ofRows
theorem box21995_13_gram53_left_eq : splitChild? row21995Orientation.signs box21995_13_gram51_right 0 0 1 11 (93328210768593) false = box21995_13_gram53_left := by decide +kernel

def box21995_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram51_right 0 0 1 11 (93328210768593) true).map Grid.toRows)
def box21995_13_gram53_right : Option (Grid 12) := box21995_13_gram53_rightRows.map Grid.ofRows
theorem box21995_13_gram53_right_eq : splitChild? row21995Orientation.signs box21995_13_gram51_right 0 0 1 11 (93328210768593) true = box21995_13_gram53_right := by decide +kernel

theorem box21995_13_gram54_run : box21995_13_gram53_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram53_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram53_left

def box21995_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram53_left 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box21995_13_gram54_left : Option (Grid 12) := box21995_13_gram54_leftRows.map Grid.ofRows
theorem box21995_13_gram54_left_eq : splitChild? row21995Orientation.signs box21995_13_gram53_left 0 0 0 5 (187478418084601) false = box21995_13_gram54_left := by decide +kernel

def box21995_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram53_left 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box21995_13_gram54_right : Option (Grid 12) := box21995_13_gram54_rightRows.map Grid.ofRows
theorem box21995_13_gram54_right_eq : splitChild? row21995Orientation.signs box21995_13_gram53_left 0 0 0 5 (187478418084601) true = box21995_13_gram54_right := by decide +kernel

theorem box21995_13_gram55_run : box21995_13_gram54_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram54_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram54_left

def box21995_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram54_left 0 0 1 11 (82387224324215) false).map Grid.toRows)
def box21995_13_gram55_left : Option (Grid 12) := box21995_13_gram55_leftRows.map Grid.ofRows
theorem box21995_13_gram55_left_eq : splitChild? row21995Orientation.signs box21995_13_gram54_left 0 0 1 11 (82387224324215) false = box21995_13_gram55_left := by decide +kernel

def box21995_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram54_left 0 0 1 11 (82387224324215) true).map Grid.toRows)
def box21995_13_gram55_right : Option (Grid 12) := box21995_13_gram55_rightRows.map Grid.ofRows
theorem box21995_13_gram55_right_eq : splitChild? row21995Orientation.signs box21995_13_gram54_left 0 0 1 11 (82387224324215) true = box21995_13_gram55_right := by decide +kernel

def box21995_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram55_left.bind (run row21995Orientation.signs 3 0xb720b251b051))).map Grid.toRows)
def box21995_13_gram56_run0 : Option (Grid 12) := box21995_13_gram56_run0Rows.map Grid.ofRows
theorem box21995_13_gram56_run0_eq : (box21995_13_gram55_left.bind (run row21995Orientation.signs 3 0xb720b251b051)) = box21995_13_gram56_run0 := by decide +kernel

theorem box21995_13_gram56_run : box21995_13_gram55_left.bind (run row21995Orientation.signs 3 0xb720b251b051) = box21995_13_gram56_run0 :=
  box21995_13_gram56_run0_eq

def box21995_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram56_run0 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram56_left : Option (Grid 12) := box21995_13_gram56_leftRows.map Grid.ofRows
theorem box21995_13_gram56_left_eq : splitChild? row21995Orientation.signs box21995_13_gram56_run0 0 0 0 5 (176737634209115) false = box21995_13_gram56_left := by decide +kernel

def box21995_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram56_run0 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram56_right : Option (Grid 12) := box21995_13_gram56_rightRows.map Grid.ofRows
theorem box21995_13_gram56_right_eq : splitChild? row21995Orientation.signs box21995_13_gram56_run0 0 0 0 5 (176737634209115) true = box21995_13_gram56_right := by decide +kernel

theorem box21995_13_gram75_run : box21995_13_gram55_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram55_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram55_right

def box21995_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram55_right 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram75_left : Option (Grid 12) := box21995_13_gram75_leftRows.map Grid.ofRows
theorem box21995_13_gram75_left_eq : splitChild? row21995Orientation.signs box21995_13_gram55_right 0 0 0 5 (176737634209115) false = box21995_13_gram75_left := by decide +kernel

def box21995_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram55_right 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram75_right : Option (Grid 12) := box21995_13_gram75_rightRows.map Grid.ofRows
theorem box21995_13_gram75_right_eq : splitChild? row21995Orientation.signs box21995_13_gram55_right 0 0 0 5 (176737634209115) true = box21995_13_gram75_right := by decide +kernel

def box21995_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram75_right.bind (run row21995Orientation.signs 2 0xb720b051))).map Grid.toRows)
def box21995_13_gram87_run0 : Option (Grid 12) := box21995_13_gram87_run0Rows.map Grid.ofRows
theorem box21995_13_gram87_run0_eq : (box21995_13_gram75_right.bind (run row21995Orientation.signs 2 0xb720b051)) = box21995_13_gram87_run0 := by decide +kernel

theorem box21995_13_gram87_run : box21995_13_gram75_right.bind (run row21995Orientation.signs 2 0xb720b051) = box21995_13_gram87_run0 :=
  box21995_13_gram87_run0_eq

def box21995_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram87_run0 0 0 1 11 (87857717546404) false).map Grid.toRows)
def box21995_13_gram87_left : Option (Grid 12) := box21995_13_gram87_leftRows.map Grid.ofRows
theorem box21995_13_gram87_left_eq : splitChild? row21995Orientation.signs box21995_13_gram87_run0 0 0 1 11 (87857717546404) false = box21995_13_gram87_left := by decide +kernel

def box21995_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram87_run0 0 0 1 11 (87857717546404) true).map Grid.toRows)
def box21995_13_gram87_right : Option (Grid 12) := box21995_13_gram87_rightRows.map Grid.ofRows
theorem box21995_13_gram87_right_eq : splitChild? row21995Orientation.signs box21995_13_gram87_run0 0 0 1 11 (87857717546404) true = box21995_13_gram87_right := by decide +kernel

theorem box21995_13_gram106_run : box21995_13_gram54_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram54_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram54_right

def box21995_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram54_right 0 0 1 11 (82387224324215) false).map Grid.toRows)
def box21995_13_gram106_left : Option (Grid 12) := box21995_13_gram106_leftRows.map Grid.ofRows
theorem box21995_13_gram106_left_eq : splitChild? row21995Orientation.signs box21995_13_gram54_right 0 0 1 11 (82387224324215) false = box21995_13_gram106_left := by decide +kernel

def box21995_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram54_right 0 0 1 11 (82387224324215) true).map Grid.toRows)
def box21995_13_gram106_right : Option (Grid 12) := box21995_13_gram106_rightRows.map Grid.ofRows
theorem box21995_13_gram106_right_eq : splitChild? row21995Orientation.signs box21995_13_gram54_right 0 0 1 11 (82387224324215) true = box21995_13_gram106_right := by decide +kernel

theorem box21995_13_gram120_run : box21995_13_gram106_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram106_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram106_right

def box21995_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram106_right 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box21995_13_gram120_left : Option (Grid 12) := box21995_13_gram120_leftRows.map Grid.ofRows
theorem box21995_13_gram120_left_eq : splitChild? row21995Orientation.signs box21995_13_gram106_right 0 0 0 5 (198219201960087) false = box21995_13_gram120_left := by decide +kernel

def box21995_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram106_right 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box21995_13_gram120_right : Option (Grid 12) := box21995_13_gram120_rightRows.map Grid.ofRows
theorem box21995_13_gram120_right_eq : splitChild? row21995Orientation.signs box21995_13_gram106_right 0 0 0 5 (198219201960087) true = box21995_13_gram120_right := by decide +kernel

theorem box21995_13_gram141_run : box21995_13_gram53_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram53_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram53_right

def box21995_13_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram53_right 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box21995_13_gram141_left : Option (Grid 12) := box21995_13_gram141_leftRows.map Grid.ofRows
theorem box21995_13_gram141_left_eq : splitChild? row21995Orientation.signs box21995_13_gram53_right 0 0 0 5 (187478418084601) false = box21995_13_gram141_left := by decide +kernel

def box21995_13_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram53_right 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box21995_13_gram141_right : Option (Grid 12) := box21995_13_gram141_rightRows.map Grid.ofRows
theorem box21995_13_gram141_right_eq : splitChild? row21995Orientation.signs box21995_13_gram53_right 0 0 0 5 (187478418084601) true = box21995_13_gram141_right := by decide +kernel

theorem box21995_13_gram142_run : box21995_13_gram141_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram141_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram141_left

def box21995_13_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram141_left 0 0 1 11 (104269197212971) false).map Grid.toRows)
def box21995_13_gram142_left : Option (Grid 12) := box21995_13_gram142_leftRows.map Grid.ofRows
theorem box21995_13_gram142_left_eq : splitChild? row21995Orientation.signs box21995_13_gram141_left 0 0 1 11 (104269197212971) false = box21995_13_gram142_left := by decide +kernel

def box21995_13_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram141_left 0 0 1 11 (104269197212971) true).map Grid.toRows)
def box21995_13_gram142_right : Option (Grid 12) := box21995_13_gram142_rightRows.map Grid.ofRows
theorem box21995_13_gram142_right_eq : splitChild? row21995Orientation.signs box21995_13_gram141_left 0 0 1 11 (104269197212971) true = box21995_13_gram142_right := by decide +kernel

theorem box21995_13_gram143_run : box21995_13_gram142_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram142_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram142_left

def box21995_13_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram142_left 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram143_left : Option (Grid 12) := box21995_13_gram143_leftRows.map Grid.ofRows
theorem box21995_13_gram143_left_eq : splitChild? row21995Orientation.signs box21995_13_gram142_left 0 0 0 5 (176737634209115) false = box21995_13_gram143_left := by decide +kernel

def box21995_13_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram142_left 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram143_right : Option (Grid 12) := box21995_13_gram143_rightRows.map Grid.ofRows
theorem box21995_13_gram143_right_eq : splitChild? row21995Orientation.signs box21995_13_gram142_left 0 0 0 5 (176737634209115) true = box21995_13_gram143_right := by decide +kernel

theorem box21995_13_gram155_run : box21995_13_gram143_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram143_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram143_right

def box21995_13_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram143_right 0 0 1 11 (98798703990782) false).map Grid.toRows)
def box21995_13_gram155_left : Option (Grid 12) := box21995_13_gram155_leftRows.map Grid.ofRows
theorem box21995_13_gram155_left_eq : splitChild? row21995Orientation.signs box21995_13_gram143_right 0 0 1 11 (98798703990782) false = box21995_13_gram155_left := by decide +kernel

def box21995_13_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram143_right 0 0 1 11 (98798703990782) true).map Grid.toRows)
def box21995_13_gram155_right : Option (Grid 12) := box21995_13_gram155_rightRows.map Grid.ofRows
theorem box21995_13_gram155_right_eq : splitChild? row21995Orientation.signs box21995_13_gram143_right 0 0 1 11 (98798703990782) true = box21995_13_gram155_right := by decide +kernel

theorem box21995_13_gram186_run : box21995_13_gram142_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram142_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram142_right

def box21995_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram142_right 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram186_left : Option (Grid 12) := box21995_13_gram186_leftRows.map Grid.ofRows
theorem box21995_13_gram186_left_eq : splitChild? row21995Orientation.signs box21995_13_gram142_right 0 0 0 5 (176737634209115) false = box21995_13_gram186_left := by decide +kernel

def box21995_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram142_right 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram186_right : Option (Grid 12) := box21995_13_gram186_rightRows.map Grid.ofRows
theorem box21995_13_gram186_right_eq : splitChild? row21995Orientation.signs box21995_13_gram142_right 0 0 0 5 (176737634209115) true = box21995_13_gram186_right := by decide +kernel

theorem box21995_13_gram198_run : box21995_13_gram186_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram186_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram186_right

def box21995_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram186_right 0 0 1 11 (109739690435160) false).map Grid.toRows)
def box21995_13_gram198_left : Option (Grid 12) := box21995_13_gram198_leftRows.map Grid.ofRows
theorem box21995_13_gram198_left_eq : splitChild? row21995Orientation.signs box21995_13_gram186_right 0 0 1 11 (109739690435160) false = box21995_13_gram198_left := by decide +kernel

def box21995_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram186_right 0 0 1 11 (109739690435160) true).map Grid.toRows)
def box21995_13_gram198_right : Option (Grid 12) := box21995_13_gram198_rightRows.map Grid.ofRows
theorem box21995_13_gram198_right_eq : splitChild? row21995Orientation.signs box21995_13_gram186_right 0 0 1 11 (109739690435160) true = box21995_13_gram198_right := by decide +kernel

theorem box21995_13_gram229_run : box21995_13_gram141_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram141_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram141_right

def box21995_13_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram141_right 0 0 1 11 (104269197212971) false).map Grid.toRows)
def box21995_13_gram229_left : Option (Grid 12) := box21995_13_gram229_leftRows.map Grid.ofRows
theorem box21995_13_gram229_left_eq : splitChild? row21995Orientation.signs box21995_13_gram141_right 0 0 1 11 (104269197212971) false = box21995_13_gram229_left := by decide +kernel

def box21995_13_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram141_right 0 0 1 11 (104269197212971) true).map Grid.toRows)
def box21995_13_gram229_right : Option (Grid 12) := box21995_13_gram229_rightRows.map Grid.ofRows
theorem box21995_13_gram229_right_eq : splitChild? row21995Orientation.signs box21995_13_gram141_right 0 0 1 11 (104269197212971) true = box21995_13_gram229_right := by decide +kernel

theorem box21995_13_gram230_run : box21995_13_gram229_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram229_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram229_left

def box21995_13_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram229_left 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box21995_13_gram230_left : Option (Grid 12) := box21995_13_gram230_leftRows.map Grid.ofRows
theorem box21995_13_gram230_left_eq : splitChild? row21995Orientation.signs box21995_13_gram229_left 0 0 0 5 (198219201960087) false = box21995_13_gram230_left := by decide +kernel

def box21995_13_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram229_left 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box21995_13_gram230_right : Option (Grid 12) := box21995_13_gram230_rightRows.map Grid.ofRows
theorem box21995_13_gram230_right_eq : splitChild? row21995Orientation.signs box21995_13_gram229_left 0 0 0 5 (198219201960087) true = box21995_13_gram230_right := by decide +kernel

theorem box21995_13_gram231_run : box21995_13_gram230_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram230_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram230_left

def box21995_13_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram230_left 0 0 1 11 (98798703990782) false).map Grid.toRows)
def box21995_13_gram231_left : Option (Grid 12) := box21995_13_gram231_leftRows.map Grid.ofRows
theorem box21995_13_gram231_left_eq : splitChild? row21995Orientation.signs box21995_13_gram230_left 0 0 1 11 (98798703990782) false = box21995_13_gram231_left := by decide +kernel

def box21995_13_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram230_left 0 0 1 11 (98798703990782) true).map Grid.toRows)
def box21995_13_gram231_right : Option (Grid 12) := box21995_13_gram231_rightRows.map Grid.ofRows
theorem box21995_13_gram231_right_eq : splitChild? row21995Orientation.signs box21995_13_gram230_left 0 0 1 11 (98798703990782) true = box21995_13_gram231_right := by decide +kernel

def box21995_13_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram230_right.bind (run row21995Orientation.signs 1 0x5310))).map Grid.toRows)
def box21995_13_gram260_run0 : Option (Grid 12) := box21995_13_gram260_run0Rows.map Grid.ofRows
theorem box21995_13_gram260_run0_eq : (box21995_13_gram230_right.bind (run row21995Orientation.signs 1 0x5310)) = box21995_13_gram260_run0 := by decide +kernel

theorem box21995_13_gram260_run : box21995_13_gram230_right.bind (run row21995Orientation.signs 1 0x5310) = box21995_13_gram260_run0 :=
  box21995_13_gram260_run0_eq

def box21995_13_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram260_run0 0 0 1 11 (98798703990782) false).map Grid.toRows)
def box21995_13_gram260_left : Option (Grid 12) := box21995_13_gram260_leftRows.map Grid.ofRows
theorem box21995_13_gram260_left_eq : splitChild? row21995Orientation.signs box21995_13_gram260_run0 0 0 1 11 (98798703990782) false = box21995_13_gram260_left := by decide +kernel

def box21995_13_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram260_run0 0 0 1 11 (98798703990782) true).map Grid.toRows)
def box21995_13_gram260_right : Option (Grid 12) := box21995_13_gram260_rightRows.map Grid.ofRows
theorem box21995_13_gram260_right_eq : splitChild? row21995Orientation.signs box21995_13_gram260_run0 0 0 1 11 (98798703990782) true = box21995_13_gram260_right := by decide +kernel

theorem box21995_13_gram275_run : box21995_13_gram229_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram229_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram229_right

def box21995_13_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram229_right 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box21995_13_gram275_left : Option (Grid 12) := box21995_13_gram275_leftRows.map Grid.ofRows
theorem box21995_13_gram275_left_eq : splitChild? row21995Orientation.signs box21995_13_gram229_right 0 0 0 5 (198219201960087) false = box21995_13_gram275_left := by decide +kernel

def box21995_13_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram229_right 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box21995_13_gram275_right : Option (Grid 12) := box21995_13_gram275_rightRows.map Grid.ofRows
theorem box21995_13_gram275_right_eq : splitChild? row21995Orientation.signs box21995_13_gram229_right 0 0 0 5 (198219201960087) true = box21995_13_gram275_right := by decide +kernel

theorem box21995_13_gram276_run : box21995_13_gram275_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram275_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram275_left

def box21995_13_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram275_left 0 0 1 11 (109739690435160) false).map Grid.toRows)
def box21995_13_gram276_left : Option (Grid 12) := box21995_13_gram276_leftRows.map Grid.ofRows
theorem box21995_13_gram276_left_eq : splitChild? row21995Orientation.signs box21995_13_gram275_left 0 0 1 11 (109739690435160) false = box21995_13_gram276_left := by decide +kernel

def box21995_13_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram275_left 0 0 1 11 (109739690435160) true).map Grid.toRows)
def box21995_13_gram276_right : Option (Grid 12) := box21995_13_gram276_rightRows.map Grid.ofRows
theorem box21995_13_gram276_right_eq : splitChild? row21995Orientation.signs box21995_13_gram275_left 0 0 1 11 (109739690435160) true = box21995_13_gram276_right := by decide +kernel

def box21995_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram275_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
def box21995_13_gram307_run0 : Option (Grid 12) := box21995_13_gram307_run0Rows.map Grid.ofRows
theorem box21995_13_gram307_run0_eq : (box21995_13_gram275_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_13_gram307_run0 := by decide +kernel

theorem box21995_13_gram307_run : box21995_13_gram275_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_13_gram307_run0 :=
  box21995_13_gram307_run0_eq

def box21995_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram307_run0 0 0 1 11 (109739690435160) false).map Grid.toRows)
def box21995_13_gram307_left : Option (Grid 12) := box21995_13_gram307_leftRows.map Grid.ofRows
theorem box21995_13_gram307_left_eq : splitChild? row21995Orientation.signs box21995_13_gram307_run0 0 0 1 11 (109739690435160) false = box21995_13_gram307_left := by decide +kernel

def box21995_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram307_run0 0 0 1 11 (109739690435160) true).map Grid.toRows)
def box21995_13_gram307_right : Option (Grid 12) := box21995_13_gram307_rightRows.map Grid.ofRows
theorem box21995_13_gram307_right_eq : splitChild? row21995Orientation.signs box21995_13_gram307_run0 0 0 1 11 (109739690435160) true = box21995_13_gram307_right := by decide +kernel

def box21995_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram0_right.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153))).map Grid.toRows)
def box21995_13_gram330_run0 : Option (Grid 12) := box21995_13_gram330_run0Rows.map Grid.ofRows
theorem box21995_13_gram330_run0_eq : (box21995_13_gram0_right.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153)) = box21995_13_gram330_run0 := by decide +kernel

theorem box21995_13_gram330_run : box21995_13_gram0_right.bind (run row21995Orientation.signs 13 0x5021213032102153213032102153213032102153213032102153) = box21995_13_gram330_run0 :=
  box21995_13_gram330_run0_eq

def box21995_13_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram330_run0 0 0 1 11 (158974129434860) false).map Grid.toRows)
def box21995_13_gram330_left : Option (Grid 12) := box21995_13_gram330_leftRows.map Grid.ofRows
theorem box21995_13_gram330_left_eq : splitChild? row21995Orientation.signs box21995_13_gram330_run0 0 0 1 11 (158974129434860) false = box21995_13_gram330_left := by decide +kernel

def box21995_13_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram330_run0 0 0 1 11 (158974129434860) true).map Grid.toRows)
def box21995_13_gram330_right : Option (Grid 12) := box21995_13_gram330_rightRows.map Grid.ofRows
theorem box21995_13_gram330_right_eq : splitChild? row21995Orientation.signs box21995_13_gram330_run0 0 0 1 11 (158974129434860) true = box21995_13_gram330_right := by decide +kernel

theorem box21995_13_gram331_run : box21995_13_gram330_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram330_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram330_left

def box21995_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram330_left 0 0 0 5 (165996850333630) false).map Grid.toRows)
def box21995_13_gram331_left : Option (Grid 12) := box21995_13_gram331_leftRows.map Grid.ofRows
theorem box21995_13_gram331_left_eq : splitChild? row21995Orientation.signs box21995_13_gram330_left 0 0 0 5 (165996850333630) false = box21995_13_gram331_left := by decide +kernel

def box21995_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram330_left 0 0 0 5 (165996850333630) true).map Grid.toRows)
def box21995_13_gram331_right : Option (Grid 12) := box21995_13_gram331_rightRows.map Grid.ofRows
theorem box21995_13_gram331_right_eq : splitChild? row21995Orientation.signs box21995_13_gram330_left 0 0 0 5 (165996850333630) true = box21995_13_gram331_right := by decide +kernel

theorem box21995_13_gram333_run : box21995_13_gram331_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram331_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram331_right

def box21995_13_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram331_right 0 0 1 11 (137092156546104) false).map Grid.toRows)
def box21995_13_gram333_left : Option (Grid 12) := box21995_13_gram333_leftRows.map Grid.ofRows
theorem box21995_13_gram333_left_eq : splitChild? row21995Orientation.signs box21995_13_gram331_right 0 0 1 11 (137092156546104) false = box21995_13_gram333_left := by decide +kernel

def box21995_13_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram331_right 0 0 1 11 (137092156546104) true).map Grid.toRows)
def box21995_13_gram333_right : Option (Grid 12) := box21995_13_gram333_rightRows.map Grid.ofRows
theorem box21995_13_gram333_right_eq : splitChild? row21995Orientation.signs box21995_13_gram331_right 0 0 1 11 (137092156546104) true = box21995_13_gram333_right := by decide +kernel

theorem box21995_13_gram334_run : box21995_13_gram333_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram333_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram333_left

def box21995_13_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram333_left 0 0 0 5 (187478418084601) false).map Grid.toRows)
def box21995_13_gram334_left : Option (Grid 12) := box21995_13_gram334_leftRows.map Grid.ofRows
theorem box21995_13_gram334_left_eq : splitChild? row21995Orientation.signs box21995_13_gram333_left 0 0 0 5 (187478418084601) false = box21995_13_gram334_left := by decide +kernel

def box21995_13_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram333_left 0 0 0 5 (187478418084601) true).map Grid.toRows)
def box21995_13_gram334_right : Option (Grid 12) := box21995_13_gram334_rightRows.map Grid.ofRows
theorem box21995_13_gram334_right_eq : splitChild? row21995Orientation.signs box21995_13_gram333_left 0 0 0 5 (187478418084601) true = box21995_13_gram334_right := by decide +kernel

theorem box21995_13_gram335_run : box21995_13_gram334_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram334_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram334_left

def box21995_13_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram334_left 0 0 1 11 (126151170101726) false).map Grid.toRows)
def box21995_13_gram335_left : Option (Grid 12) := box21995_13_gram335_leftRows.map Grid.ofRows
theorem box21995_13_gram335_left_eq : splitChild? row21995Orientation.signs box21995_13_gram334_left 0 0 1 11 (126151170101726) false = box21995_13_gram335_left := by decide +kernel

def box21995_13_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram334_left 0 0 1 11 (126151170101726) true).map Grid.toRows)
def box21995_13_gram335_right : Option (Grid 12) := box21995_13_gram335_rightRows.map Grid.ofRows
theorem box21995_13_gram335_right_eq : splitChild? row21995Orientation.signs box21995_13_gram334_left 0 0 1 11 (126151170101726) true = box21995_13_gram335_right := by decide +kernel

theorem box21995_13_gram336_run : box21995_13_gram335_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram335_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram335_left

def box21995_13_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram335_left 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram336_left : Option (Grid 12) := box21995_13_gram336_leftRows.map Grid.ofRows
theorem box21995_13_gram336_left_eq : splitChild? row21995Orientation.signs box21995_13_gram335_left 0 0 0 5 (176737634209115) false = box21995_13_gram336_left := by decide +kernel

def box21995_13_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram335_left 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram336_right : Option (Grid 12) := box21995_13_gram336_rightRows.map Grid.ofRows
theorem box21995_13_gram336_right_eq : splitChild? row21995Orientation.signs box21995_13_gram335_left 0 0 0 5 (176737634209115) true = box21995_13_gram336_right := by decide +kernel

theorem box21995_13_gram346_run : box21995_13_gram336_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram336_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram336_right

def box21995_13_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram336_right 0 0 1 11 (120680676879537) false).map Grid.toRows)
def box21995_13_gram346_left : Option (Grid 12) := box21995_13_gram346_leftRows.map Grid.ofRows
theorem box21995_13_gram346_left_eq : splitChild? row21995Orientation.signs box21995_13_gram336_right 0 0 1 11 (120680676879537) false = box21995_13_gram346_left := by decide +kernel

def box21995_13_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram336_right 0 0 1 11 (120680676879537) true).map Grid.toRows)
def box21995_13_gram346_right : Option (Grid 12) := box21995_13_gram346_rightRows.map Grid.ofRows
theorem box21995_13_gram346_right_eq : splitChild? row21995Orientation.signs box21995_13_gram336_right 0 0 1 11 (120680676879537) true = box21995_13_gram346_right := by decide +kernel

theorem box21995_13_gram373_run : box21995_13_gram335_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram335_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram335_right

def box21995_13_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram335_right 0 0 0 5 (176737634209115) false).map Grid.toRows)
def box21995_13_gram373_left : Option (Grid 12) := box21995_13_gram373_leftRows.map Grid.ofRows
theorem box21995_13_gram373_left_eq : splitChild? row21995Orientation.signs box21995_13_gram335_right 0 0 0 5 (176737634209115) false = box21995_13_gram373_left := by decide +kernel

def box21995_13_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram335_right 0 0 0 5 (176737634209115) true).map Grid.toRows)
def box21995_13_gram373_right : Option (Grid 12) := box21995_13_gram373_rightRows.map Grid.ofRows
theorem box21995_13_gram373_right_eq : splitChild? row21995Orientation.signs box21995_13_gram335_right 0 0 0 5 (176737634209115) true = box21995_13_gram373_right := by decide +kernel

theorem box21995_13_gram390_run : box21995_13_gram334_right.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram334_right :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram334_right

def box21995_13_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram334_right 0 0 1 11 (126151170101726) false).map Grid.toRows)
def box21995_13_gram390_left : Option (Grid 12) := box21995_13_gram390_leftRows.map Grid.ofRows
theorem box21995_13_gram390_left_eq : splitChild? row21995Orientation.signs box21995_13_gram334_right 0 0 1 11 (126151170101726) false = box21995_13_gram390_left := by decide +kernel

def box21995_13_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram334_right 0 0 1 11 (126151170101726) true).map Grid.toRows)
def box21995_13_gram390_right : Option (Grid 12) := box21995_13_gram390_rightRows.map Grid.ofRows
theorem box21995_13_gram390_right_eq : splitChild? row21995Orientation.signs box21995_13_gram334_right 0 0 1 11 (126151170101726) true = box21995_13_gram390_right := by decide +kernel

theorem box21995_13_gram391_run : box21995_13_gram390_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram390_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram390_left

def box21995_13_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram390_left 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box21995_13_gram391_left : Option (Grid 12) := box21995_13_gram391_leftRows.map Grid.ofRows
theorem box21995_13_gram391_left_eq : splitChild? row21995Orientation.signs box21995_13_gram390_left 0 0 0 5 (198219201960087) false = box21995_13_gram391_left := by decide +kernel

def box21995_13_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram390_left 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box21995_13_gram391_right : Option (Grid 12) := box21995_13_gram391_rightRows.map Grid.ofRows
theorem box21995_13_gram391_right_eq : splitChild? row21995Orientation.signs box21995_13_gram390_left 0 0 0 5 (198219201960087) true = box21995_13_gram391_right := by decide +kernel

theorem box21995_13_gram392_run : box21995_13_gram391_left.bind (run row21995Orientation.signs 0 0x0) = box21995_13_gram391_left :=
  run_from_zero row21995Orientation.signs 0 box21995_13_gram391_left

def box21995_13_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram391_left 0 0 1 11 (120680676879537) false).map Grid.toRows)
def box21995_13_gram392_left : Option (Grid 12) := box21995_13_gram392_leftRows.map Grid.ofRows
theorem box21995_13_gram392_left_eq : splitChild? row21995Orientation.signs box21995_13_gram391_left 0 0 1 11 (120680676879537) false = box21995_13_gram392_left := by decide +kernel

def box21995_13_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram391_left 0 0 1 11 (120680676879537) true).map Grid.toRows)
def box21995_13_gram392_right : Option (Grid 12) := box21995_13_gram392_rightRows.map Grid.ofRows
theorem box21995_13_gram392_right_eq : splitChild? row21995Orientation.signs box21995_13_gram391_left 0 0 1 11 (120680676879537) true = box21995_13_gram392_right := by decide +kernel

def box21995_13_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_13_gram390_right.bind (run row21995Orientation.signs 3 0x80b998b1b051))).map Grid.toRows)
def box21995_13_gram432_run0 : Option (Grid 12) := box21995_13_gram432_run0Rows.map Grid.ofRows
theorem box21995_13_gram432_run0_eq : (box21995_13_gram390_right.bind (run row21995Orientation.signs 3 0x80b998b1b051)) = box21995_13_gram432_run0 := by decide +kernel

theorem box21995_13_gram432_run : box21995_13_gram390_right.bind (run row21995Orientation.signs 3 0x80b998b1b051) = box21995_13_gram432_run0 :=
  box21995_13_gram432_run0_eq

def box21995_13_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram432_run0 0 0 0 5 (198219201960087) false).map Grid.toRows)
def box21995_13_gram432_left : Option (Grid 12) := box21995_13_gram432_leftRows.map Grid.ofRows
theorem box21995_13_gram432_left_eq : splitChild? row21995Orientation.signs box21995_13_gram432_run0 0 0 0 5 (198219201960087) false = box21995_13_gram432_left := by decide +kernel

def box21995_13_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_13_gram432_run0 0 0 0 5 (198219201960087) true).map Grid.toRows)
def box21995_13_gram432_right : Option (Grid 12) := box21995_13_gram432_rightRows.map Grid.ofRows
theorem box21995_13_gram432_right_eq : splitChild? row21995Orientation.signs box21995_13_gram432_run0 0 0 0 5 (198219201960087) true = box21995_13_gram432_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
