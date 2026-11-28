module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21998 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21998_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21998Pattern row21998Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
def box21998_13_start : Option (Grid 12) := box21998_13_startRows.map Grid.ofRows
theorem box21998_13_start_eq : (some (angleStart row21998Pattern row21998Cuts (208590549928640, 208959985835573))) = box21998_13_start := by decide +kernel

def box21998_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_start.bind (run row21998Orientation.signs 30 0x2153213032102153213032102153213032102153213032102130321021533210215321303210b275b7532153213032107398b0932153853121303210))).map Grid.toRows)
def box21998_13_gram0_run0 : Option (Grid 12) := box21998_13_gram0_run0Rows.map Grid.ofRows
theorem box21998_13_gram0_run0_eq : (box21998_13_start.bind (run row21998Orientation.signs 30 0x2153213032102153213032102153213032102153213032102130321021533210215321303210b275b7532153213032107398b0932153853121303210)) = box21998_13_gram0_run0 := by decide +kernel

theorem box21998_13_gram0_run : box21998_13_start.bind (run row21998Orientation.signs 30 0x2153213032102153213032102153213032102153213032102130321021533210215321303210b275b7532153213032107398b0932153853121303210) = box21998_13_gram0_run0 :=
  box21998_13_gram0_run0_eq

def box21998_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram0_run0 0 0 0 8 (120321873988820) false).map Grid.toRows)
def box21998_13_gram0_left : Option (Grid 12) := box21998_13_gram0_leftRows.map Grid.ofRows
theorem box21998_13_gram0_left_eq : splitChild? row21998Orientation.signs box21998_13_gram0_run0 0 0 0 8 (120321873988820) false = box21998_13_gram0_left := by decide +kernel

def box21998_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram0_run0 0 0 0 8 (120321873988820) true).map Grid.toRows)
def box21998_13_gram0_right : Option (Grid 12) := box21998_13_gram0_rightRows.map Grid.ofRows
theorem box21998_13_gram0_right_eq : splitChild? row21998Orientation.signs box21998_13_gram0_run0 0 0 0 8 (120321873988820) true = box21998_13_gram0_right := by decide +kernel

def box21998_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram0_right.bind (run row21998Orientation.signs 2 0x5021b253))).map Grid.toRows)
def box21998_13_gram2_run0 : Option (Grid 12) := box21998_13_gram2_run0Rows.map Grid.ofRows
theorem box21998_13_gram2_run0_eq : (box21998_13_gram0_right.bind (run row21998Orientation.signs 2 0x5021b253)) = box21998_13_gram2_run0 := by decide +kernel

theorem box21998_13_gram2_run : box21998_13_gram0_right.bind (run row21998Orientation.signs 2 0x5021b253) = box21998_13_gram2_run0 :=
  box21998_13_gram2_run0_eq

def box21998_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_run0 0 0 2 8 (115747336296686) false).map Grid.toRows)
def box21998_13_gram2_left : Option (Grid 12) := box21998_13_gram2_leftRows.map Grid.ofRows
theorem box21998_13_gram2_left_eq : splitChild? row21998Orientation.signs box21998_13_gram2_run0 0 0 2 8 (115747336296686) false = box21998_13_gram2_left := by decide +kernel

def box21998_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_run0 0 0 2 8 (115747336296686) true).map Grid.toRows)
def box21998_13_gram2_right : Option (Grid 12) := box21998_13_gram2_rightRows.map Grid.ofRows
theorem box21998_13_gram2_right_eq : splitChild? row21998Orientation.signs box21998_13_gram2_run0 0 0 2 8 (115747336296686) true = box21998_13_gram2_right := by decide +kernel

theorem box21998_13_gram3_run : box21998_13_gram2_left.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram2_left :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram2_left

def box21998_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_left 0 0 0 8 (164640929912196) false).map Grid.toRows)
def box21998_13_gram3_left : Option (Grid 12) := box21998_13_gram3_leftRows.map Grid.ofRows
theorem box21998_13_gram3_left_eq : splitChild? row21998Orientation.signs box21998_13_gram2_left 0 0 0 8 (164640929912196) false = box21998_13_gram3_left := by decide +kernel

def box21998_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_left 0 0 0 8 (164640929912196) true).map Grid.toRows)
def box21998_13_gram3_right : Option (Grid 12) := box21998_13_gram3_rightRows.map Grid.ofRows
theorem box21998_13_gram3_right_eq : splitChild? row21998Orientation.signs box21998_13_gram2_left 0 0 0 8 (164640929912196) true = box21998_13_gram3_right := by decide +kernel

def box21998_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram3_right.bind (run row21998Orientation.signs 2 0x71208230))).map Grid.toRows)
def box21998_13_gram21_run0 : Option (Grid 12) := box21998_13_gram21_run0Rows.map Grid.ofRows
theorem box21998_13_gram21_run0_eq : (box21998_13_gram3_right.bind (run row21998Orientation.signs 2 0x71208230)) = box21998_13_gram21_run0 := by decide +kernel

theorem box21998_13_gram21_run : box21998_13_gram3_right.bind (run row21998Orientation.signs 2 0x71208230) = box21998_13_gram21_run0 :=
  box21998_13_gram21_run0_eq

def box21998_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram21_run0 0 0 2 8 (75025745887753) false).map Grid.toRows)
def box21998_13_gram21_left : Option (Grid 12) := box21998_13_gram21_leftRows.map Grid.ofRows
theorem box21998_13_gram21_left_eq : splitChild? row21998Orientation.signs box21998_13_gram21_run0 0 0 2 8 (75025745887753) false = box21998_13_gram21_left := by decide +kernel

def box21998_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram21_run0 0 0 2 8 (75025745887753) true).map Grid.toRows)
def box21998_13_gram21_right : Option (Grid 12) := box21998_13_gram21_rightRows.map Grid.ofRows
theorem box21998_13_gram21_right_eq : splitChild? row21998Orientation.signs box21998_13_gram21_run0 0 0 2 8 (75025745887753) true = box21998_13_gram21_right := by decide +kernel

theorem box21998_13_gram37_run : box21998_13_gram21_right.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram21_right :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram21_right

def box21998_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram21_right 0 0 0 8 (186800457873884) false).map Grid.toRows)
def box21998_13_gram37_left : Option (Grid 12) := box21998_13_gram37_leftRows.map Grid.ofRows
theorem box21998_13_gram37_left_eq : splitChild? row21998Orientation.signs box21998_13_gram21_right 0 0 0 8 (186800457873884) false = box21998_13_gram37_left := by decide +kernel

def box21998_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram21_right 0 0 0 8 (186800457873884) true).map Grid.toRows)
def box21998_13_gram37_right : Option (Grid 12) := box21998_13_gram37_rightRows.map Grid.ofRows
theorem box21998_13_gram37_right_eq : splitChild? row21998Orientation.signs box21998_13_gram21_right 0 0 0 8 (186800457873884) true = box21998_13_gram37_right := by decide +kernel

def box21998_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram37_right.bind (run row21998Orientation.signs 1 0x9180))).map Grid.toRows)
def box21998_13_gram51_run0 : Option (Grid 12) := box21998_13_gram51_run0Rows.map Grid.ofRows
theorem box21998_13_gram51_run0_eq : (box21998_13_gram37_right.bind (run row21998Orientation.signs 1 0x9180)) = box21998_13_gram51_run0 := by decide +kernel

theorem box21998_13_gram51_run : box21998_13_gram37_right.bind (run row21998Orientation.signs 1 0x9180) = box21998_13_gram51_run0 :=
  box21998_13_gram51_run0_eq

def box21998_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram51_run0 0 0 2 8 (95386541092219) false).map Grid.toRows)
def box21998_13_gram51_left : Option (Grid 12) := box21998_13_gram51_leftRows.map Grid.ofRows
theorem box21998_13_gram51_left_eq : splitChild? row21998Orientation.signs box21998_13_gram51_run0 0 0 2 8 (95386541092219) false = box21998_13_gram51_left := by decide +kernel

def box21998_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram51_run0 0 0 2 8 (95386541092219) true).map Grid.toRows)
def box21998_13_gram51_right : Option (Grid 12) := box21998_13_gram51_rightRows.map Grid.ofRows
theorem box21998_13_gram51_right_eq : splitChild? row21998Orientation.signs box21998_13_gram51_run0 0 0 2 8 (95386541092219) true = box21998_13_gram51_right := by decide +kernel

theorem box21998_13_gram78_run : box21998_13_gram2_right.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram2_right :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram2_right

def box21998_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_right 0 0 0 8 (164640929912196) false).map Grid.toRows)
def box21998_13_gram78_left : Option (Grid 12) := box21998_13_gram78_leftRows.map Grid.ofRows
theorem box21998_13_gram78_left_eq : splitChild? row21998Orientation.signs box21998_13_gram2_right 0 0 0 8 (164640929912196) false = box21998_13_gram78_left := by decide +kernel

def box21998_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram2_right 0 0 0 8 (164640929912196) true).map Grid.toRows)
def box21998_13_gram78_right : Option (Grid 12) := box21998_13_gram78_rightRows.map Grid.ofRows
theorem box21998_13_gram78_right_eq : splitChild? row21998Orientation.signs box21998_13_gram2_right 0 0 0 8 (164640929912196) true = box21998_13_gram78_right := by decide +kernel

theorem box21998_13_gram80_run : box21998_13_gram78_right.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram78_right :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram78_right

def box21998_13_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram78_right 0 0 2 8 (159779858393865) false).map Grid.toRows)
def box21998_13_gram80_left : Option (Grid 12) := box21998_13_gram80_leftRows.map Grid.ofRows
theorem box21998_13_gram80_left_eq : splitChild? row21998Orientation.signs box21998_13_gram78_right 0 0 2 8 (159779858393865) false = box21998_13_gram80_left := by decide +kernel

def box21998_13_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram78_right 0 0 2 8 (159779858393865) true).map Grid.toRows)
def box21998_13_gram80_right : Option (Grid 12) := box21998_13_gram80_rightRows.map Grid.ofRows
theorem box21998_13_gram80_right_eq : splitChild? row21998Orientation.signs box21998_13_gram78_right 0 0 2 8 (159779858393865) true = box21998_13_gram80_right := by decide +kernel

def box21998_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram80_left.bind (run row21998Orientation.signs 1 0x7120))).map Grid.toRows)
def box21998_13_gram81_run0 : Option (Grid 12) := box21998_13_gram81_run0Rows.map Grid.ofRows
theorem box21998_13_gram81_run0_eq : (box21998_13_gram80_left.bind (run row21998Orientation.signs 1 0x7120)) = box21998_13_gram81_run0 := by decide +kernel

theorem box21998_13_gram81_run : box21998_13_gram80_left.bind (run row21998Orientation.signs 1 0x7120) = box21998_13_gram81_run0 :=
  box21998_13_gram81_run0_eq

def box21998_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram81_run0 0 0 0 8 (186800457873884) false).map Grid.toRows)
def box21998_13_gram81_left : Option (Grid 12) := box21998_13_gram81_leftRows.map Grid.ofRows
theorem box21998_13_gram81_left_eq : splitChild? row21998Orientation.signs box21998_13_gram81_run0 0 0 0 8 (186800457873884) false = box21998_13_gram81_left := by decide +kernel

def box21998_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram81_run0 0 0 0 8 (186800457873884) true).map Grid.toRows)
def box21998_13_gram81_right : Option (Grid 12) := box21998_13_gram81_rightRows.map Grid.ofRows
theorem box21998_13_gram81_right_eq : splitChild? row21998Orientation.signs box21998_13_gram81_run0 0 0 0 8 (186800457873884) true = box21998_13_gram81_right := by decide +kernel

def box21998_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram81_right.bind (run row21998Orientation.signs 5 0x91309083918081308410))).map Grid.toRows)
def box21998_13_gram87_run0 : Option (Grid 12) := box21998_13_gram87_run0Rows.map Grid.ofRows
theorem box21998_13_gram87_run0_eq : (box21998_13_gram81_right.bind (run row21998Orientation.signs 5 0x91309083918081308410)) = box21998_13_gram87_run0 := by decide +kernel

theorem box21998_13_gram87_run : box21998_13_gram81_right.bind (run row21998Orientation.signs 5 0x91309083918081308410) = box21998_13_gram87_run0 :=
  box21998_13_gram87_run0_eq

def box21998_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram87_run0 0 0 2 8 (137763597345275) false).map Grid.toRows)
def box21998_13_gram87_left : Option (Grid 12) := box21998_13_gram87_leftRows.map Grid.ofRows
theorem box21998_13_gram87_left_eq : splitChild? row21998Orientation.signs box21998_13_gram87_run0 0 0 2 8 (137763597345275) false = box21998_13_gram87_left := by decide +kernel

def box21998_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram87_run0 0 0 2 8 (137763597345275) true).map Grid.toRows)
def box21998_13_gram87_right : Option (Grid 12) := box21998_13_gram87_rightRows.map Grid.ofRows
theorem box21998_13_gram87_right_eq : splitChild? row21998Orientation.signs box21998_13_gram87_run0 0 0 2 8 (137763597345275) true = box21998_13_gram87_right := by decide +kernel

theorem box21998_13_gram88_run : box21998_13_gram87_left.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram87_left :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram87_left

def box21998_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram87_left 0 0 0 8 (197880221854728) false).map Grid.toRows)
def box21998_13_gram88_left : Option (Grid 12) := box21998_13_gram88_leftRows.map Grid.ofRows
theorem box21998_13_gram88_left_eq : splitChild? row21998Orientation.signs box21998_13_gram87_left 0 0 0 8 (197880221854728) false = box21998_13_gram88_left := by decide +kernel

def box21998_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram87_left 0 0 0 8 (197880221854728) true).map Grid.toRows)
def box21998_13_gram88_right : Option (Grid 12) := box21998_13_gram88_rightRows.map Grid.ofRows
theorem box21998_13_gram88_right_eq : splitChild? row21998Orientation.signs box21998_13_gram87_left 0 0 0 8 (197880221854728) true = box21998_13_gram88_right := by decide +kernel

def box21998_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram88_right.bind (run row21998Orientation.signs 10 0xb832869184914391409161909460913090838130))).map Grid.toRows)
def box21998_13_gram98_run0 : Option (Grid 12) := box21998_13_gram98_run0Rows.map Grid.ofRows
theorem box21998_13_gram98_run0_eq : (box21998_13_gram88_right.bind (run row21998Orientation.signs 10 0xb832869184914391409161909460913090838130)) = box21998_13_gram98_run0 := by decide +kernel

theorem box21998_13_gram98_run : box21998_13_gram88_right.bind (run row21998Orientation.signs 10 0xb832869184914391409161909460913090838130) = box21998_13_gram98_run0 :=
  box21998_13_gram98_run0_eq

def box21998_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram98_run0 0 0 2 8 (126755466820980) false).map Grid.toRows)
def box21998_13_gram98_left : Option (Grid 12) := box21998_13_gram98_leftRows.map Grid.ofRows
theorem box21998_13_gram98_left_eq : splitChild? row21998Orientation.signs box21998_13_gram98_run0 0 0 2 8 (126755466820980) false = box21998_13_gram98_left := by decide +kernel

def box21998_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram98_run0 0 0 2 8 (126755466820980) true).map Grid.toRows)
def box21998_13_gram98_right : Option (Grid 12) := box21998_13_gram98_rightRows.map Grid.ofRows
theorem box21998_13_gram98_right_eq : splitChild? row21998Orientation.signs box21998_13_gram98_run0 0 0 2 8 (126755466820980) true = box21998_13_gram98_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
