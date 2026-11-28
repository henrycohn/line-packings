module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21995 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box21995_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21995Pattern row21995Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
def box21995_12_start : Option (Grid 12) := box21995_12_startRows.map Grid.ofRows
theorem box21995_12_start_eq : (some (angleStart row21995Pattern row21995Cuts (208221114021707, 208590549928640))) = box21995_12_start := by decide +kernel

def box21995_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_start.bind (run row21995Orientation.signs 8 0x80515021213032102153213032102153))).map Grid.toRows)
def box21995_12_gram0_run0 : Option (Grid 12) := box21995_12_gram0_run0Rows.map Grid.ofRows
theorem box21995_12_gram0_run0_eq : (box21995_12_start.bind (run row21995Orientation.signs 8 0x80515021213032102153213032102153)) = box21995_12_gram0_run0 := by decide +kernel

theorem box21995_12_gram0_run : box21995_12_start.bind (run row21995Orientation.signs 8 0x80515021213032102153213032102153) = box21995_12_gram0_run0 :=
  box21995_12_gram0_run0_eq

def box21995_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram0_run0 0 0 1 11 (115134239152676) false).map Grid.toRows)
def box21995_12_gram0_left : Option (Grid 12) := box21995_12_gram0_leftRows.map Grid.ofRows
theorem box21995_12_gram0_left_eq : splitChild? row21995Orientation.signs box21995_12_gram0_run0 0 0 1 11 (115134239152676) false = box21995_12_gram0_left := by decide +kernel

def box21995_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram0_run0 0 0 1 11 (115134239152676) true).map Grid.toRows)
def box21995_12_gram0_right : Option (Grid 12) := box21995_12_gram0_rightRows.map Grid.ofRows
theorem box21995_12_gram0_right_eq : splitChild? row21995Orientation.signs box21995_12_gram0_run0 0 0 1 11 (115134239152676) true = box21995_12_gram0_right := by decide +kernel

def box21995_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box21995_12_gram1_run0 : Option (Grid 12) := box21995_12_gram1_run0Rows.map Grid.ofRows
theorem box21995_12_gram1_run0_eq : (box21995_12_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box21995_12_gram1_run0 := by decide +kernel

theorem box21995_12_gram1_run : box21995_12_gram0_left.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153) = box21995_12_gram1_run0 :=
  box21995_12_gram1_run0_eq

def box21995_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_run0 0 0 1 11 (70861200318567) false).map Grid.toRows)
def box21995_12_gram1_left : Option (Grid 12) := box21995_12_gram1_leftRows.map Grid.ofRows
theorem box21995_12_gram1_left_eq : splitChild? row21995Orientation.signs box21995_12_gram1_run0 0 0 1 11 (70861200318567) false = box21995_12_gram1_left := by decide +kernel

def box21995_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_run0 0 0 1 11 (70861200318567) true).map Grid.toRows)
def box21995_12_gram1_right : Option (Grid 12) := box21995_12_gram1_rightRows.map Grid.ofRows
theorem box21995_12_gram1_right_eq : splitChild? row21995Orientation.signs box21995_12_gram1_run0 0 0 1 11 (70861200318567) true = box21995_12_gram1_right := by decide +kernel

theorem box21995_12_gram2_run : box21995_12_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram1_left

def box21995_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_left 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box21995_12_gram2_left : Option (Grid 12) := box21995_12_gram2_leftRows.map Grid.ofRows
theorem box21995_12_gram2_left_eq : splitChild? row21995Orientation.signs box21995_12_gram1_left 0 0 0 5 (165627414455267) false = box21995_12_gram2_left := by decide +kernel

def box21995_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_left 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box21995_12_gram2_right : Option (Grid 12) := box21995_12_gram2_rightRows.map Grid.ofRows
theorem box21995_12_gram2_right_eq : splitChild? row21995Orientation.signs box21995_12_gram1_left 0 0 0 5 (165627414455267) true = box21995_12_gram2_right := by decide +kernel

def box21995_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram2_right.bind (run row21995Orientation.signs 11 0x21537032213032102130321021533210738521535310))).map Grid.toRows)
def box21995_12_gram4_run0 : Option (Grid 12) := box21995_12_gram4_run0Rows.map Grid.ofRows
theorem box21995_12_gram4_run0_eq : (box21995_12_gram2_right.bind (run row21995Orientation.signs 11 0x21537032213032102130321021533210738521535310)) = box21995_12_gram4_run0 := by decide +kernel

theorem box21995_12_gram4_run : box21995_12_gram2_right.bind (run row21995Orientation.signs 11 0x21537032213032102130321021533210738521535310) = box21995_12_gram4_run0 :=
  box21995_12_gram4_run0_eq

def box21995_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram4_run0 0 0 1 11 (48724680901512) false).map Grid.toRows)
def box21995_12_gram4_left : Option (Grid 12) := box21995_12_gram4_leftRows.map Grid.ofRows
theorem box21995_12_gram4_left_eq : splitChild? row21995Orientation.signs box21995_12_gram4_run0 0 0 1 11 (48724680901512) false = box21995_12_gram4_left := by decide +kernel

def box21995_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram4_run0 0 0 1 11 (48724680901512) true).map Grid.toRows)
def box21995_12_gram4_right : Option (Grid 12) := box21995_12_gram4_rightRows.map Grid.ofRows
theorem box21995_12_gram4_right_eq : splitChild? row21995Orientation.signs box21995_12_gram4_run0 0 0 1 11 (48724680901512) true = box21995_12_gram4_right := by decide +kernel

theorem box21995_12_gram12_run : box21995_12_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram4_right

def box21995_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram4_right 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box21995_12_gram12_left : Option (Grid 12) := box21995_12_gram12_leftRows.map Grid.ofRows
theorem box21995_12_gram12_left_eq : splitChild? row21995Orientation.signs box21995_12_gram4_right 0 0 0 5 (187108982191953) false = box21995_12_gram12_left := by decide +kernel

def box21995_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram4_right 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box21995_12_gram12_right : Option (Grid 12) := box21995_12_gram12_rightRows.map Grid.ofRows
theorem box21995_12_gram12_right_eq : splitChild? row21995Orientation.signs box21995_12_gram4_right 0 0 0 5 (187108982191953) true = box21995_12_gram12_right := by decide +kernel

def box21995_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram12_left.bind (run row21995Orientation.signs 10 0x213032102130b72032107385b251b05121505310))).map Grid.toRows)
def box21995_12_gram13_run0 : Option (Grid 12) := box21995_12_gram13_run0Rows.map Grid.ofRows
theorem box21995_12_gram13_run0_eq : (box21995_12_gram12_left.bind (run row21995Orientation.signs 10 0x213032102130b72032107385b251b05121505310)) = box21995_12_gram13_run0 := by decide +kernel

theorem box21995_12_gram13_run : box21995_12_gram12_left.bind (run row21995Orientation.signs 10 0x213032102130b72032107385b251b05121505310) = box21995_12_gram13_run0 :=
  box21995_12_gram13_run0_eq

def box21995_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram13_run0 0 0 1 11 (59792940610039) false).map Grid.toRows)
def box21995_12_gram13_left : Option (Grid 12) := box21995_12_gram13_leftRows.map Grid.ofRows
theorem box21995_12_gram13_left_eq : splitChild? row21995Orientation.signs box21995_12_gram13_run0 0 0 1 11 (59792940610039) false = box21995_12_gram13_left := by decide +kernel

def box21995_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram13_run0 0 0 1 11 (59792940610039) true).map Grid.toRows)
def box21995_12_gram13_right : Option (Grid 12) := box21995_12_gram13_rightRows.map Grid.ofRows
theorem box21995_12_gram13_right_eq : splitChild? row21995Orientation.signs box21995_12_gram13_run0 0 0 1 11 (59792940610039) true = box21995_12_gram13_right := by decide +kernel

theorem box21995_12_gram41_run : box21995_12_gram1_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram1_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram1_right

def box21995_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_right 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box21995_12_gram41_left : Option (Grid 12) := box21995_12_gram41_leftRows.map Grid.ofRows
theorem box21995_12_gram41_left_eq : splitChild? row21995Orientation.signs box21995_12_gram1_right 0 0 0 5 (165627414455267) false = box21995_12_gram41_left := by decide +kernel

def box21995_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram1_right 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box21995_12_gram41_right : Option (Grid 12) := box21995_12_gram41_rightRows.map Grid.ofRows
theorem box21995_12_gram41_right_eq : splitChild? row21995Orientation.signs box21995_12_gram1_right 0 0 0 5 (165627414455267) true = box21995_12_gram41_right := by decide +kernel

theorem box21995_12_gram43_run : box21995_12_gram41_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram41_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram41_right

def box21995_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram41_right 0 0 1 11 (92997719735621) false).map Grid.toRows)
def box21995_12_gram43_left : Option (Grid 12) := box21995_12_gram43_leftRows.map Grid.ofRows
theorem box21995_12_gram43_left_eq : splitChild? row21995Orientation.signs box21995_12_gram41_right 0 0 1 11 (92997719735621) false = box21995_12_gram43_left := by decide +kernel

def box21995_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram41_right 0 0 1 11 (92997719735621) true).map Grid.toRows)
def box21995_12_gram43_right : Option (Grid 12) := box21995_12_gram43_rightRows.map Grid.ofRows
theorem box21995_12_gram43_right_eq : splitChild? row21995Orientation.signs box21995_12_gram41_right 0 0 1 11 (92997719735621) true = box21995_12_gram43_right := by decide +kernel

theorem box21995_12_gram44_run : box21995_12_gram43_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram43_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram43_left

def box21995_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram43_left 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box21995_12_gram44_left : Option (Grid 12) := box21995_12_gram44_leftRows.map Grid.ofRows
theorem box21995_12_gram44_left_eq : splitChild? row21995Orientation.signs box21995_12_gram43_left 0 0 0 5 (187108982191953) false = box21995_12_gram44_left := by decide +kernel

def box21995_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram43_left 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box21995_12_gram44_right : Option (Grid 12) := box21995_12_gram44_rightRows.map Grid.ofRows
theorem box21995_12_gram44_right_eq : splitChild? row21995Orientation.signs box21995_12_gram43_left 0 0 0 5 (187108982191953) true = box21995_12_gram44_right := by decide +kernel

theorem box21995_12_gram45_run : box21995_12_gram44_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram44_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram44_left

def box21995_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram44_left 0 0 1 11 (81929460027094) false).map Grid.toRows)
def box21995_12_gram45_left : Option (Grid 12) := box21995_12_gram45_leftRows.map Grid.ofRows
theorem box21995_12_gram45_left_eq : splitChild? row21995Orientation.signs box21995_12_gram44_left 0 0 1 11 (81929460027094) false = box21995_12_gram45_left := by decide +kernel

def box21995_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram44_left 0 0 1 11 (81929460027094) true).map Grid.toRows)
def box21995_12_gram45_right : Option (Grid 12) := box21995_12_gram45_rightRows.map Grid.ofRows
theorem box21995_12_gram45_right_eq : splitChild? row21995Orientation.signs box21995_12_gram44_left 0 0 1 11 (81929460027094) true = box21995_12_gram45_right := by decide +kernel

theorem box21995_12_gram61_run : box21995_12_gram45_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram45_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram45_right

def box21995_12_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram45_right 0 0 0 5 (176368198323610) false).map Grid.toRows)
def box21995_12_gram61_left : Option (Grid 12) := box21995_12_gram61_leftRows.map Grid.ofRows
theorem box21995_12_gram61_left_eq : splitChild? row21995Orientation.signs box21995_12_gram45_right 0 0 0 5 (176368198323610) false = box21995_12_gram61_left := by decide +kernel

def box21995_12_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram45_right 0 0 0 5 (176368198323610) true).map Grid.toRows)
def box21995_12_gram61_right : Option (Grid 12) := box21995_12_gram61_rightRows.map Grid.ofRows
theorem box21995_12_gram61_right_eq : splitChild? row21995Orientation.signs box21995_12_gram45_right 0 0 0 5 (176368198323610) true = box21995_12_gram61_right := by decide +kernel

theorem box21995_12_gram82_run : box21995_12_gram44_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram44_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram44_right

def box21995_12_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram44_right 0 0 1 11 (81929460027094) false).map Grid.toRows)
def box21995_12_gram82_left : Option (Grid 12) := box21995_12_gram82_leftRows.map Grid.ofRows
theorem box21995_12_gram82_left_eq : splitChild? row21995Orientation.signs box21995_12_gram44_right 0 0 1 11 (81929460027094) false = box21995_12_gram82_left := by decide +kernel

def box21995_12_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram44_right 0 0 1 11 (81929460027094) true).map Grid.toRows)
def box21995_12_gram82_right : Option (Grid 12) := box21995_12_gram82_rightRows.map Grid.ofRows
theorem box21995_12_gram82_right_eq : splitChild? row21995Orientation.signs box21995_12_gram44_right 0 0 1 11 (81929460027094) true = box21995_12_gram82_right := by decide +kernel

theorem box21995_12_gram96_run : box21995_12_gram82_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram82_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram82_right

def box21995_12_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram82_right 0 0 0 5 (197849766060296) false).map Grid.toRows)
def box21995_12_gram96_left : Option (Grid 12) := box21995_12_gram96_leftRows.map Grid.ofRows
theorem box21995_12_gram96_left_eq : splitChild? row21995Orientation.signs box21995_12_gram82_right 0 0 0 5 (197849766060296) false = box21995_12_gram96_left := by decide +kernel

def box21995_12_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram82_right 0 0 0 5 (197849766060296) true).map Grid.toRows)
def box21995_12_gram96_right : Option (Grid 12) := box21995_12_gram96_rightRows.map Grid.ofRows
theorem box21995_12_gram96_right_eq : splitChild? row21995Orientation.signs box21995_12_gram82_right 0 0 0 5 (197849766060296) true = box21995_12_gram96_right := by decide +kernel

theorem box21995_12_gram115_run : box21995_12_gram43_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram43_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram43_right

def box21995_12_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram43_right 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box21995_12_gram115_left : Option (Grid 12) := box21995_12_gram115_leftRows.map Grid.ofRows
theorem box21995_12_gram115_left_eq : splitChild? row21995Orientation.signs box21995_12_gram43_right 0 0 0 5 (187108982191953) false = box21995_12_gram115_left := by decide +kernel

def box21995_12_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram43_right 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box21995_12_gram115_right : Option (Grid 12) := box21995_12_gram115_rightRows.map Grid.ofRows
theorem box21995_12_gram115_right_eq : splitChild? row21995Orientation.signs box21995_12_gram43_right 0 0 0 5 (187108982191953) true = box21995_12_gram115_right := by decide +kernel

theorem box21995_12_gram116_run : box21995_12_gram115_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram115_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram115_left

def box21995_12_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram115_left 0 0 1 11 (104065979444148) false).map Grid.toRows)
def box21995_12_gram116_left : Option (Grid 12) := box21995_12_gram116_leftRows.map Grid.ofRows
theorem box21995_12_gram116_left_eq : splitChild? row21995Orientation.signs box21995_12_gram115_left 0 0 1 11 (104065979444148) false = box21995_12_gram116_left := by decide +kernel

def box21995_12_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram115_left 0 0 1 11 (104065979444148) true).map Grid.toRows)
def box21995_12_gram116_right : Option (Grid 12) := box21995_12_gram116_rightRows.map Grid.ofRows
theorem box21995_12_gram116_right_eq : splitChild? row21995Orientation.signs box21995_12_gram115_left 0 0 1 11 (104065979444148) true = box21995_12_gram116_right := by decide +kernel

theorem box21995_12_gram117_run : box21995_12_gram116_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram116_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram116_left

def box21995_12_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram116_left 0 0 0 5 (176368198323610) false).map Grid.toRows)
def box21995_12_gram117_left : Option (Grid 12) := box21995_12_gram117_leftRows.map Grid.ofRows
theorem box21995_12_gram117_left_eq : splitChild? row21995Orientation.signs box21995_12_gram116_left 0 0 0 5 (176368198323610) false = box21995_12_gram117_left := by decide +kernel

def box21995_12_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram116_left 0 0 0 5 (176368198323610) true).map Grid.toRows)
def box21995_12_gram117_right : Option (Grid 12) := box21995_12_gram117_rightRows.map Grid.ofRows
theorem box21995_12_gram117_right_eq : splitChild? row21995Orientation.signs box21995_12_gram116_left 0 0 0 5 (176368198323610) true = box21995_12_gram117_right := by decide +kernel

theorem box21995_12_gram148_run : box21995_12_gram116_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram116_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram116_right

def box21995_12_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram116_right 0 0 0 5 (176368198323610) false).map Grid.toRows)
def box21995_12_gram148_left : Option (Grid 12) := box21995_12_gram148_leftRows.map Grid.ofRows
theorem box21995_12_gram148_left_eq : splitChild? row21995Orientation.signs box21995_12_gram116_right 0 0 0 5 (176368198323610) false = box21995_12_gram148_left := by decide +kernel

def box21995_12_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram116_right 0 0 0 5 (176368198323610) true).map Grid.toRows)
def box21995_12_gram148_right : Option (Grid 12) := box21995_12_gram148_rightRows.map Grid.ofRows
theorem box21995_12_gram148_right_eq : splitChild? row21995Orientation.signs box21995_12_gram116_right 0 0 0 5 (176368198323610) true = box21995_12_gram148_right := by decide +kernel

theorem box21995_12_gram160_run : box21995_12_gram148_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram148_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram148_right

def box21995_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram148_right 0 0 1 11 (109600109298412) false).map Grid.toRows)
def box21995_12_gram160_left : Option (Grid 12) := box21995_12_gram160_leftRows.map Grid.ofRows
theorem box21995_12_gram160_left_eq : splitChild? row21995Orientation.signs box21995_12_gram148_right 0 0 1 11 (109600109298412) false = box21995_12_gram160_left := by decide +kernel

def box21995_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram148_right 0 0 1 11 (109600109298412) true).map Grid.toRows)
def box21995_12_gram160_right : Option (Grid 12) := box21995_12_gram160_rightRows.map Grid.ofRows
theorem box21995_12_gram160_right_eq : splitChild? row21995Orientation.signs box21995_12_gram148_right 0 0 1 11 (109600109298412) true = box21995_12_gram160_right := by decide +kernel

theorem box21995_12_gram191_run : box21995_12_gram115_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram115_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram115_right

def box21995_12_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram115_right 0 0 1 11 (104065979444148) false).map Grid.toRows)
def box21995_12_gram191_left : Option (Grid 12) := box21995_12_gram191_leftRows.map Grid.ofRows
theorem box21995_12_gram191_left_eq : splitChild? row21995Orientation.signs box21995_12_gram115_right 0 0 1 11 (104065979444148) false = box21995_12_gram191_left := by decide +kernel

def box21995_12_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram115_right 0 0 1 11 (104065979444148) true).map Grid.toRows)
def box21995_12_gram191_right : Option (Grid 12) := box21995_12_gram191_rightRows.map Grid.ofRows
theorem box21995_12_gram191_right_eq : splitChild? row21995Orientation.signs box21995_12_gram115_right 0 0 1 11 (104065979444148) true = box21995_12_gram191_right := by decide +kernel

theorem box21995_12_gram192_run : box21995_12_gram191_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram191_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram191_left

def box21995_12_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram191_left 0 0 0 5 (197849766060296) false).map Grid.toRows)
def box21995_12_gram192_left : Option (Grid 12) := box21995_12_gram192_leftRows.map Grid.ofRows
theorem box21995_12_gram192_left_eq : splitChild? row21995Orientation.signs box21995_12_gram191_left 0 0 0 5 (197849766060296) false = box21995_12_gram192_left := by decide +kernel

def box21995_12_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram191_left 0 0 0 5 (197849766060296) true).map Grid.toRows)
def box21995_12_gram192_right : Option (Grid 12) := box21995_12_gram192_rightRows.map Grid.ofRows
theorem box21995_12_gram192_right_eq : splitChild? row21995Orientation.signs box21995_12_gram191_left 0 0 0 5 (197849766060296) true = box21995_12_gram192_right := by decide +kernel

theorem box21995_12_gram193_run : box21995_12_gram192_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram192_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram192_left

def box21995_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram192_left 0 0 1 11 (98531849589884) false).map Grid.toRows)
def box21995_12_gram193_left : Option (Grid 12) := box21995_12_gram193_leftRows.map Grid.ofRows
theorem box21995_12_gram193_left_eq : splitChild? row21995Orientation.signs box21995_12_gram192_left 0 0 1 11 (98531849589884) false = box21995_12_gram193_left := by decide +kernel

def box21995_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram192_left 0 0 1 11 (98531849589884) true).map Grid.toRows)
def box21995_12_gram193_right : Option (Grid 12) := box21995_12_gram193_rightRows.map Grid.ofRows
theorem box21995_12_gram193_right_eq : splitChild? row21995Orientation.signs box21995_12_gram192_left 0 0 1 11 (98531849589884) true = box21995_12_gram193_right := by decide +kernel

theorem box21995_12_gram221_run : box21995_12_gram191_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram191_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram191_right

def box21995_12_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram191_right 0 0 0 5 (197849766060296) false).map Grid.toRows)
def box21995_12_gram221_left : Option (Grid 12) := box21995_12_gram221_leftRows.map Grid.ofRows
theorem box21995_12_gram221_left_eq : splitChild? row21995Orientation.signs box21995_12_gram191_right 0 0 0 5 (197849766060296) false = box21995_12_gram221_left := by decide +kernel

def box21995_12_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram191_right 0 0 0 5 (197849766060296) true).map Grid.toRows)
def box21995_12_gram221_right : Option (Grid 12) := box21995_12_gram221_rightRows.map Grid.ofRows
theorem box21995_12_gram221_right_eq : splitChild? row21995Orientation.signs box21995_12_gram191_right 0 0 0 5 (197849766060296) true = box21995_12_gram221_right := by decide +kernel

theorem box21995_12_gram222_run : box21995_12_gram221_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram221_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram221_left

def box21995_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram221_left 0 0 1 11 (109600109298412) false).map Grid.toRows)
def box21995_12_gram222_left : Option (Grid 12) := box21995_12_gram222_leftRows.map Grid.ofRows
theorem box21995_12_gram222_left_eq : splitChild? row21995Orientation.signs box21995_12_gram221_left 0 0 1 11 (109600109298412) false = box21995_12_gram222_left := by decide +kernel

def box21995_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram221_left 0 0 1 11 (109600109298412) true).map Grid.toRows)
def box21995_12_gram222_right : Option (Grid 12) := box21995_12_gram222_rightRows.map Grid.ofRows
theorem box21995_12_gram222_right_eq : splitChild? row21995Orientation.signs box21995_12_gram221_left 0 0 1 11 (109600109298412) true = box21995_12_gram222_right := by decide +kernel

def box21995_12_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
def box21995_12_gram274_run0 : Option (Grid 12) := box21995_12_gram274_run0Rows.map Grid.ofRows
theorem box21995_12_gram274_run0_eq : (box21995_12_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box21995_12_gram274_run0 := by decide +kernel

theorem box21995_12_gram274_run : box21995_12_gram0_right.bind (run row21995Orientation.signs 10 0x5021213032102153213032102153213032102153) = box21995_12_gram274_run0 :=
  box21995_12_gram274_run0_eq

def box21995_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram274_run0 0 0 1 11 (159407277986785) false).map Grid.toRows)
def box21995_12_gram274_left : Option (Grid 12) := box21995_12_gram274_leftRows.map Grid.ofRows
theorem box21995_12_gram274_left_eq : splitChild? row21995Orientation.signs box21995_12_gram274_run0 0 0 1 11 (159407277986785) false = box21995_12_gram274_left := by decide +kernel

def box21995_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram274_run0 0 0 1 11 (159407277986785) true).map Grid.toRows)
def box21995_12_gram274_right : Option (Grid 12) := box21995_12_gram274_rightRows.map Grid.ofRows
theorem box21995_12_gram274_right_eq : splitChild? row21995Orientation.signs box21995_12_gram274_run0 0 0 1 11 (159407277986785) true = box21995_12_gram274_right := by decide +kernel

theorem box21995_12_gram275_run : box21995_12_gram274_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram274_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram274_left

def box21995_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram274_left 0 0 0 5 (165627414455267) false).map Grid.toRows)
def box21995_12_gram275_left : Option (Grid 12) := box21995_12_gram275_leftRows.map Grid.ofRows
theorem box21995_12_gram275_left_eq : splitChild? row21995Orientation.signs box21995_12_gram274_left 0 0 0 5 (165627414455267) false = box21995_12_gram275_left := by decide +kernel

def box21995_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram274_left 0 0 0 5 (165627414455267) true).map Grid.toRows)
def box21995_12_gram275_right : Option (Grid 12) := box21995_12_gram275_rightRows.map Grid.ofRows
theorem box21995_12_gram275_right_eq : splitChild? row21995Orientation.signs box21995_12_gram274_left 0 0 0 5 (165627414455267) true = box21995_12_gram275_right := by decide +kernel

theorem box21995_12_gram277_run : box21995_12_gram275_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram275_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram275_right

def box21995_12_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram275_right 0 0 1 11 (137270758569730) false).map Grid.toRows)
def box21995_12_gram277_left : Option (Grid 12) := box21995_12_gram277_leftRows.map Grid.ofRows
theorem box21995_12_gram277_left_eq : splitChild? row21995Orientation.signs box21995_12_gram275_right 0 0 1 11 (137270758569730) false = box21995_12_gram277_left := by decide +kernel

def box21995_12_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram275_right 0 0 1 11 (137270758569730) true).map Grid.toRows)
def box21995_12_gram277_right : Option (Grid 12) := box21995_12_gram277_rightRows.map Grid.ofRows
theorem box21995_12_gram277_right_eq : splitChild? row21995Orientation.signs box21995_12_gram275_right 0 0 1 11 (137270758569730) true = box21995_12_gram277_right := by decide +kernel

theorem box21995_12_gram278_run : box21995_12_gram277_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram277_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram277_left

def box21995_12_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram277_left 0 0 0 5 (187108982191953) false).map Grid.toRows)
def box21995_12_gram278_left : Option (Grid 12) := box21995_12_gram278_leftRows.map Grid.ofRows
theorem box21995_12_gram278_left_eq : splitChild? row21995Orientation.signs box21995_12_gram277_left 0 0 0 5 (187108982191953) false = box21995_12_gram278_left := by decide +kernel

def box21995_12_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram277_left 0 0 0 5 (187108982191953) true).map Grid.toRows)
def box21995_12_gram278_right : Option (Grid 12) := box21995_12_gram278_rightRows.map Grid.ofRows
theorem box21995_12_gram278_right_eq : splitChild? row21995Orientation.signs box21995_12_gram277_left 0 0 0 5 (187108982191953) true = box21995_12_gram278_right := by decide +kernel

theorem box21995_12_gram279_run : box21995_12_gram278_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram278_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram278_left

def box21995_12_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram278_left 0 0 1 11 (126202498861203) false).map Grid.toRows)
def box21995_12_gram279_left : Option (Grid 12) := box21995_12_gram279_leftRows.map Grid.ofRows
theorem box21995_12_gram279_left_eq : splitChild? row21995Orientation.signs box21995_12_gram278_left 0 0 1 11 (126202498861203) false = box21995_12_gram279_left := by decide +kernel

def box21995_12_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram278_left 0 0 1 11 (126202498861203) true).map Grid.toRows)
def box21995_12_gram279_right : Option (Grid 12) := box21995_12_gram279_rightRows.map Grid.ofRows
theorem box21995_12_gram279_right_eq : splitChild? row21995Orientation.signs box21995_12_gram278_left 0 0 1 11 (126202498861203) true = box21995_12_gram279_right := by decide +kernel

theorem box21995_12_gram280_run : box21995_12_gram279_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram279_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram279_left

def box21995_12_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram279_left 0 0 0 5 (176368198323610) false).map Grid.toRows)
def box21995_12_gram280_left : Option (Grid 12) := box21995_12_gram280_leftRows.map Grid.ofRows
theorem box21995_12_gram280_left_eq : splitChild? row21995Orientation.signs box21995_12_gram279_left 0 0 0 5 (176368198323610) false = box21995_12_gram280_left := by decide +kernel

def box21995_12_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram279_left 0 0 0 5 (176368198323610) true).map Grid.toRows)
def box21995_12_gram280_right : Option (Grid 12) := box21995_12_gram280_rightRows.map Grid.ofRows
theorem box21995_12_gram280_right_eq : splitChild? row21995Orientation.signs box21995_12_gram279_left 0 0 0 5 (176368198323610) true = box21995_12_gram280_right := by decide +kernel

def box21995_12_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_12_gram280_right.bind (run row21995Orientation.signs 1 0x2150))).map Grid.toRows)
def box21995_12_gram288_run0 : Option (Grid 12) := box21995_12_gram288_run0Rows.map Grid.ofRows
theorem box21995_12_gram288_run0_eq : (box21995_12_gram280_right.bind (run row21995Orientation.signs 1 0x2150)) = box21995_12_gram288_run0 := by decide +kernel

theorem box21995_12_gram288_run : box21995_12_gram280_right.bind (run row21995Orientation.signs 1 0x2150) = box21995_12_gram288_run0 :=
  box21995_12_gram288_run0_eq

def box21995_12_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram288_run0 0 0 1 11 (120668369006939) false).map Grid.toRows)
def box21995_12_gram288_left : Option (Grid 12) := box21995_12_gram288_leftRows.map Grid.ofRows
theorem box21995_12_gram288_left_eq : splitChild? row21995Orientation.signs box21995_12_gram288_run0 0 0 1 11 (120668369006939) false = box21995_12_gram288_left := by decide +kernel

def box21995_12_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram288_run0 0 0 1 11 (120668369006939) true).map Grid.toRows)
def box21995_12_gram288_right : Option (Grid 12) := box21995_12_gram288_rightRows.map Grid.ofRows
theorem box21995_12_gram288_right_eq : splitChild? row21995Orientation.signs box21995_12_gram288_run0 0 0 1 11 (120668369006939) true = box21995_12_gram288_right := by decide +kernel

theorem box21995_12_gram316_run : box21995_12_gram278_right.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram278_right :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram278_right

def box21995_12_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram278_right 0 0 1 11 (126202498861203) false).map Grid.toRows)
def box21995_12_gram316_left : Option (Grid 12) := box21995_12_gram316_leftRows.map Grid.ofRows
theorem box21995_12_gram316_left_eq : splitChild? row21995Orientation.signs box21995_12_gram278_right 0 0 1 11 (126202498861203) false = box21995_12_gram316_left := by decide +kernel

def box21995_12_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram278_right 0 0 1 11 (126202498861203) true).map Grid.toRows)
def box21995_12_gram316_right : Option (Grid 12) := box21995_12_gram316_rightRows.map Grid.ofRows
theorem box21995_12_gram316_right_eq : splitChild? row21995Orientation.signs box21995_12_gram278_right 0 0 1 11 (126202498861203) true = box21995_12_gram316_right := by decide +kernel

theorem box21995_12_gram317_run : box21995_12_gram316_left.bind (run row21995Orientation.signs 0 0x0) = box21995_12_gram316_left :=
  run_from_zero row21995Orientation.signs 0 box21995_12_gram316_left

def box21995_12_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram316_left 0 0 0 5 (197849766060296) false).map Grid.toRows)
def box21995_12_gram317_left : Option (Grid 12) := box21995_12_gram317_leftRows.map Grid.ofRows
theorem box21995_12_gram317_left_eq : splitChild? row21995Orientation.signs box21995_12_gram316_left 0 0 0 5 (197849766060296) false = box21995_12_gram317_left := by decide +kernel

def box21995_12_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_12_gram316_left 0 0 0 5 (197849766060296) true).map Grid.toRows)
def box21995_12_gram317_right : Option (Grid 12) := box21995_12_gram317_rightRows.map Grid.ofRows
theorem box21995_12_gram317_right_eq : splitChild? row21995Orientation.signs box21995_12_gram316_left 0 0 0 5 (197849766060296) true = box21995_12_gram317_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
