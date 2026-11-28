module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 202
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box202Bounds : ScaledIntervals.Bounds := (208345588982668, 208368151882886)

def box202StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box202Bounds))).map Grid.toRows)
def box202Start : Option (Grid 12) := box202StartRows.map Grid.ofRows
theorem box202Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box202Bounds)) = box202Start := by decide +kernel

def box202_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box202_gram0_run0 : Option (Grid 12) := box202_gram0_run0Rows.map Grid.ofRows
theorem box202_gram0_run0_eq : (box202Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box202_gram0_run0 := by decide +kernel

theorem box202_gram0_run : box202Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box202_gram0_run0 :=
  box202_gram0_run0_eq

def box202_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram0_run0 0 0 3 5 (-114405369347204) false).map Grid.toRows)
def box202_gram0_left : Option (Grid 12) := box202_gram0_leftRows.map Grid.ofRows
theorem box202_gram0_left_eq : splitChild? (encodedSigns sides) box202_gram0_run0 0 0 3 5 (-114405369347204) false = box202_gram0_left := by decide +kernel

def box202_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram0_run0 0 0 3 5 (-114405369347204) true).map Grid.toRows)
def box202_gram0_right : Option (Grid 12) := box202_gram0_rightRows.map Grid.ofRows
theorem box202_gram0_right_eq : splitChild? (encodedSigns sides) box202_gram0_run0 0 0 3 5 (-114405369347204) true = box202_gram0_right := by decide +kernel

def box202_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box202_gram1_run0 : Option (Grid 12) := box202_gram1_run0Rows.map Grid.ofRows
theorem box202_gram1_run0_eq : (box202_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box202_gram1_run0 := by decide +kernel

theorem box202_gram1_run : box202_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box202_gram1_run0 :=
  box202_gram1_run0_eq

def box202_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram1_run0 0 0 1 3 (79050806489084) false).map Grid.toRows)
def box202_gram1_left : Option (Grid 12) := box202_gram1_leftRows.map Grid.ofRows
theorem box202_gram1_left_eq : splitChild? (encodedSigns sides) box202_gram1_run0 0 0 1 3 (79050806489084) false = box202_gram1_left := by decide +kernel

def box202_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram1_run0 0 0 1 3 (79050806489084) true).map Grid.toRows)
def box202_gram1_right : Option (Grid 12) := box202_gram1_rightRows.map Grid.ofRows
theorem box202_gram1_right_eq : splitChild? (encodedSigns sides) box202_gram1_run0 0 0 1 3 (79050806489084) true = box202_gram1_right := by decide +kernel

theorem box202_gram2_run : box202_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box202_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box202_gram1_left

def box202_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram1_left 0 0 1 3 (53003699737315) false).map Grid.toRows)
def box202_gram2_left : Option (Grid 12) := box202_gram2_leftRows.map Grid.ofRows
theorem box202_gram2_left_eq : splitChild? (encodedSigns sides) box202_gram1_left 0 0 1 3 (53003699737315) false = box202_gram2_left := by decide +kernel

def box202_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram1_left 0 0 1 3 (53003699737315) true).map Grid.toRows)
def box202_gram2_right : Option (Grid 12) := box202_gram2_rightRows.map Grid.ofRows
theorem box202_gram2_right_eq : splitChild? (encodedSigns sides) box202_gram1_left 0 0 1 3 (53003699737315) true = box202_gram2_right := by decide +kernel

theorem box202_gram3_run : box202_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box202_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box202_gram2_left

def box202_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram2_left 0 0 3 5 (-135124016690916) false).map Grid.toRows)
def box202_gram3_left : Option (Grid 12) := box202_gram3_leftRows.map Grid.ofRows
theorem box202_gram3_left_eq : splitChild? (encodedSigns sides) box202_gram2_left 0 0 3 5 (-135124016690916) false = box202_gram3_left := by decide +kernel

def box202_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram2_left 0 0 3 5 (-135124016690916) true).map Grid.toRows)
def box202_gram3_right : Option (Grid 12) := box202_gram3_rightRows.map Grid.ofRows
theorem box202_gram3_right_eq : splitChild? (encodedSigns sides) box202_gram2_left 0 0 3 5 (-135124016690916) true = box202_gram3_right := by decide +kernel

def box202_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box202_gram4_run0 : Option (Grid 12) := box202_gram4_run0Rows.map Grid.ofRows
theorem box202_gram4_run0_eq : (box202_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box202_gram4_run0 := by decide +kernel

theorem box202_gram4_run : box202_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box202_gram4_run0 :=
  box202_gram4_run0_eq

def box202_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram4_run0 0 0 1 3 (39980146361430) false).map Grid.toRows)
def box202_gram4_left : Option (Grid 12) := box202_gram4_leftRows.map Grid.ofRows
theorem box202_gram4_left_eq : splitChild? (encodedSigns sides) box202_gram4_run0 0 0 1 3 (39980146361430) false = box202_gram4_left := by decide +kernel

def box202_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram4_run0 0 0 1 3 (39980146361430) true).map Grid.toRows)
def box202_gram4_right : Option (Grid 12) := box202_gram4_rightRows.map Grid.ofRows
theorem box202_gram4_right_eq : splitChild? (encodedSigns sides) box202_gram4_run0 0 0 1 3 (39980146361430) true = box202_gram4_right := by decide +kernel

def box202_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box202_gram5_run0 : Option (Grid 12) := box202_gram5_run0Rows.map Grid.ofRows
theorem box202_gram5_run0_eq : (box202_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box202_gram5_run0 := by decide +kernel

theorem box202_gram5_run : box202_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box202_gram5_run0 :=
  box202_gram5_run0_eq

def box202_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram5_run0 0 0 3 5 (-143431548322057) false).map Grid.toRows)
def box202_gram5_left : Option (Grid 12) := box202_gram5_leftRows.map Grid.ofRows
theorem box202_gram5_left_eq : splitChild? (encodedSigns sides) box202_gram5_run0 0 0 3 5 (-143431548322057) false = box202_gram5_left := by decide +kernel

def box202_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram5_run0 0 0 3 5 (-143431548322057) true).map Grid.toRows)
def box202_gram5_right : Option (Grid 12) := box202_gram5_rightRows.map Grid.ofRows
theorem box202_gram5_right_eq : splitChild? (encodedSigns sides) box202_gram5_run0 0 0 3 5 (-143431548322057) true = box202_gram5_right := by decide +kernel

def box202_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram5_right.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154b8938493918398539153754391436381))).map Grid.toRows)
def box202_gram7_run0 : Option (Grid 12) := box202_gram7_run0Rows.map Grid.ofRows
theorem box202_gram7_run0_eq : (box202_gram5_right.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154b8938493918398539153754391436381)) = box202_gram7_run0 := by decide +kernel

def box202_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run0.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154))).map Grid.toRows)
def box202_gram7_run8 : Option (Grid 12) := box202_gram7_run8Rows.map Grid.ofRows
theorem box202_gram7_run8_eq : (box202_gram7_run0.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154)) = box202_gram7_run8 := by decide +kernel

def box202_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run8.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b89196817381))).map Grid.toRows)
def box202_gram7_run16 : Option (Grid 12) := box202_gram7_run16Rows.map Grid.ofRows
theorem box202_gram7_run16_eq : (box202_gram7_run8.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b89196817381)) = box202_gram7_run16 := by decide +kernel

def box202_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run16.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b1868195))).map Grid.toRows)
def box202_gram7_run24 : Option (Grid 12) := box202_gram7_run24Rows.map Grid.ofRows
theorem box202_gram7_run24_eq : (box202_gram7_run16.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b1868195)) = box202_gram7_run24 := by decide +kernel

def box202_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run24.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672))).map Grid.toRows)
def box202_gram7_run32 : Option (Grid 12) := box202_gram7_run32Rows.map Grid.ofRows
theorem box202_gram7_run32_eq : (box202_gram7_run24.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672)) = box202_gram7_run32 := by decide +kernel

def box202_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run32.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b1868195))).map Grid.toRows)
def box202_gram7_run40 : Option (Grid 12) := box202_gram7_run40Rows.map Grid.ofRows
theorem box202_gram7_run40_eq : (box202_gram7_run32.bind (run (encodedSigns sides) 8 0x819563949183714370828672968173816381873176314097b1868195)) = box202_gram7_run40 := by decide +kernel

def box202_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram7_run40.bind (run (encodedSigns sides) 6 0x819563949183714370828672))).map Grid.toRows)
def box202_gram7_run48 : Option (Grid 12) := box202_gram7_run48Rows.map Grid.ofRows
theorem box202_gram7_run48_eq : (box202_gram7_run40.bind (run (encodedSigns sides) 6 0x819563949183714370828672)) = box202_gram7_run48 := by decide +kernel

theorem box202_gram7_run : box202_gram5_right.bind (run (encodedSigns sides) 54 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154b8938493918398539153754391436381) = box202_gram7_run48 :=
  run_from_eq (encodedSigns sides) 8 46 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154b8938493918398539153754391436381 box202_gram7_run0_eq (run_from_eq (encodedSigns sides) 8 38 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b8919681738163819451873184316431b18681957154 box202_gram7_run8_eq (run_from_eq (encodedSigns sides) 8 30 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b186819580959485639491837143b89196817381 box202_gram7_run16_eq (run_from_eq (encodedSigns sides) 8 22 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672b89196817381763184316431b1868195 box202_gram7_run24_eq (run_from_eq (encodedSigns sides) 8 14 0x819563949183714370828672968173816381873176314097b186819580959485639491839083805371438672 box202_gram7_run32_eq (run_from_eq (encodedSigns sides) 8 6 0x819563949183714370828672968173816381873176314097b1868195 box202_gram7_run40_eq (box202_gram7_run48_eq))))))

def box202_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram7_run48 0 0 1 3 (33468369673488) false).map Grid.toRows)
def box202_gram7_left : Option (Grid 12) := box202_gram7_leftRows.map Grid.ofRows
theorem box202_gram7_left_eq : splitChild? (encodedSigns sides) box202_gram7_run48 0 0 1 3 (33468369673488) false = box202_gram7_left := by decide +kernel

def box202_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram7_run48 0 0 1 3 (33468369673488) true).map Grid.toRows)
def box202_gram7_right : Option (Grid 12) := box202_gram7_rightRows.map Grid.ofRows
theorem box202_gram7_right_eq : splitChild? (encodedSigns sides) box202_gram7_run48 0 0 1 3 (33468369673488) true = box202_gram7_right := by decide +kernel

def box202_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box202_gram15_run0 : Option (Grid 12) := box202_gram15_run0Rows.map Grid.ofRows
theorem box202_gram15_run0_eq : (box202_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box202_gram15_run0 := by decide +kernel

theorem box202_gram15_run : box202_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box202_gram15_run0 :=
  box202_gram15_run0_eq

def box202_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram15_run0 0 0 1 3 (39980146361430) false).map Grid.toRows)
def box202_gram15_left : Option (Grid 12) := box202_gram15_leftRows.map Grid.ofRows
theorem box202_gram15_left_eq : splitChild? (encodedSigns sides) box202_gram15_run0 0 0 1 3 (39980146361430) false = box202_gram15_left := by decide +kernel

def box202_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram15_run0 0 0 1 3 (39980146361430) true).map Grid.toRows)
def box202_gram15_right : Option (Grid 12) := box202_gram15_rightRows.map Grid.ofRows
theorem box202_gram15_right_eq : splitChild? (encodedSigns sides) box202_gram15_run0 0 0 1 3 (39980146361430) true = box202_gram15_right := by decide +kernel

theorem box202_gram38_run : box202_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box202_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box202_gram0_right

def box202_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram0_right 0 0 1 3 (112993514139020) false).map Grid.toRows)
def box202_gram38_left : Option (Grid 12) := box202_gram38_leftRows.map Grid.ofRows
theorem box202_gram38_left_eq : splitChild? (encodedSigns sides) box202_gram0_right 0 0 1 3 (112993514139020) false = box202_gram38_left := by decide +kernel

def box202_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram0_right 0 0 1 3 (112993514139020) true).map Grid.toRows)
def box202_gram38_right : Option (Grid 12) := box202_gram38_rightRows.map Grid.ofRows
theorem box202_gram38_right_eq : splitChild? (encodedSigns sides) box202_gram0_right 0 0 1 3 (112993514139020) true = box202_gram38_right := by decide +kernel

theorem box202_gram39_run : box202_gram38_left.bind (run (encodedSigns sides) 0 0x0) = box202_gram38_left :=
  run_from_zero (encodedSigns sides) 0 box202_gram38_left

def box202_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram38_left 0 0 3 5 (-70680981166375) false).map Grid.toRows)
def box202_gram39_left : Option (Grid 12) := box202_gram39_leftRows.map Grid.ofRows
theorem box202_gram39_left_eq : splitChild? (encodedSigns sides) box202_gram38_left 0 0 3 5 (-70680981166375) false = box202_gram39_left := by decide +kernel

def box202_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram38_left 0 0 3 5 (-70680981166375) true).map Grid.toRows)
def box202_gram39_right : Option (Grid 12) := box202_gram39_rightRows.map Grid.ofRows
theorem box202_gram39_right_eq : splitChild? (encodedSigns sides) box202_gram38_left 0 0 3 5 (-70680981166375) true = box202_gram39_right := by decide +kernel

theorem box202_gram40_run : box202_gram39_left.bind (run (encodedSigns sides) 0 0x0) = box202_gram39_left :=
  run_from_zero (encodedSigns sides) 0 box202_gram39_left

def box202_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram39_left 0 0 1 3 (69975053562283) false).map Grid.toRows)
def box202_gram40_left : Option (Grid 12) := box202_gram40_leftRows.map Grid.ofRows
theorem box202_gram40_left_eq : splitChild? (encodedSigns sides) box202_gram39_left 0 0 1 3 (69975053562283) false = box202_gram40_left := by decide +kernel

def box202_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram39_left 0 0 1 3 (69975053562283) true).map Grid.toRows)
def box202_gram40_right : Option (Grid 12) := box202_gram40_rightRows.map Grid.ofRows
theorem box202_gram40_right_eq : splitChild? (encodedSigns sides) box202_gram39_left 0 0 1 3 (69975053562283) true = box202_gram40_right := by decide +kernel

def box202_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram40_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
def box202_gram41_run0 : Option (Grid 12) := box202_gram41_run0Rows.map Grid.ofRows
theorem box202_gram41_run0_eq : (box202_gram40_left.bind (run (encodedSigns sides) 1 0x6310)) = box202_gram41_run0 := by decide +kernel

theorem box202_gram41_run : box202_gram40_left.bind (run (encodedSigns sides) 1 0x6310) = box202_gram41_run0 :=
  box202_gram41_run0_eq

def box202_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram41_run0 0 0 3 5 (-92543175256790) false).map Grid.toRows)
def box202_gram41_left : Option (Grid 12) := box202_gram41_leftRows.map Grid.ofRows
theorem box202_gram41_left_eq : splitChild? (encodedSigns sides) box202_gram41_run0 0 0 3 5 (-92543175256790) false = box202_gram41_left := by decide +kernel

def box202_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram41_run0 0 0 3 5 (-92543175256790) true).map Grid.toRows)
def box202_gram41_right : Option (Grid 12) := box202_gram41_rightRows.map Grid.ofRows
theorem box202_gram41_right_eq : splitChild? (encodedSigns sides) box202_gram41_run0 0 0 3 5 (-92543175256790) true = box202_gram41_right := by decide +kernel

def box202_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box202_gram40_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box202_gram56_run0 : Option (Grid 12) := box202_gram56_run0Rows.map Grid.ofRows
theorem box202_gram56_run0_eq : (box202_gram40_right.bind (run (encodedSigns sides) 2 0x63813281)) = box202_gram56_run0 := by decide +kernel

theorem box202_gram56_run : box202_gram40_right.bind (run (encodedSigns sides) 2 0x63813281) = box202_gram56_run0 :=
  box202_gram56_run0_eq

def box202_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram56_run0 0 0 3 5 (-92543175256790) false).map Grid.toRows)
def box202_gram56_left : Option (Grid 12) := box202_gram56_leftRows.map Grid.ofRows
theorem box202_gram56_left_eq : splitChild? (encodedSigns sides) box202_gram56_run0 0 0 3 5 (-92543175256790) false = box202_gram56_left := by decide +kernel

def box202_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box202_gram56_run0 0 0 3 5 (-92543175256790) true).map Grid.toRows)
def box202_gram56_right : Option (Grid 12) := box202_gram56_rightRows.map Grid.ofRows
theorem box202_gram56_right_eq : splitChild? (encodedSigns sides) box202_gram56_run0 0 0 3 5 (-92543175256790) true = box202_gram56_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
