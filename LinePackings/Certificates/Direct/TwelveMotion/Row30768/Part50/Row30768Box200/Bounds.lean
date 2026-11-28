module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 200
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box200Bounds : ScaledIntervals.Bounds := (208300463182231, 208323026082449)

def box200StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box200Bounds))).map Grid.toRows)
def box200Start : Option (Grid 12) := box200StartRows.map Grid.ofRows
theorem box200Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box200Bounds)) = box200Start := by decide +kernel

def box200_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box200_gram0_run0 : Option (Grid 12) := box200_gram0_run0Rows.map Grid.ofRows
theorem box200_gram0_run0_eq : (box200Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box200_gram0_run0 := by decide +kernel

theorem box200_gram0_run : box200Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box200_gram0_run0 :=
  box200_gram0_run0_eq

def box200_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram0_run0 0 0 3 5 (-114396361612778) false).map Grid.toRows)
def box200_gram0_left : Option (Grid 12) := box200_gram0_leftRows.map Grid.ofRows
theorem box200_gram0_left_eq : splitChild? (encodedSigns sides) box200_gram0_run0 0 0 3 5 (-114396361612778) false = box200_gram0_left := by decide +kernel

def box200_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram0_run0 0 0 3 5 (-114396361612778) true).map Grid.toRows)
def box200_gram0_right : Option (Grid 12) := box200_gram0_rightRows.map Grid.ofRows
theorem box200_gram0_right_eq : splitChild? (encodedSigns sides) box200_gram0_run0 0 0 3 5 (-114396361612778) true = box200_gram0_right := by decide +kernel

def box200_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box200_gram1_run0 : Option (Grid 12) := box200_gram1_run0Rows.map Grid.ofRows
theorem box200_gram1_run0_eq : (box200_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box200_gram1_run0 := by decide +kernel

theorem box200_gram1_run : box200_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box200_gram1_run0 :=
  box200_gram1_run0_eq

def box200_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram1_run0 0 0 1 3 (79012368055345) false).map Grid.toRows)
def box200_gram1_left : Option (Grid 12) := box200_gram1_leftRows.map Grid.ofRows
theorem box200_gram1_left_eq : splitChild? (encodedSigns sides) box200_gram1_run0 0 0 1 3 (79012368055345) false = box200_gram1_left := by decide +kernel

def box200_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram1_run0 0 0 1 3 (79012368055345) true).map Grid.toRows)
def box200_gram1_right : Option (Grid 12) := box200_gram1_rightRows.map Grid.ofRows
theorem box200_gram1_right_eq : splitChild? (encodedSigns sides) box200_gram1_run0 0 0 1 3 (79012368055345) true = box200_gram1_right := by decide +kernel

theorem box200_gram2_run : box200_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box200_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box200_gram1_left

def box200_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram1_left 0 0 1 3 (52917684221809) false).map Grid.toRows)
def box200_gram2_left : Option (Grid 12) := box200_gram2_leftRows.map Grid.ofRows
theorem box200_gram2_left_eq : splitChild? (encodedSigns sides) box200_gram1_left 0 0 1 3 (52917684221809) false = box200_gram2_left := by decide +kernel

def box200_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram1_left 0 0 1 3 (52917684221809) true).map Grid.toRows)
def box200_gram2_right : Option (Grid 12) := box200_gram2_rightRows.map Grid.ofRows
theorem box200_gram2_right_eq : splitChild? (encodedSigns sides) box200_gram1_left 0 0 1 3 (52917684221809) true = box200_gram2_right := by decide +kernel

theorem box200_gram3_run : box200_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box200_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box200_gram2_left

def box200_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram2_left 0 0 3 5 (-135212452500435) false).map Grid.toRows)
def box200_gram3_left : Option (Grid 12) := box200_gram3_leftRows.map Grid.ofRows
theorem box200_gram3_left_eq : splitChild? (encodedSigns sides) box200_gram2_left 0 0 3 5 (-135212452500435) false = box200_gram3_left := by decide +kernel

def box200_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram2_left 0 0 3 5 (-135212452500435) true).map Grid.toRows)
def box200_gram3_right : Option (Grid 12) := box200_gram3_rightRows.map Grid.ofRows
theorem box200_gram3_right_eq : splitChild? (encodedSigns sides) box200_gram2_left 0 0 3 5 (-135212452500435) true = box200_gram3_right := by decide +kernel

def box200_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram3_left.bind (run (encodedSigns sides) 5 0xb3a59283a153a0534053))).map Grid.toRows)
def box200_gram4_run0 : Option (Grid 12) := box200_gram4_run0Rows.map Grid.ofRows
theorem box200_gram4_run0_eq : (box200_gram3_left.bind (run (encodedSigns sides) 5 0xb3a59283a153a0534053)) = box200_gram4_run0 := by decide +kernel

theorem box200_gram4_run : box200_gram3_left.bind (run (encodedSigns sides) 5 0xb3a59283a153a0534053) = box200_gram4_run0 :=
  box200_gram4_run0_eq

def box200_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram4_run0 0 0 1 3 (39870342305041) false).map Grid.toRows)
def box200_gram4_left : Option (Grid 12) := box200_gram4_leftRows.map Grid.ofRows
theorem box200_gram4_left_eq : splitChild? (encodedSigns sides) box200_gram4_run0 0 0 1 3 (39870342305041) false = box200_gram4_left := by decide +kernel

def box200_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram4_run0 0 0 1 3 (39870342305041) true).map Grid.toRows)
def box200_gram4_right : Option (Grid 12) := box200_gram4_rightRows.map Grid.ofRows
theorem box200_gram4_right_eq : splitChild? (encodedSigns sides) box200_gram4_run0 0 0 1 3 (39870342305041) true = box200_gram4_right := by decide +kernel

def box200_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box200_gram5_run0 : Option (Grid 12) := box200_gram5_run0Rows.map Grid.ofRows
theorem box200_gram5_run0_eq : (box200_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box200_gram5_run0 := by decide +kernel

theorem box200_gram5_run : box200_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box200_gram5_run0 :=
  box200_gram5_run0_eq

def box200_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram5_run0 0 0 3 5 (-143565659859088) false).map Grid.toRows)
def box200_gram5_left : Option (Grid 12) := box200_gram5_leftRows.map Grid.ofRows
theorem box200_gram5_left_eq : splitChild? (encodedSigns sides) box200_gram5_run0 0 0 3 5 (-143565659859088) false = box200_gram5_left := by decide +kernel

def box200_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram5_run0 0 0 3 5 (-143565659859088) true).map Grid.toRows)
def box200_gram5_right : Option (Grid 12) := box200_gram5_rightRows.map Grid.ofRows
theorem box200_gram5_right_eq : splitChild? (encodedSigns sides) box200_gram5_run0 0 0 3 5 (-143565659859088) true = box200_gram5_right := by decide +kernel

def box200_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram5_right.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b89196817381638187318431b1868195b8939183985391539143))).map Grid.toRows)
def box200_gram7_run0 : Option (Grid 12) := box200_gram7_run0Rows.map Grid.ofRows
theorem box200_gram7_run0_eq : (box200_gram5_right.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b89196817381638187318431b1868195b8939183985391539143)) = box200_gram7_run0 := by decide +kernel

def box200_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run0.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b8919681738163818731))).map Grid.toRows)
def box200_gram7_run8 : Option (Grid 12) := box200_gram7_run8Rows.map Grid.ofRows
theorem box200_gram7_run8_eq : (box200_gram7_run0.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b8919681738163818731)) = box200_gram7_run8 := by decide +kernel

def box200_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run8.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485))).map Grid.toRows)
def box200_gram7_run16 : Option (Grid 12) := box200_gram7_run16Rows.map Grid.ofRows
theorem box200_gram7_run16_eq : (box200_gram7_run8.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485)) = box200_gram7_run16 := by decide +kernel

def box200_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run16.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b891738150418731))).map Grid.toRows)
def box200_gram7_run24 : Option (Grid 12) := box200_gram7_run24Rows.map Grid.ofRows
theorem box200_gram7_run24_eq : (box200_gram7_run16.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b891738150418731)) = box200_gram7_run24 := by decide +kernel

def box200_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run24.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a985948563949183))).map Grid.toRows)
def box200_gram7_run32 : Option (Grid 12) := box200_gram7_run32Rows.map Grid.ofRows
theorem box200_gram7_run32_eq : (box200_gram7_run24.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a985948563949183)) = box200_gram7_run32 := by decide +kernel

def box200_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run32.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431))).map Grid.toRows)
def box200_gram7_run40 : Option (Grid 12) := box200_gram7_run40Rows.map Grid.ofRows
theorem box200_gram7_run40_eq : (box200_gram7_run32.bind (run (encodedSigns sides) 8 0xb18694856394714370828672b8919681738163818731763184316431)) = box200_gram7_run40 := by decide +kernel

def box200_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram7_run40.bind (run (encodedSigns sides) 6 0xb18694856394714370828672))).map Grid.toRows)
def box200_gram7_run48 : Option (Grid 12) := box200_gram7_run48Rows.map Grid.ofRows
theorem box200_gram7_run48_eq : (box200_gram7_run40.bind (run (encodedSigns sides) 6 0xb18694856394714370828672)) = box200_gram7_run48 := by decide +kernel

theorem box200_gram7_run : box200_gram5_right.bind (run (encodedSigns sides) 54 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b89196817381638187318431b1868195b8939183985391539143) = box200_gram7_run48 :=
  run_from_eq (encodedSigns sides) 8 46 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b89196817381638187318431b1868195b8939183985391539143 box200_gram7_run0_eq (run_from_eq (encodedSigns sides) 8 38 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485849391837143b8919681738163818731 box200_gram7_run8_eq (run_from_eq (encodedSigns sides) 8 30 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b8917381504187317631843164314097b186819580959485 box200_gram7_run16_eq (run_from_eq (encodedSigns sides) 8 22 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a9859485639491839083805371438672b891738150418731 box200_gram7_run24_eq (run_from_eq (encodedSigns sides) 8 14 0xb18694856394714370828672b8919681738163818731763184316431b186b8a581958095a985948563949183 box200_gram7_run32_eq (run_from_eq (encodedSigns sides) 8 6 0xb18694856394714370828672b8919681738163818731763184316431 box200_gram7_run40_eq (box200_gram7_run48_eq))))))

def box200_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram7_run48 0 0 1 3 (33346671346657) false).map Grid.toRows)
def box200_gram7_left : Option (Grid 12) := box200_gram7_leftRows.map Grid.ofRows
theorem box200_gram7_left_eq : splitChild? (encodedSigns sides) box200_gram7_run48 0 0 1 3 (33346671346657) false = box200_gram7_left := by decide +kernel

def box200_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram7_run48 0 0 1 3 (33346671346657) true).map Grid.toRows)
def box200_gram7_right : Option (Grid 12) := box200_gram7_rightRows.map Grid.ofRows
theorem box200_gram7_right_eq : splitChild? (encodedSigns sides) box200_gram7_run48 0 0 1 3 (33346671346657) true = box200_gram7_right := by decide +kernel

def box200_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box200_gram15_run0 : Option (Grid 12) := box200_gram15_run0Rows.map Grid.ofRows
theorem box200_gram15_run0_eq : (box200_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box200_gram15_run0 := by decide +kernel

theorem box200_gram15_run : box200_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box200_gram15_run0 :=
  box200_gram15_run0_eq

def box200_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram15_run0 0 0 1 3 (39870342305041) false).map Grid.toRows)
def box200_gram15_left : Option (Grid 12) := box200_gram15_leftRows.map Grid.ofRows
theorem box200_gram15_left_eq : splitChild? (encodedSigns sides) box200_gram15_run0 0 0 1 3 (39870342305041) false = box200_gram15_left := by decide +kernel

def box200_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram15_run0 0 0 1 3 (39870342305041) true).map Grid.toRows)
def box200_gram15_right : Option (Grid 12) := box200_gram15_rightRows.map Grid.ofRows
theorem box200_gram15_right_eq : splitChild? (encodedSigns sides) box200_gram15_run0 0 0 1 3 (39870342305041) true = box200_gram15_right := by decide +kernel

theorem box200_gram36_run : box200_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box200_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box200_gram0_right

def box200_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram0_right 0 0 1 3 (112982790622576) false).map Grid.toRows)
def box200_gram36_left : Option (Grid 12) := box200_gram36_leftRows.map Grid.ofRows
theorem box200_gram36_left_eq : splitChild? (encodedSigns sides) box200_gram0_right 0 0 1 3 (112982790622576) false = box200_gram36_left := by decide +kernel

def box200_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram0_right 0 0 1 3 (112982790622576) true).map Grid.toRows)
def box200_gram36_right : Option (Grid 12) := box200_gram36_rightRows.map Grid.ofRows
theorem box200_gram36_right_eq : splitChild? (encodedSigns sides) box200_gram0_right 0 0 1 3 (112982790622576) true = box200_gram36_right := by decide +kernel

theorem box200_gram37_run : box200_gram36_left.bind (run (encodedSigns sides) 0 0x0) = box200_gram36_left :=
  run_from_zero (encodedSigns sides) 0 box200_gram36_left

def box200_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram36_left 0 0 3 5 (-70609681000526) false).map Grid.toRows)
def box200_gram37_left : Option (Grid 12) := box200_gram37_leftRows.map Grid.ofRows
theorem box200_gram37_left_eq : splitChild? (encodedSigns sides) box200_gram36_left 0 0 3 5 (-70609681000526) false = box200_gram37_left := by decide +kernel

def box200_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram36_left 0 0 3 5 (-70609681000526) true).map Grid.toRows)
def box200_gram37_right : Option (Grid 12) := box200_gram37_rightRows.map Grid.ofRows
theorem box200_gram37_right_eq : splitChild? (encodedSigns sides) box200_gram36_left 0 0 3 5 (-70609681000526) true = box200_gram37_right := by decide +kernel

theorem box200_gram38_run : box200_gram37_left.bind (run (encodedSigns sides) 0 0x0) = box200_gram37_left :=
  run_from_zero (encodedSigns sides) 0 box200_gram37_left

def box200_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram37_left 0 0 1 3 (69902895505425) false).map Grid.toRows)
def box200_gram38_left : Option (Grid 12) := box200_gram38_leftRows.map Grid.ofRows
theorem box200_gram38_left_eq : splitChild? (encodedSigns sides) box200_gram37_left 0 0 1 3 (69902895505425) false = box200_gram38_left := by decide +kernel

def box200_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram37_left 0 0 1 3 (69902895505425) true).map Grid.toRows)
def box200_gram38_right : Option (Grid 12) := box200_gram38_rightRows.map Grid.ofRows
theorem box200_gram38_right_eq : splitChild? (encodedSigns sides) box200_gram37_left 0 0 1 3 (69902895505425) true = box200_gram38_right := by decide +kernel

def box200_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram38_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
def box200_gram39_run0 : Option (Grid 12) := box200_gram39_run0Rows.map Grid.ofRows
theorem box200_gram39_run0_eq : (box200_gram38_left.bind (run (encodedSigns sides) 1 0x6310)) = box200_gram39_run0 := by decide +kernel

theorem box200_gram39_run : box200_gram38_left.bind (run (encodedSigns sides) 1 0x6310) = box200_gram39_run0 :=
  box200_gram39_run0_eq

def box200_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram39_run0 0 0 3 5 (-92503021306652) false).map Grid.toRows)
def box200_gram39_left : Option (Grid 12) := box200_gram39_leftRows.map Grid.ofRows
theorem box200_gram39_left_eq : splitChild? (encodedSigns sides) box200_gram39_run0 0 0 3 5 (-92503021306652) false = box200_gram39_left := by decide +kernel

def box200_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram39_run0 0 0 3 5 (-92503021306652) true).map Grid.toRows)
def box200_gram39_right : Option (Grid 12) := box200_gram39_rightRows.map Grid.ofRows
theorem box200_gram39_right_eq : splitChild? (encodedSigns sides) box200_gram39_run0 0 0 3 5 (-92503021306652) true = box200_gram39_right := by decide +kernel

def box200_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box200_gram38_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box200_gram54_run0 : Option (Grid 12) := box200_gram54_run0Rows.map Grid.ofRows
theorem box200_gram54_run0_eq : (box200_gram38_right.bind (run (encodedSigns sides) 2 0x63813281)) = box200_gram54_run0 := by decide +kernel

theorem box200_gram54_run : box200_gram38_right.bind (run (encodedSigns sides) 2 0x63813281) = box200_gram54_run0 :=
  box200_gram54_run0_eq

def box200_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram54_run0 0 0 3 5 (-92503021306652) false).map Grid.toRows)
def box200_gram54_left : Option (Grid 12) := box200_gram54_leftRows.map Grid.ofRows
theorem box200_gram54_left_eq : splitChild? (encodedSigns sides) box200_gram54_run0 0 0 3 5 (-92503021306652) false = box200_gram54_left := by decide +kernel

def box200_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box200_gram54_run0 0 0 3 5 (-92503021306652) true).map Grid.toRows)
def box200_gram54_right : Option (Grid 12) := box200_gram54_rightRows.map Grid.ofRows
theorem box200_gram54_right_eq : splitChild? (encodedSigns sides) box200_gram54_run0 0 0 3 5 (-92503021306652) true = box200_gram54_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
