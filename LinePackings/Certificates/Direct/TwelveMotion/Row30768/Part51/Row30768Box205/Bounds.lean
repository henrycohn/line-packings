module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 205
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box205Bounds : ScaledIntervals.Bounds := (208413277683323, 208435840583542)

def box205StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box205Bounds))).map Grid.toRows)
def box205Start : Option (Grid 12) := box205StartRows.map Grid.ofRows
theorem box205Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box205Bounds)) = box205Start := by decide +kernel

def box205_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box205_gram0_run0 : Option (Grid 12) := box205_gram0_run0Rows.map Grid.ofRows
theorem box205_gram0_run0_eq : (box205Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box205_gram0_run0 := by decide +kernel

theorem box205_gram0_run : box205Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box205_gram0_run0 :=
  box205_gram0_run0_eq

def box205_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram0_run0 0 0 3 5 (-114330931137982) false).map Grid.toRows)
def box205_gram0_left : Option (Grid 12) := box205_gram0_leftRows.map Grid.ofRows
theorem box205_gram0_left_eq : splitChild? (encodedSigns sides) box205_gram0_run0 0 0 3 5 (-114330931137982) false = box205_gram0_left := by decide +kernel

def box205_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram0_run0 0 0 3 5 (-114330931137982) true).map Grid.toRows)
def box205_gram0_right : Option (Grid 12) := box205_gram0_rightRows.map Grid.ofRows
theorem box205_gram0_right_eq : splitChild? (encodedSigns sides) box205_gram0_run0 0 0 3 5 (-114330931137982) true = box205_gram0_right := by decide +kernel

def box205_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box205_gram1_run0 : Option (Grid 12) := box205_gram1_run0Rows.map Grid.ofRows
theorem box205_gram1_run0_eq : (box205_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box205_gram1_run0 := by decide +kernel

theorem box205_gram1_run : box205_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box205_gram1_run0 :=
  box205_gram1_run0_eq

def box205_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram1_run0 0 0 1 3 (79150030048390) false).map Grid.toRows)
def box205_gram1_left : Option (Grid 12) := box205_gram1_leftRows.map Grid.ofRows
theorem box205_gram1_left_eq : splitChild? (encodedSigns sides) box205_gram1_run0 0 0 1 3 (79150030048390) false = box205_gram1_left := by decide +kernel

def box205_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram1_run0 0 0 1 3 (79150030048390) true).map Grid.toRows)
def box205_gram1_right : Option (Grid 12) := box205_gram1_rightRows.map Grid.ofRows
theorem box205_gram1_right_eq : splitChild? (encodedSigns sides) box205_gram1_run0 0 0 1 3 (79150030048390) true = box205_gram1_right := by decide +kernel

theorem box205_gram2_run : box205_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box205_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box205_gram1_left

def box205_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram1_left 0 0 1 3 (53153533094391) false).map Grid.toRows)
def box205_gram2_left : Option (Grid 12) := box205_gram2_leftRows.map Grid.ofRows
theorem box205_gram2_left_eq : splitChild? (encodedSigns sides) box205_gram1_left 0 0 1 3 (53153533094391) false = box205_gram2_left := by decide +kernel

def box205_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram1_left 0 0 1 3 (53153533094391) true).map Grid.toRows)
def box205_gram2_right : Option (Grid 12) := box205_gram2_rightRows.map Grid.ofRows
theorem box205_gram2_right_eq : splitChild? (encodedSigns sides) box205_gram1_left 0 0 1 3 (53153533094391) true = box205_gram2_right := by decide +kernel

theorem box205_gram3_run : box205_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box205_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box205_gram2_left

def box205_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram2_left 0 0 3 5 (-134950549588973) false).map Grid.toRows)
def box205_gram3_left : Option (Grid 12) := box205_gram3_leftRows.map Grid.ofRows
theorem box205_gram3_left_eq : splitChild? (encodedSigns sides) box205_gram2_left 0 0 3 5 (-134950549588973) false = box205_gram3_left := by decide +kernel

def box205_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram2_left 0 0 3 5 (-134950549588973) true).map Grid.toRows)
def box205_gram3_right : Option (Grid 12) := box205_gram3_rightRows.map Grid.ofRows
theorem box205_gram3_right_eq : splitChild? (encodedSigns sides) box205_gram2_left 0 0 3 5 (-134950549588973) true = box205_gram3_right := by decide +kernel

def box205_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053))).map Grid.toRows)
def box205_gram4_run0 : Option (Grid 12) := box205_gram4_run0Rows.map Grid.ofRows
theorem box205_gram4_run0_eq : (box205_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053)) = box205_gram4_run0 := by decide +kernel

theorem box205_gram4_run : box205_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053) = box205_gram4_run0 :=
  box205_gram4_run0_eq

def box205_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram4_run0 0 0 1 3 (40155284617391) false).map Grid.toRows)
def box205_gram4_left : Option (Grid 12) := box205_gram4_leftRows.map Grid.ofRows
theorem box205_gram4_left_eq : splitChild? (encodedSigns sides) box205_gram4_run0 0 0 1 3 (40155284617391) false = box205_gram4_left := by decide +kernel

def box205_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram4_run0 0 0 1 3 (40155284617391) true).map Grid.toRows)
def box205_gram4_right : Option (Grid 12) := box205_gram4_rightRows.map Grid.ofRows
theorem box205_gram4_right_eq : splitChild? (encodedSigns sides) box205_gram4_run0 0 0 1 3 (40155284617391) true = box205_gram4_right := by decide +kernel

def box205_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box205_gram5_run0 : Option (Grid 12) := box205_gram5_run0Rows.map Grid.ofRows
theorem box205_gram5_run0_eq : (box205_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box205_gram5_run0 := by decide +kernel

theorem box205_gram5_run : box205_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box205_gram5_run0 :=
  box205_gram5_run0_eq

def box205_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram5_run0 0 0 3 5 (-143211504693959) false).map Grid.toRows)
def box205_gram5_left : Option (Grid 12) := box205_gram5_leftRows.map Grid.ofRows
theorem box205_gram5_left_eq : splitChild? (encodedSigns sides) box205_gram5_run0 0 0 3 5 (-143211504693959) false = box205_gram5_left := by decide +kernel

def box205_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram5_run0 0 0 3 5 (-143211504693959) true).map Grid.toRows)
def box205_gram5_right : Option (Grid 12) := box205_gram5_rightRows.map Grid.ofRows
theorem box205_gram5_right_eq : splitChild? (encodedSigns sides) box205_gram5_run0 0 0 3 5 (-143211504693959) true = box205_gram5_right := by decide +kernel

def box205_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram5_right.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a98594857154b893849391839853915375439143))).map Grid.toRows)
def box205_gram9_run0 : Option (Grid 12) := box205_gram9_run0Rows.map Grid.ofRows
theorem box205_gram9_run0_eq : (box205_gram5_right.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a98594857154b893849391839853915375439143)) = box205_gram9_run0 := by decide +kernel

def box205_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run0.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a9859485))).map Grid.toRows)
def box205_gram9_run8 : Option (Grid 12) := box205_gram9_run8Rows.map Grid.ofRows
theorem box205_gram9_run8_eq : (box205_gram9_run0.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a9859485)) = box205_gram9_run8 := by decide +kernel

def box205_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run8.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a89384939183714373816381))).map Grid.toRows)
def box205_gram9_run16 : Option (Grid 12) := box205_gram9_run16Rows.map Grid.ofRows
theorem box205_gram9_run16_eq : (box205_gram9_run8.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a89384939183714373816381)) = box205_gram9_run16 := by decide +kernel

def box205_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run16.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b891968173818731763184316431))).map Grid.toRows)
def box205_gram9_run24 : Option (Grid 12) := box205_gram9_run24Rows.map Grid.ofRows
theorem box205_gram9_run24_eq : (box205_gram9_run16.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b891968173818731763184316431)) = box205_gram9_run24 := by decide +kernel

def box205_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run24.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a98594856394918390837143))).map Grid.toRows)
def box205_gram9_run32 : Option (Grid 12) := box205_gram9_run32Rows.map Grid.ofRows
theorem box205_gram9_run32_eq : (box205_gram9_run24.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a98594856394918390837143)) = box205_gram9_run32 := by decide +kernel

def box205_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run32.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b186))).map Grid.toRows)
def box205_gram9_run40 : Option (Grid 12) := box205_gram9_run40Rows.map Grid.ofRows
theorem box205_gram9_run40_eq : (box205_gram9_run32.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b186)) = box205_gram9_run40 := by decide +kernel

def box205_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run40.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b891))).map Grid.toRows)
def box205_gram9_run48 : Option (Grid 12) := box205_gram9_run48Rows.map Grid.ofRows
theorem box205_gram9_run48_eq : (box205_gram9_run40.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b891)) = box205_gram9_run48 := by decide +kernel

def box205_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run48.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a9859485))).map Grid.toRows)
def box205_gram9_run56 : Option (Grid 12) := box205_gram9_run56Rows.map Grid.ofRows
theorem box205_gram9_run56_eq : (box205_gram9_run48.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a9859485)) = box205_gram9_run56 := by decide +kernel

def box205_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run56.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631))).map Grid.toRows)
def box205_gram9_run64 : Option (Grid 12) := box205_gram9_run64Rows.map Grid.ofRows
theorem box205_gram9_run64_eq : (box205_gram9_run56.bind (run (encodedSigns sides) 8 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631)) = box205_gram9_run64 := by decide +kernel

def box205_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run64.bind (run (encodedSigns sides) 8 0x7590b186819594856394a89391839083805371437082))).map Grid.toRows)
def box205_gram9_run72 : Option (Grid 12) := box205_gram9_run72Rows.map Grid.ofRows
theorem box205_gram9_run72_eq : (box205_gram9_run64.bind (run (encodedSigns sides) 8 0x7590b186819594856394a89391839083805371437082)) = box205_gram9_run72 := by decide +kernel

def box205_gram9_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram9_run72.bind (run (encodedSigns sides) 3 0x7590b1868195))).map Grid.toRows)
def box205_gram9_run80 : Option (Grid 12) := box205_gram9_run80Rows.map Grid.ofRows
theorem box205_gram9_run80_eq : (box205_gram9_run72.bind (run (encodedSigns sides) 3 0x7590b1868195)) = box205_gram9_run80 := by decide +kernel

theorem box205_gram9_run : box205_gram5_right.bind (run (encodedSigns sides) 83 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a98594857154b893849391839853915375439143) = box205_gram9_run80 :=
  run_from_eq (encodedSigns sides) 8 75 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a98594857154b893849391839853915375439143 box205_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 67 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a893849391837143738163819451504187314097b1868195a9859485 box205_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 59 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b89196817381873176318431643181958095a89384939183714373816381 box205_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 51 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a985948563949183908371438672b891968173818731763184316431 box205_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 43 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b18681958095a98594856394918390837143 box205_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 35 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b8919681738163818731763184316431b186 box205_gram9_run40_eq (run_from_eq (encodedSigns sides) 8 27 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a98594856394a89391839083805371438672b891 box205_gram9_run48_eq (run_from_eq (encodedSigns sides) 8 19 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631843164314097b18681958095a9859485 box205_gram9_run56_eq (run_from_eq (encodedSigns sides) 8 11 0x7590b186819594856394a893918390838053714370828672b891968173816381504187317631 box205_gram9_run64_eq (run_from_eq (encodedSigns sides) 8 3 0x7590b186819594856394a89391839083805371437082 box205_gram9_run72_eq (box205_gram9_run80_eq))))))))))

def box205_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram9_run80 0 0 1 3 (33656160378891) false).map Grid.toRows)
def box205_gram9_left : Option (Grid 12) := box205_gram9_leftRows.map Grid.ofRows
theorem box205_gram9_left_eq : splitChild? (encodedSigns sides) box205_gram9_run80 0 0 1 3 (33656160378891) false = box205_gram9_left := by decide +kernel

def box205_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram9_run80 0 0 1 3 (33656160378891) true).map Grid.toRows)
def box205_gram9_right : Option (Grid 12) := box205_gram9_rightRows.map Grid.ofRows
theorem box205_gram9_right_eq : splitChild? (encodedSigns sides) box205_gram9_run80 0 0 1 3 (33656160378891) true = box205_gram9_right := by decide +kernel

def box205_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box205_gram19_run0 : Option (Grid 12) := box205_gram19_run0Rows.map Grid.ofRows
theorem box205_gram19_run0_eq : (box205_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box205_gram19_run0 := by decide +kernel

theorem box205_gram19_run : box205_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box205_gram19_run0 :=
  box205_gram19_run0_eq

def box205_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram19_run0 0 0 1 3 (40155284617391) false).map Grid.toRows)
def box205_gram19_left : Option (Grid 12) := box205_gram19_leftRows.map Grid.ofRows
theorem box205_gram19_left_eq : splitChild? (encodedSigns sides) box205_gram19_run0 0 0 1 3 (40155284617391) false = box205_gram19_left := by decide +kernel

def box205_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram19_run0 0 0 1 3 (40155284617391) true).map Grid.toRows)
def box205_gram19_right : Option (Grid 12) := box205_gram19_rightRows.map Grid.ofRows
theorem box205_gram19_right_eq : splitChild? (encodedSigns sides) box205_gram19_run0 0 0 1 3 (40155284617391) true = box205_gram19_right := by decide +kernel

theorem box205_gram42_run : box205_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box205_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box205_gram0_right

def box205_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram0_right 0 0 1 3 (113009434365788) false).map Grid.toRows)
def box205_gram42_left : Option (Grid 12) := box205_gram42_leftRows.map Grid.ofRows
theorem box205_gram42_left_eq : splitChild? (encodedSigns sides) box205_gram0_right 0 0 1 3 (113009434365788) false = box205_gram42_left := by decide +kernel

def box205_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram0_right 0 0 1 3 (113009434365788) true).map Grid.toRows)
def box205_gram42_right : Option (Grid 12) := box205_gram42_rightRows.map Grid.ofRows
theorem box205_gram42_right_eq : splitChild? (encodedSigns sides) box205_gram0_right 0 0 1 3 (113009434365788) true = box205_gram42_right := by decide +kernel

theorem box205_gram43_run : box205_gram42_left.bind (run (encodedSigns sides) 0 0x0) = box205_gram42_left :=
  run_from_zero (encodedSigns sides) 0 box205_gram42_left

def box205_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram42_left 0 0 3 5 (-70743983639187) false).map Grid.toRows)
def box205_gram43_left : Option (Grid 12) := box205_gram43_leftRows.map Grid.ofRows
theorem box205_gram43_left_eq : splitChild? (encodedSigns sides) box205_gram42_left 0 0 3 5 (-70743983639187) false = box205_gram43_left := by decide +kernel

def box205_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram42_left 0 0 3 5 (-70743983639187) true).map Grid.toRows)
def box205_gram43_right : Option (Grid 12) := box205_gram43_rightRows.map Grid.ofRows
theorem box205_gram43_right_eq : splitChild? (encodedSigns sides) box205_gram42_left 0 0 3 5 (-70743983639187) true = box205_gram43_right := by decide +kernel

theorem box205_gram44_run : box205_gram43_left.bind (run (encodedSigns sides) 0 0x0) = box205_gram43_left :=
  run_from_zero (encodedSigns sides) 0 box205_gram43_left

def box205_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram43_left 0 0 1 3 (70083235253090) false).map Grid.toRows)
def box205_gram44_left : Option (Grid 12) := box205_gram44_leftRows.map Grid.ofRows
theorem box205_gram44_left_eq : splitChild? (encodedSigns sides) box205_gram43_left 0 0 1 3 (70083235253090) false = box205_gram44_left := by decide +kernel

def box205_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram43_left 0 0 1 3 (70083235253090) true).map Grid.toRows)
def box205_gram44_right : Option (Grid 12) := box205_gram44_rightRows.map Grid.ofRows
theorem box205_gram44_right_eq : splitChild? (encodedSigns sides) box205_gram43_left 0 0 1 3 (70083235253090) true = box205_gram44_right := by decide +kernel

def box205_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box205_gram44_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box205_gram45_run0 : Option (Grid 12) := box205_gram45_run0Rows.map Grid.ofRows
theorem box205_gram45_run0_eq : (box205_gram44_left.bind (run (encodedSigns sides) 2 0x73106310)) = box205_gram45_run0 := by decide +kernel

theorem box205_gram45_run : box205_gram44_left.bind (run (encodedSigns sides) 2 0x73106310) = box205_gram45_run0 :=
  box205_gram45_run0_eq

def box205_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram45_run0 0 0 3 5 (-92537457388585) false).map Grid.toRows)
def box205_gram45_left : Option (Grid 12) := box205_gram45_leftRows.map Grid.ofRows
theorem box205_gram45_left_eq : splitChild? (encodedSigns sides) box205_gram45_run0 0 0 3 5 (-92537457388585) false = box205_gram45_left := by decide +kernel

def box205_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box205_gram45_run0 0 0 3 5 (-92537457388585) true).map Grid.toRows)
def box205_gram45_right : Option (Grid 12) := box205_gram45_rightRows.map Grid.ofRows
theorem box205_gram45_right_eq : splitChild? (encodedSigns sides) box205_gram45_run0 0 0 3 5 (-92537457388585) true = box205_gram45_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
