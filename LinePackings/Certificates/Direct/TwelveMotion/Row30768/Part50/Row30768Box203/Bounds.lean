module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 203
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box203Bounds : ScaledIntervals.Bounds := (208368151882886, 208390714783105)

def box203StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box203Bounds))).map Grid.toRows)
def box203Start : Option (Grid 12) := box203StartRows.map Grid.ofRows
theorem box203Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box203Bounds)) = box203Start := by decide +kernel

def box203_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203Start.bind (run (encodedSigns sides) 8 0x65a84097a18673947590319091703250))).map Grid.toRows)
def box203_gram0_run0 : Option (Grid 12) := box203_gram0_run0Rows.map Grid.ofRows
theorem box203_gram0_run0_eq : (box203Start.bind (run (encodedSigns sides) 8 0x65a84097a18673947590319091703250)) = box203_gram0_run0 := by decide +kernel

theorem box203_gram0_run : box203Start.bind (run (encodedSigns sides) 8 0x65a84097a18673947590319091703250) = box203_gram0_run0 :=
  box203_gram0_run0_eq

def box203_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram0_run0 0 0 3 5 (-114380582058927) false).map Grid.toRows)
def box203_gram0_left : Option (Grid 12) := box203_gram0_leftRows.map Grid.ofRows
theorem box203_gram0_left_eq : splitChild? (encodedSigns sides) box203_gram0_run0 0 0 3 5 (-114380582058927) false = box203_gram0_left := by decide +kernel

def box203_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram0_run0 0 0 3 5 (-114380582058927) true).map Grid.toRows)
def box203_gram0_right : Option (Grid 12) := box203_gram0_rightRows.map Grid.ofRows
theorem box203_gram0_right_eq : splitChild? (encodedSigns sides) box203_gram0_run0 0 0 3 5 (-114380582058927) true = box203_gram0_right := by decide +kernel

def box203_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box203_gram1_run0 : Option (Grid 12) := box203_gram1_run0Rows.map Grid.ofRows
theorem box203_gram1_run0_eq : (box203_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box203_gram1_run0 := by decide +kernel

theorem box203_gram1_run : box203_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box203_gram1_run0 :=
  box203_gram1_run0_eq

def box203_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram1_run0 0 0 1 3 (79083879940223) false).map Grid.toRows)
def box203_gram1_left : Option (Grid 12) := box203_gram1_leftRows.map Grid.ofRows
theorem box203_gram1_left_eq : splitChild? (encodedSigns sides) box203_gram1_run0 0 0 1 3 (79083879940223) false = box203_gram1_left := by decide +kernel

def box203_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram1_run0 0 0 1 3 (79083879940223) true).map Grid.toRows)
def box203_gram1_right : Option (Grid 12) := box203_gram1_rightRows.map Grid.ofRows
theorem box203_gram1_right_eq : splitChild? (encodedSigns sides) box203_gram1_run0 0 0 1 3 (79083879940223) true = box203_gram1_right := by decide +kernel

theorem box203_gram2_run : box203_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box203_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box203_gram1_left

def box203_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram1_left 0 0 1 3 (53053640038095) false).map Grid.toRows)
def box203_gram2_left : Option (Grid 12) := box203_gram2_leftRows.map Grid.ofRows
theorem box203_gram2_left_eq : splitChild? (encodedSigns sides) box203_gram1_left 0 0 1 3 (53053640038095) false = box203_gram2_left := by decide +kernel

def box203_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram1_left 0 0 1 3 (53053640038095) true).map Grid.toRows)
def box203_gram2_right : Option (Grid 12) := box203_gram2_rightRows.map Grid.ofRows
theorem box203_gram2_right_eq : splitChild? (encodedSigns sides) box203_gram1_left 0 0 1 3 (53053640038095) true = box203_gram2_right := by decide +kernel

theorem box203_gram3_run : box203_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box203_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box203_gram2_left

def box203_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram2_left 0 0 3 5 (-135066221845641) false).map Grid.toRows)
def box203_gram3_left : Option (Grid 12) := box203_gram3_leftRows.map Grid.ofRows
theorem box203_gram3_left_eq : splitChild? (encodedSigns sides) box203_gram2_left 0 0 3 5 (-135066221845641) false = box203_gram3_left := by decide +kernel

def box203_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram2_left 0 0 3 5 (-135066221845641) true).map Grid.toRows)
def box203_gram3_right : Option (Grid 12) := box203_gram3_rightRows.map Grid.ofRows
theorem box203_gram3_right_eq : splitChild? (encodedSigns sides) box203_gram2_left 0 0 3 5 (-135066221845641) true = box203_gram3_right := by decide +kernel

def box203_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box203_gram4_run0 : Option (Grid 12) := box203_gram4_run0Rows.map Grid.ofRows
theorem box203_gram4_run0_eq : (box203_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box203_gram4_run0 := by decide +kernel

theorem box203_gram4_run : box203_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box203_gram4_run0 :=
  box203_gram4_run0_eq

def box203_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram4_run0 0 0 1 3 (40038520087031) false).map Grid.toRows)
def box203_gram4_left : Option (Grid 12) := box203_gram4_leftRows.map Grid.ofRows
theorem box203_gram4_left_eq : splitChild? (encodedSigns sides) box203_gram4_run0 0 0 1 3 (40038520087031) false = box203_gram4_left := by decide +kernel

def box203_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram4_run0 0 0 1 3 (40038520087031) true).map Grid.toRows)
def box203_gram4_right : Option (Grid 12) := box203_gram4_rightRows.map Grid.ofRows
theorem box203_gram4_right_eq : splitChild? (encodedSigns sides) box203_gram4_run0 0 0 1 3 (40038520087031) true = box203_gram4_right := by decide +kernel

def box203_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box203_gram5_run0 : Option (Grid 12) := box203_gram5_run0Rows.map Grid.ofRows
theorem box203_gram5_run0_eq : (box203_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box203_gram5_run0 := by decide +kernel

theorem box203_gram5_run : box203_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box203_gram5_run0 :=
  box203_gram5_run0_eq

def box203_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram5_run0 0 0 3 5 (-143358228324670) false).map Grid.toRows)
def box203_gram5_left : Option (Grid 12) := box203_gram5_leftRows.map Grid.ofRows
theorem box203_gram5_left_eq : splitChild? (encodedSigns sides) box203_gram5_run0 0 0 3 5 (-143358228324670) false = box203_gram5_left := by decide +kernel

def box203_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram5_run0 0 0 3 5 (-143358228324670) true).map Grid.toRows)
def box203_gram5_right : Option (Grid 12) := box203_gram5_rightRows.map Grid.ofRows
theorem box203_gram5_right_eq : splitChild? (encodedSigns sides) box203_gram5_run0 0 0 3 5 (-143358228324670) true = box203_gram5_right := by decide +kernel

def box203_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram5_right.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b18681957154b89391839853915375439143))).map Grid.toRows)
def box203_gram7_run0 : Option (Grid 12) := box203_gram7_run0Rows.map Grid.ofRows
theorem box203_gram7_run0_eq : (box203_gram5_right.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b18681957154b89391839853915375439143)) = box203_gram7_run0 := by decide +kernel

def box203_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run0.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b186))).map Grid.toRows)
def box203_gram7_run8 : Option (Grid 12) := box203_gram7_run8Rows.map Grid.ofRows
theorem box203_gram7_run8_eq : (box203_gram7_run0.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b186)) = box203_gram7_run8 := by decide +kernel

def box203_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run8.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b186819580959485))).map Grid.toRows)
def box203_gram7_run16 : Option (Grid 12) := box203_gram7_run16Rows.map Grid.ofRows
theorem box203_gram7_run16_eq : (box203_gram7_run8.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b186819580959485)) = box203_gram7_run16 := by decide +kernel

def box203_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run16.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a985948563948493918390838053714386727381))).map Grid.toRows)
def box203_gram7_run24 : Option (Grid 12) := box203_gram7_run24Rows.map Grid.ofRows
theorem box203_gram7_run24_eq : (box203_gram7_run16.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a985948563948493918390838053714386727381)) = box203_gram7_run24 := by decide +kernel

def box203_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run24.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485))).map Grid.toRows)
def box203_gram7_run32 : Option (Grid 12) := box203_gram7_run32Rows.map Grid.ofRows
theorem box203_gram7_run32_eq : (box203_gram7_run24.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485)) = box203_gram7_run32 := by decide +kernel

def box203_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run32.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891))).map Grid.toRows)
def box203_gram7_run40 : Option (Grid 12) := box203_gram7_run40Rows.map Grid.ofRows
theorem box203_gram7_run40_eq : (box203_gram7_run32.bind (run (encodedSigns sides) 8 0x4097b1868195a98594856394a893849391839083714370828672b891)) = box203_gram7_run40 := by decide +kernel

def box203_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram7_run40.bind (run (encodedSigns sides) 6 0x4097b1868195a98594856394))).map Grid.toRows)
def box203_gram7_run48 : Option (Grid 12) := box203_gram7_run48Rows.map Grid.ofRows
theorem box203_gram7_run48_eq : (box203_gram7_run40.bind (run (encodedSigns sides) 6 0x4097b1868195a98594856394)) = box203_gram7_run48 := by decide +kernel

theorem box203_gram7_run : box203_gram5_right.bind (run (encodedSigns sides) 54 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b18681957154b89391839853915375439143) = box203_gram7_run48 :=
  run_from_eq (encodedSigns sides) 8 46 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b18681957154b89391839853915375439143 box203_gram7_run0_eq (run_from_eq (encodedSigns sides) 8 38 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b18681958095948591837143b8919681738163818431b186 box203_gram7_run8_eq (run_from_eq (encodedSigns sides) 8 30 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485639484939183908380537143867273818731763184316431b186819580959485 box203_gram7_run16_eq (run_from_eq (encodedSigns sides) 8 22 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a985948563948493918390838053714386727381 box203_gram7_run24_eq (run_from_eq (encodedSigns sides) 8 14 0x4097b1868195a98594856394a893849391839083714370828672b891968173816381763181958095a9859485 box203_gram7_run32_eq (run_from_eq (encodedSigns sides) 8 6 0x4097b1868195a98594856394a893849391839083714370828672b891 box203_gram7_run40_eq (box203_gram7_run48_eq))))))

def box203_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram7_run48 0 0 1 3 (33530960111499) false).map Grid.toRows)
def box203_gram7_left : Option (Grid 12) := box203_gram7_leftRows.map Grid.ofRows
theorem box203_gram7_left_eq : splitChild? (encodedSigns sides) box203_gram7_run48 0 0 1 3 (33530960111499) false = box203_gram7_left := by decide +kernel

def box203_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram7_run48 0 0 1 3 (33530960111499) true).map Grid.toRows)
def box203_gram7_right : Option (Grid 12) := box203_gram7_rightRows.map Grid.ofRows
theorem box203_gram7_right_eq : splitChild? (encodedSigns sides) box203_gram7_run48 0 0 1 3 (33530960111499) true = box203_gram7_right := by decide +kernel

def box203_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box203_gram15_run0 : Option (Grid 12) := box203_gram15_run0Rows.map Grid.ofRows
theorem box203_gram15_run0_eq : (box203_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box203_gram15_run0 := by decide +kernel

theorem box203_gram15_run : box203_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box203_gram15_run0 :=
  box203_gram15_run0_eq

def box203_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram15_run0 0 0 1 3 (40038520087031) false).map Grid.toRows)
def box203_gram15_left : Option (Grid 12) := box203_gram15_leftRows.map Grid.ofRows
theorem box203_gram15_left_eq : splitChild? (encodedSigns sides) box203_gram15_run0 0 0 1 3 (40038520087031) false = box203_gram15_left := by decide +kernel

def box203_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram15_run0 0 0 1 3 (40038520087031) true).map Grid.toRows)
def box203_gram15_right : Option (Grid 12) := box203_gram15_rightRows.map Grid.ofRows
theorem box203_gram15_right_eq : splitChild? (encodedSigns sides) box203_gram15_run0 0 0 1 3 (40038520087031) true = box203_gram15_right := by decide +kernel

theorem box203_gram38_run : box203_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box203_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box203_gram0_right

def box203_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram0_right 0 0 1 3 (112998842922294) false).map Grid.toRows)
def box203_gram38_left : Option (Grid 12) := box203_gram38_leftRows.map Grid.ofRows
theorem box203_gram38_left_eq : splitChild? (encodedSigns sides) box203_gram0_right 0 0 1 3 (112998842922294) false = box203_gram38_left := by decide +kernel

def box203_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram0_right 0 0 1 3 (112998842922294) true).map Grid.toRows)
def box203_gram38_right : Option (Grid 12) := box203_gram38_rightRows.map Grid.ofRows
theorem box203_gram38_right_eq : splitChild? (encodedSigns sides) box203_gram0_right 0 0 1 3 (112998842922294) true = box203_gram38_right := by decide +kernel

theorem box203_gram39_run : box203_gram38_left.bind (run (encodedSigns sides) 0 0x0) = box203_gram38_left :=
  run_from_zero (encodedSigns sides) 0 box203_gram38_left

def box203_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram38_left 0 0 3 5 (-70701991097448) false).map Grid.toRows)
def box203_gram39_left : Option (Grid 12) := box203_gram39_leftRows.map Grid.ofRows
theorem box203_gram39_left_eq : splitChild? (encodedSigns sides) box203_gram38_left 0 0 3 5 (-70701991097448) false = box203_gram39_left := by decide +kernel

def box203_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram38_left 0 0 3 5 (-70701991097448) true).map Grid.toRows)
def box203_gram39_right : Option (Grid 12) := box203_gram39_rightRows.map Grid.ofRows
theorem box203_gram39_right_eq : splitChild? (encodedSigns sides) box203_gram38_left 0 0 3 5 (-70701991097448) true = box203_gram39_right := by decide +kernel

theorem box203_gram40_run : box203_gram39_left.bind (run (encodedSigns sides) 0 0x0) = box203_gram39_left :=
  run_from_zero (encodedSigns sides) 0 box203_gram39_left

def box203_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram39_left 0 0 1 3 (70011121529131) false).map Grid.toRows)
def box203_gram40_left : Option (Grid 12) := box203_gram40_leftRows.map Grid.ofRows
theorem box203_gram40_left_eq : splitChild? (encodedSigns sides) box203_gram39_left 0 0 1 3 (70011121529131) false = box203_gram40_left := by decide +kernel

def box203_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram39_left 0 0 1 3 (70011121529131) true).map Grid.toRows)
def box203_gram40_right : Option (Grid 12) := box203_gram40_rightRows.map Grid.ofRows
theorem box203_gram40_right_eq : splitChild? (encodedSigns sides) box203_gram39_left 0 0 1 3 (70011121529131) true = box203_gram40_right := by decide +kernel

def box203_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram40_left.bind (run (encodedSigns sides) 1 0x6310))).map Grid.toRows)
def box203_gram41_run0 : Option (Grid 12) := box203_gram41_run0Rows.map Grid.ofRows
theorem box203_gram41_run0_eq : (box203_gram40_left.bind (run (encodedSigns sides) 1 0x6310)) = box203_gram41_run0 := by decide +kernel

theorem box203_gram41_run : box203_gram40_left.bind (run (encodedSigns sides) 1 0x6310) = box203_gram41_run0 :=
  box203_gram41_run0_eq

def box203_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram41_run0 0 0 3 5 (-92541286578188) false).map Grid.toRows)
def box203_gram41_left : Option (Grid 12) := box203_gram41_leftRows.map Grid.ofRows
theorem box203_gram41_left_eq : splitChild? (encodedSigns sides) box203_gram41_run0 0 0 3 5 (-92541286578188) false = box203_gram41_left := by decide +kernel

def box203_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram41_run0 0 0 3 5 (-92541286578188) true).map Grid.toRows)
def box203_gram41_right : Option (Grid 12) := box203_gram41_rightRows.map Grid.ofRows
theorem box203_gram41_right_eq : splitChild? (encodedSigns sides) box203_gram41_run0 0 0 3 5 (-92541286578188) true = box203_gram41_right := by decide +kernel

def box203_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box203_gram40_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box203_gram56_run0 : Option (Grid 12) := box203_gram56_run0Rows.map Grid.ofRows
theorem box203_gram56_run0_eq : (box203_gram40_right.bind (run (encodedSigns sides) 2 0x63813281)) = box203_gram56_run0 := by decide +kernel

theorem box203_gram56_run : box203_gram40_right.bind (run (encodedSigns sides) 2 0x63813281) = box203_gram56_run0 :=
  box203_gram56_run0_eq

def box203_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram56_run0 0 0 3 5 (-92541286578188) false).map Grid.toRows)
def box203_gram56_left : Option (Grid 12) := box203_gram56_leftRows.map Grid.ofRows
theorem box203_gram56_left_eq : splitChild? (encodedSigns sides) box203_gram56_run0 0 0 3 5 (-92541286578188) false = box203_gram56_left := by decide +kernel

def box203_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box203_gram56_run0 0 0 3 5 (-92541286578188) true).map Grid.toRows)
def box203_gram56_right : Option (Grid 12) := box203_gram56_rightRows.map Grid.ofRows
theorem box203_gram56_right_eq : splitChild? (encodedSigns sides) box203_gram56_run0 0 0 3 5 (-92541286578188) true = box203_gram56_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
