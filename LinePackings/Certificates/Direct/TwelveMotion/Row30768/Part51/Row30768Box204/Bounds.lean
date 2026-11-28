module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 204
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box204Bounds : ScaledIntervals.Bounds := (208390714783105, 208413277683323)

def box204StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box204Bounds))).map Grid.toRows)
def box204Start : Option (Grid 12) := box204StartRows.map Grid.ofRows
theorem box204Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box204Bounds)) = box204Start := by decide +kernel

def box204_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box204_gram0_run0 : Option (Grid 12) := box204_gram0_run0Rows.map Grid.ofRows
theorem box204_gram0_run0_eq : (box204Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box204_gram0_run0 := by decide +kernel

theorem box204_gram0_run : box204Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box204_gram0_run0 :=
  box204_gram0_run0_eq

def box204_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram0_run0 0 0 3 5 (-114355769328096) false).map Grid.toRows)
def box204_gram0_left : Option (Grid 12) := box204_gram0_leftRows.map Grid.ofRows
theorem box204_gram0_left_eq : splitChild? (encodedSigns sides) box204_gram0_run0 0 0 3 5 (-114355769328096) false = box204_gram0_left := by decide +kernel

def box204_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram0_run0 0 0 3 5 (-114355769328096) true).map Grid.toRows)
def box204_gram0_right : Option (Grid 12) := box204_gram0_rightRows.map Grid.ofRows
theorem box204_gram0_right_eq : splitChild? (encodedSigns sides) box204_gram0_run0 0 0 3 5 (-114355769328096) true = box204_gram0_right := by decide +kernel

def box204_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box204_gram1_run0 : Option (Grid 12) := box204_gram1_run0Rows.map Grid.ofRows
theorem box204_gram1_run0_eq : (box204_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box204_gram1_run0 := by decide +kernel

theorem box204_gram1_run : box204_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box204_gram1_run0 :=
  box204_gram1_run0_eq

def box204_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram1_run0 0 0 1 3 (79116954461650) false).map Grid.toRows)
def box204_gram1_left : Option (Grid 12) := box204_gram1_leftRows.map Grid.ofRows
theorem box204_gram1_left_eq : splitChild? (encodedSigns sides) box204_gram1_run0 0 0 1 3 (79116954461650) false = box204_gram1_left := by decide +kernel

def box204_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram1_run0 0 0 1 3 (79116954461650) true).map Grid.toRows)
def box204_gram1_right : Option (Grid 12) := box204_gram1_rightRows.map Grid.ofRows
theorem box204_gram1_right_eq : splitChild? (encodedSigns sides) box204_gram1_run0 0 0 1 3 (79116954461650) true = box204_gram1_right := by decide +kernel

theorem box204_gram2_run : box204_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box204_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box204_gram1_left

def box204_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram1_left 0 0 1 3 (53103584491284) false).map Grid.toRows)
def box204_gram2_left : Option (Grid 12) := box204_gram2_leftRows.map Grid.ofRows
theorem box204_gram2_left_eq : splitChild? (encodedSigns sides) box204_gram1_left 0 0 1 3 (53103584491284) false = box204_gram2_left := by decide +kernel

def box204_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram1_left 0 0 1 3 (53103584491284) true).map Grid.toRows)
def box204_gram2_right : Option (Grid 12) := box204_gram2_rightRows.map Grid.ofRows
theorem box204_gram2_right_eq : splitChild? (encodedSigns sides) box204_gram1_left 0 0 1 3 (53103584491284) true = box204_gram2_right := by decide +kernel

theorem box204_gram3_run : box204_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box204_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box204_gram2_left

def box204_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram2_left 0 0 3 5 (-135008399481543) false).map Grid.toRows)
def box204_gram3_left : Option (Grid 12) := box204_gram3_leftRows.map Grid.ofRows
theorem box204_gram3_left_eq : splitChild? (encodedSigns sides) box204_gram2_left 0 0 3 5 (-135008399481543) false = box204_gram3_left := by decide +kernel

def box204_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram2_left 0 0 3 5 (-135008399481543) true).map Grid.toRows)
def box204_gram3_right : Option (Grid 12) := box204_gram3_rightRows.map Grid.ofRows
theorem box204_gram3_right_eq : splitChild? (encodedSigns sides) box204_gram2_left 0 0 3 5 (-135008399481543) true = box204_gram3_right := by decide +kernel

def box204_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053))).map Grid.toRows)
def box204_gram4_run0 : Option (Grid 12) := box204_gram4_run0Rows.map Grid.ofRows
theorem box204_gram4_run0_eq : (box204_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053)) = box204_gram4_run0 := by decide +kernel

theorem box204_gram4_run : box204_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a0534053) = box204_gram4_run0 :=
  box204_gram4_run0_eq

def box204_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram4_run0 0 0 1 3 (40096899506101) false).map Grid.toRows)
def box204_gram4_left : Option (Grid 12) := box204_gram4_leftRows.map Grid.ofRows
theorem box204_gram4_left_eq : splitChild? (encodedSigns sides) box204_gram4_run0 0 0 1 3 (40096899506101) false = box204_gram4_left := by decide +kernel

def box204_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram4_run0 0 0 1 3 (40096899506101) true).map Grid.toRows)
def box204_gram4_right : Option (Grid 12) := box204_gram4_rightRows.map Grid.ofRows
theorem box204_gram4_right_eq : splitChild? (encodedSigns sides) box204_gram4_run0 0 0 1 3 (40096899506101) true = box204_gram4_right := by decide +kernel

def box204_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box204_gram5_run0 : Option (Grid 12) := box204_gram5_run0Rows.map Grid.ofRows
theorem box204_gram5_run0_eq : (box204_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box204_gram5_run0 := by decide +kernel

theorem box204_gram5_run : box204_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box204_gram5_run0 :=
  box204_gram5_run0_eq

def box204_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram5_run0 0 0 3 5 (-143284880450557) false).map Grid.toRows)
def box204_gram5_left : Option (Grid 12) := box204_gram5_leftRows.map Grid.ofRows
theorem box204_gram5_left_eq : splitChild? (encodedSigns sides) box204_gram5_run0 0 0 3 5 (-143284880450557) false = box204_gram5_left := by decide +kernel

def box204_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram5_run0 0 0 3 5 (-143284880450557) true).map Grid.toRows)
def box204_gram5_right : Option (Grid 12) := box204_gram5_rightRows.map Grid.ofRows
theorem box204_gram5_right_eq : splitChild? (encodedSigns sides) box204_gram5_run0 0 0 3 5 (-143284880450557) true = box204_gram5_right := by decide +kernel

def box204_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram5_right.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b1868195a9857154b8939853915375439143))).map Grid.toRows)
def box204_gram9_run0 : Option (Grid 12) := box204_gram9_run0Rows.map Grid.ofRows
theorem box204_gram9_run0_eq : (box204_gram5_right.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b1868195a9857154b8939853915375439143)) = box204_gram9_run0 := by decide +kernel

def box204_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run0.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b186))).map Grid.toRows)
def box204_gram9_run8 : Option (Grid 12) := box204_gram9_run8Rows.map Grid.ofRows
theorem box204_gram9_run8_eq : (box204_gram9_run0.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b186)) = box204_gram9_run8 := by decide +kernel

def box204_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run8.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485))).map Grid.toRows)
def box204_gram9_run16 : Option (Grid 12) := box204_gram9_run16Rows.map Grid.ofRows
theorem box204_gram9_run16_eq : (box204_gram9_run8.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485)) = box204_gram9_run16 := by decide +kernel

def box204_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run16.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681))).map Grid.toRows)
def box204_gram9_run24 : Option (Grid 12) := box204_gram9_run24Rows.map Grid.ofRows
theorem box204_gram9_run24_eq : (box204_gram9_run16.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681)) = box204_gram9_run24 := by decide +kernel

def box204_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run24.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195))).map Grid.toRows)
def box204_gram9_run32 : Option (Grid 12) := box204_gram9_run32Rows.map Grid.ofRows
theorem box204_gram9_run32_eq : (box204_gram9_run24.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195)) = box204_gram9_run32 := by decide +kernel

def box204_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run32.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381))).map Grid.toRows)
def box204_gram9_run40 : Option (Grid 12) := box204_gram9_run40Rows.map Grid.ofRows
theorem box204_gram9_run40_eq : (box204_gram9_run32.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381)) = box204_gram9_run40 := by decide +kernel

def box204_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run40.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a8938493))).map Grid.toRows)
def box204_gram9_run48 : Option (Grid 12) := box204_gram9_run48Rows.map Grid.ofRows
theorem box204_gram9_run48_eq : (box204_gram9_run40.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a8938493)) = box204_gram9_run48 := by decide +kernel

def box204_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run48.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431))).map Grid.toRows)
def box204_gram9_run56 : Option (Grid 12) := box204_gram9_run56Rows.map Grid.ofRows
theorem box204_gram9_run56_eq : (box204_gram9_run48.bind (run (encodedSigns sides) 8 0x75904097b18681959485639491839083714370828672b891968173816381763184316431)) = box204_gram9_run56 := by decide +kernel

def box204_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run56.bind (run (encodedSigns sides) 8 0x75904097b1868195948563949183908371437082))).map Grid.toRows)
def box204_gram9_run64 : Option (Grid 12) := box204_gram9_run64Rows.map Grid.ofRows
theorem box204_gram9_run64_eq : (box204_gram9_run56.bind (run (encodedSigns sides) 8 0x75904097b1868195948563949183908371437082)) = box204_gram9_run64 := by decide +kernel

def box204_gram9_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram9_run64.bind (run (encodedSigns sides) 2 0x75904097))).map Grid.toRows)
def box204_gram9_run72 : Option (Grid 12) := box204_gram9_run72Rows.map Grid.ofRows
theorem box204_gram9_run72_eq : (box204_gram9_run64.bind (run (encodedSigns sides) 2 0x75904097)) = box204_gram9_run72 := by decide +kernel

theorem box204_gram9_run : box204_gram5_right.bind (run (encodedSigns sides) 74 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b1868195a9857154b8939853915375439143) = box204_gram9_run72 :=
  run_from_eq (encodedSigns sides) 8 66 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b1868195a9857154b8939853915375439143 box204_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 58 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485a893849391837381638187318431b186 box204_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 50 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681738176318431643181958095a9859485 box204_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 42 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195948563949183908371438672b8919681 box204_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 34 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381504187317631843164314097b1868195 box204_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 26 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a89384939183805371438672b891968173816381 box204_gram9_run40_eq (run_from_eq (encodedSigns sides) 8 18 0x75904097b18681959485639491839083714370828672b891968173816381763184316431b18681958095a98594856394a8938493 box204_gram9_run48_eq (run_from_eq (encodedSigns sides) 8 10 0x75904097b18681959485639491839083714370828672b891968173816381763184316431 box204_gram9_run56_eq (run_from_eq (encodedSigns sides) 8 2 0x75904097b1868195948563949183908371437082 box204_gram9_run64_eq (box204_gram9_run72_eq)))))))))

def box204_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram9_run72 0 0 1 3 (33593557013509) false).map Grid.toRows)
def box204_gram9_left : Option (Grid 12) := box204_gram9_leftRows.map Grid.ofRows
theorem box204_gram9_left_eq : splitChild? (encodedSigns sides) box204_gram9_run72 0 0 1 3 (33593557013509) false = box204_gram9_left := by decide +kernel

def box204_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram9_run72 0 0 1 3 (33593557013509) true).map Grid.toRows)
def box204_gram9_right : Option (Grid 12) := box204_gram9_rightRows.map Grid.ofRows
theorem box204_gram9_right_eq : splitChild? (encodedSigns sides) box204_gram9_run72 0 0 1 3 (33593557013509) true = box204_gram9_right := by decide +kernel

def box204_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box204_gram17_run0 : Option (Grid 12) := box204_gram17_run0Rows.map Grid.ofRows
theorem box204_gram17_run0_eq : (box204_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box204_gram17_run0 := by decide +kernel

theorem box204_gram17_run : box204_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box204_gram17_run0 :=
  box204_gram17_run0_eq

def box204_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram17_run0 0 0 1 3 (40096899506101) false).map Grid.toRows)
def box204_gram17_left : Option (Grid 12) := box204_gram17_leftRows.map Grid.ofRows
theorem box204_gram17_left_eq : splitChild? (encodedSigns sides) box204_gram17_run0 0 0 1 3 (40096899506101) false = box204_gram17_left := by decide +kernel

def box204_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram17_run0 0 0 1 3 (40096899506101) true).map Grid.toRows)
def box204_gram17_right : Option (Grid 12) := box204_gram17_rightRows.map Grid.ofRows
theorem box204_gram17_right_eq : splitChild? (encodedSigns sides) box204_gram17_run0 0 0 1 3 (40096899506101) true = box204_gram17_right := by decide +kernel

theorem box204_gram40_run : box204_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box204_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box204_gram0_right

def box204_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram0_right 0 0 1 3 (113004149676122) false).map Grid.toRows)
def box204_gram40_left : Option (Grid 12) := box204_gram40_leftRows.map Grid.ofRows
theorem box204_gram40_left_eq : splitChild? (encodedSigns sides) box204_gram0_right 0 0 1 3 (113004149676122) false = box204_gram40_left := by decide +kernel

def box204_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram0_right 0 0 1 3 (113004149676122) true).map Grid.toRows)
def box204_gram40_right : Option (Grid 12) := box204_gram40_rightRows.map Grid.ofRows
theorem box204_gram40_right_eq : splitChild? (encodedSigns sides) box204_gram0_right 0 0 1 3 (113004149676122) true = box204_gram40_right := by decide +kernel

theorem box204_gram41_run : box204_gram40_left.bind (run (encodedSigns sides) 0 0x0) = box204_gram40_left :=
  run_from_zero (encodedSigns sides) 0 box204_gram40_left

def box204_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram40_left 0 0 3 5 (-70722991924507) false).map Grid.toRows)
def box204_gram41_left : Option (Grid 12) := box204_gram41_leftRows.map Grid.ofRows
theorem box204_gram41_left_eq : splitChild? (encodedSigns sides) box204_gram40_left 0 0 3 5 (-70722991924507) false = box204_gram41_left := by decide +kernel

def box204_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram40_left 0 0 3 5 (-70722991924507) true).map Grid.toRows)
def box204_gram41_right : Option (Grid 12) := box204_gram41_rightRows.map Grid.ofRows
theorem box204_gram41_right_eq : splitChild? (encodedSigns sides) box204_gram40_left 0 0 3 5 (-70722991924507) true = box204_gram41_right := by decide +kernel

theorem box204_gram42_run : box204_gram41_left.bind (run (encodedSigns sides) 0 0x0) = box204_gram41_left :=
  run_from_zero (encodedSigns sides) 0 box204_gram41_left

def box204_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram41_left 0 0 1 3 (70047182098520) false).map Grid.toRows)
def box204_gram42_left : Option (Grid 12) := box204_gram42_leftRows.map Grid.ofRows
theorem box204_gram42_left_eq : splitChild? (encodedSigns sides) box204_gram41_left 0 0 1 3 (70047182098520) false = box204_gram42_left := by decide +kernel

def box204_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram41_left 0 0 1 3 (70047182098520) true).map Grid.toRows)
def box204_gram42_right : Option (Grid 12) := box204_gram42_rightRows.map Grid.ofRows
theorem box204_gram42_right_eq : splitChild? (encodedSigns sides) box204_gram41_left 0 0 1 3 (70047182098520) true = box204_gram42_right := by decide +kernel

def box204_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box204_gram42_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box204_gram43_run0 : Option (Grid 12) := box204_gram43_run0Rows.map Grid.ofRows
theorem box204_gram43_run0_eq : (box204_gram42_left.bind (run (encodedSigns sides) 2 0x73106310)) = box204_gram43_run0 := by decide +kernel

theorem box204_gram43_run : box204_gram42_left.bind (run (encodedSigns sides) 2 0x73106310) = box204_gram43_run0 :=
  box204_gram43_run0_eq

def box204_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram43_run0 0 0 3 5 (-92539380626302) false).map Grid.toRows)
def box204_gram43_left : Option (Grid 12) := box204_gram43_leftRows.map Grid.ofRows
theorem box204_gram43_left_eq : splitChild? (encodedSigns sides) box204_gram43_run0 0 0 3 5 (-92539380626302) false = box204_gram43_left := by decide +kernel

def box204_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box204_gram43_run0 0 0 3 5 (-92539380626302) true).map Grid.toRows)
def box204_gram43_right : Option (Grid 12) := box204_gram43_rightRows.map Grid.ofRows
theorem box204_gram43_right_eq : splitChild? (encodedSigns sides) box204_gram43_run0 0 0 3 5 (-92539380626302) true = box204_gram43_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
