module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 252
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box252Bounds : ScaledIntervals.Bounds := (209473733993598, 209496296893816)

def box252StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box252Bounds))).map Grid.toRows)
def box252Start : Option (Grid 12) := box252StartRows.map Grid.ofRows
theorem box252Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box252Bounds)) = box252Start := by decide +kernel

def box252_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252Start.bind (run (encodedSigns sides) 7 0x65a84097a1867394759031909170))).map Grid.toRows)
def box252_gram0_run0 : Option (Grid 12) := box252_gram0_run0Rows.map Grid.ofRows
theorem box252_gram0_run0_eq : (box252Start.bind (run (encodedSigns sides) 7 0x65a84097a1867394759031909170)) = box252_gram0_run0 := by decide +kernel

theorem box252_gram0_run : box252Start.bind (run (encodedSigns sides) 7 0x65a84097a1867394759031909170) = box252_gram0_run0 :=
  box252_gram0_run0_eq

def box252_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram0_run0 0 0 1 3 (113232264129302) false).map Grid.toRows)
def box252_gram0_left : Option (Grid 12) := box252_gram0_leftRows.map Grid.ofRows
theorem box252_gram0_left_eq : splitChild? (encodedSigns sides) box252_gram0_run0 0 0 1 3 (113232264129302) false = box252_gram0_left := by decide +kernel

def box252_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram0_run0 0 0 1 3 (113232264129302) true).map Grid.toRows)
def box252_gram0_right : Option (Grid 12) := box252_gram0_rightRows.map Grid.ofRows
theorem box252_gram0_right_eq : splitChild? (encodedSigns sides) box252_gram0_run0 0 0 1 3 (113232264129302) true = box252_gram0_right := by decide +kernel

theorem box252_gram1_run : box252_gram0_left.bind (run (encodedSigns sides) 0 0x0) = box252_gram0_left :=
  run_from_zero (encodedSigns sides) 0 box252_gram0_left

def box252_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram0_left 0 0 3 5 (-99958242906026) false).map Grid.toRows)
def box252_gram1_left : Option (Grid 12) := box252_gram1_leftRows.map Grid.ofRows
theorem box252_gram1_left_eq : splitChild? (encodedSigns sides) box252_gram0_left 0 0 3 5 (-99958242906026) false = box252_gram1_left := by decide +kernel

def box252_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram0_left 0 0 3 5 (-99958242906026) true).map Grid.toRows)
def box252_gram1_right : Option (Grid 12) := box252_gram1_rightRows.map Grid.ofRows
theorem box252_gram1_right_eq : splitChild? (encodedSigns sides) box252_gram0_left 0 0 3 5 (-99958242906026) true = box252_gram1_right := by decide +kernel

def box252_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250))).map Grid.toRows)
def box252_gram2_run0 : Option (Grid 12) := box252_gram2_run0Rows.map Grid.ofRows
theorem box252_gram2_run0_eq : (box252_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250)) = box252_gram2_run0 := by decide +kernel

theorem box252_gram2_run : box252_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250) = box252_gram2_run0 :=
  box252_gram2_run0_eq

def box252_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram2_run0 0 0 1 3 (71769038464827) false).map Grid.toRows)
def box252_gram2_left : Option (Grid 12) := box252_gram2_leftRows.map Grid.ofRows
theorem box252_gram2_left_eq : splitChild? (encodedSigns sides) box252_gram2_run0 0 0 1 3 (71769038464827) false = box252_gram2_left := by decide +kernel

def box252_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram2_run0 0 0 1 3 (71769038464827) true).map Grid.toRows)
def box252_gram2_right : Option (Grid 12) := box252_gram2_rightRows.map Grid.ofRows
theorem box252_gram2_right_eq : splitChild? (encodedSigns sides) box252_gram2_run0 0 0 1 3 (71769038464827) true = box252_gram2_right := by decide +kernel

theorem box252_gram3_run : box252_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box252_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box252_gram2_left

def box252_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram2_left 0 0 3 5 (-128196329023386) false).map Grid.toRows)
def box252_gram3_left : Option (Grid 12) := box252_gram3_leftRows.map Grid.ofRows
theorem box252_gram3_left_eq : splitChild? (encodedSigns sides) box252_gram2_left 0 0 3 5 (-128196329023386) false = box252_gram3_left := by decide +kernel

def box252_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram2_left 0 0 3 5 (-128196329023386) true).map Grid.toRows)
def box252_gram3_right : Option (Grid 12) := box252_gram3_rightRows.map Grid.ofRows
theorem box252_gram3_right_eq : splitChild? (encodedSigns sides) box252_gram2_left 0 0 3 5 (-128196329023386) true = box252_gram3_right := by decide +kernel

def box252_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram3_left.bind (run (encodedSigns sides) 3 0xa05340533250))).map Grid.toRows)
def box252_gram4_run0 : Option (Grid 12) := box252_gram4_run0Rows.map Grid.ofRows
theorem box252_gram4_run0_eq : (box252_gram3_left.bind (run (encodedSigns sides) 3 0xa05340533250)) = box252_gram4_run0 := by decide +kernel

theorem box252_gram4_run : box252_gram3_left.bind (run (encodedSigns sides) 3 0xa05340533250) = box252_gram4_run0 :=
  box252_gram4_run0_eq

def box252_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram4_run0 0 0 1 3 (51037425632589) false).map Grid.toRows)
def box252_gram4_left : Option (Grid 12) := box252_gram4_leftRows.map Grid.ofRows
theorem box252_gram4_left_eq : splitChild? (encodedSigns sides) box252_gram4_run0 0 0 1 3 (51037425632589) false = box252_gram4_left := by decide +kernel

def box252_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram4_run0 0 0 1 3 (51037425632589) true).map Grid.toRows)
def box252_gram4_right : Option (Grid 12) := box252_gram4_rightRows.map Grid.ofRows
theorem box252_gram4_right_eq : splitChild? (encodedSigns sides) box252_gram4_run0 0 0 1 3 (51037425632589) true = box252_gram4_right := by decide +kernel

theorem box252_gram5_run : box252_gram4_left.bind (run (encodedSigns sides) 0 0x0) = box252_gram4_left :=
  run_from_zero (encodedSigns sides) 0 box252_gram4_left

def box252_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram4_left 0 0 3 5 (-139021307614329) false).map Grid.toRows)
def box252_gram5_left : Option (Grid 12) := box252_gram5_leftRows.map Grid.ofRows
theorem box252_gram5_left_eq : splitChild? (encodedSigns sides) box252_gram4_left 0 0 3 5 (-139021307614329) false = box252_gram5_left := by decide +kernel

def box252_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram4_left 0 0 3 5 (-139021307614329) true).map Grid.toRows)
def box252_gram5_right : Option (Grid 12) := box252_gram5_rightRows.map Grid.ofRows
theorem box252_gram5_right_eq : splitChild? (encodedSigns sides) box252_gram4_left 0 0 3 5 (-139021307614329) true = box252_gram5_right := by decide +kernel

def box252_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram5_right.bind (run (encodedSigns sides) 2 0xb8939853))).map Grid.toRows)
def box252_gram15_run0 : Option (Grid 12) := box252_gram15_run0Rows.map Grid.ofRows
theorem box252_gram15_run0_eq : (box252_gram5_right.bind (run (encodedSigns sides) 2 0xb8939853)) = box252_gram15_run0 := by decide +kernel

theorem box252_gram15_run : box252_gram5_right.bind (run (encodedSigns sides) 2 0xb8939853) = box252_gram15_run0 :=
  box252_gram15_run0_eq

def box252_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram15_run0 0 0 1 3 (40671619216470) false).map Grid.toRows)
def box252_gram15_left : Option (Grid 12) := box252_gram15_leftRows.map Grid.ofRows
theorem box252_gram15_left_eq : splitChild? (encodedSigns sides) box252_gram15_run0 0 0 1 3 (40671619216470) false = box252_gram15_left := by decide +kernel

def box252_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram15_run0 0 0 1 3 (40671619216470) true).map Grid.toRows)
def box252_gram15_right : Option (Grid 12) := box252_gram15_rightRows.map Grid.ofRows
theorem box252_gram15_right_eq : splitChild? (encodedSigns sides) box252_gram15_run0 0 0 1 3 (40671619216470) true = box252_gram15_right := by decide +kernel

def box252_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram15_left.bind (run (encodedSigns sides) 2 0x40317310))).map Grid.toRows)
def box252_gram16_run0 : Option (Grid 12) := box252_gram16_run0Rows.map Grid.ofRows
theorem box252_gram16_run0_eq : (box252_gram15_left.bind (run (encodedSigns sides) 2 0x40317310)) = box252_gram16_run0 := by decide +kernel

theorem box252_gram16_run : box252_gram15_left.bind (run (encodedSigns sides) 2 0x40317310) = box252_gram16_run0 :=
  box252_gram16_run0_eq

def box252_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram16_run0 0 0 3 5 (-133608818318858) false).map Grid.toRows)
def box252_gram16_left : Option (Grid 12) := box252_gram16_leftRows.map Grid.ofRows
theorem box252_gram16_left_eq : splitChild? (encodedSigns sides) box252_gram16_run0 0 0 3 5 (-133608818318858) false = box252_gram16_left := by decide +kernel

def box252_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram16_run0 0 0 3 5 (-133608818318858) true).map Grid.toRows)
def box252_gram16_right : Option (Grid 12) := box252_gram16_rightRows.map Grid.ofRows
theorem box252_gram16_right_eq : splitChild? (encodedSigns sides) box252_gram16_run0 0 0 3 5 (-133608818318858) true = box252_gram16_right := by decide +kernel

def box252_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram16_left.bind (run (encodedSigns sides) 4 0x80538095a0535041))).map Grid.toRows)
def box252_gram17_run0 : Option (Grid 12) := box252_gram17_run0Rows.map Grid.ofRows
theorem box252_gram17_run0_eq : (box252_gram16_left.bind (run (encodedSigns sides) 4 0x80538095a0535041)) = box252_gram17_run0 := by decide +kernel

theorem box252_gram17_run : box252_gram16_left.bind (run (encodedSigns sides) 4 0x80538095a0535041) = box252_gram17_run0 :=
  box252_gram17_run0_eq

def box252_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram17_run0 0 0 1 3 (35488716008411) false).map Grid.toRows)
def box252_gram17_left : Option (Grid 12) := box252_gram17_leftRows.map Grid.ofRows
theorem box252_gram17_left_eq : splitChild? (encodedSigns sides) box252_gram17_run0 0 0 1 3 (35488716008411) false = box252_gram17_left := by decide +kernel

def box252_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram17_run0 0 0 1 3 (35488716008411) true).map Grid.toRows)
def box252_gram17_right : Option (Grid 12) := box252_gram17_rightRows.map Grid.ofRows
theorem box252_gram17_right_eq : splitChild? (encodedSigns sides) box252_gram17_run0 0 0 1 3 (35488716008411) true = box252_gram17_right := by decide +kernel

def box252_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram17_right.bind (run (encodedSigns sides) 7 0x608180318195918381959183a153))).map Grid.toRows)
def box252_gram23_run0 : Option (Grid 12) := box252_gram23_run0Rows.map Grid.ofRows
theorem box252_gram23_run0_eq : (box252_gram17_right.bind (run (encodedSigns sides) 7 0x608180318195918381959183a153)) = box252_gram23_run0 := by decide +kernel

theorem box252_gram23_run : box252_gram17_right.bind (run (encodedSigns sides) 7 0x608180318195918381959183a153) = box252_gram23_run0 :=
  box252_gram23_run0_eq

def box252_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram23_run0 0 0 3 5 (-136315062966594) false).map Grid.toRows)
def box252_gram23_left : Option (Grid 12) := box252_gram23_leftRows.map Grid.ofRows
theorem box252_gram23_left_eq : splitChild? (encodedSigns sides) box252_gram23_run0 0 0 3 5 (-136315062966594) false = box252_gram23_left := by decide +kernel

def box252_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram23_run0 0 0 3 5 (-136315062966594) true).map Grid.toRows)
def box252_gram23_right : Option (Grid 12) := box252_gram23_rightRows.map Grid.ofRows
theorem box252_gram23_right_eq : splitChild? (encodedSigns sides) box252_gram23_run0 0 0 3 5 (-136315062966594) true = box252_gram23_right := by decide +kernel

def box252_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram23_left.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485a8938493918390837643714370828672b89173816381b071a541763184316431803181958095a985918390839853a1539153a053714373816381435187315031))).map Grid.toRows)
def box252_gram24_run0 : Option (Grid 12) := box252_gram24_run0Rows.map Grid.ofRows
theorem box252_gram24_run0_eq : (box252_gram23_left.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485a8938493918390837643714370828672b89173816381b071a541763184316431803181958095a985918390839853a1539153a053714373816381435187315031)) = box252_gram24_run0 := by decide +kernel

def box252_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram24_run0.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485))).map Grid.toRows)
def box252_gram24_run32 : Option (Grid 12) := box252_gram24_run32Rows.map Grid.ofRows
theorem box252_gram24_run32_eq : (box252_gram24_run0.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485)) = box252_gram24_run32 := by decide +kernel

def box252_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram24_run32.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a58195))).map Grid.toRows)
def box252_gram24_run64 : Option (Grid 12) := box252_gram24_run64Rows.map Grid.ofRows
theorem box252_gram24_run64_eq : (box252_gram24_run32.bind (run (encodedSigns sides) 32 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a58195)) = box252_gram24_run64 := by decide +kernel

def box252_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram24_run64.bind (run (encodedSigns sides) 21 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b871))).map Grid.toRows)
def box252_gram24_run96 : Option (Grid 12) := box252_gram24_run96Rows.map Grid.ofRows
theorem box252_gram24_run96_eq : (box252_gram24_run64.bind (run (encodedSigns sides) 21 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b871)) = box252_gram24_run96 := by decide +kernel

theorem box252_gram24_run : box252_gram23_left.bind (run (encodedSigns sides) 117 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485a8938493918390837643714370828672b89173816381b071a541763184316431803181958095a985918390839853a1539153a053714373816381435187315031) = box252_gram24_run96 :=
  run_from_eq (encodedSigns sides) 32 85 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485a8938493918390837643714370828672b89173816381b071a541763184316431803181958095a985918390839853a1539153a053714373816381435187315031 box252_gram24_run0_eq (run_from_eq (encodedSigns sides) 32 53 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a581958095a98594856394a8938493918390837643714370828672b8919681738163818451a54176316431803197b08790b590b186a186b8a5b0a581958095a9859485 box252_gram24_run32_eq (run_from_eq (encodedSigns sides) 32 21 0xb186a186b0a581958095948573946394a8938493918390837643714370828672b891968173816381b8718451a5417631803197b08790b590b186a186b0a58195918390837643714370828672b89173816381b871a54176316431803197b08790b590b186a186b0a58195 box252_gram24_run64_eq (box252_gram24_run96_eq)))

def box252_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram24_run96 0 0 1 3 (38080167612440) false).map Grid.toRows)
def box252_gram24_left : Option (Grid 12) := box252_gram24_leftRows.map Grid.ofRows
theorem box252_gram24_left_eq : splitChild? (encodedSigns sides) box252_gram24_run96 0 0 1 3 (38080167612440) false = box252_gram24_left := by decide +kernel

def box252_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram24_run96 0 0 1 3 (38080167612440) true).map Grid.toRows)
def box252_gram24_right : Option (Grid 12) := box252_gram24_rightRows.map Grid.ofRows
theorem box252_gram24_right_eq : splitChild? (encodedSigns sides) box252_gram24_run96 0 0 1 3 (38080167612440) true = box252_gram24_right := by decide +kernel

def box252_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram23_right.bind (run (encodedSigns sides) 32 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a5417631b031b186a186819580957154918390838672b89173816381763180317590b186b8a581958095a89391839083a95398539153805373816381a54187315031))).map Grid.toRows)
def box252_gram29_run0 : Option (Grid 12) := box252_gram29_run0Rows.map Grid.ofRows
theorem box252_gram29_run0_eq : (box252_gram23_right.bind (run (encodedSigns sides) 32 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a5417631b031b186a186819580957154918390838672b89173816381763180317590b186b8a581958095a89391839083a95398539153805373816381a54187315031)) = box252_gram29_run0 := by decide +kernel

def box252_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram29_run0.bind (run (encodedSigns sides) 32 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a541))).map Grid.toRows)
def box252_gram29_run32 : Option (Grid 12) := box252_gram29_run32Rows.map Grid.ofRows
theorem box252_gram29_run32_eq : (box252_gram29_run0.bind (run (encodedSigns sides) 32 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a541)) = box252_gram29_run32 := by decide +kernel

def box252_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram29_run32.bind (run (encodedSigns sides) 9 0x73816381b071803197b08790b18681958095))).map Grid.toRows)
def box252_gram29_run64 : Option (Grid 12) := box252_gram29_run64Rows.map Grid.ofRows
theorem box252_gram29_run64_eq : (box252_gram29_run32.bind (run (encodedSigns sides) 9 0x73816381b071803197b08790b18681958095)) = box252_gram29_run64 := by decide +kernel

theorem box252_gram29_run : box252_gram23_right.bind (run (encodedSigns sides) 73 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a5417631b031b186a186819580957154918390838672b89173816381763180317590b186b8a581958095a89391839083a95398539153805373816381a54187315031) = box252_gram29_run64 :=
  run_from_eq (encodedSigns sides) 32 41 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a5417631b031b186a186819580957154918390838672b89173816381763180317590b186b8a581958095a89391839083a95398539153805373816381a54187315031 box252_gram29_run0_eq (run_from_eq (encodedSigns sides) 32 9 0x73816381b071803197b08790b18681958095a98571549183908370828672b891b0717631803187907590b186819571548672b891738163817631803197b087907590918390837082867273816381b071a541 box252_gram29_run32_eq (box252_gram29_run64_eq))

def box252_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram29_run64 0 0 1 3 (38080167612440) false).map Grid.toRows)
def box252_gram29_left : Option (Grid 12) := box252_gram29_leftRows.map Grid.ofRows
theorem box252_gram29_left_eq : splitChild? (encodedSigns sides) box252_gram29_run64 0 0 1 3 (38080167612440) false = box252_gram29_left := by decide +kernel

def box252_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram29_run64 0 0 1 3 (38080167612440) true).map Grid.toRows)
def box252_gram29_right : Option (Grid 12) := box252_gram29_rightRows.map Grid.ofRows
theorem box252_gram29_right_eq : splitChild? (encodedSigns sides) box252_gram29_run64 0 0 1 3 (38080167612440) true = box252_gram29_right := by decide +kernel

def box252_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram16_right.bind (run (encodedSigns sides) 32 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985948571549283918370828672b891738163818731763175318431b0317590b1868195715491839083805373816381873175314031819580959183985343515041))).map Grid.toRows)
def box252_gram38_run0 : Option (Grid 12) := box252_gram38_run0Rows.map Grid.ofRows
theorem box252_gram38_run0_eq : (box252_gram16_right.bind (run (encodedSigns sides) 32 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985948571549283918370828672b891738163818731763175318431b0317590b1868195715491839083805373816381873175314031819580959183985343515041)) = box252_gram38_run0 := by decide +kernel

def box252_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram38_run0.bind (run (encodedSigns sides) 32 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985))).map Grid.toRows)
def box252_gram38_run32 : Option (Grid 12) := box252_gram38_run32Rows.map Grid.ofRows
theorem box252_gram38_run32_eq : (box252_gram38_run0.bind (run (encodedSigns sides) 32 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985)) = box252_gram38_run32 := by decide +kernel

def box252_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram38_run32.bind (run (encodedSigns sides) 23 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b89173816381))).map Grid.toRows)
def box252_gram38_run64 : Option (Grid 12) := box252_gram38_run64Rows.map Grid.ofRows
theorem box252_gram38_run64_eq : (box252_gram38_run32.bind (run (encodedSigns sides) 23 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b89173816381)) = box252_gram38_run64 := by decide +kernel

theorem box252_gram38_run : box252_gram16_right.bind (run (encodedSigns sides) 87 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985948571549283918370828672b891738163818731763175318431b0317590b1868195715491839083805373816381873175314031819580959183985343515041) = box252_gram38_run64 :=
  run_from_eq (encodedSigns sides) 32 55 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985948571549283918370828672b891738163818731763175318431b0317590b1868195715491839083805373816381873175314031819580959183985343515041 box252_gram38_run0_eq (run_from_eq (encodedSigns sides) 32 23 0x9083a95380537082867273816381b3715041873176314097b18681959485a5747154215491838672b8917381638184517631753197b075909170a730b18681953264715491839083805370828672b89173816381b071504187317631753142909170a9504097b18681958095a985 box252_gram38_run32_eq (box252_gram38_run64_eq))

def box252_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram38_run64 0 0 1 3 (35488716008411) false).map Grid.toRows)
def box252_gram38_left : Option (Grid 12) := box252_gram38_leftRows.map Grid.ofRows
theorem box252_gram38_left_eq : splitChild? (encodedSigns sides) box252_gram38_run64 0 0 1 3 (35488716008411) false = box252_gram38_left := by decide +kernel

def box252_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram38_run64 0 0 1 3 (35488716008411) true).map Grid.toRows)
def box252_gram38_right : Option (Grid 12) := box252_gram38_rightRows.map Grid.ofRows
theorem box252_gram38_right_eq : splitChild? (encodedSigns sides) box252_gram38_run64 0 0 1 3 (35488716008411) true = box252_gram38_right := by decide +kernel

def box252_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram38_right.bind (run (encodedSigns sides) 21 0x71549183708273816381b0718731753175903280b186908370828672b891763180318195918373816381))).map Grid.toRows)
def box252_gram40_run0 : Option (Grid 12) := box252_gram40_run0Rows.map Grid.ofRows
theorem box252_gram40_run0_eq : (box252_gram38_right.bind (run (encodedSigns sides) 21 0x71549183708273816381b0718731753175903280b186908370828672b891763180318195918373816381)) = box252_gram40_run0 := by decide +kernel

theorem box252_gram40_run : box252_gram38_right.bind (run (encodedSigns sides) 21 0x71549183708273816381b0718731753175903280b186908370828672b891763180318195918373816381) = box252_gram40_run0 :=
  box252_gram40_run0_eq

def box252_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram40_run0 0 0 3 5 (-130902573671122) false).map Grid.toRows)
def box252_gram40_left : Option (Grid 12) := box252_gram40_leftRows.map Grid.ofRows
theorem box252_gram40_left_eq : splitChild? (encodedSigns sides) box252_gram40_run0 0 0 3 5 (-130902573671122) false = box252_gram40_left := by decide +kernel

def box252_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram40_run0 0 0 3 5 (-130902573671122) true).map Grid.toRows)
def box252_gram40_right : Option (Grid 12) := box252_gram40_rightRows.map Grid.ofRows
theorem box252_gram40_right_eq : splitChild? (encodedSigns sides) box252_gram40_run0 0 0 3 5 (-130902573671122) true = box252_gram40_right := by decide +kernel

def box252_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram40_left.bind (run (encodedSigns sides) 32 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381b871b07184518731b18681958095a985a5747154a8939183908370828672b891a73081958095a985a89391839083a9539853a0538053b8714351763175315031))).map Grid.toRows)
def box252_gram41_run0 : Option (Grid 12) := box252_gram41_run0Rows.map Grid.ofRows
theorem box252_gram41_run0_eq : (box252_gram40_left.bind (run (encodedSigns sides) 32 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381b871b07184518731b18681958095a985a5747154a8939183908370828672b891a73081958095a985a89391839083a9539853a0538053b8714351763175315031)) = box252_gram41_run0 := by decide +kernel

def box252_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram41_run0.bind (run (encodedSigns sides) 32 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381))).map Grid.toRows)
def box252_gram41_run32 : Option (Grid 12) := box252_gram41_run32Rows.map Grid.ofRows
theorem box252_gram41_run32_eq : (box252_gram41_run0.bind (run (encodedSigns sides) 32 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381)) = box252_gram41_run32 := by decide +kernel

def box252_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram41_run32.bind (run (encodedSigns sides) 19 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b8917381))).map Grid.toRows)
def box252_gram41_run64 : Option (Grid 12) := box252_gram41_run64Rows.map Grid.ofRows
theorem box252_gram41_run64_eq : (box252_gram41_run32.bind (run (encodedSigns sides) 19 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b8917381)) = box252_gram41_run64 := by decide +kernel

theorem box252_gram41_run : box252_gram40_left.bind (run (encodedSigns sides) 83 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381b871b07184518731b18681958095a985a5747154a8939183908370828672b891a73081958095a985a89391839083a9539853a0538053b8714351763175315031) = box252_gram41_run64 :=
  run_from_eq (encodedSigns sides) 32 51 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381b871b07184518731b18681958095a985a5747154a8939183908370828672b891a73081958095a985a89391839083a9539853a0538053b8714351763175315031 box252_gram41_run0_eq (run_from_eq (encodedSigns sides) 32 19 0xa6b8b1867154a89370828672b8916381b871b0718731763197b07590b18671548672b89173816381b071763197b07590b186715470828672b891b0718731763197b0759071546381b07197b07590b18694859183908370828672b8917631803197b073816381 box252_gram41_run32_eq (box252_gram41_run64_eq))

def box252_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram41_run64 0 0 1 3 (38080167612440) false).map Grid.toRows)
def box252_gram41_left : Option (Grid 12) := box252_gram41_leftRows.map Grid.ofRows
theorem box252_gram41_left_eq : splitChild? (encodedSigns sides) box252_gram41_run64 0 0 1 3 (38080167612440) false = box252_gram41_left := by decide +kernel

def box252_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram41_run64 0 0 1 3 (38080167612440) true).map Grid.toRows)
def box252_gram41_right : Option (Grid 12) := box252_gram41_rightRows.map Grid.ofRows
theorem box252_gram41_right_eq : splitChild? (encodedSigns sides) box252_gram41_run64 0 0 1 3 (38080167612440) true = box252_gram41_right := by decide +kernel

def box252_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram41_right.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031403197b08790b5907590b186b0a5819594857154a59391839083a153a053a943a14370828672b89173816381b07143518731763184318031503197b0b5907590))).map Grid.toRows)
def box252_gram43_run0 : Option (Grid 12) := box252_gram43_run0Rows.map Grid.ofRows
theorem box252_gram43_run0_eq : (box252_gram41_right.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031403197b08790b5907590b186b0a5819594857154a59391839083a153a053a943a14370828672b89173816381b07143518731763184318031503197b0b5907590)) = box252_gram43_run0 := by decide +kernel

def box252_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run0.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031))).map Grid.toRows)
def box252_gram43_run32 : Option (Grid 12) := box252_gram43_run32Rows.map Grid.ofRows
theorem box252_gram43_run32_eq : (box252_gram43_run0.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031)) = box252_gram43_run32 := by decide +kernel

def box252_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run32.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431))).map Grid.toRows)
def box252_gram43_run64 : Option (Grid 12) := box252_gram43_run64Rows.map Grid.ofRows
theorem box252_gram43_run64_eq : (box252_gram43_run32.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431)) = box252_gram43_run64 := by decide +kernel

def box252_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run64.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b0))).map Grid.toRows)
def box252_gram43_run96 : Option (Grid 12) := box252_gram43_run96Rows.map Grid.ofRows
theorem box252_gram43_run96_eq : (box252_gram43_run64.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b0)) = box252_gram43_run96 := by decide +kernel

def box252_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run96.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b5907590))).map Grid.toRows)
def box252_gram43_run128 : Option (Grid 12) := box252_gram43_run128Rows.map Grid.ofRows
theorem box252_gram43_run128_eq : (box252_gram43_run96.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b5907590)) = box252_gram43_run128 := by decide +kernel

def box252_gram43_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run128.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5))).map Grid.toRows)
def box252_gram43_run160 : Option (Grid 12) := box252_gram43_run160Rows.map Grid.ofRows
theorem box252_gram43_run160_eq : (box252_gram43_run128.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5)) = box252_gram43_run160 := by decide +kernel

def box252_gram43_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run160.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154))).map Grid.toRows)
def box252_gram43_run192 : Option (Grid 12) := box252_gram43_run192Rows.map Grid.ofRows
theorem box252_gram43_run192_eq : (box252_gram43_run160.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154)) = box252_gram43_run192 := by decide +kernel

def box252_gram43_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run192.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943))).map Grid.toRows)
def box252_gram43_run224 : Option (Grid 12) := box252_gram43_run224Rows.map Grid.ofRows
theorem box252_gram43_run224_eq : (box252_gram43_run192.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943)) = box252_gram43_run224 := by decide +kernel

def box252_gram43_run256Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run224.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082))).map Grid.toRows)
def box252_gram43_run256 : Option (Grid 12) := box252_gram43_run256Rows.map Grid.ofRows
theorem box252_gram43_run256_eq : (box252_gram43_run224.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082)) = box252_gram43_run256 := by decide +kernel

def box252_gram43_run288Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run256.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871))).map Grid.toRows)
def box252_gram43_run288 : Option (Grid 12) := box252_gram43_run288Rows.map Grid.ofRows
theorem box252_gram43_run288_eq : (box252_gram43_run256.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871)) = box252_gram43_run288 := by decide +kernel

def box252_gram43_run320Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run288.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431))).map Grid.toRows)
def box252_gram43_run320 : Option (Grid 12) := box252_gram43_run320Rows.map Grid.ofRows
theorem box252_gram43_run320_eq : (box252_gram43_run288.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431)) = box252_gram43_run320 := by decide +kernel

def box252_gram43_run352Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run320.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250))).map Grid.toRows)
def box252_gram43_run352 : Option (Grid 12) := box252_gram43_run352Rows.map Grid.ofRows
theorem box252_gram43_run352_eq : (box252_gram43_run320.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250)) = box252_gram43_run352 := by decide +kernel

def box252_gram43_run384Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run352.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186))).map Grid.toRows)
def box252_gram43_run384 : Option (Grid 12) := box252_gram43_run384Rows.map Grid.ofRows
theorem box252_gram43_run384_eq : (box252_gram43_run352.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186)) = box252_gram43_run384 := by decide +kernel

def box252_gram43_run416Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram43_run384.bind (run (encodedSigns sides) 8 0xa6b852a843a6b186a186b8a5b0a59485))).map Grid.toRows)
def box252_gram43_run416 : Option (Grid 12) := box252_gram43_run416Rows.map Grid.ofRows
theorem box252_gram43_run416_eq : (box252_gram43_run384.bind (run (encodedSigns sides) 8 0xa6b852a843a6b186a186b8a5b0a59485)) = box252_gram43_run416 := by decide +kernel

theorem box252_gram43_run : box252_gram41_right.bind (run (encodedSigns sides) 424 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031403197b08790b5907590b186b0a5819594857154a59391839083a153a053a943a14370828672b89173816381b07143518731763184318031503197b0b5907590) = box252_gram43_run416 :=
  run_from_eq (encodedSigns sides) 32 392 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031403197b08790b5907590b186b0a5819594857154a59391839083a153a053a943a14370828672b89173816381b07143518731763184318031503197b0b5907590 box252_gram43_run0_eq (run_from_eq (encodedSigns sides) 32 360 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431803197b08790b59075903280a6b84297b186b0a5819594857154a893928391839083a053a943a54370828672b89173816381b871b071a5415041763184318031 box252_gram43_run32_eq (run_from_eq (encodedSigns sides) 32 328 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b08790b59075903280a230a6b84297b186a186b0a581959485a7b4739492647154a893928391839083a94370828672b89173816381b871b071b451763184316431 box252_gram43_run64_eq (run_from_eq (encodedSigns sides) 32 296 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a57492647154a893928391839083a94370828672a781968173816381b871b071763184316431803197b0 box252_gram43_run96_eq (run_from_eq (encodedSigns sides) 32 264 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a574a26492647154a893928391839083a943a14370828672a781968173816381b871b0715041763184316431a0318031403197b08790b5907590 box252_gram43_run128_eq (run_from_eq (encodedSigns sides) 32 232 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a89392839083a943a143a08270828672a78196816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5 box252_gram43_run160_eq (run_from_eq (encodedSigns sides) 32 200 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a78196816381b871b071504184316431a031403197b08790b59075903280a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154 box252_gram43_run192_eq (run_from_eq (encodedSigns sides) 32 168 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943 box252_gram43_run224_eq (run_from_eq (encodedSigns sides) 32 136 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082 box252_gram43_run256_eq (run_from_eq (encodedSigns sides) 32 104 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14386a2a0827082a781968173816381b871 box252_gram43_run288_eq (run_from_eq (encodedSigns sides) 32 72 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250a230a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431 box252_gram43_run320_eq (run_from_eq (encodedSigns sides) 32 40 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186a186b8a5b0a5948573946394a574a26492647154a893a943a14386a2a0827082a781968173816381b871b0715041873184316431a031403197b0b59075909250 box252_gram43_run352_eq (run_from_eq (encodedSigns sides) 32 8 0xa6b852a843a6b186a186b8a5b0a5948573946394a574a264715496a3a893a943a14386a2a0827082a78173816381b871b0715041873184316431a031403197b0b5907590a250a6b852a8429743a6b186 box252_gram43_run384_eq (box252_gram43_run416_eq)))))))))))))

def box252_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram43_run416 0 0 2 11 (143860033219248) false).map Grid.toRows)
def box252_gram43_left : Option (Grid 12) := box252_gram43_leftRows.map Grid.ofRows
theorem box252_gram43_left_eq : splitChild? (encodedSigns sides) box252_gram43_run416 0 0 2 11 (143860033219248) false = box252_gram43_left := by decide +kernel

def box252_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram43_run416 0 0 2 11 (143860033219248) true).map Grid.toRows)
def box252_gram43_right : Option (Grid 12) := box252_gram43_rightRows.map Grid.ofRows
theorem box252_gram43_right_eq : splitChild? (encodedSigns sides) box252_gram43_run416 0 0 2 11 (143860033219248) true = box252_gram43_right := by decide +kernel

def box252_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram15_right.bind (run (encodedSigns sides) 3 0x504140314351))).map Grid.toRows)
def box252_gram47_run0 : Option (Grid 12) := box252_gram47_run0Rows.map Grid.ofRows
theorem box252_gram47_run0_eq : (box252_gram15_right.bind (run (encodedSigns sides) 3 0x504140314351)) = box252_gram47_run0 := by decide +kernel

theorem box252_gram47_run : box252_gram15_right.bind (run (encodedSigns sides) 3 0x504140314351) = box252_gram47_run0 :=
  box252_gram47_run0_eq

def box252_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram47_run0 0 0 3 5 (-133608818318858) false).map Grid.toRows)
def box252_gram47_left : Option (Grid 12) := box252_gram47_leftRows.map Grid.ofRows
theorem box252_gram47_left_eq : splitChild? (encodedSigns sides) box252_gram47_run0 0 0 3 5 (-133608818318858) false = box252_gram47_left := by decide +kernel

def box252_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram47_run0 0 0 3 5 (-133608818318858) true).map Grid.toRows)
def box252_gram47_right : Option (Grid 12) := box252_gram47_rightRows.map Grid.ofRows
theorem box252_gram47_right_eq : splitChild? (encodedSigns sides) box252_gram47_run0 0 0 3 5 (-133608818318858) true = box252_gram47_right := by decide +kernel

def box252_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram47_right.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672763197b08790759073107082b89173816381803197b08790b186b0a581958095918390837082843180318790b59081958095b0a39183985391539143b0715031))).map Grid.toRows)
def box252_gram51_run0 : Option (Grid 12) := box252_gram51_run0Rows.map Grid.ofRows
theorem box252_gram51_run0_eq : (box252_gram47_right.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672763197b08790759073107082b89173816381803197b08790b186b0a581958095918390837082843180318790b59081958095b0a39183985391539143b0715031)) = box252_gram51_run0 := by decide +kernel

def box252_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram51_run0.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672))).map Grid.toRows)
def box252_gram51_run32 : Option (Grid 12) := box252_gram51_run32Rows.map Grid.ofRows
theorem box252_gram51_run32_eq : (box252_gram51_run0.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672)) = box252_gram51_run32 := by decide +kernel

def box252_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram51_run32.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b891))).map Grid.toRows)
def box252_gram51_run64 : Option (Grid 12) := box252_gram51_run64Rows.map Grid.ofRows
theorem box252_gram51_run64_eq : (box252_gram51_run32.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b891)) = box252_gram51_run64 := by decide +kernel

def box252_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram51_run64.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b18681957154918390837082))).map Grid.toRows)
def box252_gram51_run96 : Option (Grid 12) := box252_gram51_run96Rows.map Grid.ofRows
theorem box252_gram51_run96_eq : (box252_gram51_run64.bind (run (encodedSigns sides) 32 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b18681957154918390837082)) = box252_gram51_run96 := by decide +kernel

def box252_gram51_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram51_run96.bind (run (encodedSigns sides) 20 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b1868195))).map Grid.toRows)
def box252_gram51_run128 : Option (Grid 12) := box252_gram51_run128Rows.map Grid.ofRows
theorem box252_gram51_run128_eq : (box252_gram51_run96.bind (run (encodedSigns sides) 20 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b1868195)) = box252_gram51_run128 := by decide +kernel

theorem box252_gram51_run : box252_gram47_right.bind (run (encodedSigns sides) 148 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672763197b08790759073107082b89173816381803197b08790b186b0a581958095918390837082843180318790b59081958095b0a39183985391539143b0715031) = box252_gram51_run128 :=
  run_from_eq (encodedSigns sides) 32 116 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672763197b08790759073107082b89173816381803197b08790b186b0a581958095918390837082843180318790b59081958095b0a39183985391539143b0715031 box252_gram51_run0_eq (run_from_eq (encodedSigns sides) 32 84 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b8916381b0717631803197b0759073507310b1868195948571549183908370828672b891b0717631803197b0879075907350b186b8a5819571549183908370828672 box252_gram51_run32_eq (run_from_eq (encodedSigns sides) 32 52 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b1868195609471549183908370828672b89196816381b071763197b0879075907350b18670828672b891 box252_gram51_run64_eq (run_from_eq (encodedSigns sides) 32 20 0xb186819594857154918370828672b8916381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b087907590735073107154708286726381b071763197b08790759073507310b18681957154918390837082 box252_gram51_run96_eq (box252_gram51_run128_eq))))

def box252_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram51_run128 0 0 1 3 (45854522424529) false).map Grid.toRows)
def box252_gram51_left : Option (Grid 12) := box252_gram51_leftRows.map Grid.ofRows
theorem box252_gram51_left_eq : splitChild? (encodedSigns sides) box252_gram51_run128 0 0 1 3 (45854522424529) false = box252_gram51_left := by decide +kernel

def box252_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram51_run128 0 0 1 3 (45854522424529) true).map Grid.toRows)
def box252_gram51_right : Option (Grid 12) := box252_gram51_rightRows.map Grid.ofRows
theorem box252_gram51_right_eq : splitChild? (encodedSigns sides) box252_gram51_run128 0 0 1 3 (45854522424529) true = box252_gram51_right := by decide +kernel

def box252_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box252_gram59_run0 : Option (Grid 12) := box252_gram59_run0Rows.map Grid.ofRows
theorem box252_gram59_run0_eq : (box252_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box252_gram59_run0 := by decide +kernel

theorem box252_gram59_run : box252_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box252_gram59_run0 :=
  box252_gram59_run0_eq

def box252_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram59_run0 0 0 1 3 (51037425632589) false).map Grid.toRows)
def box252_gram59_left : Option (Grid 12) := box252_gram59_leftRows.map Grid.ofRows
theorem box252_gram59_left_eq : splitChild? (encodedSigns sides) box252_gram59_run0 0 0 1 3 (51037425632589) false = box252_gram59_left := by decide +kernel

def box252_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram59_run0 0 0 1 3 (51037425632589) true).map Grid.toRows)
def box252_gram59_right : Option (Grid 12) := box252_gram59_rightRows.map Grid.ofRows
theorem box252_gram59_right_eq : splitChild? (encodedSigns sides) box252_gram59_run0 0 0 1 3 (51037425632589) true = box252_gram59_right := by decide +kernel

def box252_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310))).map Grid.toRows)
def box252_gram60_run0 : Option (Grid 12) := box252_gram60_run0Rows.map Grid.ofRows
theorem box252_gram60_run0_eq : (box252_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310)) = box252_gram60_run0 := by decide +kernel

theorem box252_gram60_run : box252_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310) = box252_gram60_run0 :=
  box252_gram60_run0_eq

def box252_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram60_run0 0 0 3 5 (-114077285964706) false).map Grid.toRows)
def box252_gram60_left : Option (Grid 12) := box252_gram60_leftRows.map Grid.ofRows
theorem box252_gram60_left_eq : splitChild? (encodedSigns sides) box252_gram60_run0 0 0 3 5 (-114077285964706) false = box252_gram60_left := by decide +kernel

def box252_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram60_run0 0 0 3 5 (-114077285964706) true).map Grid.toRows)
def box252_gram60_right : Option (Grid 12) := box252_gram60_rightRows.map Grid.ofRows
theorem box252_gram60_right_eq : splitChild? (encodedSigns sides) box252_gram60_run0 0 0 3 5 (-114077285964706) true = box252_gram60_right := by decide +kernel

def box252_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram60_left.bind (run (encodedSigns sides) 32 0x819571549183708286727381638187317631753181957154918386727381873176317531819571549183819591837381638187317531819571549183753181959183819591837590b3a590839853a0538053))).map Grid.toRows)
def box252_gram61_run0 : Option (Grid 12) := box252_gram61_run0Rows.map Grid.ofRows
theorem box252_gram61_run0_eq : (box252_gram60_left.bind (run (encodedSigns sides) 32 0x819571549183708286727381638187317631753181957154918386727381873176317531819571549183819591837381638187317531819571549183753181959183819591837590b3a590839853a0538053)) = box252_gram61_run0 := by decide +kernel

def box252_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram61_run0.bind (run (encodedSigns sides) 9 0x819571549183708286727381638187317631))).map Grid.toRows)
def box252_gram61_run32 : Option (Grid 12) := box252_gram61_run32Rows.map Grid.ofRows
theorem box252_gram61_run32_eq : (box252_gram61_run0.bind (run (encodedSigns sides) 9 0x819571549183708286727381638187317631)) = box252_gram61_run32 := by decide +kernel

theorem box252_gram61_run : box252_gram60_left.bind (run (encodedSigns sides) 41 0x819571549183708286727381638187317631753181957154918386727381873176317531819571549183819591837381638187317531819571549183753181959183819591837590b3a590839853a0538053) = box252_gram61_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x819571549183708286727381638187317631753181957154918386727381873176317531819571549183819591837381638187317531819571549183753181959183819591837590b3a590839853a0538053 box252_gram61_run0_eq (box252_gram61_run32_eq)

def box252_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram61_run32 0 0 1 3 (40671619216470) false).map Grid.toRows)
def box252_gram61_left : Option (Grid 12) := box252_gram61_leftRows.map Grid.ofRows
theorem box252_gram61_left_eq : splitChild? (encodedSigns sides) box252_gram61_run32 0 0 1 3 (40671619216470) false = box252_gram61_left := by decide +kernel

def box252_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram61_run32 0 0 1 3 (40671619216470) true).map Grid.toRows)
def box252_gram61_right : Option (Grid 12) := box252_gram61_rightRows.map Grid.ofRows
theorem box252_gram61_right_eq : splitChild? (encodedSigns sides) box252_gram61_run32 0 0 1 3 (40671619216470) true = box252_gram61_right := by decide +kernel

theorem box252_gram63_run : box252_gram61_right.bind (run (encodedSigns sides) 0 0x0) = box252_gram61_right :=
  run_from_zero (encodedSigns sides) 0 box252_gram61_right

def box252_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram61_right 0 0 3 5 (-121136807494046) false).map Grid.toRows)
def box252_gram63_left : Option (Grid 12) := box252_gram63_leftRows.map Grid.ofRows
theorem box252_gram63_left_eq : splitChild? (encodedSigns sides) box252_gram61_right 0 0 3 5 (-121136807494046) false = box252_gram63_left := by decide +kernel

def box252_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram61_right 0 0 3 5 (-121136807494046) true).map Grid.toRows)
def box252_gram63_right : Option (Grid 12) := box252_gram63_rightRows.map Grid.ofRows
theorem box252_gram63_right_eq : splitChild? (encodedSigns sides) box252_gram61_right 0 0 3 5 (-121136807494046) true = box252_gram63_right := by decide +kernel

def box252_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram63_left.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18681957154b0a39183908370828672b38173816381b071763180318790759081958095918390837082b891738163818031b186b3a58195b89391839853a05380535031))).map Grid.toRows)
def box252_gram64_run0 : Option (Grid 12) := box252_gram64_run0Rows.map Grid.ofRows
theorem box252_gram64_run0_eq : (box252_gram63_left.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18681957154b0a39183908370828672b38173816381b071763180318790759081958095918390837082b891738163818031b186b3a58195b89391839853a05380535031)) = box252_gram64_run0 := by decide +kernel

def box252_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram64_run0.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195))).map Grid.toRows)
def box252_gram64_run32 : Option (Grid 12) := box252_gram64_run32Rows.map Grid.ofRows
theorem box252_gram64_run32_eq : (box252_gram64_run0.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195)) = box252_gram64_run32 := by decide +kernel

def box252_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram64_run32.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195))).map Grid.toRows)
def box252_gram64_run64 : Option (Grid 12) := box252_gram64_run64Rows.map Grid.ofRows
theorem box252_gram64_run64_eq : (box252_gram64_run32.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195)) = box252_gram64_run64 := by decide +kernel

def box252_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram64_run64.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b186))).map Grid.toRows)
def box252_gram64_run96 : Option (Grid 12) := box252_gram64_run96Rows.map Grid.ofRows
theorem box252_gram64_run96_eq : (box252_gram64_run64.bind (run (encodedSigns sides) 32 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b186)) = box252_gram64_run96 := by decide +kernel

def box252_gram64_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram64_run96.bind (run (encodedSigns sides) 30 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381))).map Grid.toRows)
def box252_gram64_run128 : Option (Grid 12) := box252_gram64_run128Rows.map Grid.ofRows
theorem box252_gram64_run128_eq : (box252_gram64_run96.bind (run (encodedSigns sides) 30 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381)) = box252_gram64_run128 := by decide +kernel

theorem box252_gram64_run : box252_gram63_left.bind (run (encodedSigns sides) 158 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18681957154b0a39183908370828672b38173816381b071763180318790759081958095918390837082b891738163818031b186b3a58195b89391839853a05380535031) = box252_gram64_run128 :=
  run_from_eq (encodedSigns sides) 32 126 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18681957154b0a39183908370828672b38173816381b071763180318790759081958095918390837082b891738163818031b186b3a58195b89391839853a05380535031 box252_gram64_run0_eq (run_from_eq (encodedSigns sides) 32 94 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195 box252_gram64_run32_eq (run_from_eq (encodedSigns sides) 32 62 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b1868195 box252_gram64_run64_eq (run_from_eq (encodedSigns sides) 32 30 0xb18671548672b8916381b071763197b07590b186715470828672b89173816381b0717631803197b087907590b1868195715491838672b89173816381b071763197b087907590b186715470828672b89173816381b071763197b087907590b1867154908370828672b89173816381b0717631803197b087907590b186 box252_gram64_run96_eq (box252_gram64_run128_eq))))

def box252_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram64_run128 0 0 1 3 (45854522424529) false).map Grid.toRows)
def box252_gram64_left : Option (Grid 12) := box252_gram64_leftRows.map Grid.ofRows
theorem box252_gram64_left_eq : splitChild? (encodedSigns sides) box252_gram64_run128 0 0 1 3 (45854522424529) false = box252_gram64_left := by decide +kernel

def box252_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram64_run128 0 0 1 3 (45854522424529) true).map Grid.toRows)
def box252_gram64_right : Option (Grid 12) := box252_gram64_rightRows.map Grid.ofRows
theorem box252_gram64_right_eq : splitChild? (encodedSigns sides) box252_gram64_run128 0 0 1 3 (45854522424529) true = box252_gram64_right := by decide +kernel

def box252_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram59_right.bind (run (encodedSigns sides) 2 0x50414031))).map Grid.toRows)
def box252_gram75_run0 : Option (Grid 12) := box252_gram75_run0Rows.map Grid.ofRows
theorem box252_gram75_run0_eq : (box252_gram59_right.bind (run (encodedSigns sides) 2 0x50414031)) = box252_gram75_run0 := by decide +kernel

theorem box252_gram75_run : box252_gram59_right.bind (run (encodedSigns sides) 2 0x50414031) = box252_gram75_run0 :=
  box252_gram75_run0_eq

def box252_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram75_run0 0 0 3 5 (-114077285964706) false).map Grid.toRows)
def box252_gram75_left : Option (Grid 12) := box252_gram75_leftRows.map Grid.ofRows
theorem box252_gram75_left_eq : splitChild? (encodedSigns sides) box252_gram75_run0 0 0 3 5 (-114077285964706) false = box252_gram75_left := by decide +kernel

def box252_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram75_run0 0 0 3 5 (-114077285964706) true).map Grid.toRows)
def box252_gram75_right : Option (Grid 12) := box252_gram75_rightRows.map Grid.ofRows
theorem box252_gram75_right_eq : splitChild? (encodedSigns sides) box252_gram75_run0 0 0 3 5 (-114077285964706) true = box252_gram75_right := by decide +kernel

theorem box252_gram103_run : box252_gram1_right.bind (run (encodedSigns sides) 0 0x0) = box252_gram1_right :=
  run_from_zero (encodedSigns sides) 0 box252_gram1_right

def box252_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram1_right 0 0 1 3 (71769038464827) false).map Grid.toRows)
def box252_gram103_left : Option (Grid 12) := box252_gram103_leftRows.map Grid.ofRows
theorem box252_gram103_left_eq : splitChild? (encodedSigns sides) box252_gram1_right 0 0 1 3 (71769038464827) false = box252_gram103_left := by decide +kernel

def box252_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram1_right 0 0 1 3 (71769038464827) true).map Grid.toRows)
def box252_gram103_right : Option (Grid 12) := box252_gram103_rightRows.map Grid.ofRows
theorem box252_gram103_right_eq : splitChild? (encodedSigns sides) box252_gram1_right 0 0 1 3 (71769038464827) true = box252_gram103_right := by decide +kernel

def box252_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281))).map Grid.toRows)
def box252_gram117_run0 : Option (Grid 12) := box252_gram117_run0Rows.map Grid.ofRows
theorem box252_gram117_run0_eq : (box252_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281)) = box252_gram117_run0 := by decide +kernel

theorem box252_gram117_run : box252_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281) = box252_gram117_run0 :=
  box252_gram117_run0_eq

def box252_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram117_run0 0 0 3 5 (-65132027853189) false).map Grid.toRows)
def box252_gram117_left : Option (Grid 12) := box252_gram117_leftRows.map Grid.ofRows
theorem box252_gram117_left_eq : splitChild? (encodedSigns sides) box252_gram117_run0 0 0 3 5 (-65132027853189) false = box252_gram117_left := by decide +kernel

def box252_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram117_run0 0 0 3 5 (-65132027853189) true).map Grid.toRows)
def box252_gram117_right : Option (Grid 12) := box252_gram117_rightRows.map Grid.ofRows
theorem box252_gram117_right_eq : splitChild? (encodedSigns sides) box252_gram117_run0 0 0 3 5 (-65132027853189) true = box252_gram117_right := by decide +kernel

def box252_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box252_gram117_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box252_gram118_run0 : Option (Grid 12) := box252_gram118_run0Rows.map Grid.ofRows
theorem box252_gram118_run0_eq : (box252_gram117_left.bind (run (encodedSigns sides) 1 0x9853)) = box252_gram118_run0 := by decide +kernel

theorem box252_gram118_run : box252_gram117_left.bind (run (encodedSigns sides) 1 0x9853) = box252_gram118_run0 :=
  box252_gram118_run0_eq

def box252_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram118_run0 0 0 1 3 (92500651297064) false).map Grid.toRows)
def box252_gram118_left : Option (Grid 12) := box252_gram118_leftRows.map Grid.ofRows
theorem box252_gram118_left_eq : splitChild? (encodedSigns sides) box252_gram118_run0 0 0 1 3 (92500651297064) false = box252_gram118_left := by decide +kernel

def box252_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box252_gram118_run0 0 0 1 3 (92500651297064) true).map Grid.toRows)
def box252_gram118_right : Option (Grid 12) := box252_gram118_rightRows.map Grid.ofRows
theorem box252_gram118_right_eq : splitChild? (encodedSigns sides) box252_gram118_run0 0 0 1 3 (92500651297064) true = box252_gram118_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
