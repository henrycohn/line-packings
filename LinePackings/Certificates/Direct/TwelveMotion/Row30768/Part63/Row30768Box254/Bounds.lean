module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 254
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box254Bounds : ScaledIntervals.Bounds := (209518859794035, 209541422694254)

def box254StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box254Bounds))).map Grid.toRows)
def box254Start : Option (Grid 12) := box254StartRows.map Grid.ofRows
theorem box254Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box254Bounds)) = box254Start := by decide +kernel

def box254_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186759073903190))).map Grid.toRows)
def box254_gram0_run0 : Option (Grid 12) := box254_gram0_run0Rows.map Grid.ofRows
theorem box254_gram0_run0_eq : (box254Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186759073903190)) = box254_gram0_run0 := by decide +kernel

theorem box254_gram0_run : box254Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186759073903190) = box254_gram0_run0 :=
  box254_gram0_run0_eq

def box254_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram0_run0 0 0 1 3 (113240605915993) false).map Grid.toRows)
def box254_gram0_left : Option (Grid 12) := box254_gram0_leftRows.map Grid.ofRows
theorem box254_gram0_left_eq : splitChild? (encodedSigns sides) box254_gram0_run0 0 0 1 3 (113240605915993) false = box254_gram0_left := by decide +kernel

def box254_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram0_run0 0 0 1 3 (113240605915993) true).map Grid.toRows)
def box254_gram0_right : Option (Grid 12) := box254_gram0_rightRows.map Grid.ofRows
theorem box254_gram0_right_eq : splitChild? (encodedSigns sides) box254_gram0_run0 0 0 1 3 (113240605915993) true = box254_gram0_right := by decide +kernel

theorem box254_gram1_run : box254_gram0_left.bind (run (encodedSigns sides) 0 0x0) = box254_gram0_left :=
  run_from_zero (encodedSigns sides) 0 box254_gram0_left

def box254_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram0_left 0 0 3 5 (-99921612046943) false).map Grid.toRows)
def box254_gram1_left : Option (Grid 12) := box254_gram1_leftRows.map Grid.ofRows
theorem box254_gram1_left_eq : splitChild? (encodedSigns sides) box254_gram0_left 0 0 3 5 (-99921612046943) false = box254_gram1_left := by decide +kernel

def box254_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram0_left 0 0 3 5 (-99921612046943) true).map Grid.toRows)
def box254_gram1_right : Option (Grid 12) := box254_gram1_rightRows.map Grid.ofRows
theorem box254_gram1_right_eq : splitChild? (encodedSigns sides) box254_gram0_left 0 0 3 5 (-99921612046943) true = box254_gram1_right := by decide +kernel

def box254_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250))).map Grid.toRows)
def box254_gram2_run0 : Option (Grid 12) := box254_gram2_run0Rows.map Grid.ofRows
theorem box254_gram2_run0_eq : (box254_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250)) = box254_gram2_run0 := by decide +kernel

theorem box254_gram2_run : box254_gram1_left.bind (run (encodedSigns sides) 3 0xb3a563a53250) = box254_gram2_run0 :=
  box254_gram2_run0_eq

def box254_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram2_run0 0 0 1 3 (71840381852128) false).map Grid.toRows)
def box254_gram2_left : Option (Grid 12) := box254_gram2_leftRows.map Grid.ofRows
theorem box254_gram2_left_eq : splitChild? (encodedSigns sides) box254_gram2_run0 0 0 1 3 (71840381852128) false = box254_gram2_left := by decide +kernel

def box254_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram2_run0 0 0 1 3 (71840381852128) true).map Grid.toRows)
def box254_gram2_right : Option (Grid 12) := box254_gram2_rightRows.map Grid.ofRows
theorem box254_gram2_right_eq : splitChild? (encodedSigns sides) box254_gram2_run0 0 0 1 3 (71840381852128) true = box254_gram2_right := by decide +kernel

theorem box254_gram3_run : box254_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box254_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box254_gram2_left

def box254_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram2_left 0 0 3 5 (-128081988665909) false).map Grid.toRows)
def box254_gram3_left : Option (Grid 12) := box254_gram3_leftRows.map Grid.ofRows
theorem box254_gram3_left_eq : splitChild? (encodedSigns sides) box254_gram2_left 0 0 3 5 (-128081988665909) false = box254_gram3_left := by decide +kernel

def box254_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram2_left 0 0 3 5 (-128081988665909) true).map Grid.toRows)
def box254_gram3_right : Option (Grid 12) := box254_gram3_rightRows.map Grid.ofRows
theorem box254_gram3_right_eq : splitChild? (encodedSigns sides) box254_gram2_left 0 0 3 5 (-128081988665909) true = box254_gram3_right := by decide +kernel

def box254_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053))).map Grid.toRows)
def box254_gram4_run0 : Option (Grid 12) := box254_gram4_run0Rows.map Grid.ofRows
theorem box254_gram4_run0_eq : (box254_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053)) = box254_gram4_run0 := by decide +kernel

theorem box254_gram4_run : box254_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053) = box254_gram4_run0 :=
  box254_gram4_run0_eq

def box254_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram4_run0 0 0 1 3 (51140269820196) false).map Grid.toRows)
def box254_gram4_left : Option (Grid 12) := box254_gram4_leftRows.map Grid.ofRows
theorem box254_gram4_left_eq : splitChild? (encodedSigns sides) box254_gram4_run0 0 0 1 3 (51140269820196) false = box254_gram4_left := by decide +kernel

def box254_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram4_run0 0 0 1 3 (51140269820196) true).map Grid.toRows)
def box254_gram4_right : Option (Grid 12) := box254_gram4_rightRows.map Grid.ofRows
theorem box254_gram4_right_eq : splitChild? (encodedSigns sides) box254_gram4_run0 0 0 1 3 (51140269820196) true = box254_gram4_right := by decide +kernel

def box254_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram4_left.bind (run (encodedSigns sides) 2 0x91434351))).map Grid.toRows)
def box254_gram5_run0 : Option (Grid 12) := box254_gram5_run0Rows.map Grid.ofRows
theorem box254_gram5_run0_eq : (box254_gram4_left.bind (run (encodedSigns sides) 2 0x91434351)) = box254_gram5_run0 := by decide +kernel

theorem box254_gram5_run : box254_gram4_left.bind (run (encodedSigns sides) 2 0x91434351) = box254_gram5_run0 :=
  box254_gram5_run0_eq

def box254_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram5_run0 0 0 3 5 (-138872001720205) false).map Grid.toRows)
def box254_gram5_left : Option (Grid 12) := box254_gram5_leftRows.map Grid.ofRows
theorem box254_gram5_left_eq : splitChild? (encodedSigns sides) box254_gram5_run0 0 0 3 5 (-138872001720205) false = box254_gram5_left := by decide +kernel

def box254_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram5_run0 0 0 3 5 (-138872001720205) true).map Grid.toRows)
def box254_gram5_right : Option (Grid 12) := box254_gram5_rightRows.map Grid.ofRows
theorem box254_gram5_right_eq : splitChild? (encodedSigns sides) box254_gram5_run0 0 0 3 5 (-138872001720205) true = box254_gram5_right := by decide +kernel

theorem box254_gram6_run : box254_gram5_left.bind (run (encodedSigns sides) 0 0x0) = box254_gram5_left :=
  run_from_zero (encodedSigns sides) 0 box254_gram5_left

def box254_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram5_left 0 0 1 3 (40790213804230) false).map Grid.toRows)
def box254_gram6_left : Option (Grid 12) := box254_gram6_leftRows.map Grid.ofRows
theorem box254_gram6_left_eq : splitChild? (encodedSigns sides) box254_gram5_left 0 0 1 3 (40790213804230) false = box254_gram6_left := by decide +kernel

def box254_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram5_left 0 0 1 3 (40790213804230) true).map Grid.toRows)
def box254_gram6_right : Option (Grid 12) := box254_gram6_rightRows.map Grid.ofRows
theorem box254_gram6_right_eq : splitChild? (encodedSigns sides) box254_gram5_left 0 0 1 3 (40790213804230) true = box254_gram6_right := by decide +kernel

theorem box254_gram7_run : box254_gram6_left.bind (run (encodedSigns sides) 0 0x0) = box254_gram6_left :=
  run_from_zero (encodedSigns sides) 0 box254_gram6_left

def box254_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram6_left 0 0 1 3 (35615185796247) false).map Grid.toRows)
def box254_gram7_left : Option (Grid 12) := box254_gram7_leftRows.map Grid.ofRows
theorem box254_gram7_left_eq : splitChild? (encodedSigns sides) box254_gram6_left 0 0 1 3 (35615185796247) false = box254_gram7_left := by decide +kernel

def box254_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram6_left 0 0 1 3 (35615185796247) true).map Grid.toRows)
def box254_gram7_right : Option (Grid 12) := box254_gram7_rightRows.map Grid.ofRows
theorem box254_gram7_right_eq : splitChild? (encodedSigns sides) box254_gram6_left 0 0 1 3 (35615185796247) true = box254_gram7_right := by decide +kernel

def box254_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram5_right.bind (run (encodedSigns sides) 5 0x8195b893849398539153))).map Grid.toRows)
def box254_gram15_run0 : Option (Grid 12) := box254_gram15_run0Rows.map Grid.ofRows
theorem box254_gram15_run0_eq : (box254_gram5_right.bind (run (encodedSigns sides) 5 0x8195b893849398539153)) = box254_gram15_run0 := by decide +kernel

theorem box254_gram15_run : box254_gram5_right.bind (run (encodedSigns sides) 5 0x8195b893849398539153) = box254_gram15_run0 :=
  box254_gram15_run0_eq

def box254_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram15_run0 0 0 1 3 (40790213804230) false).map Grid.toRows)
def box254_gram15_left : Option (Grid 12) := box254_gram15_leftRows.map Grid.ofRows
theorem box254_gram15_left_eq : splitChild? (encodedSigns sides) box254_gram15_run0 0 0 1 3 (40790213804230) false = box254_gram15_left := by decide +kernel

def box254_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram15_run0 0 0 1 3 (40790213804230) true).map Grid.toRows)
def box254_gram15_right : Option (Grid 12) := box254_gram15_rightRows.map Grid.ofRows
theorem box254_gram15_right_eq : splitChild? (encodedSigns sides) box254_gram15_run0 0 0 1 3 (40790213804230) true = box254_gram15_right := by decide +kernel

def box254_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram15_left.bind (run (encodedSigns sides) 2 0x40317310))).map Grid.toRows)
def box254_gram16_run0 : Option (Grid 12) := box254_gram16_run0Rows.map Grid.ofRows
theorem box254_gram16_run0_eq : (box254_gram15_left.bind (run (encodedSigns sides) 2 0x40317310)) = box254_gram16_run0 := by decide +kernel

theorem box254_gram16_run : box254_gram15_left.bind (run (encodedSigns sides) 2 0x40317310) = box254_gram16_run0 :=
  box254_gram16_run0_eq

def box254_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram16_run0 0 0 3 5 (-133476995193057) false).map Grid.toRows)
def box254_gram16_left : Option (Grid 12) := box254_gram16_leftRows.map Grid.ofRows
theorem box254_gram16_left_eq : splitChild? (encodedSigns sides) box254_gram16_run0 0 0 3 5 (-133476995193057) false = box254_gram16_left := by decide +kernel

def box254_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram16_run0 0 0 3 5 (-133476995193057) true).map Grid.toRows)
def box254_gram16_right : Option (Grid 12) := box254_gram16_rightRows.map Grid.ofRows
theorem box254_gram16_right_eq : splitChild? (encodedSigns sides) box254_gram16_run0 0 0 3 5 (-133476995193057) true = box254_gram16_right := by decide +kernel

def box254_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram16_left.bind (run (encodedSigns sides) 3 0x805380955041))).map Grid.toRows)
def box254_gram17_run0 : Option (Grid 12) := box254_gram17_run0Rows.map Grid.ofRows
theorem box254_gram17_run0_eq : (box254_gram16_left.bind (run (encodedSigns sides) 3 0x805380955041)) = box254_gram17_run0 := by decide +kernel

theorem box254_gram17_run : box254_gram16_left.bind (run (encodedSigns sides) 3 0x805380955041) = box254_gram17_run0 :=
  box254_gram17_run0_eq

def box254_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram17_run0 0 0 1 3 (35615185796247) false).map Grid.toRows)
def box254_gram17_left : Option (Grid 12) := box254_gram17_leftRows.map Grid.ofRows
theorem box254_gram17_left_eq : splitChild? (encodedSigns sides) box254_gram17_run0 0 0 1 3 (35615185796247) false = box254_gram17_left := by decide +kernel

def box254_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram17_run0 0 0 1 3 (35615185796247) true).map Grid.toRows)
def box254_gram17_right : Option (Grid 12) := box254_gram17_rightRows.map Grid.ofRows
theorem box254_gram17_right_eq : splitChild? (encodedSigns sides) box254_gram17_run0 0 0 1 3 (35615185796247) true = box254_gram17_right := by decide +kernel

def box254_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram17_left.bind (run (encodedSigns sides) 32 0x4097b18681959485a57432647154b893928391832183a0537082867273816381b3718731763175318431643175909170a7307310819571549183908370828672738187317631753181959183738163818731))).map Grid.toRows)
def box254_gram18_run0 : Option (Grid 12) := box254_gram18_run0Rows.map Grid.ofRows
theorem box254_gram18_run0_eq : (box254_gram17_left.bind (run (encodedSigns sides) 32 0x4097b18681959485a57432647154b893928391832183a0537082867273816381b3718731763175318431643175909170a7307310819571549183908370828672738187317631753181959183738163818731)) = box254_gram18_run0 := by decide +kernel

def box254_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram18_run0.bind (run (encodedSigns sides) 9 0x4097b18681959485a57432647154b8939283))).map Grid.toRows)
def box254_gram18_run32 : Option (Grid 12) := box254_gram18_run32Rows.map Grid.ofRows
theorem box254_gram18_run32_eq : (box254_gram18_run0.bind (run (encodedSigns sides) 9 0x4097b18681959485a57432647154b8939283)) = box254_gram18_run32 := by decide +kernel

theorem box254_gram18_run : box254_gram17_left.bind (run (encodedSigns sides) 41 0x4097b18681959485a57432647154b893928391832183a0537082867273816381b3718731763175318431643175909170a7307310819571549183908370828672738187317631753181959183738163818731) = box254_gram18_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x4097b18681959485a57432647154b893928391832183a0537082867273816381b3718731763175318431643175909170a7307310819571549183908370828672738187317631753181959183738163818731 box254_gram18_run0_eq (box254_gram18_run32_eq)

def box254_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram18_run32 0 0 3 5 (-136174498456631) false).map Grid.toRows)
def box254_gram18_left : Option (Grid 12) := box254_gram18_leftRows.map Grid.ofRows
theorem box254_gram18_left_eq : splitChild? (encodedSigns sides) box254_gram18_run32 0 0 3 5 (-136174498456631) false = box254_gram18_left := by decide +kernel

def box254_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram18_run32 0 0 3 5 (-136174498456631) true).map Grid.toRows)
def box254_gram18_right : Option (Grid 12) := box254_gram18_rightRows.map Grid.ofRows
theorem box254_gram18_right_eq : splitChild? (encodedSigns sides) box254_gram18_run32 0 0 3 5 (-136174498456631) true = box254_gram18_right := by decide +kernel

def box254_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram17_right.bind (run (encodedSigns sides) 4 0x6081803181959183))).map Grid.toRows)
def box254_gram23_run0 : Option (Grid 12) := box254_gram23_run0Rows.map Grid.ofRows
theorem box254_gram23_run0_eq : (box254_gram17_right.bind (run (encodedSigns sides) 4 0x6081803181959183)) = box254_gram23_run0 := by decide +kernel

theorem box254_gram23_run : box254_gram17_right.bind (run (encodedSigns sides) 4 0x6081803181959183) = box254_gram23_run0 :=
  box254_gram23_run0_eq

def box254_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram23_run0 0 0 3 5 (-136174498456631) false).map Grid.toRows)
def box254_gram23_left : Option (Grid 12) := box254_gram23_leftRows.map Grid.ofRows
theorem box254_gram23_left_eq : splitChild? (encodedSigns sides) box254_gram23_run0 0 0 3 5 (-136174498456631) false = box254_gram23_left := by decide +kernel

def box254_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram23_run0 0 0 3 5 (-136174498456631) true).map Grid.toRows)
def box254_gram23_right : Option (Grid 12) := box254_gram23_rightRows.map Grid.ofRows
theorem box254_gram23_right_eq : splitChild? (encodedSigns sides) box254_gram23_run0 0 0 3 5 (-136174498456631) true = box254_gram23_right := by decide +kernel

def box254_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram23_left.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a581958095a985a8938493918390837082b891738163818451a541b8a5819580959485849391839083a9539853a1539153a053805371437381b071435187315031))).map Grid.toRows)
def box254_gram24_run0 : Option (Grid 12) := box254_gram24_run0Rows.map Grid.ofRows
theorem box254_gram24_run0_eq : (box254_gram23_left.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a581958095a985a8938493918390837082b891738163818451a541b8a5819580959485849391839083a9539853a1539153a053805371437381b071435187315031)) = box254_gram24_run0 := by decide +kernel

def box254_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram24_run0.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a5))).map Grid.toRows)
def box254_gram24_run32 : Option (Grid 12) := box254_gram24_run32Rows.map Grid.ofRows
theorem box254_gram24_run32_eq : (box254_gram24_run0.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a5)) = box254_gram24_run32 := by decide +kernel

def box254_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram24_run32.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394))).map Grid.toRows)
def box254_gram24_run64 : Option (Grid 12) := box254_gram24_run64Rows.map Grid.ofRows
theorem box254_gram24_run64_eq : (box254_gram24_run32.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394)) = box254_gram24_run64 := by decide +kernel

def box254_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram24_run64.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b0))).map Grid.toRows)
def box254_gram24_run96 : Option (Grid 12) := box254_gram24_run96Rows.map Grid.ofRows
theorem box254_gram24_run96_eq : (box254_gram24_run64.bind (run (encodedSigns sides) 32 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b0)) = box254_gram24_run96 := by decide +kernel

def box254_gram24_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram24_run96.bind (run (encodedSigns sides) 7 0xb186a186b0a57394639471547643))).map Grid.toRows)
def box254_gram24_run128 : Option (Grid 12) := box254_gram24_run128Rows.map Grid.ofRows
theorem box254_gram24_run128_eq : (box254_gram24_run96.bind (run (encodedSigns sides) 7 0xb186a186b0a57394639471547643)) = box254_gram24_run128 := by decide +kernel

theorem box254_gram24_run : box254_gram23_left.bind (run (encodedSigns sides) 135 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a581958095a985a8938493918390837082b891738163818451a541b8a5819580959485849391839083a9539853a1539153a053805371437381b071435187315031) = box254_gram24_run128 :=
  run_from_eq (encodedSigns sides) 32 103 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a581958095a985a8938493918390837082b891738163818451a541b8a5819580959485849391839083a9539853a1539153a053805371437381b071435187315031 box254_gram24_run0_eq (run_from_eq (encodedSigns sides) 32 71 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394715491837643708286729681738163818451a54197b08790b5907590b186a186b0a581959485a8939183908376437082867276316431803197b08790b590b0a5 box254_gram24_run32_eq (run_from_eq (encodedSigns sides) 32 39 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5819573946394715491839083764370828672b891968173816381a54176316431803197b08790b5907590a186b0a5819594856394 box254_gram24_run64_eq (run_from_eq (encodedSigns sides) 32 7 0xb186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b08790b5907590b186a186b0a5739463947154764370828672b891968173816381b871a5417631643197b0 box254_gram24_run96_eq (box254_gram24_run128_eq))))

def box254_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram24_run128 0 0 1 3 (38202699800238) false).map Grid.toRows)
def box254_gram24_left : Option (Grid 12) := box254_gram24_leftRows.map Grid.ofRows
theorem box254_gram24_left_eq : splitChild? (encodedSigns sides) box254_gram24_run128 0 0 1 3 (38202699800238) false = box254_gram24_left := by decide +kernel

def box254_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram24_run128 0 0 1 3 (38202699800238) true).map Grid.toRows)
def box254_gram24_right : Option (Grid 12) := box254_gram24_rightRows.map Grid.ofRows
theorem box254_gram24_right_eq : splitChild? (encodedSigns sides) box254_gram24_run128 0 0 1 3 (38202699800238) true = box254_gram24_right := by decide +kernel

def box254_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram23_right.bind (run (encodedSigns sides) 10 0xa964968164319485845184318195918398536381))).map Grid.toRows)
def box254_gram29_run0 : Option (Grid 12) := box254_gram29_run0Rows.map Grid.ofRows
theorem box254_gram29_run0_eq : (box254_gram23_right.bind (run (encodedSigns sides) 10 0xa964968164319485845184318195918398536381)) = box254_gram29_run0 := by decide +kernel

theorem box254_gram29_run : box254_gram23_right.bind (run (encodedSigns sides) 10 0xa964968164319485845184318195918398536381) = box254_gram29_run0 :=
  box254_gram29_run0_eq

def box254_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram29_run0 0 0 1 3 (38202699800238) false).map Grid.toRows)
def box254_gram29_left : Option (Grid 12) := box254_gram29_leftRows.map Grid.ofRows
theorem box254_gram29_left_eq : splitChild? (encodedSigns sides) box254_gram29_run0 0 0 1 3 (38202699800238) false = box254_gram29_left := by decide +kernel

def box254_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram29_run0 0 0 1 3 (38202699800238) true).map Grid.toRows)
def box254_gram29_right : Option (Grid 12) := box254_gram29_rightRows.map Grid.ofRows
theorem box254_gram29_right_eq : splitChild? (encodedSigns sides) box254_gram29_run0 0 0 1 3 (38202699800238) true = box254_gram29_right := by decide +kernel

def box254_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram29_right.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b18681959485918390837643714370828672b89173816381b071763184316431803140318790b186819591839083915371437082b891738163814351803150318790))).map Grid.toRows)
def box254_gram35_run0 : Option (Grid 12) := box254_gram35_run0Rows.map Grid.ofRows
theorem box254_gram35_run0_eq : (box254_gram29_right.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b18681959485918390837643714370828672b89173816381b071763184316431803140318790b186819591839083915371437082b891738163814351803150318790)) = box254_gram35_run0 := by decide +kernel

def box254_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run0.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b186))).map Grid.toRows)
def box254_gram35_run32 : Option (Grid 12) := box254_gram35_run32Rows.map Grid.ofRows
theorem box254_gram35_run32_eq : (box254_gram35_run0.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b186)) = box254_gram35_run32 := by decide +kernel

def box254_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run32.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b1868195948573947154))).map Grid.toRows)
def box254_gram35_run64 : Option (Grid 12) := box254_gram35_run64Rows.map Grid.ofRows
theorem box254_gram35_run64_eq : (box254_gram35_run32.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b1868195948573947154)) = box254_gram35_run64 := by decide +kernel

def box254_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run64.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031))).map Grid.toRows)
def box254_gram35_run96 : Option (Grid 12) := box254_gram35_run96Rows.map Grid.ofRows
theorem box254_gram35_run96_eq : (box254_gram35_run64.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031)) = box254_gram35_run96 := by decide +kernel

def box254_gram35_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run96.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b071))).map Grid.toRows)
def box254_gram35_run128 : Option (Grid 12) := box254_gram35_run128Rows.map Grid.ofRows
theorem box254_gram35_run128_eq : (box254_gram35_run96.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b071)) = box254_gram35_run128 := by decide +kernel

def box254_gram35_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run128.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b590))).map Grid.toRows)
def box254_gram35_run160 : Option (Grid 12) := box254_gram35_run160Rows.map Grid.ofRows
theorem box254_gram35_run160_eq : (box254_gram35_run128.bind (run (encodedSigns sides) 32 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b590)) = box254_gram35_run160 := by decide +kernel

def box254_gram35_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram35_run160.bind (run (encodedSigns sides) 25 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186))).map Grid.toRows)
def box254_gram35_run192 : Option (Grid 12) := box254_gram35_run192Rows.map Grid.ofRows
theorem box254_gram35_run192_eq : (box254_gram35_run160.bind (run (encodedSigns sides) 25 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186)) = box254_gram35_run192 := by decide +kernel

theorem box254_gram35_run : box254_gram29_right.bind (run (encodedSigns sides) 217 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b18681959485918390837643714370828672b89173816381b071763184316431803140318790b186819591839083915371437082b891738163814351803150318790) = box254_gram35_run192 :=
  run_from_eq (encodedSigns sides) 32 185 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b18681959485918390837643714370828672b89173816381b071763184316431803140318790b186819591839083915371437082b891738163814351803150318790 box254_gram35_run0_eq (run_from_eq (encodedSigns sides) 32 153 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b18681959485739471549183764386727062b89173816381b871b07197b087907590b186819591839083764386727062b891b0717631843164318031603197b0b09173816381b871b186 box254_gram35_run32_eq (run_from_eq (encodedSigns sides) 32 121 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031603197b08790b5907590a730b18681957394715491839083764386727062b89173816381b871b071763164318031603197b087907590b1868195948573947154 box254_gram35_run64_eq (run_from_eq (encodedSigns sides) 32 89 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b07176316431603197b08790b59075903280a730a230b186b0a5a98594857394a5747154a8939183a953764386727062b89173816381b871b0717631843164318031 box254_gram35_run96_eq (run_from_eq (encodedSigns sides) 32 57 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b5907590a730b186b0a57394a574715486727062b891968173816381b871b071763197b08790b5907590a730b0a57394a5747154928376438672706273816381b071 box254_gram35_run128_eq (run_from_eq (encodedSigns sides) 32 25 0xa6b84297b186b0a57394a57492647154a893a95386727062b89173816381b871b071763197b08790b5907590a7304297b186b0a57394a57492647154867273816381b871b071763197b08790b5907590a7304297b186b0a57394a57471548672b89173816381b871b071763197b08790b590 box254_gram35_run160_eq (box254_gram35_run192_eq))))))

def box254_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram35_run192 0 0 2 11 (140240048824237) false).map Grid.toRows)
def box254_gram35_left : Option (Grid 12) := box254_gram35_leftRows.map Grid.ofRows
theorem box254_gram35_left_eq : splitChild? (encodedSigns sides) box254_gram35_run192 0 0 2 11 (140240048824237) false = box254_gram35_left := by decide +kernel

def box254_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram35_run192 0 0 2 11 (140240048824237) true).map Grid.toRows)
def box254_gram35_right : Option (Grid 12) := box254_gram35_rightRows.map Grid.ofRows
theorem box254_gram35_right_eq : splitChild? (encodedSigns sides) box254_gram35_run192 0 0 2 11 (140240048824237) true = box254_gram35_right := by decide +kernel

def box254_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram16_right.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b891738163818451504187317631a9504097b18681958095a98594857154b8939183908380537381638175318431b031403181958095985391537381b371435150418731))).map Grid.toRows)
def box254_gram38_run0 : Option (Grid 12) := box254_gram38_run0Rows.map Grid.ofRows
theorem box254_gram38_run0_eq : (box254_gram16_right.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b891738163818451504187317631a9504097b18681958095a98594857154b8939183908380537381638175318431b031403181958095985391537381b371435150418731)) = box254_gram38_run0 := by decide +kernel

def box254_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram38_run0.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b8917381))).map Grid.toRows)
def box254_gram38_run32 : Option (Grid 12) := box254_gram38_run32Rows.map Grid.ofRows
theorem box254_gram38_run32_eq : (box254_gram38_run0.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b8917381)) = box254_gram38_run32 := by decide +kernel

def box254_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram38_run32.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b07184515041873176317531))).map Grid.toRows)
def box254_gram38_run64 : Option (Grid 12) := box254_gram38_run64Rows.map Grid.ofRows
theorem box254_gram38_run64_eq : (box254_gram38_run32.bind (run (encodedSigns sides) 32 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b07184515041873176317531)) = box254_gram38_run64 := by decide +kernel

def box254_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram38_run64.bind (run (encodedSigns sides) 5 0x4097b186819580957154))).map Grid.toRows)
def box254_gram38_run96 : Option (Grid 12) := box254_gram38_run96Rows.map Grid.ofRows
theorem box254_gram38_run96_eq : (box254_gram38_run64.bind (run (encodedSigns sides) 5 0x4097b186819580957154)) = box254_gram38_run96 := by decide +kernel

theorem box254_gram38_run : box254_gram16_right.bind (run (encodedSigns sides) 101 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b891738163818451504187317631a9504097b18681958095a98594857154b8939183908380537381638175318431b031403181958095985391537381b371435150418731) = box254_gram38_run96 :=
  run_from_eq (encodedSigns sides) 32 69 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b891738163818451504187317631a9504097b18681958095a98594857154b8939183908380537381638175318431b031403181958095985391537381b371435150418731 box254_gram38_run0_eq (run_from_eq (encodedSigns sides) 32 37 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b0718451504187317631753197b04097b1868195809594857154918370828672b89173816381b071845150417631753175909170a7304097b1868195948591839083805370828672b8917381 box254_gram38_run32_eq (run_from_eq (encodedSigns sides) 32 5 0x4097b1868195809571549083a95370828672b89173816381b37150417631753197b0759091704097b18680959485a5747154908370828672b89173816381b07184515041873176317531 box254_gram38_run64_eq (box254_gram38_run96_eq)))

def box254_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram38_run96 0 0 1 3 (35615185796247) false).map Grid.toRows)
def box254_gram38_left : Option (Grid 12) := box254_gram38_leftRows.map Grid.ofRows
theorem box254_gram38_left_eq : splitChild? (encodedSigns sides) box254_gram38_run96 0 0 1 3 (35615185796247) false = box254_gram38_left := by decide +kernel

def box254_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram38_run96 0 0 1 3 (35615185796247) true).map Grid.toRows)
def box254_gram38_right : Option (Grid 12) := box254_gram38_rightRows.map Grid.ofRows
theorem box254_gram38_right_eq : splitChild? (encodedSigns sides) box254_gram38_run96 0 0 1 3 (35615185796247) true = box254_gram38_right := by decide +kernel

def box254_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram38_right.bind (run (encodedSigns sides) 32 0xb18681959485715470828672b8916381b071873176317531843175903280a730b1869183908370828672b8917381638176318031819571549183867273816381435176317531))).map Grid.toRows)
def box254_gram40_run0 : Option (Grid 12) := box254_gram40_run0Rows.map Grid.ofRows
theorem box254_gram40_run0_eq : (box254_gram38_right.bind (run (encodedSigns sides) 32 0xb18681959485715470828672b8916381b071873176317531843175903280a730b1869183908370828672b8917381638176318031819571549183867273816381435176317531)) = box254_gram40_run0 := by decide +kernel

def box254_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram40_run0.bind (run (encodedSigns sides) 3 0xb18681959485))).map Grid.toRows)
def box254_gram40_run32 : Option (Grid 12) := box254_gram40_run32Rows.map Grid.ofRows
theorem box254_gram40_run32_eq : (box254_gram40_run0.bind (run (encodedSigns sides) 3 0xb18681959485)) = box254_gram40_run32 := by decide +kernel

theorem box254_gram40_run : box254_gram38_right.bind (run (encodedSigns sides) 35 0xb18681959485715470828672b8916381b071873176317531843175903280a730b1869183908370828672b8917381638176318031819571549183867273816381435176317531) = box254_gram40_run32 :=
  run_from_eq (encodedSigns sides) 32 3 0xb18681959485715470828672b8916381b071873176317531843175903280a730b1869183908370828672b8917381638176318031819571549183867273816381435176317531 box254_gram40_run0_eq (box254_gram40_run32_eq)

def box254_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram40_run32 0 0 3 5 (-130779491929483) false).map Grid.toRows)
def box254_gram40_left : Option (Grid 12) := box254_gram40_leftRows.map Grid.ofRows
theorem box254_gram40_left_eq : splitChild? (encodedSigns sides) box254_gram40_run32 0 0 3 5 (-130779491929483) false = box254_gram40_left := by decide +kernel

def box254_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram40_run32 0 0 3 5 (-130779491929483) true).map Grid.toRows)
def box254_gram40_right : Option (Grid 12) := box254_gram40_rightRows.map Grid.ofRows
theorem box254_gram40_right_eq : splitChild? (encodedSigns sides) box254_gram40_run32 0 0 3 5 (-130779491929483) true = box254_gram40_right := by decide +kernel

def box254_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram40_left.bind (run (encodedSigns sides) 30 0xa79391839083708286726381b07187317631b18681958095a9859485a893918390837082b89173816381b8718451b3a581958095a985918390839853))).map Grid.toRows)
def box254_gram41_run0 : Option (Grid 12) := box254_gram41_run0Rows.map Grid.ofRows
theorem box254_gram41_run0_eq : (box254_gram40_left.bind (run (encodedSigns sides) 30 0xa79391839083708286726381b07187317631b18681958095a9859485a893918390837082b89173816381b8718451b3a581958095a985918390839853)) = box254_gram41_run0 := by decide +kernel

theorem box254_gram41_run : box254_gram40_left.bind (run (encodedSigns sides) 30 0xa79391839083708286726381b07187317631b18681958095a9859485a893918390837082b89173816381b8718451b3a581958095a985918390839853) = box254_gram41_run0 :=
  box254_gram41_run0_eq

def box254_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram41_run0 0 0 1 3 (38202699800238) false).map Grid.toRows)
def box254_gram41_left : Option (Grid 12) := box254_gram41_leftRows.map Grid.ofRows
theorem box254_gram41_left_eq : splitChild? (encodedSigns sides) box254_gram41_run0 0 0 1 3 (38202699800238) false = box254_gram41_left := by decide +kernel

def box254_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram41_run0 0 0 1 3 (38202699800238) true).map Grid.toRows)
def box254_gram41_right : Option (Grid 12) := box254_gram41_rightRows.map Grid.ofRows
theorem box254_gram41_right_eq : splitChild? (encodedSigns sides) box254_gram41_run0 0 0 1 3 (38202699800238) true = box254_gram41_right := by decide +kernel

def box254_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram41_right.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b0715041763184318031403197b08790b5907590b18681957154a89391839083a153a943a14370828672b89173816381b871b0714351873176318031503197b07590))).map Grid.toRows)
def box254_gram43_run0 : Option (Grid 12) := box254_gram43_run0Rows.map Grid.ofRows
theorem box254_gram43_run0_eq : (box254_gram41_right.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b0715041763184318031403197b08790b5907590b18681957154a89391839083a153a943a14370828672b89173816381b871b0714351873176318031503197b07590)) = box254_gram43_run0 := by decide +kernel

def box254_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run0.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b071))).map Grid.toRows)
def box254_gram43_run32 : Option (Grid 12) := box254_gram43_run32Rows.map Grid.ofRows
theorem box254_gram43_run32_eq : (box254_gram43_run0.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b071)) = box254_gram43_run32 := by decide +kernel

def box254_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run32.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a543))).map Grid.toRows)
def box254_gram43_run64 : Option (Grid 12) := box254_gram43_run64Rows.map Grid.ofRows
theorem box254_gram43_run64_eq : (box254_gram43_run32.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a543)) = box254_gram43_run64 := by decide +kernel

def box254_gram43_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run64.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a581959485))).map Grid.toRows)
def box254_gram43_run96 : Option (Grid 12) := box254_gram43_run96Rows.map Grid.ofRows
theorem box254_gram43_run96_eq : (box254_gram43_run64.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a581959485)) = box254_gram43_run96 := by decide +kernel

def box254_gram43_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run96.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394))).map Grid.toRows)
def box254_gram43_run128 : Option (Grid 12) := box254_gram43_run128Rows.map Grid.ofRows
theorem box254_gram43_run128_eq : (box254_gram43_run96.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394)) = box254_gram43_run128 := by decide +kernel

def box254_gram43_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run128.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a893))).map Grid.toRows)
def box254_gram43_run160 : Option (Grid 12) := box254_gram43_run160Rows.map Grid.ofRows
theorem box254_gram43_run160_eq : (box254_gram43_run128.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a893)) = box254_gram43_run160 := by decide +kernel

def box254_gram43_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run160.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943))).map Grid.toRows)
def box254_gram43_run192 : Option (Grid 12) := box254_gram43_run192Rows.map Grid.ofRows
theorem box254_gram43_run192_eq : (box254_gram43_run160.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943)) = box254_gram43_run192 := by decide +kernel

def box254_gram43_run224Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run192.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672))).map Grid.toRows)
def box254_gram43_run224 : Option (Grid 12) := box254_gram43_run224Rows.map Grid.ofRows
theorem box254_gram43_run224_eq : (box254_gram43_run192.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672)) = box254_gram43_run224 := by decide +kernel

def box254_gram43_run256Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run224.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381))).map Grid.toRows)
def box254_gram43_run256 : Option (Grid 12) := box254_gram43_run256Rows.map Grid.ofRows
theorem box254_gram43_run256_eq : (box254_gram43_run224.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381)) = box254_gram43_run256 := by decide +kernel

def box254_gram43_run288Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run256.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381))).map Grid.toRows)
def box254_gram43_run288 : Option (Grid 12) := box254_gram43_run288Rows.map Grid.ofRows
theorem box254_gram43_run288_eq : (box254_gram43_run256.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381)) = box254_gram43_run288 := by decide +kernel

def box254_gram43_run320Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run288.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071))).map Grid.toRows)
def box254_gram43_run320 : Option (Grid 12) := box254_gram43_run320Rows.map Grid.ofRows
theorem box254_gram43_run320_eq : (box254_gram43_run288.bind (run (encodedSigns sides) 32 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071)) = box254_gram43_run320 := by decide +kernel

def box254_gram43_run352Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram43_run320.bind (run (encodedSigns sides) 21 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071))).map Grid.toRows)
def box254_gram43_run352 : Option (Grid 12) := box254_gram43_run352Rows.map Grid.ofRows
theorem box254_gram43_run352_eq : (box254_gram43_run320.bind (run (encodedSigns sides) 21 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071)) = box254_gram43_run352 := by decide +kernel

theorem box254_gram43_run : box254_gram41_right.bind (run (encodedSigns sides) 373 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b0715041763184318031403197b08790b5907590b18681957154a89391839083a153a943a14370828672b89173816381b871b0714351873176318031503197b07590) = box254_gram43_run352 :=
  run_from_eq (encodedSigns sides) 32 341 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b0715041763184318031403197b08790b5907590b18681957154a89391839083a153a943a14370828672b89173816381b871b0714351873176318031503197b07590 box254_gram43_run0_eq (run_from_eq (encodedSigns sides) 32 309 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a54370828672b89173816381b871b07176318431803197b08790b5907590b186b0a581959485a574715491839083a05370828672b891a781968173816381b871b071 box254_gram43_run32_eq (run_from_eq (encodedSigns sides) 32 277 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a58195948573947154a89391839083a94370828672b89173816381b871b071763184316431803197b08790b5907590a6b8b186b0a5819594857154a89391839083a943a543 box254_gram43_run64_eq (run_from_eq (encodedSigns sides) 32 245 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394a5747154a89392839183a943a14370828672a78173816381b871b07150417631843164318031403197b08790b59075903280a6b843a6b186a186b0a581959485 box254_gram43_run96_eq (run_from_eq (encodedSigns sides) 32 213 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a8939083a943a14370828672a78173816381b871b0715041763184316431a0318031403197b08790b59075903280a6b8429743a6b186a186b8a5b0a5819594857394 box254_gram43_run128_eq (run_from_eq (encodedSigns sides) 32 181 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943a14370828672a78173816381b871b0715041763184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a594857394a57492647154a893 box254_gram43_run160_eq (run_from_eq (encodedSigns sides) 32 149 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672a781968173816381b871b071b4515041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a594857394a574a26492647154a893a943 box254_gram43_run192_eq (run_from_eq (encodedSigns sides) 32 117 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381b871b0715041763184316431a031403197b08790b5907590a6b8429743a6b186a186b8a5b0a59485a7b47394a574a26492647154a893a943a143a08270828672 box254_gram43_run224_eq (run_from_eq (encodedSigns sides) 32 85 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a143a08270828672a7816381 box254_gram43_run256_eq (run_from_eq (encodedSigns sides) 32 53 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b59075909250a230a6b852a8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381 box254_gram43_run288_eq (run_from_eq (encodedSigns sides) 32 21 0xa6b852a843a6b186a186b8a5b0a59485a574a2647154a893a943a14386a2a0827082a7816381b871b071504184316431a031403197b08790b5907590a230a6b8429743a6b186a186b8a5b0a59485a574a26492647154a893a943a14386a2a0827082a7816381b871b071 box254_gram43_run320_eq (box254_gram43_run352_eq)))))))))))

def box254_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram43_run352 0 0 2 11 (142694430717450) false).map Grid.toRows)
def box254_gram43_left : Option (Grid 12) := box254_gram43_leftRows.map Grid.ofRows
theorem box254_gram43_left_eq : splitChild? (encodedSigns sides) box254_gram43_run352 0 0 2 11 (142694430717450) false = box254_gram43_left := by decide +kernel

def box254_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram43_run352 0 0 2 11 (142694430717450) true).map Grid.toRows)
def box254_gram43_right : Option (Grid 12) := box254_gram43_rightRows.map Grid.ofRows
theorem box254_gram43_right_eq : splitChild? (encodedSigns sides) box254_gram43_run352 0 0 2 11 (142694430717450) true = box254_gram43_right := by decide +kernel

def box254_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram15_right.bind (run (encodedSigns sides) 15 0x9083b891504180314031b1a881959183a153915380534351804150414031))).map Grid.toRows)
def box254_gram47_run0 : Option (Grid 12) := box254_gram47_run0Rows.map Grid.ofRows
theorem box254_gram47_run0_eq : (box254_gram15_right.bind (run (encodedSigns sides) 15 0x9083b891504180314031b1a881959183a153915380534351804150414031)) = box254_gram47_run0 := by decide +kernel

theorem box254_gram47_run : box254_gram15_right.bind (run (encodedSigns sides) 15 0x9083b891504180314031b1a881959183a153915380534351804150414031) = box254_gram47_run0 :=
  box254_gram47_run0_eq

def box254_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram47_run0 0 0 3 5 (-133476995193057) false).map Grid.toRows)
def box254_gram47_left : Option (Grid 12) := box254_gram47_leftRows.map Grid.ofRows
theorem box254_gram47_left_eq : splitChild? (encodedSigns sides) box254_gram47_run0 0 0 3 5 (-133476995193057) false = box254_gram47_left := by decide +kernel

def box254_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram47_run0 0 0 3 5 (-133476995193057) true).map Grid.toRows)
def box254_gram47_right : Option (Grid 12) := box254_gram47_rightRows.map Grid.ofRows
theorem box254_gram47_right_eq : splitChild? (encodedSigns sides) box254_gram47_run0 0 0 3 5 (-133476995193057) true = box254_gram47_right := by decide +kernel

def box254_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram47_right.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a5819580959485715491839083708273816381b071a541843180318790b5907590b186a186819580957154b0a38493918390839853915380537082b381b071503187907590))).map Grid.toRows)
def box254_gram51_run0 : Option (Grid 12) := box254_gram51_run0Rows.map Grid.ofRows
theorem box254_gram51_run0_eq : (box254_gram47_right.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a5819580959485715491839083708273816381b071a541843180318790b5907590b186a186819580957154b0a38493918390839853915380537082b381b071503187907590)) = box254_gram51_run0 := by decide +kernel

def box254_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run0.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a581958095))).map Grid.toRows)
def box254_gram51_run32 : Option (Grid 12) := box254_gram51_run32Rows.map Grid.ofRows
theorem box254_gram51_run32_eq : (box254_gram51_run0.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a581958095)) = box254_gram51_run32 := by decide +kernel

def box254_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run32.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672))).map Grid.toRows)
def box254_gram51_run64 : Option (Grid 12) := box254_gram51_run64Rows.map Grid.ofRows
theorem box254_gram51_run64_eq : (box254_gram51_run32.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672)) = box254_gram51_run64 := by decide +kernel

def box254_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run64.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381))).map Grid.toRows)
def box254_gram51_run96 : Option (Grid 12) := box254_gram51_run96Rows.map Grid.ofRows
theorem box254_gram51_run96_eq : (box254_gram51_run64.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381)) = box254_gram51_run96 := by decide +kernel

def box254_gram51_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run96.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631))).map Grid.toRows)
def box254_gram51_run128 : Option (Grid 12) := box254_gram51_run128Rows.map Grid.ofRows
theorem box254_gram51_run128_eq : (box254_gram51_run96.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631)) = box254_gram51_run128 := by decide +kernel

def box254_gram51_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run128.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b0))).map Grid.toRows)
def box254_gram51_run160 : Option (Grid 12) := box254_gram51_run160Rows.map Grid.ofRows
theorem box254_gram51_run160_eq : (box254_gram51_run128.bind (run (encodedSigns sides) 32 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b0)) = box254_gram51_run160 := by decide +kernel

def box254_gram51_run192Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_run160.bind (run (encodedSigns sides) 15 0xb18681959485609471549183908370828672b89196816381b07184517631))).map Grid.toRows)
def box254_gram51_run192 : Option (Grid 12) := box254_gram51_run192Rows.map Grid.ofRows
theorem box254_gram51_run192_eq : (box254_gram51_run160.bind (run (encodedSigns sides) 15 0xb18681959485609471549183908370828672b89196816381b07184517631)) = box254_gram51_run192 := by decide +kernel

theorem box254_gram51_run : box254_gram47_right.bind (run (encodedSigns sides) 207 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a5819580959485715491839083708273816381b071a541843180318790b5907590b186a186819580957154b0a38493918390839853915380537082b381b071503187907590) = box254_gram51_run192 :=
  run_from_eq (encodedSigns sides) 32 175 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a5819580959485715491839083708273816381b071a541843180318790b5907590b186a186819580957154b0a38493918390839853915380537082b381b071503187907590 box254_gram51_run0_eq (run_from_eq (encodedSigns sides) 32 143 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b0879075907310b18681958095715484939183908370828672b89173816381b0717631803197b0879075907350b8a5b0a581958095 box254_gram51_run32_eq (run_from_eq (encodedSigns sides) 32 111 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672 box254_gram51_run64_eq (run_from_eq (encodedSigns sides) 32 79 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381 box254_gram51_run96_eq (run_from_eq (encodedSigns sides) 32 47 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186819571549183908370828672b8916381b0717631 box254_gram51_run128_eq (run_from_eq (encodedSigns sides) 32 15 0xb18681959485609471549183908370828672b89196816381b07184517631803197b08790759073507310b186819571549183908370828672b8916381b0717631803197b08790759073507310b186715470828672b8916381b071763197b0 box254_gram51_run160_eq (box254_gram51_run192_eq))))))

def box254_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram51_run192 0 0 1 3 (45965241812213) false).map Grid.toRows)
def box254_gram51_left : Option (Grid 12) := box254_gram51_leftRows.map Grid.ofRows
theorem box254_gram51_left_eq : splitChild? (encodedSigns sides) box254_gram51_run192 0 0 1 3 (45965241812213) false = box254_gram51_left := by decide +kernel

def box254_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram51_run192 0 0 1 3 (45965241812213) true).map Grid.toRows)
def box254_gram51_right : Option (Grid 12) := box254_gram51_rightRows.map Grid.ofRows
theorem box254_gram51_right_eq : splitChild? (encodedSigns sides) box254_gram51_run192 0 0 1 3 (45965241812213) true = box254_gram51_right := by decide +kernel

def box254_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram51_left.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431803197b0879075907310b186819571549183908370828672b8916381b0717631803197b0879075907310b1868195918390837082867263814351763180315031))).map Grid.toRows)
def box254_gram52_run0 : Option (Grid 12) := box254_gram52_run0Rows.map Grid.ofRows
theorem box254_gram52_run0_eq : (box254_gram51_left.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431803197b0879075907310b186819571549183908370828672b8916381b0717631803197b0879075907310b1868195918390837082867263814351763180315031)) = box254_gram52_run0 := by decide +kernel

def box254_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram52_run0.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431))).map Grid.toRows)
def box254_gram52_run32 : Option (Grid 12) := box254_gram52_run32Rows.map Grid.ofRows
theorem box254_gram52_run32_eq : (box254_gram52_run0.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431)) = box254_gram52_run32 := by decide +kernel

def box254_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram52_run32.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590))).map Grid.toRows)
def box254_gram52_run64 : Option (Grid 12) := box254_gram52_run64Rows.map Grid.ofRows
theorem box254_gram52_run64_eq : (box254_gram52_run32.bind (run (encodedSigns sides) 32 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590)) = box254_gram52_run64 := by decide +kernel

def box254_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram52_run64.bind (run (encodedSigns sides) 20 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b0717590))).map Grid.toRows)
def box254_gram52_run96 : Option (Grid 12) := box254_gram52_run96Rows.map Grid.ofRows
theorem box254_gram52_run96_eq : (box254_gram52_run64.bind (run (encodedSigns sides) 20 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b0717590)) = box254_gram52_run96 := by decide +kernel

theorem box254_gram52_run : box254_gram51_left.bind (run (encodedSigns sides) 116 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431803197b0879075907310b186819571549183908370828672b8916381b0717631803197b0879075907310b1868195918390837082867263814351763180315031) = box254_gram52_run96 :=
  run_from_eq (encodedSigns sides) 32 84 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431803197b0879075907310b186819571549183908370828672b8916381b0717631803197b0879075907310b1868195918390837082867263814351763180315031 box254_gram52_run0_eq (run_from_eq (encodedSigns sides) 32 52 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590b18681959485739471549183908370828672b8916381b07176318431803197b0879075907310b1868195948571549183908370828672b8916381b07176318431 box254_gram52_run32_eq (run_from_eq (encodedSigns sides) 32 20 0xb186715486727062b8916381b0717631603175907310b186739471548672763197b06381b07175907310b1868195948573947154918390838672b89176318431803197b075907310b1868195948573947154918390838672b8916381b07176318431803197b07590 box254_gram52_run64_eq (box254_gram52_run96_eq)))

def box254_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram52_run96 0 0 3 5 (-130779491929483) false).map Grid.toRows)
def box254_gram52_left : Option (Grid 12) := box254_gram52_leftRows.map Grid.ofRows
theorem box254_gram52_left_eq : splitChild? (encodedSigns sides) box254_gram52_run96 0 0 3 5 (-130779491929483) false = box254_gram52_left := by decide +kernel

def box254_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram52_run96 0 0 3 5 (-130779491929483) true).map Grid.toRows)
def box254_gram52_right : Option (Grid 12) := box254_gram52_rightRows.map Grid.ofRows
theorem box254_gram52_right_eq : splitChild? (encodedSigns sides) box254_gram52_run96 0 0 3 5 (-130779491929483) true = box254_gram52_right := by decide +kernel

def box254_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box254_gram59_run0 : Option (Grid 12) := box254_gram59_run0Rows.map Grid.ofRows
theorem box254_gram59_run0_eq : (box254_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box254_gram59_run0 := by decide +kernel

theorem box254_gram59_run : box254_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box254_gram59_run0 :=
  box254_gram59_run0_eq

def box254_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram59_run0 0 0 1 3 (51140269820196) false).map Grid.toRows)
def box254_gram59_left : Option (Grid 12) := box254_gram59_leftRows.map Grid.ofRows
theorem box254_gram59_left_eq : splitChild? (encodedSigns sides) box254_gram59_run0 0 0 1 3 (51140269820196) false = box254_gram59_left := by decide +kernel

def box254_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram59_run0 0 0 1 3 (51140269820196) true).map Grid.toRows)
def box254_gram59_right : Option (Grid 12) := box254_gram59_rightRows.map Grid.ofRows
theorem box254_gram59_right_eq : splitChild? (encodedSigns sides) box254_gram59_run0 0 0 1 3 (51140269820196) true = box254_gram59_right := by decide +kernel

def box254_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310))).map Grid.toRows)
def box254_gram60_run0 : Option (Grid 12) := box254_gram60_run0Rows.map Grid.ofRows
theorem box254_gram60_run0_eq : (box254_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310)) = box254_gram60_run0 := by decide +kernel

theorem box254_gram60_run : box254_gram59_left.bind (run (encodedSigns sides) 4 0x8095504140317310) = box254_gram60_run0 :=
  box254_gram60_run0_eq

def box254_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram60_run0 0 0 3 5 (-114001800356426) false).map Grid.toRows)
def box254_gram60_left : Option (Grid 12) := box254_gram60_leftRows.map Grid.ofRows
theorem box254_gram60_left_eq : splitChild? (encodedSigns sides) box254_gram60_run0 0 0 3 5 (-114001800356426) false = box254_gram60_left := by decide +kernel

def box254_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram60_run0 0 0 3 5 (-114001800356426) true).map Grid.toRows)
def box254_gram60_right : Option (Grid 12) := box254_gram60_rightRows.map Grid.ofRows
theorem box254_gram60_right_eq : splitChild? (encodedSigns sides) box254_gram60_run0 0 0 3 5 (-114001800356426) true = box254_gram60_right := by decide +kernel

def box254_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram60_left.bind (run (encodedSigns sides) 23 0x819571549183708287317531819591837381638187318195918381959183819591837590b3a590839853a0538053))).map Grid.toRows)
def box254_gram61_run0 : Option (Grid 12) := box254_gram61_run0Rows.map Grid.ofRows
theorem box254_gram61_run0_eq : (box254_gram60_left.bind (run (encodedSigns sides) 23 0x819571549183708287317531819591837381638187318195918381959183819591837590b3a590839853a0538053)) = box254_gram61_run0 := by decide +kernel

theorem box254_gram61_run : box254_gram60_left.bind (run (encodedSigns sides) 23 0x819571549183708287317531819591837381638187318195918381959183819591837590b3a590839853a0538053) = box254_gram61_run0 :=
  box254_gram61_run0_eq

def box254_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram61_run0 0 0 1 3 (40790213804230) false).map Grid.toRows)
def box254_gram61_left : Option (Grid 12) := box254_gram61_leftRows.map Grid.ofRows
theorem box254_gram61_left_eq : splitChild? (encodedSigns sides) box254_gram61_run0 0 0 1 3 (40790213804230) false = box254_gram61_left := by decide +kernel

def box254_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram61_run0 0 0 1 3 (40790213804230) true).map Grid.toRows)
def box254_gram61_right : Option (Grid 12) := box254_gram61_rightRows.map Grid.ofRows
theorem box254_gram61_right_eq : splitChild? (encodedSigns sides) box254_gram61_run0 0 0 1 3 (40790213804230) true = box254_gram61_right := by decide +kernel

def box254_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram61_right.bind (run (encodedSigns sides) 2 0x6381b071))).map Grid.toRows)
def box254_gram63_run0 : Option (Grid 12) := box254_gram63_run0Rows.map Grid.ofRows
theorem box254_gram63_run0_eq : (box254_gram61_right.bind (run (encodedSigns sides) 2 0x6381b071)) = box254_gram63_run0 := by decide +kernel

theorem box254_gram63_run : box254_gram61_right.bind (run (encodedSigns sides) 2 0x6381b071) = box254_gram63_run0 :=
  box254_gram63_run0_eq

def box254_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram63_run0 0 0 3 5 (-121041894511168) false).map Grid.toRows)
def box254_gram63_left : Option (Grid 12) := box254_gram63_leftRows.map Grid.ofRows
theorem box254_gram63_left_eq : splitChild? (encodedSigns sides) box254_gram63_run0 0 0 3 5 (-121041894511168) false = box254_gram63_left := by decide +kernel

def box254_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram63_run0 0 0 3 5 (-121041894511168) true).map Grid.toRows)
def box254_gram63_right : Option (Grid 12) := box254_gram63_rightRows.map Grid.ofRows
theorem box254_gram63_right_eq : splitChild? (encodedSigns sides) box254_gram63_run0 0 0 3 5 (-121041894511168) true = box254_gram63_right := by decide +kernel

def box254_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram63_left.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590b186819580957154918370828672b89173816381763197b087907590b0a39083708287318031b186b3a581958095b893918390839853a153a053805343515031))).map Grid.toRows)
def box254_gram64_run0 : Option (Grid 12) := box254_gram64_run0Rows.map Grid.ofRows
theorem box254_gram64_run0_eq : (box254_gram63_left.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590b186819580957154918370828672b89173816381763197b087907590b0a39083708287318031b186b3a581958095b893918390839853a153a053805343515031)) = box254_gram64_run0 := by decide +kernel

def box254_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram64_run0.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590))).map Grid.toRows)
def box254_gram64_run32 : Option (Grid 12) := box254_gram64_run32Rows.map Grid.ofRows
theorem box254_gram64_run32_eq : (box254_gram64_run0.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590)) = box254_gram64_run32 := by decide +kernel

def box254_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram64_run32.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b186819580957154))).map Grid.toRows)
def box254_gram64_run64 : Option (Grid 12) := box254_gram64_run64Rows.map Grid.ofRows
theorem box254_gram64_run64_eq : (box254_gram64_run32.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b186819580957154)) = box254_gram64_run64 := by decide +kernel

def box254_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram64_run64.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071))).map Grid.toRows)
def box254_gram64_run96 : Option (Grid 12) := box254_gram64_run96Rows.map Grid.ofRows
theorem box254_gram64_run96_eq : (box254_gram64_run64.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071)) = box254_gram64_run96 := by decide +kernel

def box254_gram64_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram64_run96.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b071))).map Grid.toRows)
def box254_gram64_run128 : Option (Grid 12) := box254_gram64_run128Rows.map Grid.ofRows
theorem box254_gram64_run128_eq : (box254_gram64_run96.bind (run (encodedSigns sides) 32 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b071)) = box254_gram64_run128 := by decide +kernel

def box254_gram64_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram64_run128.bind (run (encodedSigns sides) 1 0xb186))).map Grid.toRows)
def box254_gram64_run160 : Option (Grid 12) := box254_gram64_run160Rows.map Grid.ofRows
theorem box254_gram64_run160_eq : (box254_gram64_run128.bind (run (encodedSigns sides) 1 0xb186)) = box254_gram64_run160 := by decide +kernel

theorem box254_gram64_run : box254_gram63_left.bind (run (encodedSigns sides) 161 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590b186819580957154918370828672b89173816381763197b087907590b0a39083708287318031b186b3a581958095b893918390839853a153a053805343515031) = box254_gram64_run160 :=
  run_from_eq (encodedSigns sides) 32 129 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590b186819580957154918370828672b89173816381763197b087907590b0a39083708287318031b186b3a581958095b893918390839853a153a053805343515031 box254_gram64_run0_eq (run_from_eq (encodedSigns sides) 32 97 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b1868195809571549183908370828672b891738163816081b0717631803197b087907590b18681957154b0a39183908370828672b891b38173816381b0717631803197b087907590 box254_gram64_run32_eq (run_from_eq (encodedSigns sides) 32 65 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071763197b087907590b18671547082867273816381b071763197b0879075907154908370828672b89173816381b0717631803197b087907590b186819580957154 box254_gram64_run64_eq (run_from_eq (encodedSigns sides) 32 33 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b07176318431803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681957154918370828672b89173816381b071 box254_gram64_run96_eq (run_from_eq (encodedSigns sides) 32 1 0xb186715470828672b8916381b071763197b087907590b186715470828672b89173816381b071763197b087907590b18694857154908370828672b89173816381b071 box254_gram64_run128_eq (box254_gram64_run160_eq)))))

def box254_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram64_run160 0 0 1 3 (45965241812213) false).map Grid.toRows)
def box254_gram64_left : Option (Grid 12) := box254_gram64_leftRows.map Grid.ofRows
theorem box254_gram64_left_eq : splitChild? (encodedSigns sides) box254_gram64_run160 0 0 1 3 (45965241812213) false = box254_gram64_left := by decide +kernel

def box254_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram64_run160 0 0 1 3 (45965241812213) true).map Grid.toRows)
def box254_gram64_right : Option (Grid 12) := box254_gram64_rightRows.map Grid.ofRows
theorem box254_gram64_right_eq : splitChild? (encodedSigns sides) box254_gram64_run160 0 0 1 3 (45965241812213) true = box254_gram64_right := by decide +kernel

def box254_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram59_right.bind (run (encodedSigns sides) 2 0x50414031))).map Grid.toRows)
def box254_gram75_run0 : Option (Grid 12) := box254_gram75_run0Rows.map Grid.ofRows
theorem box254_gram75_run0_eq : (box254_gram59_right.bind (run (encodedSigns sides) 2 0x50414031)) = box254_gram75_run0 := by decide +kernel

theorem box254_gram75_run : box254_gram59_right.bind (run (encodedSigns sides) 2 0x50414031) = box254_gram75_run0 :=
  box254_gram75_run0_eq

def box254_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram75_run0 0 0 3 5 (-114001800356426) false).map Grid.toRows)
def box254_gram75_left : Option (Grid 12) := box254_gram75_leftRows.map Grid.ofRows
theorem box254_gram75_left_eq : splitChild? (encodedSigns sides) box254_gram75_run0 0 0 3 5 (-114001800356426) false = box254_gram75_left := by decide +kernel

def box254_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram75_run0 0 0 3 5 (-114001800356426) true).map Grid.toRows)
def box254_gram75_right : Option (Grid 12) := box254_gram75_rightRows.map Grid.ofRows
theorem box254_gram75_right_eq : splitChild? (encodedSigns sides) box254_gram75_run0 0 0 3 5 (-114001800356426) true = box254_gram75_right := by decide +kernel

def box254_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram75_right.bind (run (encodedSigns sides) 25 0x8053809590838095908380959083809590838095908380959083809590838095908380959083809590838095985390538053))).map Grid.toRows)
def box254_gram83_run0 : Option (Grid 12) := box254_gram83_run0Rows.map Grid.ofRows
theorem box254_gram83_run0_eq : (box254_gram75_right.bind (run (encodedSigns sides) 25 0x8053809590838095908380959083809590838095908380959083809590838095908380959083809590838095985390538053)) = box254_gram83_run0 := by decide +kernel

theorem box254_gram83_run : box254_gram75_right.bind (run (encodedSigns sides) 25 0x8053809590838095908380959083809590838095908380959083809590838095908380959083809590838095985390538053) = box254_gram83_run0 :=
  box254_gram83_run0_eq

def box254_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram83_run0 0 0 1 3 (61490325836162) false).map Grid.toRows)
def box254_gram83_left : Option (Grid 12) := box254_gram83_leftRows.map Grid.ofRows
theorem box254_gram83_left_eq : splitChild? (encodedSigns sides) box254_gram83_run0 0 0 1 3 (61490325836162) false = box254_gram83_left := by decide +kernel

def box254_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram83_run0 0 0 1 3 (61490325836162) true).map Grid.toRows)
def box254_gram83_right : Option (Grid 12) := box254_gram83_rightRows.map Grid.ofRows
theorem box254_gram83_right_eq : splitChild? (encodedSigns sides) box254_gram83_run0 0 0 1 3 (61490325836162) true = box254_gram83_right := by decide +kernel

theorem box254_gram103_run : box254_gram1_right.bind (run (encodedSigns sides) 0 0x0) = box254_gram1_right :=
  run_from_zero (encodedSigns sides) 0 box254_gram1_right

def box254_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram1_right 0 0 1 3 (71840381852128) false).map Grid.toRows)
def box254_gram103_left : Option (Grid 12) := box254_gram103_leftRows.map Grid.ofRows
theorem box254_gram103_left_eq : splitChild? (encodedSigns sides) box254_gram1_right 0 0 1 3 (71840381852128) false = box254_gram103_left := by decide +kernel

def box254_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram1_right 0 0 1 3 (71840381852128) true).map Grid.toRows)
def box254_gram103_right : Option (Grid 12) := box254_gram103_rightRows.map Grid.ofRows
theorem box254_gram103_right_eq : splitChild? (encodedSigns sides) box254_gram1_right 0 0 1 3 (71840381852128) true = box254_gram103_right := by decide +kernel

def box254_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281))).map Grid.toRows)
def box254_gram117_run0 : Option (Grid 12) := box254_gram117_run0Rows.map Grid.ofRows
theorem box254_gram117_run0_eq : (box254_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281)) = box254_gram117_run0 := by decide +kernel

theorem box254_gram117_run : box254_gram103_right.bind (run (encodedSigns sides) 4 0x6021213063813281) = box254_gram117_run0 :=
  box254_gram117_run0_eq

def box254_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram117_run0 0 0 3 5 (-65180884917604) false).map Grid.toRows)
def box254_gram117_left : Option (Grid 12) := box254_gram117_leftRows.map Grid.ofRows
theorem box254_gram117_left_eq : splitChild? (encodedSigns sides) box254_gram117_run0 0 0 3 5 (-65180884917604) false = box254_gram117_left := by decide +kernel

def box254_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram117_run0 0 0 3 5 (-65180884917604) true).map Grid.toRows)
def box254_gram117_right : Option (Grid 12) := box254_gram117_rightRows.map Grid.ofRows
theorem box254_gram117_right_eq : splitChild? (encodedSigns sides) box254_gram117_run0 0 0 3 5 (-65180884917604) true = box254_gram117_right := by decide +kernel

def box254_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box254_gram117_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box254_gram118_run0 : Option (Grid 12) := box254_gram118_run0Rows.map Grid.ofRows
theorem box254_gram118_run0_eq : (box254_gram117_left.bind (run (encodedSigns sides) 1 0x9853)) = box254_gram118_run0 := by decide +kernel

theorem box254_gram118_run : box254_gram117_left.bind (run (encodedSigns sides) 1 0x9853) = box254_gram118_run0 :=
  box254_gram118_run0_eq

def box254_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram118_run0 0 0 1 3 (92540493884060) false).map Grid.toRows)
def box254_gram118_left : Option (Grid 12) := box254_gram118_leftRows.map Grid.ofRows
theorem box254_gram118_left_eq : splitChild? (encodedSigns sides) box254_gram118_run0 0 0 1 3 (92540493884060) false = box254_gram118_left := by decide +kernel

def box254_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box254_gram118_run0 0 0 1 3 (92540493884060) true).map Grid.toRows)
def box254_gram118_right : Option (Grid 12) := box254_gram118_rightRows.map Grid.ofRows
theorem box254_gram118_right_eq : splitChild? (encodedSigns sides) box254_gram118_run0 0 0 1 3 (92540493884060) true = box254_gram118_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
