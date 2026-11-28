module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 248
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box248Bounds : ScaledIntervals.Bounds := (209383482392724, 209406045292942)

def box248StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box248Bounds))).map Grid.toRows)
def box248Start : Option (Grid 12) := box248StartRows.map Grid.ofRows
theorem box248Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box248Bounds)) = box248Start := by decide +kernel

def box248_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186739431909170))).map Grid.toRows)
def box248_gram0_run0 : Option (Grid 12) := box248_gram0_run0Rows.map Grid.ofRows
theorem box248_gram0_run0_eq : (box248Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186739431909170)) = box248_gram0_run0 := by decide +kernel

theorem box248_gram0_run : box248Start.bind (run (encodedSigns sides) 7 0x65a8409784a6a186739431909170) = box248_gram0_run0 :=
  box248_gram0_run0_eq

def box248_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram0_run0 0 0 3 5 (-113238560629058) false).map Grid.toRows)
def box248_gram0_left : Option (Grid 12) := box248_gram0_leftRows.map Grid.ofRows
theorem box248_gram0_left_eq : splitChild? (encodedSigns sides) box248_gram0_run0 0 0 3 5 (-113238560629058) false = box248_gram0_left := by decide +kernel

def box248_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram0_run0 0 0 3 5 (-113238560629058) true).map Grid.toRows)
def box248_gram0_right : Option (Grid 12) := box248_gram0_rightRows.map Grid.ofRows
theorem box248_gram0_right_eq : splitChild? (encodedSigns sides) box248_gram0_run0 0 0 3 5 (-113238560629058) true = box248_gram0_right := by decide +kernel

def box248_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram0_left.bind (run (encodedSigns sides) 3 0xb3a563a53250))).map Grid.toRows)
def box248_gram1_run0 : Option (Grid 12) := box248_gram1_run0Rows.map Grid.ofRows
theorem box248_gram1_run0_eq : (box248_gram0_left.bind (run (encodedSigns sides) 3 0xb3a563a53250)) = box248_gram1_run0 := by decide +kernel

theorem box248_gram1_run : box248_gram0_left.bind (run (encodedSigns sides) 3 0xb3a563a53250) = box248_gram1_run0 :=
  box248_gram1_run0_eq

def box248_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram1_run0 0 0 1 3 (80573216165537) false).map Grid.toRows)
def box248_gram1_left : Option (Grid 12) := box248_gram1_leftRows.map Grid.ofRows
theorem box248_gram1_left_eq : splitChild? (encodedSigns sides) box248_gram1_run0 0 0 1 3 (80573216165537) false = box248_gram1_left := by decide +kernel

def box248_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram1_run0 0 0 1 3 (80573216165537) true).map Grid.toRows)
def box248_gram1_right : Option (Grid 12) := box248_gram1_rightRows.map Grid.ofRows
theorem box248_gram1_right_eq : splitChild? (encodedSigns sides) box248_gram1_run0 0 0 1 3 (80573216165537) true = box248_gram1_right := by decide +kernel

theorem box248_gram2_run : box248_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box248_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box248_gram1_left

def box248_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram1_left 0 0 1 3 (55305212902185) false).map Grid.toRows)
def box248_gram2_left : Option (Grid 12) := box248_gram2_leftRows.map Grid.ofRows
theorem box248_gram2_left_eq : splitChild? (encodedSigns sides) box248_gram1_left 0 0 1 3 (55305212902185) false = box248_gram2_left := by decide +kernel

def box248_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram1_left 0 0 1 3 (55305212902185) true).map Grid.toRows)
def box248_gram2_right : Option (Grid 12) := box248_gram2_rightRows.map Grid.ofRows
theorem box248_gram2_right_eq : splitChild? (encodedSigns sides) box248_gram1_left 0 0 1 3 (55305212902185) true = box248_gram2_right := by decide +kernel

def box248_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram2_left.bind (run (encodedSigns sides) 3 0x504140317310))).map Grid.toRows)
def box248_gram3_run0 : Option (Grid 12) := box248_gram3_run0Rows.map Grid.ofRows
theorem box248_gram3_run0_eq : (box248_gram2_left.bind (run (encodedSigns sides) 3 0x504140317310)) = box248_gram3_run0 := by decide +kernel

theorem box248_gram3_run : box248_gram2_left.bind (run (encodedSigns sides) 3 0x504140317310) = box248_gram3_run0 :=
  box248_gram3_run0_eq

def box248_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram3_run0 0 0 3 5 (-132436821859612) false).map Grid.toRows)
def box248_gram3_left : Option (Grid 12) := box248_gram3_leftRows.map Grid.ofRows
theorem box248_gram3_left_eq : splitChild? (encodedSigns sides) box248_gram3_run0 0 0 3 5 (-132436821859612) false = box248_gram3_left := by decide +kernel

def box248_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram3_run0 0 0 3 5 (-132436821859612) true).map Grid.toRows)
def box248_gram3_right : Option (Grid 12) := box248_gram3_rightRows.map Grid.ofRows
theorem box248_gram3_right_eq : splitChild? (encodedSigns sides) box248_gram3_run0 0 0 3 5 (-132436821859612) true = box248_gram3_right := by decide +kernel

def box248_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053))).map Grid.toRows)
def box248_gram4_run0 : Option (Grid 12) := box248_gram4_run0Rows.map Grid.ofRows
theorem box248_gram4_run0_eq : (box248_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053)) = box248_gram4_run0 := by decide +kernel

theorem box248_gram4_run : box248_gram3_left.bind (run (encodedSigns sides) 2 0xa0534053) = box248_gram4_run0 :=
  box248_gram4_run0_eq

def box248_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram4_run0 0 0 1 3 (42671211270509) false).map Grid.toRows)
def box248_gram4_left : Option (Grid 12) := box248_gram4_leftRows.map Grid.ofRows
theorem box248_gram4_left_eq : splitChild? (encodedSigns sides) box248_gram4_run0 0 0 1 3 (42671211270509) false = box248_gram4_left := by decide +kernel

def box248_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram4_run0 0 0 1 3 (42671211270509) true).map Grid.toRows)
def box248_gram4_right : Option (Grid 12) := box248_gram4_rightRows.map Grid.ofRows
theorem box248_gram4_right_eq : splitChild? (encodedSigns sides) box248_gram4_run0 0 0 1 3 (42671211270509) true = box248_gram4_right := by decide +kernel

def box248_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram4_left.bind (run (encodedSigns sides) 1 0x4031))).map Grid.toRows)
def box248_gram5_run0 : Option (Grid 12) := box248_gram5_run0Rows.map Grid.ofRows
theorem box248_gram5_run0_eq : (box248_gram4_left.bind (run (encodedSigns sides) 1 0x4031)) = box248_gram5_run0 := by decide +kernel

theorem box248_gram5_run : box248_gram4_left.bind (run (encodedSigns sides) 1 0x4031) = box248_gram5_run0 :=
  box248_gram5_run0_eq

def box248_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram5_run0 0 0 3 5 (-140029886730790) false).map Grid.toRows)
def box248_gram5_left : Option (Grid 12) := box248_gram5_leftRows.map Grid.ofRows
theorem box248_gram5_left_eq : splitChild? (encodedSigns sides) box248_gram5_run0 0 0 3 5 (-140029886730790) false = box248_gram5_left := by decide +kernel

def box248_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram5_run0 0 0 3 5 (-140029886730790) true).map Grid.toRows)
def box248_gram5_right : Option (Grid 12) := box248_gram5_rightRows.map Grid.ofRows
theorem box248_gram5_right_eq : splitChild? (encodedSigns sides) box248_gram5_run0 0 0 3 5 (-140029886730790) true = box248_gram5_right := by decide +kernel

def box248_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram5_right.bind (run (encodedSigns sides) 1 0x5041))).map Grid.toRows)
def box248_gram11_run0 : Option (Grid 12) := box248_gram11_run0Rows.map Grid.ofRows
theorem box248_gram11_run0_eq : (box248_gram5_right.bind (run (encodedSigns sides) 1 0x5041)) = box248_gram11_run0 := by decide +kernel

theorem box248_gram11_run : box248_gram5_right.bind (run (encodedSigns sides) 1 0x5041) = box248_gram11_run0 :=
  box248_gram11_run0_eq

def box248_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram11_run0 0 0 1 3 (36354210454671) false).map Grid.toRows)
def box248_gram11_left : Option (Grid 12) := box248_gram11_leftRows.map Grid.ofRows
theorem box248_gram11_left_eq : splitChild? (encodedSigns sides) box248_gram11_run0 0 0 1 3 (36354210454671) false = box248_gram11_left := by decide +kernel

def box248_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram11_run0 0 0 1 3 (36354210454671) true).map Grid.toRows)
def box248_gram11_right : Option (Grid 12) := box248_gram11_rightRows.map Grid.ofRows
theorem box248_gram11_right_eq : splitChild? (encodedSigns sides) box248_gram11_run0 0 0 1 3 (36354210454671) true = box248_gram11_right := by decide +kernel

def box248_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram11_left.bind (run (encodedSigns sides) 1 0x7310))).map Grid.toRows)
def box248_gram12_run0 : Option (Grid 12) := box248_gram12_run0Rows.map Grid.ofRows
theorem box248_gram12_run0_eq : (box248_gram11_left.bind (run (encodedSigns sides) 1 0x7310)) = box248_gram12_run0 := by decide +kernel

theorem box248_gram12_run : box248_gram11_left.bind (run (encodedSigns sides) 1 0x7310) = box248_gram12_run0 :=
  box248_gram12_run0_eq

def box248_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram12_run0 0 0 3 5 (-136233354295201) false).map Grid.toRows)
def box248_gram12_left : Option (Grid 12) := box248_gram12_leftRows.map Grid.ofRows
theorem box248_gram12_left_eq : splitChild? (encodedSigns sides) box248_gram12_run0 0 0 3 5 (-136233354295201) false = box248_gram12_left := by decide +kernel

def box248_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram12_run0 0 0 3 5 (-136233354295201) true).map Grid.toRows)
def box248_gram12_right : Option (Grid 12) := box248_gram12_rightRows.map Grid.ofRows
theorem box248_gram12_right_eq : splitChild? (encodedSigns sides) box248_gram12_run0 0 0 3 5 (-136233354295201) true = box248_gram12_right := by decide +kernel

def box248_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram11_right.bind (run (encodedSigns sides) 1 0x4351))).map Grid.toRows)
def box248_gram23_run0 : Option (Grid 12) := box248_gram23_run0Rows.map Grid.ofRows
theorem box248_gram23_run0_eq : (box248_gram11_right.bind (run (encodedSigns sides) 1 0x4351)) = box248_gram23_run0 := by decide +kernel

theorem box248_gram23_run : box248_gram11_right.bind (run (encodedSigns sides) 1 0x4351) = box248_gram23_run0 :=
  box248_gram23_run0_eq

def box248_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram23_run0 0 0 3 5 (-136233354295201) false).map Grid.toRows)
def box248_gram23_left : Option (Grid 12) := box248_gram23_leftRows.map Grid.ofRows
theorem box248_gram23_left_eq : splitChild? (encodedSigns sides) box248_gram23_run0 0 0 3 5 (-136233354295201) false = box248_gram23_left := by decide +kernel

def box248_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram23_run0 0 0 3 5 (-136233354295201) true).map Grid.toRows)
def box248_gram23_right : Option (Grid 12) := box248_gram23_rightRows.map Grid.ofRows
theorem box248_gram23_right_eq : splitChild? (encodedSigns sides) box248_gram23_run0 0 0 3 5 (-136233354295201) true = box248_gram23_right := by decide +kernel

def box248_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram23_right.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681958095715470828672b8917381b871763197b087907590918390837082738163816081b07180318790b0a581958095918390839853815380535031))).map Grid.toRows)
def box248_gram31_run0 : Option (Grid 12) := box248_gram31_run0Rows.map Grid.ofRows
theorem box248_gram31_run0_eq : (box248_gram23_right.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681958095715470828672b8917381b871763197b087907590918390837082738163816081b07180318790b0a581958095918390839853815380535031)) = box248_gram31_run0 := by decide +kernel

def box248_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram31_run0.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b08790))).map Grid.toRows)
def box248_gram31_run32 : Option (Grid 12) := box248_gram31_run32Rows.map Grid.ofRows
theorem box248_gram31_run32_eq : (box248_gram31_run0.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b08790)) = box248_gram31_run32 := by decide +kernel

def box248_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram31_run32.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590))).map Grid.toRows)
def box248_gram31_run64 : Option (Grid 12) := box248_gram31_run64Rows.map Grid.ofRows
theorem box248_gram31_run64_eq : (box248_gram31_run32.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590)) = box248_gram31_run64 := by decide +kernel

def box248_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram31_run64.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b0))).map Grid.toRows)
def box248_gram31_run96 : Option (Grid 12) := box248_gram31_run96Rows.map Grid.ofRows
theorem box248_gram31_run96_eq : (box248_gram31_run64.bind (run (encodedSigns sides) 32 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b0)) = box248_gram31_run96 := by decide +kernel

def box248_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram31_run96.bind (run (encodedSigns sides) 11 0xb1867394715470828672b89173816381b871b0717631))).map Grid.toRows)
def box248_gram31_run128 : Option (Grid 12) := box248_gram31_run128Rows.map Grid.ofRows
theorem box248_gram31_run128_eq : (box248_gram31_run96.bind (run (encodedSigns sides) 11 0xb1867394715470828672b89173816381b871b0717631)) = box248_gram31_run128 := by decide +kernel

theorem box248_gram31_run : box248_gram23_right.bind (run (encodedSigns sides) 139 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681958095715470828672b8917381b871763197b087907590918390837082738163816081b07180318790b0a581958095918390839853815380535031) = box248_gram31_run128 :=
  run_from_eq (encodedSigns sides) 32 107 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b087907590b18681958095715470828672b8917381b871763197b087907590918390837082738163816081b07180318790b0a581958095918390839853815380535031 box248_gram31_run0_eq (run_from_eq (encodedSigns sides) 32 75 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590b186819571549183908370828672b89173816381b871b0717631803197b087907590b186819571549183908370828672b89173816381b0717631803197b08790 box248_gram31_run32_eq (run_from_eq (encodedSigns sides) 32 43 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b087907590715491837082867273816381b0718451763197b087907590b1868195948571549183908370828672b891b871b071845176318431803197b087907590 box248_gram31_run64_eq (run_from_eq (encodedSigns sides) 32 11 0xb1867394715470828672b89173816381b871b071763197b087907590b18673947154918370828672b89173816381b871b0717631803197b087907590b18681959485739471548672b89173816381b871b071763197b0 box248_gram31_run96_eq (box248_gram31_run128_eq))))

def box248_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram31_run128 0 0 1 3 (39512710862590) false).map Grid.toRows)
def box248_gram31_left : Option (Grid 12) := box248_gram31_leftRows.map Grid.ofRows
theorem box248_gram31_left_eq : splitChild? (encodedSigns sides) box248_gram31_run128 0 0 1 3 (39512710862590) false = box248_gram31_left := by decide +kernel

def box248_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram31_run128 0 0 1 3 (39512710862590) true).map Grid.toRows)
def box248_gram31_right : Option (Grid 12) := box248_gram31_rightRows.map Grid.ofRows
theorem box248_gram31_right_eq : splitChild? (encodedSigns sides) box248_gram31_run128 0 0 1 3 (39512710862590) true = box248_gram31_right := by decide +kernel

def box248_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram31_left.bind (run (encodedSigns sides) 32 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183908370828672b89173816381b871b07176318431803197b0b5907590b18681959183908370828672b89173816381b871b07143518731763180315031a7307310))).map Grid.toRows)
def box248_gram32_run0 : Option (Grid 12) := box248_gram32_run0Rows.map Grid.ofRows
theorem box248_gram32_run0_eq : (box248_gram31_left.bind (run (encodedSigns sides) 32 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183908370828672b89173816381b871b07176318431803197b0b5907590b18681959183908370828672b89173816381b871b07143518731763180315031a7307310)) = box248_gram32_run0 := by decide +kernel

def box248_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram32_run0.bind (run (encodedSigns sides) 32 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183))).map Grid.toRows)
def box248_gram32_run32 : Option (Grid 12) := box248_gram32_run32Rows.map Grid.ofRows
theorem box248_gram32_run32_eq : (box248_gram32_run0.bind (run (encodedSigns sides) 32 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183)) = box248_gram32_run32 := by decide +kernel

def box248_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram32_run32.bind (run (encodedSigns sides) 12 0x918390837082867273816381b0717631803197b08790b186))).map Grid.toRows)
def box248_gram32_run64 : Option (Grid 12) := box248_gram32_run64Rows.map Grid.ofRows
theorem box248_gram32_run64_eq : (box248_gram32_run32.bind (run (encodedSigns sides) 12 0x918390837082867273816381b0717631803197b08790b186)) = box248_gram32_run64 := by decide +kernel

theorem box248_gram32_run : box248_gram31_left.bind (run (encodedSigns sides) 76 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183908370828672b89173816381b871b07176318431803197b0b5907590b18681959183908370828672b89173816381b871b07143518731763180315031a7307310) = box248_gram32_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183908370828672b89173816381b871b07176318431803197b0b5907590b18681959183908370828672b89173816381b871b07143518731763180315031a7307310 box248_gram32_run0_eq (run_from_eq (encodedSigns sides) 32 12 0x918390837082867273816381b0717631803197b08790b186b0a5819594856394a574a96471549183908370828672b891968173816381b871b071763184316431803197b0b5907590a730b186b0a581959485a57471549183 box248_gram32_run32_eq (box248_gram32_run64_eq))

def box248_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram32_run64 0 0 3 5 (-134335088077407) false).map Grid.toRows)
def box248_gram32_left : Option (Grid 12) := box248_gram32_leftRows.map Grid.ofRows
theorem box248_gram32_left_eq : splitChild? (encodedSigns sides) box248_gram32_run64 0 0 3 5 (-134335088077407) false = box248_gram32_left := by decide +kernel

def box248_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram32_run64 0 0 3 5 (-134335088077407) true).map Grid.toRows)
def box248_gram32_right : Option (Grid 12) := box248_gram32_rightRows.map Grid.ofRows
theorem box248_gram32_right_eq : splitChild? (encodedSigns sides) box248_gram32_run64 0 0 3 5 (-134335088077407) true = box248_gram32_right := by decide +kernel

def box248_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram3_right.bind (run (encodedSigns sides) 3 0x80959853a053))).map Grid.toRows)
def box248_gram41_run0 : Option (Grid 12) := box248_gram41_run0Rows.map Grid.ofRows
theorem box248_gram41_run0_eq : (box248_gram3_right.bind (run (encodedSigns sides) 3 0x80959853a053)) = box248_gram41_run0 := by decide +kernel

theorem box248_gram41_run : box248_gram3_right.bind (run (encodedSigns sides) 3 0x80959853a053) = box248_gram41_run0 :=
  box248_gram41_run0_eq

def box248_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram41_run0 0 0 1 3 (42671211270509) false).map Grid.toRows)
def box248_gram41_left : Option (Grid 12) := box248_gram41_leftRows.map Grid.ofRows
theorem box248_gram41_left_eq : splitChild? (encodedSigns sides) box248_gram41_run0 0 0 1 3 (42671211270509) false = box248_gram41_left := by decide +kernel

def box248_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram41_run0 0 0 1 3 (42671211270509) true).map Grid.toRows)
def box248_gram41_right : Option (Grid 12) := box248_gram41_rightRows.map Grid.ofRows
theorem box248_gram41_right_eq : splitChild? (encodedSigns sides) box248_gram41_run0 0 0 1 3 (42671211270509) true = box248_gram41_right := by decide +kernel

def box248_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram41_left.bind (run (encodedSigns sides) 32 0x43a6708273816381b37181957154918386728731763175316431803191708195918370827381638181957154918375908195918390838053504187317531403173104310))).map Grid.toRows)
def box248_gram42_run0 : Option (Grid 12) := box248_gram42_run0Rows.map Grid.ofRows
theorem box248_gram42_run0_eq : (box248_gram41_left.bind (run (encodedSigns sides) 32 0x43a6708273816381b37181957154918386728731763175316431803191708195918370827381638181957154918375908195918390838053504187317531403173104310)) = box248_gram42_run0 := by decide +kernel

def box248_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram42_run0.bind (run (encodedSigns sides) 2 0x43a67082))).map Grid.toRows)
def box248_gram42_run32 : Option (Grid 12) := box248_gram42_run32Rows.map Grid.ofRows
theorem box248_gram42_run32_eq : (box248_gram42_run0.bind (run (encodedSigns sides) 2 0x43a67082)) = box248_gram42_run32 := by decide +kernel

theorem box248_gram42_run : box248_gram41_left.bind (run (encodedSigns sides) 34 0x43a6708273816381b37181957154918386728731763175316431803191708195918370827381638181957154918375908195918390838053504187317531403173104310) = box248_gram42_run32 :=
  run_from_eq (encodedSigns sides) 32 2 0x43a6708273816381b37181957154918386728731763175316431803191708195918370827381638181957154918375908195918390838053504187317531403173104310 box248_gram42_run0_eq (box248_gram42_run32_eq)

def box248_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram42_run32 0 0 3 5 (-122837691244335) false).map Grid.toRows)
def box248_gram42_left : Option (Grid 12) := box248_gram42_leftRows.map Grid.ofRows
theorem box248_gram42_left_eq : splitChild? (encodedSigns sides) box248_gram42_run32 0 0 3 5 (-122837691244335) false = box248_gram42_left := by decide +kernel

def box248_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram42_run32 0 0 3 5 (-122837691244335) true).map Grid.toRows)
def box248_gram42_right : Option (Grid 12) := box248_gram42_rightRows.map Grid.ofRows
theorem box248_gram42_right_eq : splitChild? (encodedSigns sides) box248_gram42_run32 0 0 3 5 (-122837691244335) true = box248_gram42_right := by decide +kernel

def box248_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram42_left.bind (run (encodedSigns sides) 18 0xb1868195b893918381959183908380538195918381959183b3a5819591839853a153a053))).map Grid.toRows)
def box248_gram43_run0 : Option (Grid 12) := box248_gram43_run0Rows.map Grid.ofRows
theorem box248_gram43_run0_eq : (box248_gram42_left.bind (run (encodedSigns sides) 18 0xb1868195b893918381959183908380538195918381959183b3a5819591839853a153a053)) = box248_gram43_run0 := by decide +kernel

theorem box248_gram43_run : box248_gram42_left.bind (run (encodedSigns sides) 18 0xb1868195b893918381959183908380538195918381959183b3a5819591839853a153a053) = box248_gram43_run0 :=
  box248_gram43_run0_eq

def box248_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram43_run0 0 0 1 3 (36354210454671) false).map Grid.toRows)
def box248_gram43_left : Option (Grid 12) := box248_gram43_leftRows.map Grid.ofRows
theorem box248_gram43_left_eq : splitChild? (encodedSigns sides) box248_gram43_run0 0 0 1 3 (36354210454671) false = box248_gram43_left := by decide +kernel

def box248_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram43_run0 0 0 1 3 (36354210454671) true).map Grid.toRows)
def box248_gram43_right : Option (Grid 12) := box248_gram43_rightRows.map Grid.ofRows
theorem box248_gram43_right_eq : splitChild? (encodedSigns sides) box248_gram43_run0 0 0 1 3 (36354210454671) true = box248_gram43_right := by decide +kernel

def box248_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram43_right.bind (run (encodedSigns sides) 32 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b8917381873176317531b1867154b89173816381753171548672738194518731763175318431b0317590715491839083708273816381608143518731753180317590))).map Grid.toRows)
def box248_gram45_run0 : Option (Grid 12) := box248_gram45_run0Rows.map Grid.ofRows
theorem box248_gram45_run0_eq : (box248_gram43_right.bind (run (encodedSigns sides) 32 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b8917381873176317531b1867154b89173816381753171548672738194518731763175318431b0317590715491839083708273816381608143518731753180317590)) = box248_gram45_run0 := by decide +kernel

def box248_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram45_run0.bind (run (encodedSigns sides) 32 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b891))).map Grid.toRows)
def box248_gram45_run32 : Option (Grid 12) := box248_gram45_run32Rows.map Grid.ofRows
theorem box248_gram45_run32_eq : (box248_gram45_run0.bind (run (encodedSigns sides) 32 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b891)) = box248_gram45_run32 := by decide +kernel

def box248_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram45_run32.bind (run (encodedSigns sides) 5 0xb186a96496838672b891))).map Grid.toRows)
def box248_gram45_run64 : Option (Grid 12) := box248_gram45_run64Rows.map Grid.ofRows
theorem box248_gram45_run64_eq : (box248_gram45_run32.bind (run (encodedSigns sides) 5 0xb186a96496838672b891)) = box248_gram45_run64 := by decide +kernel

theorem box248_gram45_run : box248_gram43_right.bind (run (encodedSigns sides) 69 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b8917381873176317531b1867154b89173816381753171548672738194518731763175318431b0317590715491839083708273816381608143518731753180317590) = box248_gram45_run64 :=
  run_from_eq (encodedSigns sides) 32 37 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b8917381873176317531b1867154b89173816381753171548672738194518731763175318431b0317590715491839083708273816381608143518731753180317590 box248_gram45_run0_eq (run_from_eq (encodedSigns sides) 32 5 0xb186a96496838672b891b0717631b186b8916381b186a7938672b89176316381b371a6b8b186a8638672b8917631b8a5a985a574715473816381873175316431a730b18671548672b891 box248_gram45_run32_eq (box248_gram45_run64_eq))

def box248_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram45_run64 0 0 3 5 (-127637256551974) false).map Grid.toRows)
def box248_gram45_left : Option (Grid 12) := box248_gram45_leftRows.map Grid.ofRows
theorem box248_gram45_left_eq : splitChild? (encodedSigns sides) box248_gram45_run64 0 0 3 5 (-127637256551974) false = box248_gram45_left := by decide +kernel

def box248_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram45_run64 0 0 3 5 (-127637256551974) true).map Grid.toRows)
def box248_gram45_right : Option (Grid 12) := box248_gram45_rightRows.map Grid.ofRows
theorem box248_gram45_right_eq : splitChild? (encodedSigns sides) box248_gram45_run64 0 0 3 5 (-127637256551974) true = box248_gram45_right := by decide +kernel

theorem box248_gram51_run : box248_gram41_right.bind (run (encodedSigns sides) 0 0x0) = box248_gram41_right :=
  run_from_zero (encodedSigns sides) 0 box248_gram41_right

def box248_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram41_right 0 0 3 5 (-122837691244335) false).map Grid.toRows)
def box248_gram51_left : Option (Grid 12) := box248_gram51_leftRows.map Grid.ofRows
theorem box248_gram51_left_eq : splitChild? (encodedSigns sides) box248_gram41_right 0 0 3 5 (-122837691244335) false = box248_gram51_left := by decide +kernel

def box248_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram41_right 0 0 3 5 (-122837691244335) true).map Grid.toRows)
def box248_gram51_right : Option (Grid 12) := box248_gram51_rightRows.map Grid.ofRows
theorem box248_gram51_right_eq : splitChild? (encodedSigns sides) box248_gram41_right 0 0 3 5 (-122837691244335) true = box248_gram51_right := by decide +kernel

def box248_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram51_left.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b891803187907590b18681958095918390837082b8916381803187908195809573945031948591839083504184314031b3a581958095b1a3b89391839853a153a05390534351))).map Grid.toRows)
def box248_gram52_run0 : Option (Grid 12) := box248_gram52_run0Rows.map Grid.ofRows
theorem box248_gram52_run0_eq : (box248_gram51_left.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b891803187907590b18681958095918390837082b8916381803187908195809573945031948591839083504184314031b3a581958095b1a3b89391839853a153a05390534351)) = box248_gram52_run0 := by decide +kernel

def box248_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram52_run0.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b89180318790))).map Grid.toRows)
def box248_gram52_run32 : Option (Grid 12) := box248_gram52_run32Rows.map Grid.ofRows
theorem box248_gram52_run32_eq : (box248_gram52_run0.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b89180318790)) = box248_gram52_run32 := by decide +kernel

def box248_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram52_run32.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381))).map Grid.toRows)
def box248_gram52_run64 : Option (Grid 12) := box248_gram52_run64Rows.map Grid.ofRows
theorem box248_gram52_run64_eq : (box248_gram52_run32.bind (run (encodedSigns sides) 32 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381)) = box248_gram52_run64 := by decide +kernel

def box248_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram52_run64.bind (run (encodedSigns sides) 15 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b0))).map Grid.toRows)
def box248_gram52_run96 : Option (Grid 12) := box248_gram52_run96Rows.map Grid.ofRows
theorem box248_gram52_run96_eq : (box248_gram52_run64.bind (run (encodedSigns sides) 15 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b0)) = box248_gram52_run96 := by decide +kernel

theorem box248_gram52_run : box248_gram51_left.bind (run (encodedSigns sides) 111 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b891803187907590b18681958095918390837082b8916381803187908195809573945031948591839083504184314031b3a581958095b1a3b89391839853a153a05390534351) = box248_gram52_run96 :=
  run_from_eq (encodedSigns sides) 32 79 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b891803187907590b18681958095918390837082b8916381803187908195809573945031948591839083504184314031b3a581958095b1a3b89391839853a153a05390534351 box248_gram52_run0_eq (run_from_eq (encodedSigns sides) 32 47 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b18681957154b0a39183908370828672b891b3816381b0717631803187907590b186819580957154918390837082b89180318790 box248_gram52_run32_eq (run_from_eq (encodedSigns sides) 32 15 0xb18681957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381b0717631803197b087907590b186819580957154b0a39183908370828672b891b3816381 box248_gram52_run64_eq (box248_gram52_run96_eq)))

def box248_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram52_run96 0 0 1 3 (48988212086347) false).map Grid.toRows)
def box248_gram52_left : Option (Grid 12) := box248_gram52_leftRows.map Grid.ofRows
theorem box248_gram52_left_eq : splitChild? (encodedSigns sides) box248_gram52_run96 0 0 1 3 (48988212086347) false = box248_gram52_left := by decide +kernel

def box248_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram52_run96 0 0 1 3 (48988212086347) true).map Grid.toRows)
def box248_gram52_right : Option (Grid 12) := box248_gram52_rightRows.map Grid.ofRows
theorem box248_gram52_right_eq : splitChild? (encodedSigns sides) box248_gram52_run96 0 0 1 3 (48988212086347) true = box248_gram52_right := by decide +kernel

theorem box248_gram68_run : box248_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box248_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box248_gram0_right

def box248_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram0_right 0 0 1 3 (113215294684631) false).map Grid.toRows)
def box248_gram68_left : Option (Grid 12) := box248_gram68_leftRows.map Grid.ofRows
theorem box248_gram68_left_eq : splitChild? (encodedSigns sides) box248_gram0_right 0 0 1 3 (113215294684631) false = box248_gram68_left := by decide +kernel

def box248_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram0_right 0 0 1 3 (113215294684631) true).map Grid.toRows)
def box248_gram68_right : Option (Grid 12) := box248_gram68_rightRows.map Grid.ofRows
theorem box248_gram68_right_eq : splitChild? (encodedSigns sides) box248_gram0_right 0 0 1 3 (113215294684631) true = box248_gram68_right := by decide +kernel

theorem box248_gram69_run : box248_gram68_left.bind (run (encodedSigns sides) 0 0x0) = box248_gram68_left :=
  run_from_zero (encodedSigns sides) 0 box248_gram68_left

def box248_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram68_left 0 0 3 5 (-71637885133946) false).map Grid.toRows)
def box248_gram69_left : Option (Grid 12) := box248_gram69_leftRows.map Grid.ofRows
theorem box248_gram69_left_eq : splitChild? (encodedSigns sides) box248_gram68_left 0 0 3 5 (-71637885133946) false = box248_gram69_left := by decide +kernel

def box248_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram68_left 0 0 3 5 (-71637885133946) true).map Grid.toRows)
def box248_gram69_right : Option (Grid 12) := box248_gram69_rightRows.map Grid.ofRows
theorem box248_gram69_right_eq : splitChild? (encodedSigns sides) box248_gram68_left 0 0 3 5 (-71637885133946) true = box248_gram69_right := by decide +kernel

theorem box248_gram70_run : box248_gram69_left.bind (run (encodedSigns sides) 0 0x0) = box248_gram69_left :=
  run_from_zero (encodedSigns sides) 0 box248_gram69_left

def box248_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram69_left 0 0 1 3 (71626252161732) false).map Grid.toRows)
def box248_gram70_left : Option (Grid 12) := box248_gram70_leftRows.map Grid.ofRows
theorem box248_gram70_left_eq : splitChild? (encodedSigns sides) box248_gram69_left 0 0 1 3 (71626252161732) false = box248_gram70_left := by decide +kernel

def box248_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram69_left 0 0 1 3 (71626252161732) true).map Grid.toRows)
def box248_gram70_right : Option (Grid 12) := box248_gram70_rightRows.map Grid.ofRows
theorem box248_gram70_right_eq : splitChild? (encodedSigns sides) box248_gram69_left 0 0 1 3 (71626252161732) true = box248_gram70_right := by decide +kernel

def box248_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram70_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box248_gram71_run0 : Option (Grid 12) := box248_gram71_run0Rows.map Grid.ofRows
theorem box248_gram71_run0_eq : (box248_gram70_left.bind (run (encodedSigns sides) 2 0x73106310)) = box248_gram71_run0 := by decide +kernel

theorem box248_gram71_run : box248_gram70_left.bind (run (encodedSigns sides) 2 0x73106310) = box248_gram71_run0 :=
  box248_gram71_run0_eq

def box248_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram71_run0 0 0 3 5 (-92438222881502) false).map Grid.toRows)
def box248_gram71_left : Option (Grid 12) := box248_gram71_leftRows.map Grid.ofRows
theorem box248_gram71_left_eq : splitChild? (encodedSigns sides) box248_gram71_run0 0 0 3 5 (-92438222881502) false = box248_gram71_left := by decide +kernel

def box248_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram71_run0 0 0 3 5 (-92438222881502) true).map Grid.toRows)
def box248_gram71_right : Option (Grid 12) := box248_gram71_rightRows.map Grid.ofRows
theorem box248_gram71_right_eq : splitChild? (encodedSigns sides) box248_gram71_run0 0 0 3 5 (-92438222881502) true = box248_gram71_right := by decide +kernel

def box248_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram71_left.bind (run (encodedSigns sides) 2 0xb3a59853))).map Grid.toRows)
def box248_gram72_run0 : Option (Grid 12) := box248_gram72_run0Rows.map Grid.ofRows
theorem box248_gram72_run0_eq : (box248_gram71_left.bind (run (encodedSigns sides) 2 0xb3a59853)) = box248_gram72_run0 := by decide +kernel

theorem box248_gram72_run : box248_gram71_left.bind (run (encodedSigns sides) 2 0xb3a59853) = box248_gram72_run0 :=
  box248_gram72_run0_eq

def box248_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram72_run0 0 0 1 3 (50831730900283) false).map Grid.toRows)
def box248_gram72_left : Option (Grid 12) := box248_gram72_leftRows.map Grid.ofRows
theorem box248_gram72_left_eq : splitChild? (encodedSigns sides) box248_gram72_run0 0 0 1 3 (50831730900283) false = box248_gram72_left := by decide +kernel

def box248_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram72_run0 0 0 1 3 (50831730900283) true).map Grid.toRows)
def box248_gram72_right : Option (Grid 12) := box248_gram72_rightRows.map Grid.ofRows
theorem box248_gram72_right_eq : splitChild? (encodedSigns sides) box248_gram72_run0 0 0 1 3 (50831730900283) true = box248_gram72_right := by decide +kernel

def box248_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram72_right.bind (run (encodedSigns sides) 4 0x8095918350414031))).map Grid.toRows)
def box248_gram78_run0 : Option (Grid 12) := box248_gram78_run0Rows.map Grid.ofRows
theorem box248_gram78_run0_eq : (box248_gram72_right.bind (run (encodedSigns sides) 4 0x8095918350414031)) = box248_gram78_run0 := by decide +kernel

theorem box248_gram78_run : box248_gram72_right.bind (run (encodedSigns sides) 4 0x8095918350414031) = box248_gram78_run0 :=
  box248_gram78_run0_eq

def box248_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram78_run0 0 0 3 5 (-102838391755280) false).map Grid.toRows)
def box248_gram78_left : Option (Grid 12) := box248_gram78_leftRows.map Grid.ofRows
theorem box248_gram78_left_eq : splitChild? (encodedSigns sides) box248_gram78_run0 0 0 3 5 (-102838391755280) false = box248_gram78_left := by decide +kernel

def box248_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram78_run0 0 0 3 5 (-102838391755280) true).map Grid.toRows)
def box248_gram78_right : Option (Grid 12) := box248_gram78_rightRows.map Grid.ofRows
theorem box248_gram78_right_eq : splitChild? (encodedSigns sides) box248_gram78_run0 0 0 3 5 (-102838391755280) true = box248_gram78_right := by decide +kernel

def box248_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box248_gram70_right.bind (run (encodedSigns sides) 1 0x3281))).map Grid.toRows)
def box248_gram98_run0 : Option (Grid 12) := box248_gram98_run0Rows.map Grid.ofRows
theorem box248_gram98_run0_eq : (box248_gram70_right.bind (run (encodedSigns sides) 1 0x3281)) = box248_gram98_run0 := by decide +kernel

theorem box248_gram98_run : box248_gram70_right.bind (run (encodedSigns sides) 1 0x3281) = box248_gram98_run0 :=
  box248_gram98_run0_eq

def box248_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram98_run0 0 0 3 5 (-92438222881502) false).map Grid.toRows)
def box248_gram98_left : Option (Grid 12) := box248_gram98_leftRows.map Grid.ofRows
theorem box248_gram98_left_eq : splitChild? (encodedSigns sides) box248_gram98_run0 0 0 3 5 (-92438222881502) false = box248_gram98_left := by decide +kernel

def box248_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box248_gram98_run0 0 0 3 5 (-92438222881502) true).map Grid.toRows)
def box248_gram98_right : Option (Grid 12) := box248_gram98_rightRows.map Grid.ofRows
theorem box248_gram98_right_eq : splitChild? (encodedSigns sides) box248_gram98_run0 0 0 3 5 (-92438222881502) true = box248_gram98_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
