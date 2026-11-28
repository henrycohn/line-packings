module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 210
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box210Bounds : ScaledIntervals.Bounds := (208526092184417, 208548655084635)

def box210StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box210Bounds))).map Grid.toRows)
def box210Start : Option (Grid 12) := box210StartRows.map Grid.ofRows
theorem box210Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box210Bounds)) = box210Start := by decide +kernel

def box210_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170))).map Grid.toRows)
def box210_gram0_run0 : Option (Grid 12) := box210_gram0_run0Rows.map Grid.ofRows
theorem box210_gram0_run0_eq : (box210Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170)) = box210_gram0_run0 := by decide +kernel

def box210_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8))).map Grid.toRows)
def box210_gram0_run8 : Option (Grid 12) := box210_gram0_run8Rows.map Grid.ofRows
theorem box210_gram0_run8_eq : (box210_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8)) = box210_gram0_run8 := by decide +kernel

theorem box210_gram0_run : box210Start.bind (run (encodedSigns sides) 9 0x65a8409784a6a18673943281759031909170) = box210_gram0_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x65a8409784a6a18673943281759031909170 box210_gram0_run0_eq (box210_gram0_run8_eq)

def box210_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram0_run8 0 0 3 5 (-114206357709562) false).map Grid.toRows)
def box210_gram0_left : Option (Grid 12) := box210_gram0_leftRows.map Grid.ofRows
theorem box210_gram0_left_eq : splitChild? (encodedSigns sides) box210_gram0_run8 0 0 3 5 (-114206357709562) false = box210_gram0_left := by decide +kernel

def box210_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram0_run8 0 0 3 5 (-114206357709562) true).map Grid.toRows)
def box210_gram0_right : Option (Grid 12) := box210_gram0_rightRows.map Grid.ofRows
theorem box210_gram0_right_eq : splitChild? (encodedSigns sides) box210_gram0_run8 0 0 3 5 (-114206357709562) true = box210_gram0_right := by decide +kernel

def box210_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box210_gram1_run0 : Option (Grid 12) := box210_gram1_run0Rows.map Grid.ofRows
theorem box210_gram1_run0_eq : (box210_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box210_gram1_run0 := by decide +kernel

theorem box210_gram1_run : box210_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box210_gram1_run0 :=
  box210_gram1_run0_eq

def box210_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram1_run0 0 0 1 3 (79315423787119) false).map Grid.toRows)
def box210_gram1_left : Option (Grid 12) := box210_gram1_leftRows.map Grid.ofRows
theorem box210_gram1_left_eq : splitChild? (encodedSigns sides) box210_gram1_run0 0 0 1 3 (79315423787119) false = box210_gram1_left := by decide +kernel

def box210_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram1_run0 0 0 1 3 (79315423787119) true).map Grid.toRows)
def box210_gram1_right : Option (Grid 12) := box210_gram1_rightRows.map Grid.ofRows
theorem box210_gram1_right_eq : splitChild? (encodedSigns sides) box210_gram1_run0 0 0 1 3 (79315423787119) true = box210_gram1_right := by decide +kernel

theorem box210_gram2_run : box210_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box210_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box210_gram1_left

def box210_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram1_left 0 0 1 3 (53403338271384) false).map Grid.toRows)
def box210_gram2_left : Option (Grid 12) := box210_gram2_leftRows.map Grid.ofRows
theorem box210_gram2_left_eq : splitChild? (encodedSigns sides) box210_gram1_left 0 0 1 3 (53403338271384) false = box210_gram2_left := by decide +kernel

def box210_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram1_left 0 0 1 3 (53403338271384) true).map Grid.toRows)
def box210_gram2_right : Option (Grid 12) := box210_gram2_rightRows.map Grid.ofRows
theorem box210_gram2_right_eq : splitChild? (encodedSigns sides) box210_gram1_left 0 0 1 3 (53403338271384) true = box210_gram2_right := by decide +kernel

theorem box210_gram3_run : box210_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box210_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box210_gram2_left

def box210_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram2_left 0 0 3 5 (-134660886859358) false).map Grid.toRows)
def box210_gram3_left : Option (Grid 12) := box210_gram3_leftRows.map Grid.ofRows
theorem box210_gram3_left_eq : splitChild? (encodedSigns sides) box210_gram2_left 0 0 3 5 (-134660886859358) false = box210_gram3_left := by decide +kernel

def box210_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram2_left 0 0 3 5 (-134660886859358) true).map Grid.toRows)
def box210_gram3_right : Option (Grid 12) := box210_gram3_rightRows.map Grid.ofRows
theorem box210_gram3_right_eq : splitChild? (encodedSigns sides) box210_gram2_left 0 0 3 5 (-134660886859358) true = box210_gram3_right := by decide +kernel

def box210_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram3_left.bind (run (encodedSigns sides) 3 0xa153a0534053))).map Grid.toRows)
def box210_gram4_run0 : Option (Grid 12) := box210_gram4_run0Rows.map Grid.ofRows
theorem box210_gram4_run0_eq : (box210_gram3_left.bind (run (encodedSigns sides) 3 0xa153a0534053)) = box210_gram4_run0 := by decide +kernel

theorem box210_gram4_run : box210_gram3_left.bind (run (encodedSigns sides) 3 0xa153a0534053) = box210_gram4_run0 :=
  box210_gram4_run0_eq

def box210_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram4_run0 0 0 1 3 (40447295513517) false).map Grid.toRows)
def box210_gram4_left : Option (Grid 12) := box210_gram4_leftRows.map Grid.ofRows
theorem box210_gram4_left_eq : splitChild? (encodedSigns sides) box210_gram4_run0 0 0 1 3 (40447295513517) false = box210_gram4_left := by decide +kernel

def box210_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram4_run0 0 0 1 3 (40447295513517) true).map Grid.toRows)
def box210_gram4_right : Option (Grid 12) := box210_gram4_rightRows.map Grid.ofRows
theorem box210_gram4_right_eq : splitChild? (encodedSigns sides) box210_gram4_run0 0 0 1 3 (40447295513517) true = box210_gram4_right := by decide +kernel

def box210_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram4_left.bind (run (encodedSigns sides) 4 0x4351534150417310))).map Grid.toRows)
def box210_gram5_run0 : Option (Grid 12) := box210_gram5_run0Rows.map Grid.ofRows
theorem box210_gram5_run0_eq : (box210_gram4_left.bind (run (encodedSigns sides) 4 0x4351534150417310)) = box210_gram5_run0 := by decide +kernel

theorem box210_gram5_run : box210_gram4_left.bind (run (encodedSigns sides) 4 0x4351534150417310) = box210_gram5_run0 :=
  box210_gram5_run0_eq

def box210_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram5_run0 0 0 3 5 (-142844207470915) false).map Grid.toRows)
def box210_gram5_left : Option (Grid 12) := box210_gram5_leftRows.map Grid.ofRows
theorem box210_gram5_left_eq : splitChild? (encodedSigns sides) box210_gram5_run0 0 0 3 5 (-142844207470915) false = box210_gram5_left := by decide +kernel

def box210_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram5_run0 0 0 3 5 (-142844207470915) true).map Grid.toRows)
def box210_gram5_right : Option (Grid 12) := box210_gram5_rightRows.map Grid.ofRows
theorem box210_gram5_right_eq : splitChild? (encodedSigns sides) box210_gram5_run0 0 0 3 5 (-142844207470915) true = box210_gram5_right := by decide +kernel

def box210_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram5_right.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a8938493918390837143738163818731843181958095a985b8939183985391539143))).map Grid.toRows)
def box210_gram9_run0 : Option (Grid 12) := box210_gram9_run0Rows.map Grid.ofRows
theorem box210_gram9_run0_eq : (box210_gram5_right.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a8938493918390837143738163818731843181958095a985b8939183985391539143)) = box210_gram9_run0 := by decide +kernel

def box210_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram9_run0.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a89384939183908371437381638187318431))).map Grid.toRows)
def box210_gram9_run8 : Option (Grid 12) := box210_gram9_run8Rows.map Grid.ofRows
theorem box210_gram9_run8_eq : (box210_gram9_run0.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a89384939183908371437381638187318431)) = box210_gram9_run8 := by decide +kernel

def box210_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram9_run8.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a893))).map Grid.toRows)
def box210_gram9_run16 : Option (Grid 12) := box210_gram9_run16Rows.map Grid.ofRows
theorem box210_gram9_run16_eq : (box210_gram9_run8.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a893)) = box210_gram9_run16 := by decide +kernel

def box210_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram9_run16.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b891968173818731))).map Grid.toRows)
def box210_gram9_run24 : Option (Grid 12) := box210_gram9_run24Rows.map Grid.ofRows
theorem box210_gram9_run24_eq : (box210_gram9_run16.bind (run (encodedSigns sides) 8 0xb186b8a5819594856394918371438672b891968173818731)) = box210_gram9_run24 := by decide +kernel

def box210_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram9_run24.bind (run (encodedSigns sides) 4 0xb186b8a581959485))).map Grid.toRows)
def box210_gram9_run32 : Option (Grid 12) := box210_gram9_run32Rows.map Grid.ofRows
theorem box210_gram9_run32_eq : (box210_gram9_run24.bind (run (encodedSigns sides) 4 0xb186b8a581959485)) = box210_gram9_run32 := by decide +kernel

theorem box210_gram9_run : box210_gram5_right.bind (run (encodedSigns sides) 36 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a8938493918390837143738163818731843181958095a985b8939183985391539143) = box210_gram9_run32 :=
  run_from_eq (encodedSigns sides) 8 28 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a8938493918390837143738163818731843181958095a985b8939183985391539143 box210_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 20 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a89384939183908371437381638187318431 box210_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 12 0xb186b8a5819594856394918371438672b8919681738187317631843164314097b18681959485a893 box210_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 4 0xb186b8a5819594856394918371438672b891968173818731 box210_gram9_run24_eq (box210_gram9_run32_eq))))

def box210_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram9_run32 0 0 1 3 (33969274134583) false).map Grid.toRows)
def box210_gram9_left : Option (Grid 12) := box210_gram9_leftRows.map Grid.ofRows
theorem box210_gram9_left_eq : splitChild? (encodedSigns sides) box210_gram9_run32 0 0 1 3 (33969274134583) false = box210_gram9_left := by decide +kernel

def box210_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram9_run32 0 0 1 3 (33969274134583) true).map Grid.toRows)
def box210_gram9_right : Option (Grid 12) := box210_gram9_rightRows.map Grid.ofRows
theorem box210_gram9_right_eq : splitChild? (encodedSigns sides) box210_gram9_run32 0 0 1 3 (33969274134583) true = box210_gram9_right := by decide +kernel

def box210_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box210_gram19_run0 : Option (Grid 12) := box210_gram19_run0Rows.map Grid.ofRows
theorem box210_gram19_run0_eq : (box210_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box210_gram19_run0 := by decide +kernel

theorem box210_gram19_run : box210_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box210_gram19_run0 :=
  box210_gram19_run0_eq

def box210_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram19_run0 0 0 1 3 (40447295513517) false).map Grid.toRows)
def box210_gram19_left : Option (Grid 12) := box210_gram19_leftRows.map Grid.ofRows
theorem box210_gram19_left_eq : splitChild? (encodedSigns sides) box210_gram19_run0 0 0 1 3 (40447295513517) false = box210_gram19_left := by decide +kernel

def box210_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram19_run0 0 0 1 3 (40447295513517) true).map Grid.toRows)
def box210_gram19_right : Option (Grid 12) := box210_gram19_rightRows.map Grid.ofRows
theorem box210_gram19_right_eq : splitChild? (encodedSigns sides) box210_gram19_run0 0 0 1 3 (40447295513517) true = box210_gram19_right := by decide +kernel

theorem box210_gram46_run : box210_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box210_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box210_gram0_right

def box210_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram0_right 0 0 1 3 (113035525629633) false).map Grid.toRows)
def box210_gram46_left : Option (Grid 12) := box210_gram46_leftRows.map Grid.ofRows
theorem box210_gram46_left_eq : splitChild? (encodedSigns sides) box210_gram0_right 0 0 1 3 (113035525629633) false = box210_gram46_left := by decide +kernel

def box210_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram0_right 0 0 1 3 (113035525629633) true).map Grid.toRows)
def box210_gram46_right : Option (Grid 12) := box210_gram46_rightRows.map Grid.ofRows
theorem box210_gram46_right_eq : splitChild? (encodedSigns sides) box210_gram0_right 0 0 1 3 (113035525629633) true = box210_gram46_right := by decide +kernel

theorem box210_gram47_run : box210_gram46_left.bind (run (encodedSigns sides) 0 0x0) = box210_gram46_left :=
  run_from_zero (encodedSigns sides) 0 box210_gram46_left

def box210_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram46_left 0 0 3 5 (-70848805232606) false).map Grid.toRows)
def box210_gram47_left : Option (Grid 12) := box210_gram47_leftRows.map Grid.ofRows
theorem box210_gram47_left_eq : splitChild? (encodedSigns sides) box210_gram46_left 0 0 3 5 (-70848805232606) false = box210_gram47_left := by decide +kernel

def box210_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram46_left 0 0 3 5 (-70848805232606) true).map Grid.toRows)
def box210_gram47_right : Option (Grid 12) := box210_gram47_rightRows.map Grid.ofRows
theorem box210_gram47_right_eq : splitChild? (encodedSigns sides) box210_gram46_left 0 0 3 5 (-70848805232606) true = box210_gram47_right := by decide +kernel

theorem box210_gram48_run : box210_gram47_left.bind (run (encodedSigns sides) 0 0x0) = box210_gram47_left :=
  run_from_zero (encodedSigns sides) 0 box210_gram47_left

def box210_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram47_left 0 0 1 3 (70263389192641) false).map Grid.toRows)
def box210_gram48_left : Option (Grid 12) := box210_gram48_leftRows.map Grid.ofRows
theorem box210_gram48_left_eq : splitChild? (encodedSigns sides) box210_gram47_left 0 0 1 3 (70263389192641) false = box210_gram48_left := by decide +kernel

def box210_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram47_left 0 0 1 3 (70263389192641) true).map Grid.toRows)
def box210_gram48_right : Option (Grid 12) := box210_gram48_rightRows.map Grid.ofRows
theorem box210_gram48_right_eq : splitChild? (encodedSigns sides) box210_gram47_left 0 0 1 3 (70263389192641) true = box210_gram48_right := by decide +kernel

def box210_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram48_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box210_gram49_run0 : Option (Grid 12) := box210_gram49_run0Rows.map Grid.ofRows
theorem box210_gram49_run0_eq : (box210_gram48_left.bind (run (encodedSigns sides) 2 0x73106310)) = box210_gram49_run0 := by decide +kernel

theorem box210_gram49_run : box210_gram48_left.bind (run (encodedSigns sides) 2 0x73106310) = box210_gram49_run0 :=
  box210_gram49_run0_eq

def box210_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram49_run0 0 0 3 5 (-92527581471084) false).map Grid.toRows)
def box210_gram49_left : Option (Grid 12) := box210_gram49_leftRows.map Grid.ofRows
theorem box210_gram49_left_eq : splitChild? (encodedSigns sides) box210_gram49_run0 0 0 3 5 (-92527581471084) false = box210_gram49_left := by decide +kernel

def box210_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram49_run0 0 0 3 5 (-92527581471084) true).map Grid.toRows)
def box210_gram49_right : Option (Grid 12) := box210_gram49_rightRows.map Grid.ofRows
theorem box210_gram49_right_eq : splitChild? (encodedSigns sides) box210_gram49_run0 0 0 3 5 (-92527581471084) true = box210_gram49_right := by decide +kernel

def box210_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box210_gram48_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box210_gram66_run0 : Option (Grid 12) := box210_gram66_run0Rows.map Grid.ofRows
theorem box210_gram66_run0_eq : (box210_gram48_right.bind (run (encodedSigns sides) 2 0x63813281)) = box210_gram66_run0 := by decide +kernel

theorem box210_gram66_run : box210_gram48_right.bind (run (encodedSigns sides) 2 0x63813281) = box210_gram66_run0 :=
  box210_gram66_run0_eq

def box210_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram66_run0 0 0 3 5 (-92527581471084) false).map Grid.toRows)
def box210_gram66_left : Option (Grid 12) := box210_gram66_leftRows.map Grid.ofRows
theorem box210_gram66_left_eq : splitChild? (encodedSigns sides) box210_gram66_run0 0 0 3 5 (-92527581471084) false = box210_gram66_left := by decide +kernel

def box210_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box210_gram66_run0 0 0 3 5 (-92527581471084) true).map Grid.toRows)
def box210_gram66_right : Option (Grid 12) := box210_gram66_rightRows.map Grid.ofRows
theorem box210_gram66_right_eq : splitChild? (encodedSigns sides) box210_gram66_run0 0 0 3 5 (-92527581471084) true = box210_gram66_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
