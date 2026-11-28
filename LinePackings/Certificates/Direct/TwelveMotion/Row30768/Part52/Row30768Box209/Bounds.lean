module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 209
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box209Bounds : ScaledIntervals.Bounds := (208503529284198, 208526092184417)

def box209StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box209Bounds))).map Grid.toRows)
def box209Start : Option (Grid 12) := box209StartRows.map Grid.ofRows
theorem box209Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box209Bounds)) = box209Start := by decide +kernel

def box209_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170))).map Grid.toRows)
def box209_gram0_run0 : Option (Grid 12) := box209_gram0_run0Rows.map Grid.ofRows
theorem box209_gram0_run0_eq : (box209Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170)) = box209_gram0_run0 := by decide +kernel

def box209_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8))).map Grid.toRows)
def box209_gram0_run8 : Option (Grid 12) := box209_gram0_run8Rows.map Grid.ofRows
theorem box209_gram0_run8_eq : (box209_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8)) = box209_gram0_run8 := by decide +kernel

theorem box209_gram0_run : box209Start.bind (run (encodedSigns sides) 9 0x65a8409784a6a18673943281759031909170) = box209_gram0_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x65a8409784a6a18673943281759031909170 box209_gram0_run0_eq (box209_gram0_run8_eq)

def box209_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram0_run8 0 0 3 5 (-114231323448529) false).map Grid.toRows)
def box209_gram0_left : Option (Grid 12) := box209_gram0_leftRows.map Grid.ofRows
theorem box209_gram0_left_eq : splitChild? (encodedSigns sides) box209_gram0_run8 0 0 3 5 (-114231323448529) false = box209_gram0_left := by decide +kernel

def box209_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram0_run8 0 0 3 5 (-114231323448529) true).map Grid.toRows)
def box209_gram0_right : Option (Grid 12) := box209_gram0_rightRows.map Grid.ofRows
theorem box209_gram0_right_eq : splitChild? (encodedSigns sides) box209_gram0_run8 0 0 3 5 (-114231323448529) true = box209_gram0_right := by decide +kernel

def box209_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box209_gram1_run0 : Option (Grid 12) := box209_gram1_run0Rows.map Grid.ofRows
theorem box209_gram1_run0_eq : (box209_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box209_gram1_run0 := by decide +kernel

theorem box209_gram1_run : box209_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box209_gram1_run0 :=
  box209_gram1_run0_eq

def box209_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram1_run0 0 0 1 3 (79282342948711) false).map Grid.toRows)
def box209_gram1_left : Option (Grid 12) := box209_gram1_leftRows.map Grid.ofRows
theorem box209_gram1_left_eq : splitChild? (encodedSigns sides) box209_gram1_run0 0 0 1 3 (79282342948711) false = box209_gram1_left := by decide +kernel

def box209_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram1_run0 0 0 1 3 (79282342948711) true).map Grid.toRows)
def box209_gram1_right : Option (Grid 12) := box209_gram1_rightRows.map Grid.ofRows
theorem box209_gram1_right_eq : splitChild? (encodedSigns sides) box209_gram1_run0 0 0 1 3 (79282342948711) true = box209_gram1_right := by decide +kernel

theorem box209_gram2_run : box209_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box209_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box209_gram1_left

def box209_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram1_left 0 0 1 3 (53353368956128) false).map Grid.toRows)
def box209_gram2_left : Option (Grid 12) := box209_gram2_leftRows.map Grid.ofRows
theorem box209_gram2_left_eq : splitChild? (encodedSigns sides) box209_gram1_left 0 0 1 3 (53353368956128) false = box209_gram2_left := by decide +kernel

def box209_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram1_left 0 0 1 3 (53353368956128) true).map Grid.toRows)
def box209_gram2_right : Option (Grid 12) := box209_gram2_rightRows.map Grid.ofRows
theorem box209_gram2_right_eq : splitChild? (encodedSigns sides) box209_gram1_left 0 0 1 3 (53353368956128) true = box209_gram2_right := by decide +kernel

theorem box209_gram3_run : box209_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box209_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box209_gram2_left

def box209_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram2_left 0 0 3 5 (-134718874539953) false).map Grid.toRows)
def box209_gram3_left : Option (Grid 12) := box209_gram3_leftRows.map Grid.ofRows
theorem box209_gram3_left_eq : splitChild? (encodedSigns sides) box209_gram2_left 0 0 3 5 (-134718874539953) false = box209_gram3_left := by decide +kernel

def box209_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram2_left 0 0 3 5 (-134718874539953) true).map Grid.toRows)
def box209_gram3_right : Option (Grid 12) := box209_gram3_rightRows.map Grid.ofRows
theorem box209_gram3_right_eq : splitChild? (encodedSigns sides) box209_gram2_left 0 0 3 5 (-134718874539953) true = box209_gram3_right := by decide +kernel

def box209_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box209_gram4_run0 : Option (Grid 12) := box209_gram4_run0Rows.map Grid.ofRows
theorem box209_gram4_run0_eq : (box209_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box209_gram4_run0 := by decide +kernel

theorem box209_gram4_run : box209_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box209_gram4_run0 :=
  box209_gram4_run0_eq

def box209_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram4_run0 0 0 1 3 (40388881959837) false).map Grid.toRows)
def box209_gram4_left : Option (Grid 12) := box209_gram4_leftRows.map Grid.ofRows
theorem box209_gram4_left_eq : splitChild? (encodedSigns sides) box209_gram4_run0 0 0 1 3 (40388881959837) false = box209_gram4_left := by decide +kernel

def box209_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram4_run0 0 0 1 3 (40388881959837) true).map Grid.toRows)
def box209_gram4_right : Option (Grid 12) := box209_gram4_rightRows.map Grid.ofRows
theorem box209_gram4_right_eq : splitChild? (encodedSigns sides) box209_gram4_run0 0 0 1 3 (40388881959837) true = box209_gram4_right := by decide +kernel

def box209_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box209_gram5_run0 : Option (Grid 12) := box209_gram5_run0Rows.map Grid.ofRows
theorem box209_gram5_run0_eq : (box209_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box209_gram5_run0 := by decide +kernel

theorem box209_gram5_run : box209_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box209_gram5_run0 :=
  box209_gram5_run0_eq

def box209_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram5_run0 0 0 3 5 (-142917722726882) false).map Grid.toRows)
def box209_gram5_left : Option (Grid 12) := box209_gram5_leftRows.map Grid.ofRows
theorem box209_gram5_left_eq : splitChild? (encodedSigns sides) box209_gram5_run0 0 0 3 5 (-142917722726882) false = box209_gram5_left := by decide +kernel

def box209_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram5_run0 0 0 3 5 (-142917722726882) true).map Grid.toRows)
def box209_gram5_right : Option (Grid 12) := box209_gram5_rightRows.map Grid.ofRows
theorem box209_gram5_right_eq : splitChild? (encodedSigns sides) box209_gram5_run0 0 0 3 5 (-142917722726882) true = box209_gram5_right := by decide +kernel

def box209_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram5_right.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b186819580957154b89391839853915375439143))).map Grid.toRows)
def box209_gram9_run0 : Option (Grid 12) := box209_gram9_run0Rows.map Grid.ofRows
theorem box209_gram9_run0_eq : (box209_gram5_right.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b186819580957154b89391839853915375439143)) = box209_gram9_run0 := by decide +kernel

def box209_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run0.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b1868195))).map Grid.toRows)
def box209_gram9_run8 : Option (Grid 12) := box209_gram9_run8Rows.map Grid.ofRows
theorem box209_gram9_run8_eq : (box209_gram9_run0.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b1868195)) = box209_gram9_run8 := by decide +kernel

def box209_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run8.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a98594858493918390838053))).map Grid.toRows)
def box209_gram9_run16 : Option (Grid 12) := box209_gram9_run16Rows.map Grid.ofRows
theorem box209_gram9_run16_eq : (box209_gram9_run8.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a98594858493918390838053)) = box209_gram9_run16 := by decide +kernel

def box209_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run16.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b186))).map Grid.toRows)
def box209_gram9_run24 : Option (Grid 12) := box209_gram9_run24Rows.map Grid.ofRows
theorem box209_gram9_run24_eq : (box209_gram9_run16.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b186)) = box209_gram9_run24 := by decide +kernel

def box209_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run24.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b891))).map Grid.toRows)
def box209_gram9_run32 : Option (Grid 12) := box209_gram9_run32Rows.map Grid.ofRows
theorem box209_gram9_run32_eq : (box209_gram9_run24.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b891)) = box209_gram9_run32 := by decide +kernel

def box209_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run32.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a9859485))).map Grid.toRows)
def box209_gram9_run40 : Option (Grid 12) := box209_gram9_run40Rows.map Grid.ofRows
theorem box209_gram9_run40_eq : (box209_gram9_run32.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a9859485)) = box209_gram9_run40 := by decide +kernel

def box209_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run40.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b8919681738163818731))).map Grid.toRows)
def box209_gram9_run48 : Option (Grid 12) := box209_gram9_run48Rows.map Grid.ofRows
theorem box209_gram9_run48_eq : (box209_gram9_run40.bind (run (encodedSigns sides) 8 0xb186819594856394a8939183714370828672b8919681738163818731)) = box209_gram9_run48 := by decide +kernel

def box209_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram9_run48.bind (run (encodedSigns sides) 6 0xb186819594856394a8939183))).map Grid.toRows)
def box209_gram9_run56 : Option (Grid 12) := box209_gram9_run56Rows.map Grid.ofRows
theorem box209_gram9_run56_eq : (box209_gram9_run48.bind (run (encodedSigns sides) 6 0xb186819594856394a8939183)) = box209_gram9_run56 := by decide +kernel

theorem box209_gram9_run : box209_gram5_right.bind (run (encodedSigns sides) 62 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b186819580957154b89391839853915375439143) = box209_gram9_run56 :=
  run_from_eq (encodedSigns sides) 8 54 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b186819580957154b89391839853915375439143 box209_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 46 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a985948584939183908380537143b8917381638187318431b1868195 box209_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 38 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b18681958095a98594858493918390838053 box209_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 30 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b8919681738187317631843164317590b186 box209_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 22 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a98594856394a89384939183908371438672b891 box209_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 14 0xb186819594856394a8939183714370828672b89196817381638187317631843164314097b1868195a9859485 box209_gram9_run40_eq (run_from_eq (encodedSigns sides) 8 6 0xb186819594856394a8939183714370828672b8919681738163818731 box209_gram9_run48_eq (box209_gram9_run56_eq)))))))

def box209_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram9_run56 0 0 1 3 (33906638461691) false).map Grid.toRows)
def box209_gram9_left : Option (Grid 12) := box209_gram9_leftRows.map Grid.ofRows
theorem box209_gram9_left_eq : splitChild? (encodedSigns sides) box209_gram9_run56 0 0 1 3 (33906638461691) false = box209_gram9_left := by decide +kernel

def box209_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram9_run56 0 0 1 3 (33906638461691) true).map Grid.toRows)
def box209_gram9_right : Option (Grid 12) := box209_gram9_rightRows.map Grid.ofRows
theorem box209_gram9_right_eq : splitChild? (encodedSigns sides) box209_gram9_run56 0 0 1 3 (33906638461691) true = box209_gram9_right := by decide +kernel

def box209_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box209_gram19_run0 : Option (Grid 12) := box209_gram19_run0Rows.map Grid.ofRows
theorem box209_gram19_run0_eq : (box209_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box209_gram19_run0 := by decide +kernel

theorem box209_gram19_run : box209_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box209_gram19_run0 :=
  box209_gram19_run0_eq

def box209_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram19_run0 0 0 1 3 (40388881959837) false).map Grid.toRows)
def box209_gram19_left : Option (Grid 12) := box209_gram19_leftRows.map Grid.ofRows
theorem box209_gram19_left_eq : splitChild? (encodedSigns sides) box209_gram19_run0 0 0 1 3 (40388881959837) false = box209_gram19_left := by decide +kernel

def box209_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram19_run0 0 0 1 3 (40388881959837) true).map Grid.toRows)
def box209_gram19_right : Option (Grid 12) := box209_gram19_rightRows.map Grid.ofRows
theorem box209_gram19_right_eq : splitChild? (encodedSigns sides) box209_gram19_run0 0 0 1 3 (40388881959837) true = box209_gram19_right := by decide +kernel

theorem box209_gram44_run : box209_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box209_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box209_gram0_right

def box209_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram0_right 0 0 1 3 (113030351784980) false).map Grid.toRows)
def box209_gram44_left : Option (Grid 12) := box209_gram44_leftRows.map Grid.ofRows
theorem box209_gram44_left_eq : splitChild? (encodedSigns sides) box209_gram0_right 0 0 1 3 (113030351784980) false = box209_gram44_left := by decide +kernel

def box209_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram0_right 0 0 1 3 (113030351784980) true).map Grid.toRows)
def box209_gram44_right : Option (Grid 12) := box209_gram44_rightRows.map Grid.ofRows
theorem box209_gram44_right_eq : splitChild? (encodedSigns sides) box209_gram0_right 0 0 1 3 (113030351784980) true = box209_gram44_right := by decide +kernel

theorem box209_gram45_run : box209_gram44_left.bind (run (encodedSigns sides) 0 0x0) = box209_gram44_left :=
  run_from_zero (encodedSigns sides) 0 box209_gram44_left

def box209_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram44_left 0 0 3 5 (-70827859206038) false).map Grid.toRows)
def box209_gram45_left : Option (Grid 12) := box209_gram45_leftRows.map Grid.ofRows
theorem box209_gram45_left_eq : splitChild? (encodedSigns sides) box209_gram44_left 0 0 3 5 (-70827859206038) false = box209_gram45_left := by decide +kernel

def box209_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram44_left 0 0 3 5 (-70827859206038) true).map Grid.toRows)
def box209_gram45_right : Option (Grid 12) := box209_gram45_rightRows.map Grid.ofRows
theorem box209_gram45_right_eq : splitChild? (encodedSigns sides) box209_gram44_left 0 0 3 5 (-70827859206038) true = box209_gram45_right := by decide +kernel

theorem box209_gram46_run : box209_gram45_left.bind (run (encodedSigns sides) 0 0x0) = box209_gram45_left :=
  run_from_zero (encodedSigns sides) 0 box209_gram45_left

def box209_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram45_left 0 0 1 3 (70227373374263) false).map Grid.toRows)
def box209_gram46_left : Option (Grid 12) := box209_gram46_leftRows.map Grid.ofRows
theorem box209_gram46_left_eq : splitChild? (encodedSigns sides) box209_gram45_left 0 0 1 3 (70227373374263) false = box209_gram46_left := by decide +kernel

def box209_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram45_left 0 0 1 3 (70227373374263) true).map Grid.toRows)
def box209_gram46_right : Option (Grid 12) := box209_gram46_rightRows.map Grid.ofRows
theorem box209_gram46_right_eq : splitChild? (encodedSigns sides) box209_gram45_left 0 0 1 3 (70227373374263) true = box209_gram46_right := by decide +kernel

def box209_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram46_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box209_gram47_run0 : Option (Grid 12) := box209_gram47_run0Rows.map Grid.ofRows
theorem box209_gram47_run0_eq : (box209_gram46_left.bind (run (encodedSigns sides) 2 0x73106310)) = box209_gram47_run0 := by decide +kernel

theorem box209_gram47_run : box209_gram46_left.bind (run (encodedSigns sides) 2 0x73106310) = box209_gram47_run0 :=
  box209_gram47_run0_eq

def box209_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram47_run0 0 0 3 5 (-92529591327284) false).map Grid.toRows)
def box209_gram47_left : Option (Grid 12) := box209_gram47_leftRows.map Grid.ofRows
theorem box209_gram47_left_eq : splitChild? (encodedSigns sides) box209_gram47_run0 0 0 3 5 (-92529591327284) false = box209_gram47_left := by decide +kernel

def box209_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram47_run0 0 0 3 5 (-92529591327284) true).map Grid.toRows)
def box209_gram47_right : Option (Grid 12) := box209_gram47_rightRows.map Grid.ofRows
theorem box209_gram47_right_eq : splitChild? (encodedSigns sides) box209_gram47_run0 0 0 3 5 (-92529591327284) true = box209_gram47_right := by decide +kernel

def box209_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box209_gram46_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box209_gram64_run0 : Option (Grid 12) := box209_gram64_run0Rows.map Grid.ofRows
theorem box209_gram64_run0_eq : (box209_gram46_right.bind (run (encodedSigns sides) 2 0x63813281)) = box209_gram64_run0 := by decide +kernel

theorem box209_gram64_run : box209_gram46_right.bind (run (encodedSigns sides) 2 0x63813281) = box209_gram64_run0 :=
  box209_gram64_run0_eq

def box209_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram64_run0 0 0 3 5 (-92529591327284) false).map Grid.toRows)
def box209_gram64_left : Option (Grid 12) := box209_gram64_leftRows.map Grid.ofRows
theorem box209_gram64_left_eq : splitChild? (encodedSigns sides) box209_gram64_run0 0 0 3 5 (-92529591327284) false = box209_gram64_left := by decide +kernel

def box209_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box209_gram64_run0 0 0 3 5 (-92529591327284) true).map Grid.toRows)
def box209_gram64_right : Option (Grid 12) := box209_gram64_rightRows.map Grid.ofRows
theorem box209_gram64_right_eq : splitChild? (encodedSigns sides) box209_gram64_run0 0 0 3 5 (-92529591327284) true = box209_gram64_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
