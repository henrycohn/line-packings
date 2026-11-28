module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 208
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box208Bounds : ScaledIntervals.Bounds := (208480966383980, 208503529284198)

def box208StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box208Bounds))).map Grid.toRows)
def box208Start : Option (Grid 12) := box208StartRows.map Grid.ofRows
theorem box208Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box208Bounds)) = box208Start := by decide +kernel

def box208_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170))).map Grid.toRows)
def box208_gram0_run0 : Option (Grid 12) := box208_gram0_run0Rows.map Grid.ofRows
theorem box208_gram0_run0_eq : (box208Start.bind (run (encodedSigns sides) 8 0x65a8409784a6a18673943281759031909170)) = box208_gram0_run0 := by decide +kernel

def box208_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8))).map Grid.toRows)
def box208_gram0_run8 : Option (Grid 12) := box208_gram0_run8Rows.map Grid.ofRows
theorem box208_gram0_run8_eq : (box208_gram0_run0.bind (run (encodedSigns sides) 1 0x65a8)) = box208_gram0_run8 := by decide +kernel

theorem box208_gram0_run : box208Start.bind (run (encodedSigns sides) 9 0x65a8409784a6a18673943281759031909170) = box208_gram0_run8 :=
  run_from_eq (encodedSigns sides) 8 1 0x65a8409784a6a18673943281759031909170 box208_gram0_run0_eq (box208_gram0_run8_eq)

def box208_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram0_run8 0 0 3 5 (-114256263643938) false).map Grid.toRows)
def box208_gram0_left : Option (Grid 12) := box208_gram0_leftRows.map Grid.ofRows
theorem box208_gram0_left_eq : splitChild? (encodedSigns sides) box208_gram0_run8 0 0 3 5 (-114256263643938) false = box208_gram0_left := by decide +kernel

def box208_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram0_run8 0 0 3 5 (-114256263643938) true).map Grid.toRows)
def box208_gram0_right : Option (Grid 12) := box208_gram0_rightRows.map Grid.ofRows
theorem box208_gram0_right_eq : splitChild? (encodedSigns sides) box208_gram0_run8 0 0 3 5 (-114256263643938) true = box208_gram0_right := by decide +kernel

def box208_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box208_gram1_run0 : Option (Grid 12) := box208_gram1_run0Rows.map Grid.ofRows
theorem box208_gram1_run0_eq : (box208_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box208_gram1_run0 := by decide +kernel

theorem box208_gram1_run : box208_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box208_gram1_run0 :=
  box208_gram1_run0_eq

def box208_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram1_run0 0 0 1 3 (79249263150625) false).map Grid.toRows)
def box208_gram1_left : Option (Grid 12) := box208_gram1_leftRows.map Grid.ofRows
theorem box208_gram1_left_eq : splitChild? (encodedSigns sides) box208_gram1_run0 0 0 1 3 (79249263150625) false = box208_gram1_left := by decide +kernel

def box208_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram1_run0 0 0 1 3 (79249263150625) true).map Grid.toRows)
def box208_gram1_right : Option (Grid 12) := box208_gram1_rightRows.map Grid.ofRows
theorem box208_gram1_right_eq : splitChild? (encodedSigns sides) box208_gram1_run0 0 0 1 3 (79249263150625) true = box208_gram1_right := by decide +kernel

theorem box208_gram2_run : box208_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box208_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box208_gram1_left

def box208_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram1_left 0 0 1 3 (53303403778298) false).map Grid.toRows)
def box208_gram2_left : Option (Grid 12) := box208_gram2_leftRows.map Grid.ofRows
theorem box208_gram2_left_eq : splitChild? (encodedSigns sides) box208_gram1_left 0 0 1 3 (53303403778298) false = box208_gram2_left := by decide +kernel

def box208_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram1_left 0 0 1 3 (53303403778298) true).map Grid.toRows)
def box208_gram2_right : Option (Grid 12) := box208_gram2_rightRows.map Grid.ofRows
theorem box208_gram2_right_eq : splitChild? (encodedSigns sides) box208_gram1_left 0 0 1 3 (53303403778298) true = box208_gram2_right := by decide +kernel

theorem box208_gram3_run : box208_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box208_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box208_gram2_left

def box208_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram2_left 0 0 3 5 (-134776834643451) false).map Grid.toRows)
def box208_gram3_left : Option (Grid 12) := box208_gram3_leftRows.map Grid.ofRows
theorem box208_gram3_left_eq : splitChild? (encodedSigns sides) box208_gram2_left 0 0 3 5 (-134776834643451) false = box208_gram3_left := by decide +kernel

def box208_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram2_left 0 0 3 5 (-134776834643451) true).map Grid.toRows)
def box208_gram3_right : Option (Grid 12) := box208_gram3_rightRows.map Grid.ofRows
theorem box208_gram3_right_eq : splitChild? (encodedSigns sides) box208_gram2_left 0 0 3 5 (-134776834643451) true = box208_gram3_right := by decide +kernel

def box208_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a153a053))).map Grid.toRows)
def box208_gram4_run0 : Option (Grid 12) := box208_gram4_run0Rows.map Grid.ofRows
theorem box208_gram4_run0_eq : (box208_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a153a053)) = box208_gram4_run0 := by decide +kernel

theorem box208_gram4_run : box208_gram3_left.bind (run (encodedSigns sides) 3 0xb3a5a153a053) = box208_gram4_run0 :=
  box208_gram4_run0_eq

def box208_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram4_run0 0 0 1 3 (40330474092135) false).map Grid.toRows)
def box208_gram4_left : Option (Grid 12) := box208_gram4_leftRows.map Grid.ofRows
theorem box208_gram4_left_eq : splitChild? (encodedSigns sides) box208_gram4_run0 0 0 1 3 (40330474092135) false = box208_gram4_left := by decide +kernel

def box208_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram4_run0 0 0 1 3 (40330474092135) true).map Grid.toRows)
def box208_gram4_right : Option (Grid 12) := box208_gram4_rightRows.map Grid.ofRows
theorem box208_gram4_right_eq : splitChild? (encodedSigns sides) box208_gram4_run0 0 0 1 3 (40330474092135) true = box208_gram4_right := by decide +kernel

def box208_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box208_gram5_run0 : Option (Grid 12) := box208_gram5_run0Rows.map Grid.ofRows
theorem box208_gram5_run0_eq : (box208_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box208_gram5_run0 := by decide +kernel

theorem box208_gram5_run : box208_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box208_gram5_run0 :=
  box208_gram5_run0_eq

def box208_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram5_run0 0 0 3 5 (-142991210071345) false).map Grid.toRows)
def box208_gram5_left : Option (Grid 12) := box208_gram5_leftRows.map Grid.ofRows
theorem box208_gram5_left_eq : splitChild? (encodedSigns sides) box208_gram5_run0 0 0 3 5 (-142991210071345) false = box208_gram5_left := by decide +kernel

def box208_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram5_run0 0 0 3 5 (-142991210071345) true).map Grid.toRows)
def box208_gram5_right : Option (Grid 12) := box208_gram5_rightRows.map Grid.ofRows
theorem box208_gram5_right_eq : splitChild? (encodedSigns sides) box208_gram5_run0 0 0 3 5 (-142991210071345) true = box208_gram5_right := by decide +kernel

def box208_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram5_right.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b18681958095a9857154b8939853915375439143))).map Grid.toRows)
def box208_gram9_run0 : Option (Grid 12) := box208_gram9_run0Rows.map Grid.ofRows
theorem box208_gram9_run0_eq : (box208_gram5_right.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b18681958095a9857154b8939853915375439143)) = box208_gram9_run0 := by decide +kernel

def box208_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run0.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b1868195))).map Grid.toRows)
def box208_gram9_run8 : Option (Grid 12) := box208_gram9_run8Rows.map Grid.ofRows
theorem box208_gram9_run8_eq : (box208_gram9_run0.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b1868195)) = box208_gram9_run8 := by decide +kernel

def box208_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run8.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183))).map Grid.toRows)
def box208_gram9_run16 : Option (Grid 12) := box208_gram9_run16Rows.map Grid.ofRows
theorem box208_gram9_run16_eq : (box208_gram9_run8.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183)) = box208_gram9_run16 := by decide +kernel

def box208_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run16.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431))).map Grid.toRows)
def box208_gram9_run24 : Option (Grid 12) := box208_gram9_run24Rows.map Grid.ofRows
theorem box208_gram9_run24_eq : (box208_gram9_run16.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431)) = box208_gram9_run24 := by decide +kernel

def box208_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run24.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a893849391839083))).map Grid.toRows)
def box208_gram9_run32 : Option (Grid 12) := box208_gram9_run32Rows.map Grid.ofRows
theorem box208_gram9_run32_eq : (box208_gram9_run24.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a893849391839083)) = box208_gram9_run32 := by decide +kernel

def box208_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run32.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b1868195))).map Grid.toRows)
def box208_gram9_run40 : Option (Grid 12) := box208_gram9_run40Rows.map Grid.ofRows
theorem box208_gram9_run40_eq : (box208_gram9_run32.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b1868195)) = box208_gram9_run40 := by decide +kernel

def box208_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run40.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381))).map Grid.toRows)
def box208_gram9_run48 : Option (Grid 12) := box208_gram9_run48Rows.map Grid.ofRows
theorem box208_gram9_run48_eq : (box208_gram9_run40.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381)) = box208_gram9_run48 := by decide +kernel

def box208_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run48.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a89384939183))).map Grid.toRows)
def box208_gram9_run56 : Option (Grid 12) := box208_gram9_run56Rows.map Grid.ofRows
theorem box208_gram9_run56_eq : (box208_gram9_run48.bind (run (encodedSigns sides) 8 0x70828672738163818731763175904097b186819594856394a89384939183)) = box208_gram9_run56 := by decide +kernel

def box208_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram9_run56.bind (run (encodedSigns sides) 7 0x7082867273816381873176317590))).map Grid.toRows)
def box208_gram9_run64 : Option (Grid 12) := box208_gram9_run64Rows.map Grid.ofRows
theorem box208_gram9_run64_eq : (box208_gram9_run56.bind (run (encodedSigns sides) 7 0x7082867273816381873176317590)) = box208_gram9_run64 := by decide +kernel

theorem box208_gram9_run : box208_gram5_right.bind (run (encodedSigns sides) 71 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b18681958095a9857154b8939853915375439143) = box208_gram9_run64 :=
  run_from_eq (encodedSigns sides) 8 63 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b18681958095a9857154b8939853915375439143 box208_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 55 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183908371437381638187318431b1868195 box208_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 47 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431643181958095a9859485a89384939183 box208_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 39 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a89384939183908371438672b89196817381873176318431 box208_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 31 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b18681958095a98594856394a893849391839083 box208_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 23 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381504187317631843164314097b1868195 box208_gram9_run40_eq (run_from_eq (encodedSigns sides) 8 15 0x70828672738163818731763175904097b186819594856394a893849391839083805371438672b891968173816381 box208_gram9_run48_eq (run_from_eq (encodedSigns sides) 8 7 0x70828672738163818731763175904097b186819594856394a89384939183 box208_gram9_run56_eq (box208_gram9_run64_eq))))))))

def box208_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram9_run64 0 0 1 3 (33844009249053) false).map Grid.toRows)
def box208_gram9_left : Option (Grid 12) := box208_gram9_leftRows.map Grid.ofRows
theorem box208_gram9_left_eq : splitChild? (encodedSigns sides) box208_gram9_run64 0 0 1 3 (33844009249053) false = box208_gram9_left := by decide +kernel

def box208_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram9_run64 0 0 1 3 (33844009249053) true).map Grid.toRows)
def box208_gram9_right : Option (Grid 12) := box208_gram9_rightRows.map Grid.ofRows
theorem box208_gram9_right_eq : splitChild? (encodedSigns sides) box208_gram9_run64 0 0 1 3 (33844009249053) true = box208_gram9_right := by decide +kernel

def box208_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box208_gram19_run0 : Option (Grid 12) := box208_gram19_run0Rows.map Grid.ofRows
theorem box208_gram19_run0_eq : (box208_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box208_gram19_run0 := by decide +kernel

theorem box208_gram19_run : box208_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box208_gram19_run0 :=
  box208_gram19_run0_eq

def box208_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram19_run0 0 0 1 3 (40330474092135) false).map Grid.toRows)
def box208_gram19_left : Option (Grid 12) := box208_gram19_leftRows.map Grid.ofRows
theorem box208_gram19_left_eq : splitChild? (encodedSigns sides) box208_gram19_run0 0 0 1 3 (40330474092135) false = box208_gram19_left := by decide +kernel

def box208_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram19_run0 0 0 1 3 (40330474092135) true).map Grid.toRows)
def box208_gram19_right : Option (Grid 12) := box208_gram19_rightRows.map Grid.ofRows
theorem box208_gram19_right_eq : splitChild? (encodedSigns sides) box208_gram19_run0 0 0 1 3 (40330474092135) true = box208_gram19_right := by decide +kernel

def box208_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram19_left.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b89391839083805373815041403180956381b371435150418731753140317310))).map Grid.toRows)
def box208_gram20_run0 : Option (Grid 12) := box208_gram20_run0Rows.map Grid.ofRows
theorem box208_gram20_run0_eq : (box208_gram19_left.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b89391839083805373815041403180956381b371435150418731753140317310)) = box208_gram20_run0 := by decide +kernel

def box208_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run0.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b8939183908380537381504140318095))).map Grid.toRows)
def box208_gram20_run8 : Option (Grid 12) := box208_gram20_run8Rows.map Grid.ofRows
theorem box208_gram20_run8_eq : (box208_gram20_run0.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b8939183908380537381504140318095)) = box208_gram20_run8 := by decide +kernel

def box208_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run8.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154))).map Grid.toRows)
def box208_gram20_run16 : Option (Grid 12) := box208_gram20_run16Rows.map Grid.ofRows
theorem box208_gram20_run16_eq : (box208_gram20_run8.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154)) = box208_gram20_run16 := by decide +kernel

def box208_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run16.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b186819571549183867287317631753164318195918373816381819571549183))).map Grid.toRows)
def box208_gram20_run24 : Option (Grid 12) := box208_gram20_run24Rows.map Grid.ofRows
theorem box208_gram20_run24_eq : (box208_gram20_run16.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b186819571549183867287317631753164318195918373816381819571549183)) = box208_gram20_run24 := by decide +kernel

def box208_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run24.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b1868195715491838672873176317531))).map Grid.toRows)
def box208_gram20_run32 : Option (Grid 12) := box208_gram20_run32Rows.map Grid.ofRows
theorem box208_gram20_run32_eq : (box208_gram20_run24.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b1868195715491838672873176317531)) = box208_gram20_run32 := by decide +kernel

def box208_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run32.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871))).map Grid.toRows)
def box208_gram20_run40 : Option (Grid 12) := box208_gram20_run40Rows.map Grid.ofRows
theorem box208_gram20_run40_eq : (box208_gram20_run32.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871)) = box208_gram20_run40 := by decide +kernel

def box208_gram20_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run40.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531))).map Grid.toRows)
def box208_gram20_run48 : Option (Grid 12) := box208_gram20_run48Rows.map Grid.ofRows
theorem box208_gram20_run48_eq : (box208_gram20_run40.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531)) = box208_gram20_run48 := by decide +kernel

def box208_gram20_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run48.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b18681957154))).map Grid.toRows)
def box208_gram20_run56 : Option (Grid 12) := box208_gram20_run56Rows.map Grid.ofRows
theorem box208_gram20_run56_eq : (box208_gram20_run48.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b18681957154)) = box208_gram20_run56 := by decide +kernel

def box208_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run56.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731))).map Grid.toRows)
def box208_gram20_run64 : Option (Grid 12) := box208_gram20_run64Rows.map Grid.ofRows
theorem box208_gram20_run64_eq : (box208_gram20_run56.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731)) = box208_gram20_run64 := by decide +kernel

def box208_gram20_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run64.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195))).map Grid.toRows)
def box208_gram20_run72 : Option (Grid 12) := box208_gram20_run72Rows.map Grid.ofRows
theorem box208_gram20_run72_eq : (box208_gram20_run64.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195)) = box208_gram20_run72 := by decide +kernel

def box208_gram20_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run72.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b8719451))).map Grid.toRows)
def box208_gram20_run80 : Option (Grid 12) := box208_gram20_run80Rows.map Grid.ofRows
theorem box208_gram20_run80_eq : (box208_gram20_run72.bind (run (encodedSigns sides) 8 0x43a6b1868195a964715491838672968173816381b8719451)) = box208_gram20_run80 := by decide +kernel

def box208_gram20_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram20_run80.bind (run (encodedSigns sides) 4 0x43a6b1868195a964))).map Grid.toRows)
def box208_gram20_run88 : Option (Grid 12) := box208_gram20_run88Rows.map Grid.ofRows
theorem box208_gram20_run88_eq : (box208_gram20_run80.bind (run (encodedSigns sides) 4 0x43a6b1868195a964)) = box208_gram20_run88 := by decide +kernel

theorem box208_gram20_run : box208_gram19_left.bind (run (encodedSigns sides) 92 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b89391839083805373815041403180956381b371435150418731753140317310) = box208_gram20_run88 :=
  run_from_eq (encodedSigns sides) 8 84 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b89391839083805373815041403180956381b371435150418731753140317310 box208_gram20_run0_eq (run_from_eq (encodedSigns sides) 8 76 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154b8939183908380537381504140318095 box208_gram20_run8_eq (run_from_eq (encodedSigns sides) 8 68 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b18681957154918386728731763175316431819591837381638181957154918386728195918376317531759081957154 box208_gram20_run16_eq (run_from_eq (encodedSigns sides) 8 60 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b186819571549183867287317631753164318195918373816381819571549183 box208_gram20_run24_eq (run_from_eq (encodedSigns sides) 8 52 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871b1868195715491838672873176317531 box208_gram20_run32_eq (run_from_eq (encodedSigns sides) 8 44 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531643143a6b1868195918373816381b871 box208_gram20_run40_eq (run_from_eq (encodedSigns sides) 8 36 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b186819571549183867273816381b871873176317531 box208_gram20_run48_eq (run_from_eq (encodedSigns sides) 8 28 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731763175316431803143a6b18681957154 box208_gram20_run56_eq (run_from_eq (encodedSigns sides) 8 20 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195715491837082867273816381b8718731 box208_gram20_run64_eq (run_from_eq (encodedSigns sides) 8 12 0x43a6b1868195a964715491838672968173816381b87194518731763175316431917043a6b1868195 box208_gram20_run72_eq (run_from_eq (encodedSigns sides) 8 4 0x43a6b1868195a964715491838672968173816381b8719451 box208_gram20_run80_eq (box208_gram20_run88_eq)))))))))))

def box208_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram20_run88 0 0 3 5 (-124516549143695) false).map Grid.toRows)
def box208_gram20_left : Option (Grid 12) := box208_gram20_leftRows.map Grid.ofRows
theorem box208_gram20_left_eq : splitChild? (encodedSigns sides) box208_gram20_run88 0 0 3 5 (-124516549143695) false = box208_gram20_left := by decide +kernel

def box208_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram20_run88 0 0 3 5 (-124516549143695) true).map Grid.toRows)
def box208_gram20_right : Option (Grid 12) := box208_gram20_rightRows.map Grid.ofRows
theorem box208_gram20_right_eq : splitChild? (encodedSigns sides) box208_gram20_run88 0 0 3 5 (-124516549143695) true = box208_gram20_right := by decide +kernel

theorem box208_gram44_run : box208_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box208_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box208_gram0_right

def box208_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram0_right 0 0 1 3 (113025155701115) false).map Grid.toRows)
def box208_gram44_left : Option (Grid 12) := box208_gram44_leftRows.map Grid.ofRows
theorem box208_gram44_left_eq : splitChild? (encodedSigns sides) box208_gram0_right 0 0 1 3 (113025155701115) false = box208_gram44_left := by decide +kernel

def box208_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram0_right 0 0 1 3 (113025155701115) true).map Grid.toRows)
def box208_gram44_right : Option (Grid 12) := box208_gram44_rightRows.map Grid.ofRows
theorem box208_gram44_right_eq : splitChild? (encodedSigns sides) box208_gram0_right 0 0 1 3 (113025155701115) true = box208_gram44_right := by decide +kernel

theorem box208_gram45_run : box208_gram44_left.bind (run (encodedSigns sides) 0 0x0) = box208_gram44_left :=
  run_from_zero (encodedSigns sides) 0 box208_gram44_left

def box208_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram44_left 0 0 3 5 (-70806904024955) false).map Grid.toRows)
def box208_gram45_left : Option (Grid 12) := box208_gram45_leftRows.map Grid.ofRows
theorem box208_gram45_left_eq : splitChild? (encodedSigns sides) box208_gram44_left 0 0 3 5 (-70806904024955) false = box208_gram45_left := by decide +kernel

def box208_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram44_left 0 0 3 5 (-70806904024955) true).map Grid.toRows)
def box208_gram45_right : Option (Grid 12) := box208_gram45_rightRows.map Grid.ofRows
theorem box208_gram45_right_eq : splitChild? (encodedSigns sides) box208_gram44_left 0 0 3 5 (-70806904024955) true = box208_gram45_right := by decide +kernel

theorem box208_gram46_run : box208_gram45_left.bind (run (encodedSigns sides) 0 0x0) = box208_gram45_left :=
  run_from_zero (encodedSigns sides) 0 box208_gram45_left

def box208_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram45_left 0 0 1 3 (70191350053543) false).map Grid.toRows)
def box208_gram46_left : Option (Grid 12) := box208_gram46_leftRows.map Grid.ofRows
theorem box208_gram46_left_eq : splitChild? (encodedSigns sides) box208_gram45_left 0 0 1 3 (70191350053543) false = box208_gram46_left := by decide +kernel

def box208_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram45_left 0 0 1 3 (70191350053543) true).map Grid.toRows)
def box208_gram46_right : Option (Grid 12) := box208_gram46_rightRows.map Grid.ofRows
theorem box208_gram46_right_eq : splitChild? (encodedSigns sides) box208_gram45_left 0 0 1 3 (70191350053543) true = box208_gram46_right := by decide +kernel

def box208_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram46_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box208_gram47_run0 : Option (Grid 12) := box208_gram47_run0Rows.map Grid.ofRows
theorem box208_gram47_run0_eq : (box208_gram46_left.bind (run (encodedSigns sides) 2 0x73106310)) = box208_gram47_run0 := by decide +kernel

theorem box208_gram47_run : box208_gram46_left.bind (run (encodedSigns sides) 2 0x73106310) = box208_gram47_run0 :=
  box208_gram47_run0_eq

def box208_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram47_run0 0 0 3 5 (-92531583834447) false).map Grid.toRows)
def box208_gram47_left : Option (Grid 12) := box208_gram47_leftRows.map Grid.ofRows
theorem box208_gram47_left_eq : splitChild? (encodedSigns sides) box208_gram47_run0 0 0 3 5 (-92531583834447) false = box208_gram47_left := by decide +kernel

def box208_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram47_run0 0 0 3 5 (-92531583834447) true).map Grid.toRows)
def box208_gram47_right : Option (Grid 12) := box208_gram47_rightRows.map Grid.ofRows
theorem box208_gram47_right_eq : splitChild? (encodedSigns sides) box208_gram47_run0 0 0 3 5 (-92531583834447) true = box208_gram47_right := by decide +kernel

def box208_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box208_gram46_right.bind (run (encodedSigns sides) 2 0x63813281))).map Grid.toRows)
def box208_gram62_run0 : Option (Grid 12) := box208_gram62_run0Rows.map Grid.ofRows
theorem box208_gram62_run0_eq : (box208_gram46_right.bind (run (encodedSigns sides) 2 0x63813281)) = box208_gram62_run0 := by decide +kernel

theorem box208_gram62_run : box208_gram46_right.bind (run (encodedSigns sides) 2 0x63813281) = box208_gram62_run0 :=
  box208_gram62_run0_eq

def box208_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram62_run0 0 0 3 5 (-92531583834447) false).map Grid.toRows)
def box208_gram62_left : Option (Grid 12) := box208_gram62_leftRows.map Grid.ofRows
theorem box208_gram62_left_eq : splitChild? (encodedSigns sides) box208_gram62_run0 0 0 3 5 (-92531583834447) false = box208_gram62_left := by decide +kernel

def box208_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box208_gram62_run0 0 0 3 5 (-92531583834447) true).map Grid.toRows)
def box208_gram62_right : Option (Grid 12) := box208_gram62_rightRows.map Grid.ofRows
theorem box208_gram62_right_eq : splitChild? (encodedSigns sides) box208_gram62_run0 0 0 3 5 (-92531583834447) true = box208_gram62_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
