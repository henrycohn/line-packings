module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Motion replay on coherence interval 206
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000


def box206Bounds : ScaledIntervals.Bounds := (208435840583542, 208458403483761)

def box206StartRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart (PackedGram.pattern code.edges) cuts box206Bounds))).map Grid.toRows)
def box206Start : Option (Grid 12) := box206StartRows.map Grid.ofRows
theorem box206Start_eq : (some (angleStart (PackedGram.pattern code.edges) cuts box206Bounds)) = box206Start := by decide +kernel

def box206_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170))).map Grid.toRows)
def box206_gram0_run0 : Option (Grid 12) := box206_gram0_run0Rows.map Grid.ofRows
theorem box206_gram0_run0_eq : (box206Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170)) = box206_gram0_run0 := by decide +kernel

theorem box206_gram0_run : box206Start.bind (run (encodedSigns sides) 8 0x65a84097a18673943281759031909170) = box206_gram0_run0 :=
  box206_gram0_run0_eq

def box206_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram0_run0 0 0 3 5 (-114306067471795) false).map Grid.toRows)
def box206_gram0_left : Option (Grid 12) := box206_gram0_leftRows.map Grid.ofRows
theorem box206_gram0_left_eq : splitChild? (encodedSigns sides) box206_gram0_run0 0 0 3 5 (-114306067471795) false = box206_gram0_left := by decide +kernel

def box206_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram0_run0 0 0 3 5 (-114306067471795) true).map Grid.toRows)
def box206_gram0_right : Option (Grid 12) := box206_gram0_rightRows.map Grid.ofRows
theorem box206_gram0_right_eq : splitChild? (encodedSigns sides) box206_gram0_run0 0 0 3 5 (-114306067471795) true = box206_gram0_right := by decide +kernel

def box206_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150))).map Grid.toRows)
def box206_gram1_run0 : Option (Grid 12) := box206_gram1_run0Rows.map Grid.ofRows
theorem box206_gram1_run0_eq : (box206_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150)) = box206_gram1_run0 := by decide +kernel

theorem box206_gram1_run : box206_gram0_left.bind (run (encodedSigns sides) 6 0xb3a563a5a053534132503150) = box206_gram1_run0 :=
  box206_gram1_run0_eq

def box206_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram1_run0 0 0 1 3 (79183106695462) false).map Grid.toRows)
def box206_gram1_left : Option (Grid 12) := box206_gram1_leftRows.map Grid.ofRows
theorem box206_gram1_left_eq : splitChild? (encodedSigns sides) box206_gram1_run0 0 0 1 3 (79183106695462) false = box206_gram1_left := by decide +kernel

def box206_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram1_run0 0 0 1 3 (79183106695462) true).map Grid.toRows)
def box206_gram1_right : Option (Grid 12) := box206_gram1_rightRows.map Grid.ofRows
theorem box206_gram1_right_eq : splitChild? (encodedSigns sides) box206_gram1_run0 0 0 1 3 (79183106695462) true = box206_gram1_right := by decide +kernel

theorem box206_gram2_run : box206_gram1_left.bind (run (encodedSigns sides) 0 0x0) = box206_gram1_left :=
  run_from_zero (encodedSigns sides) 0 box206_gram1_left

def box206_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram1_left 0 0 1 3 (53203485844928) false).map Grid.toRows)
def box206_gram2_left : Option (Grid 12) := box206_gram2_leftRows.map Grid.ofRows
theorem box206_gram2_left_eq : splitChild? (encodedSigns sides) box206_gram1_left 0 0 1 3 (53203485844928) false = box206_gram2_left := by decide +kernel

def box206_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram1_left 0 0 1 3 (53203485844928) true).map Grid.toRows)
def box206_gram2_right : Option (Grid 12) := box206_gram2_rightRows.map Grid.ofRows
theorem box206_gram2_right_eq : splitChild? (encodedSigns sides) box206_gram1_left 0 0 1 3 (53203485844928) true = box206_gram2_right := by decide +kernel

theorem box206_gram3_run : box206_gram2_left.bind (run (encodedSigns sides) 0 0x0) = box206_gram2_left :=
  run_from_zero (encodedSigns sides) 0 box206_gram2_left

def box206_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram2_left 0 0 3 5 (-134892672158232) false).map Grid.toRows)
def box206_gram3_left : Option (Grid 12) := box206_gram3_leftRows.map Grid.ofRows
theorem box206_gram3_left_eq : splitChild? (encodedSigns sides) box206_gram2_left 0 0 3 5 (-134892672158232) false = box206_gram3_left := by decide +kernel

def box206_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram2_left 0 0 3 5 (-134892672158232) true).map Grid.toRows)
def box206_gram3_right : Option (Grid 12) := box206_gram3_rightRows.map Grid.ofRows
theorem box206_gram3_right_eq : splitChild? (encodedSigns sides) box206_gram2_left 0 0 3 5 (-134892672158232) true = box206_gram3_right := by decide +kernel

def box206_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053))).map Grid.toRows)
def box206_gram4_run0 : Option (Grid 12) := box206_gram4_run0Rows.map Grid.ofRows
theorem box206_gram4_run0_eq : (box206_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053)) = box206_gram4_run0 := by decide +kernel

theorem box206_gram4_run : box206_gram3_left.bind (run (encodedSigns sides) 4 0xb3a5a153a0534053) = box206_gram4_run0 :=
  box206_gram4_run0_eq

def box206_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram4_run0 0 0 1 3 (40213675419661) false).map Grid.toRows)
def box206_gram4_left : Option (Grid 12) := box206_gram4_leftRows.map Grid.ofRows
theorem box206_gram4_left_eq : splitChild? (encodedSigns sides) box206_gram4_run0 0 0 1 3 (40213675419661) false = box206_gram4_left := by decide +kernel

def box206_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram4_run0 0 0 1 3 (40213675419661) true).map Grid.toRows)
def box206_gram4_right : Option (Grid 12) := box206_gram4_rightRows.map Grid.ofRows
theorem box206_gram4_right_eq : splitChild? (encodedSigns sides) box206_gram4_run0 0 0 1 3 (40213675419661) true = box206_gram4_right := by decide +kernel

def box206_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310))).map Grid.toRows)
def box206_gram5_run0 : Option (Grid 12) := box206_gram5_run0Rows.map Grid.ofRows
theorem box206_gram5_run0_eq : (box206_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310)) = box206_gram5_run0 := by decide +kernel

theorem box206_gram5_run : box206_gram4_left.bind (run (encodedSigns sides) 5 0x43515341504140317310) = box206_gram5_run0 :=
  box206_gram5_run0_eq

def box206_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram5_run0 0 0 3 5 (-143138101049079) false).map Grid.toRows)
def box206_gram5_left : Option (Grid 12) := box206_gram5_leftRows.map Grid.ofRows
theorem box206_gram5_left_eq : splitChild? (encodedSigns sides) box206_gram5_run0 0 0 3 5 (-143138101049079) false = box206_gram5_left := by decide +kernel

def box206_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram5_run0 0 0 3 5 (-143138101049079) true).map Grid.toRows)
def box206_gram5_right : Option (Grid 12) := box206_gram5_rightRows.map Grid.ofRows
theorem box206_gram5_right_eq : splitChild? (encodedSigns sides) box206_gram5_run0 0 0 3 5 (-143138101049079) true = box206_gram5_right := by decide +kernel

def box206_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram5_right.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a98594857154b893849391839853915375439143))).map Grid.toRows)
def box206_gram9_run0 : Option (Grid 12) := box206_gram9_run0Rows.map Grid.ofRows
theorem box206_gram9_run0_eq : (box206_gram5_right.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a98594857154b893849391839853915375439143)) = box206_gram9_run0 := by decide +kernel

def box206_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run0.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a9859485))).map Grid.toRows)
def box206_gram9_run8 : Option (Grid 12) := box206_gram9_run8Rows.map Grid.ofRows
theorem box206_gram9_run8_eq : (box206_gram9_run0.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a9859485)) = box206_gram9_run8 := by decide +kernel

def box206_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run8.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083))).map Grid.toRows)
def box206_gram9_run16 : Option (Grid 12) := box206_gram9_run16Rows.map Grid.ofRows
theorem box206_gram9_run16_eq : (box206_gram9_run8.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083)) = box206_gram9_run16 := by decide +kernel

def box206_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run16.bind (run (encodedSigns sides) 8 0x7590819594856394a893908380537143708286729681738163815041763184316431409791838053714386727381638187317631))).map Grid.toRows)
def box206_gram9_run24 : Option (Grid 12) := box206_gram9_run24Rows.map Grid.ofRows
theorem box206_gram9_run24_eq : (box206_gram9_run16.bind (run (encodedSigns sides) 8 0x7590819594856394a893908380537143708286729681738163815041763184316431409791838053714386727381638187317631)) = box206_gram9_run24 := by decide +kernel

def box206_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run24.bind (run (encodedSigns sides) 8 0x7590819594856394a8939083805371437082867296817381638150417631843164314097))).map Grid.toRows)
def box206_gram9_run32 : Option (Grid 12) := box206_gram9_run32Rows.map Grid.ofRows
theorem box206_gram9_run32_eq : (box206_gram9_run24.bind (run (encodedSigns sides) 8 0x7590819594856394a8939083805371437082867296817381638150417631843164314097)) = box206_gram9_run32 := by decide +kernel

def box206_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run32.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672))).map Grid.toRows)
def box206_gram9_run40 : Option (Grid 12) := box206_gram9_run40Rows.map Grid.ofRows
theorem box206_gram9_run40_eq : (box206_gram9_run32.bind (run (encodedSigns sides) 8 0x7590819594856394a89390838053714370828672)) = box206_gram9_run40 := by decide +kernel

def box206_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram9_run40.bind (run (encodedSigns sides) 2 0x75908195))).map Grid.toRows)
def box206_gram9_run48 : Option (Grid 12) := box206_gram9_run48Rows.map Grid.ofRows
theorem box206_gram9_run48_eq : (box206_gram9_run40.bind (run (encodedSigns sides) 2 0x75908195)) = box206_gram9_run48 := by decide +kernel

theorem box206_gram9_run : box206_gram5_right.bind (run (encodedSigns sides) 50 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a98594857154b893849391839853915375439143) = box206_gram9_run48 :=
  run_from_eq (encodedSigns sides) 8 42 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a98594857154b893849391839853915375439143 box206_gram9_run0_eq (run_from_eq (encodedSigns sides) 8 34 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083714373816381843181958095a9859485 box206_gram9_run8_eq (run_from_eq (encodedSigns sides) 8 26 0x7590819594856394a89390838053714370828672968173816381504176318431643140979183805371438672738163818731763181958095a9859485a893849391839083 box206_gram9_run16_eq (run_from_eq (encodedSigns sides) 8 18 0x7590819594856394a893908380537143708286729681738163815041763184316431409791838053714386727381638187317631 box206_gram9_run24_eq (run_from_eq (encodedSigns sides) 8 10 0x7590819594856394a8939083805371437082867296817381638150417631843164314097 box206_gram9_run32_eq (run_from_eq (encodedSigns sides) 8 2 0x7590819594856394a89390838053714370828672 box206_gram9_run40_eq (box206_gram9_run48_eq))))))

def box206_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram9_run48 0 0 1 3 (33718770207027) false).map Grid.toRows)
def box206_gram9_left : Option (Grid 12) := box206_gram9_leftRows.map Grid.ofRows
theorem box206_gram9_left_eq : splitChild? (encodedSigns sides) box206_gram9_run48 0 0 1 3 (33718770207027) false = box206_gram9_left := by decide +kernel

def box206_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram9_run48 0 0 1 3 (33718770207027) true).map Grid.toRows)
def box206_gram9_right : Option (Grid 12) := box206_gram9_rightRows.map Grid.ofRows
theorem box206_gram9_right_eq : splitChild? (encodedSigns sides) box206_gram9_run48 0 0 1 3 (33718770207027) true = box206_gram9_right := by decide +kernel

def box206_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram3_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
def box206_gram19_run0 : Option (Grid 12) := box206_gram19_run0Rows.map Grid.ofRows
theorem box206_gram19_run0_eq : (box206_gram3_right.bind (run (encodedSigns sides) 1 0x9853)) = box206_gram19_run0 := by decide +kernel

theorem box206_gram19_run : box206_gram3_right.bind (run (encodedSigns sides) 1 0x9853) = box206_gram19_run0 :=
  box206_gram19_run0_eq

def box206_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram19_run0 0 0 1 3 (40213675419661) false).map Grid.toRows)
def box206_gram19_left : Option (Grid 12) := box206_gram19_leftRows.map Grid.ofRows
theorem box206_gram19_left_eq : splitChild? (encodedSigns sides) box206_gram19_run0 0 0 1 3 (40213675419661) false = box206_gram19_left := by decide +kernel

def box206_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram19_run0 0 0 1 3 (40213675419661) true).map Grid.toRows)
def box206_gram19_right : Option (Grid 12) := box206_gram19_rightRows.map Grid.ofRows
theorem box206_gram19_right_eq : splitChild? (encodedSigns sides) box206_gram19_run0 0 0 1 3 (40213675419661) true = box206_gram19_right := by decide +kernel

theorem box206_gram42_run : box206_gram0_right.bind (run (encodedSigns sides) 0 0x0) = box206_gram0_right :=
  run_from_zero (encodedSigns sides) 0 box206_gram0_right

def box206_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram0_right 0 0 1 3 (113014696956464) false).map Grid.toRows)
def box206_gram42_left : Option (Grid 12) := box206_gram42_leftRows.map Grid.ofRows
theorem box206_gram42_left_eq : splitChild? (encodedSigns sides) box206_gram0_right 0 0 1 3 (113014696956464) false = box206_gram42_left := by decide +kernel

def box206_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram0_right 0 0 1 3 (113014696956464) true).map Grid.toRows)
def box206_gram42_right : Option (Grid 12) := box206_gram42_rightRows.map Grid.ofRows
theorem box206_gram42_right_eq : splitChild? (encodedSigns sides) box206_gram0_right 0 0 1 3 (113014696956464) true = box206_gram42_right := by decide +kernel

theorem box206_gram43_run : box206_gram42_left.bind (run (encodedSigns sides) 0 0x0) = box206_gram42_left :=
  run_from_zero (encodedSigns sides) 0 box206_gram42_left

def box206_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram42_left 0 0 3 5 (-70764966233095) false).map Grid.toRows)
def box206_gram43_left : Option (Grid 12) := box206_gram43_leftRows.map Grid.ofRows
theorem box206_gram43_left_eq : splitChild? (encodedSigns sides) box206_gram42_left 0 0 3 5 (-70764966233095) false = box206_gram43_left := by decide +kernel

def box206_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram42_left 0 0 3 5 (-70764966233095) true).map Grid.toRows)
def box206_gram43_right : Option (Grid 12) := box206_gram43_rightRows.map Grid.ofRows
theorem box206_gram43_right_eq : splitChild? (encodedSigns sides) box206_gram42_left 0 0 3 5 (-70764966233095) true = box206_gram43_right := by decide +kernel

theorem box206_gram44_run : box206_gram43_left.bind (run (encodedSigns sides) 0 0x0) = box206_gram43_left :=
  run_from_zero (encodedSigns sides) 0 box206_gram43_left

def box206_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram43_left 0 0 1 3 (70119280975429) false).map Grid.toRows)
def box206_gram44_left : Option (Grid 12) := box206_gram44_leftRows.map Grid.ofRows
theorem box206_gram44_left_eq : splitChild? (encodedSigns sides) box206_gram43_left 0 0 1 3 (70119280975429) false = box206_gram44_left := by decide +kernel

def box206_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram43_left 0 0 1 3 (70119280975429) true).map Grid.toRows)
def box206_gram44_right : Option (Grid 12) := box206_gram44_rightRows.map Grid.ofRows
theorem box206_gram44_right_eq : splitChild? (encodedSigns sides) box206_gram43_left 0 0 1 3 (70119280975429) true = box206_gram44_right := by decide +kernel

def box206_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box206_gram44_left.bind (run (encodedSigns sides) 2 0x73106310))).map Grid.toRows)
def box206_gram45_run0 : Option (Grid 12) := box206_gram45_run0Rows.map Grid.ofRows
theorem box206_gram45_run0_eq : (box206_gram44_left.bind (run (encodedSigns sides) 2 0x73106310)) = box206_gram45_run0 := by decide +kernel

theorem box206_gram45_run : box206_gram44_left.bind (run (encodedSigns sides) 2 0x73106310) = box206_gram45_run0 :=
  box206_gram45_run0_eq

def box206_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram45_run0 0 0 3 5 (-92535516852445) false).map Grid.toRows)
def box206_gram45_left : Option (Grid 12) := box206_gram45_leftRows.map Grid.ofRows
theorem box206_gram45_left_eq : splitChild? (encodedSigns sides) box206_gram45_run0 0 0 3 5 (-92535516852445) false = box206_gram45_left := by decide +kernel

def box206_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box206_gram45_run0 0 0 3 5 (-92535516852445) true).map Grid.toRows)
def box206_gram45_right : Option (Grid 12) := box206_gram45_rightRows.map Grid.ofRows
theorem box206_gram45_right_eq : splitChild? (encodedSigns sides) box206_gram45_run0 0 0 3 5 (-92535516852445) true = box206_gram45_right := by decide +kernel

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
