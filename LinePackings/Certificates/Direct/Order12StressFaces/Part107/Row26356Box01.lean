module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26356Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26356 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26356_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26356Pattern row26356Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box26356_1_start : Option (Grid 12) := box26356_1_startRows.map Grid.ofRows
private theorem box26356_1_start_eq : (some (angleStart row26356Pattern row26356Cuts (204157319045446, 204526754952379))) = box26356_1_start := by decide +kernel

private def box26356_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531))).map Grid.toRows)
private def box26356_1_gram0_run0 : Option (Grid 12) := box26356_1_gram0_run0Rows.map Grid.ofRows
private theorem box26356_1_gram0_run0_eq : (box26356_1_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531)) = box26356_1_gram0_run0 := by decide +kernel

private theorem box26356_1_gram0_run : box26356_1_start.bind (run row26356Orientation.signs 7 0x86b4549350939153904352618531) = box26356_1_gram0_run0 :=
  box26356_1_gram0_run0_eq

private def box26356_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_run0 0 0 0 7 (109603744591009) false).map Grid.toRows)
private def box26356_1_gram0_left : Option (Grid 12) := box26356_1_gram0_leftRows.map Grid.ofRows
private theorem box26356_1_gram0_left_eq : splitChild? row26356Orientation.signs box26356_1_gram0_run0 0 0 0 7 (109603744591009) false = box26356_1_gram0_left := by decide +kernel

private def box26356_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_run0 0 0 0 7 (109603744591009) true).map Grid.toRows)
private def box26356_1_gram0_right : Option (Grid 12) := box26356_1_gram0_rightRows.map Grid.ofRows
private theorem box26356_1_gram0_right_eq : splitChild? row26356Orientation.signs box26356_1_gram0_run0 0 0 0 7 (109603744591009) true = box26356_1_gram0_right := by decide +kernel

private theorem box26356_1_gram1_run : box26356_1_gram0_left.bind (run row26356Orientation.signs 0 0x0) = box26356_1_gram0_left :=
  run_from_zero row26356Orientation.signs 0 box26356_1_gram0_left

private def box26356_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_left 0 0 4 7 (-112005162850217) false).map Grid.toRows)
private def box26356_1_gram1_left : Option (Grid 12) := box26356_1_gram1_leftRows.map Grid.ofRows
private theorem box26356_1_gram1_left_eq : splitChild? row26356Orientation.signs box26356_1_gram0_left 0 0 4 7 (-112005162850217) false = box26356_1_gram1_left := by decide +kernel

private def box26356_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_left 0 0 4 7 (-112005162850217) true).map Grid.toRows)
private def box26356_1_gram1_right : Option (Grid 12) := box26356_1_gram1_rightRows.map Grid.ofRows
private theorem box26356_1_gram1_right_eq : splitChild? row26356Orientation.signs box26356_1_gram0_left 0 0 4 7 (-112005162850217) true = box26356_1_gram1_right := by decide +kernel

private def box26356_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340))).map Grid.toRows)
private def box26356_1_gram2_run0 : Option (Grid 12) := box26356_1_gram2_run0Rows.map Grid.ofRows
private theorem box26356_1_gram2_run0_eq : (box26356_1_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340)) = box26356_1_gram2_run0 := by decide +kernel

private theorem box26356_1_gram2_run : box26356_1_gram1_left.bind (run row26356Orientation.signs 7 0x7043749073907094905350737340) = box26356_1_gram2_run0 :=
  box26356_1_gram2_run0_eq

def box26356_1_gram2 : Tree 12 := .close 7 0x7043749073907094905350737340
private theorem box26356_1_gram2_checked : box26356_1_gram2.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram2_run (by decide +kernel)

private def box26356_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470))).map Grid.toRows)
private def box26356_1_gram3_run0 : Option (Grid 12) := box26356_1_gram3_run0Rows.map Grid.ofRows
private theorem box26356_1_gram3_run0_eq : (box26356_1_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470)) = box26356_1_gram3_run0 := by decide +kernel

private theorem box26356_1_gram3_run : box26356_1_gram1_right.bind (run row26356Orientation.signs 3 0x507450415470) = box26356_1_gram3_run0 :=
  box26356_1_gram3_run0_eq

def box26356_1_gram3 : Tree 12 := .close 3 0x507450415470
private theorem box26356_1_gram3_checked : box26356_1_gram3.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram3_run (by decide +kernel)

def box26356_1_gram1 : Tree 12 := .split 0 0x0 4 7 (-112005162850217) box26356_1_gram2 box26356_1_gram3
private theorem box26356_1_gram1_checked : box26356_1_gram1.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26356_1_gram1_run box26356_1_gram1_left_eq box26356_1_gram1_right_eq box26356_1_gram2_checked box26356_1_gram3_checked

private theorem box26356_1_gram4_run : box26356_1_gram0_right.bind (run row26356Orientation.signs 0 0x0) = box26356_1_gram0_right :=
  run_from_zero row26356Orientation.signs 0 box26356_1_gram0_right

private def box26356_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_right 0 0 4 7 (-112005162850217) false).map Grid.toRows)
private def box26356_1_gram4_left : Option (Grid 12) := box26356_1_gram4_leftRows.map Grid.ofRows
private theorem box26356_1_gram4_left_eq : splitChild? row26356Orientation.signs box26356_1_gram0_right 0 0 4 7 (-112005162850217) false = box26356_1_gram4_left := by decide +kernel

private def box26356_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram0_right 0 0 4 7 (-112005162850217) true).map Grid.toRows)
private def box26356_1_gram4_right : Option (Grid 12) := box26356_1_gram4_rightRows.map Grid.ofRows
private theorem box26356_1_gram4_right_eq : splitChild? row26356Orientation.signs box26356_1_gram0_right 0 0 4 7 (-112005162850217) true = box26356_1_gram4_right := by decide +kernel

private def box26356_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram4_left.bind (run row26356Orientation.signs 1 0xb784))).map Grid.toRows)
private def box26356_1_gram5_run0 : Option (Grid 12) := box26356_1_gram5_run0Rows.map Grid.ofRows
private theorem box26356_1_gram5_run0_eq : (box26356_1_gram4_left.bind (run row26356Orientation.signs 1 0xb784)) = box26356_1_gram5_run0 := by decide +kernel

private theorem box26356_1_gram5_run : box26356_1_gram4_left.bind (run row26356Orientation.signs 1 0xb784) = box26356_1_gram5_run0 :=
  box26356_1_gram5_run0_eq

private def box26356_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram5_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box26356_1_gram5_left : Option (Grid 12) := box26356_1_gram5_leftRows.map Grid.ofRows
private theorem box26356_1_gram5_left_eq : splitChild? row26356Orientation.signs box26356_1_gram5_run0 0 0 0 7 (157065249771694) false = box26356_1_gram5_left := by decide +kernel

private def box26356_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram5_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box26356_1_gram5_right : Option (Grid 12) := box26356_1_gram5_rightRows.map Grid.ofRows
private theorem box26356_1_gram5_right_eq : splitChild? row26356Orientation.signs box26356_1_gram5_run0 0 0 0 7 (157065249771694) true = box26356_1_gram5_right := by decide +kernel

private def box26356_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram5_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_1_gram6_run0 : Option (Grid 12) := box26356_1_gram6_run0Rows.map Grid.ofRows
private theorem box26356_1_gram6_run0_eq : (box26356_1_gram5_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_1_gram6_run0 := by decide +kernel

private theorem box26356_1_gram6_run : box26356_1_gram5_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_1_gram6_run0 :=
  box26356_1_gram6_run0_eq

private def box26356_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram6_run0 0 0 4 7 (-158265958901298) false).map Grid.toRows)
private def box26356_1_gram6_left : Option (Grid 12) := box26356_1_gram6_leftRows.map Grid.ofRows
private theorem box26356_1_gram6_left_eq : splitChild? row26356Orientation.signs box26356_1_gram6_run0 0 0 4 7 (-158265958901298) false = box26356_1_gram6_left := by decide +kernel

private def box26356_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram6_run0 0 0 4 7 (-158265958901298) true).map Grid.toRows)
private def box26356_1_gram6_right : Option (Grid 12) := box26356_1_gram6_rightRows.map Grid.ofRows
private theorem box26356_1_gram6_right_eq : splitChild? row26356Orientation.signs box26356_1_gram6_run0 0 0 4 7 (-158265958901298) true = box26356_1_gram6_right := by decide +kernel

private def box26356_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b187b395b195b58785b9b0439841854191408497b395b5739072984191405430b3849273847132907194907291329273925371302130b7845273507332707340))).map Grid.toRows)
private def box26356_1_gram7_run0 : Option (Grid 12) := box26356_1_gram7_run0Rows.map Grid.ofRows
private theorem box26356_1_gram7_run0_eq : (box26356_1_gram6_left.bind (run row26356Orientation.signs 32 0xb083804384b1b041b187b395b195b58785b9b0439841854191408497b395b5739072984191405430b3849273847132907194907291329273925371302130b7845273507332707340)) = box26356_1_gram7_run0 := by decide +kernel

private def box26356_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram7_run0.bind (run row26356Orientation.signs 4 0xb083804384b1b041))).map Grid.toRows)
private def box26356_1_gram7_run32 : Option (Grid 12) := box26356_1_gram7_run32Rows.map Grid.ofRows
private theorem box26356_1_gram7_run32_eq : (box26356_1_gram7_run0.bind (run row26356Orientation.signs 4 0xb083804384b1b041)) = box26356_1_gram7_run32 := by decide +kernel

private theorem box26356_1_gram7_run : box26356_1_gram6_left.bind (run row26356Orientation.signs 36 0xb083804384b1b041b187b395b195b58785b9b0439841854191408497b395b5739072984191405430b3849273847132907194907291329273925371302130b7845273507332707340) = box26356_1_gram7_run32 :=
  run_from_eq row26356Orientation.signs 32 4 0xb083804384b1b041b187b395b195b58785b9b0439841854191408497b395b5739072984191405430b3849273847132907194907291329273925371302130b7845273507332707340 box26356_1_gram7_run0_eq (box26356_1_gram7_run32_eq)

def box26356_1_gram7 : Tree 12 := .close 36 0xb083804384b1b041b187b395b195b58785b9b0439841854191408497b395b5739072984191405430b3849273847132907194907291329273925371302130b7845273507332707340
private theorem box26356_1_gram7_checked : box26356_1_gram7.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram7_run (by decide +kernel)

private def box26356_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram6_right.bind (run row26356Orientation.signs 1 0x7194))).map Grid.toRows)
private def box26356_1_gram8_run0 : Option (Grid 12) := box26356_1_gram8_run0Rows.map Grid.ofRows
private theorem box26356_1_gram8_run0_eq : (box26356_1_gram6_right.bind (run row26356Orientation.signs 1 0x7194)) = box26356_1_gram8_run0 := by decide +kernel

private theorem box26356_1_gram8_run : box26356_1_gram6_right.bind (run row26356Orientation.signs 1 0x7194) = box26356_1_gram8_run0 :=
  box26356_1_gram8_run0_eq

private def box26356_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram8_run0 0 0 0 7 (133334497181351) false).map Grid.toRows)
private def box26356_1_gram8_left : Option (Grid 12) := box26356_1_gram8_leftRows.map Grid.ofRows
private theorem box26356_1_gram8_left_eq : splitChild? row26356Orientation.signs box26356_1_gram8_run0 0 0 0 7 (133334497181351) false = box26356_1_gram8_left := by decide +kernel

private def box26356_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram8_run0 0 0 0 7 (133334497181351) true).map Grid.toRows)
private def box26356_1_gram8_right : Option (Grid 12) := box26356_1_gram8_rightRows.map Grid.ofRows
private theorem box26356_1_gram8_right_eq : splitChild? row26356Orientation.signs box26356_1_gram8_run0 0 0 0 7 (133334497181351) true = box26356_1_gram8_right := by decide +kernel

private def box26356_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130))).map Grid.toRows)
private def box26356_1_gram9_run0 : Option (Grid 12) := box26356_1_gram9_run0Rows.map Grid.ofRows
private theorem box26356_1_gram9_run0_eq : (box26356_1_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130)) = box26356_1_gram9_run0 := by decide +kernel

private theorem box26356_1_gram9_run : box26356_1_gram8_left.bind (run row26356Orientation.signs 6 0x709490545043547171407130) = box26356_1_gram9_run0 :=
  box26356_1_gram9_run0_eq

def box26356_1_gram9 : Tree 12 := .close 6 0x709490545043547171407130
private theorem box26356_1_gram9_checked : box26356_1_gram9.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram9_run (by decide +kernel)

private def box26356_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram8_right.bind (run row26356Orientation.signs 25 0x40b550b4b574b074b7815041b187b087b1957194b574b7549154547171949132927392532130527380733270734071407130))).map Grid.toRows)
private def box26356_1_gram10_run0 : Option (Grid 12) := box26356_1_gram10_run0Rows.map Grid.ofRows
private theorem box26356_1_gram10_run0_eq : (box26356_1_gram8_right.bind (run row26356Orientation.signs 25 0x40b550b4b574b074b7815041b187b087b1957194b574b7549154547171949132927392532130527380733270734071407130)) = box26356_1_gram10_run0 := by decide +kernel

private theorem box26356_1_gram10_run : box26356_1_gram8_right.bind (run row26356Orientation.signs 25 0x40b550b4b574b074b7815041b187b087b1957194b574b7549154547171949132927392532130527380733270734071407130) = box26356_1_gram10_run0 :=
  box26356_1_gram10_run0_eq

def box26356_1_gram10 : Tree 12 := .close 25 0x40b550b4b574b074b7815041b187b087b1957194b574b7549154547171949132927392532130527380733270734071407130
private theorem box26356_1_gram10_checked : box26356_1_gram10.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram10_run (by decide +kernel)

def box26356_1_gram8 : Tree 12 := .split 1 0x7194 0 7 (133334497181351) box26356_1_gram9 box26356_1_gram10
private theorem box26356_1_gram8_checked : box26356_1_gram8.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram8_run box26356_1_gram8_left_eq box26356_1_gram8_right_eq box26356_1_gram9_checked box26356_1_gram10_checked

def box26356_1_gram6 : Tree 12 := .split 1 0x7340 4 7 (-158265958901298) box26356_1_gram7 box26356_1_gram8
private theorem box26356_1_gram6_checked : box26356_1_gram6.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box26356_1_gram6_run box26356_1_gram6_left_eq box26356_1_gram6_right_eq box26356_1_gram7_checked box26356_1_gram8_checked

private theorem box26356_1_gram11_run : box26356_1_gram5_right.bind (run row26356Orientation.signs 0 0x0) = box26356_1_gram5_right :=
  run_from_zero row26356Orientation.signs 0 box26356_1_gram5_right

private def box26356_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram5_right 0 0 4 7 (-158265958901298) false).map Grid.toRows)
private def box26356_1_gram11_left : Option (Grid 12) := box26356_1_gram11_leftRows.map Grid.ofRows
private theorem box26356_1_gram11_left_eq : splitChild? row26356Orientation.signs box26356_1_gram5_right 0 0 4 7 (-158265958901298) false = box26356_1_gram11_left := by decide +kernel

private def box26356_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram5_right 0 0 4 7 (-158265958901298) true).map Grid.toRows)
private def box26356_1_gram11_right : Option (Grid 12) := box26356_1_gram11_rightRows.map Grid.ofRows
private theorem box26356_1_gram11_right_eq : splitChild? row26356Orientation.signs box26356_1_gram5_right 0 0 4 7 (-158265958901298) true = box26356_1_gram11_right := by decide +kernel

private def box26356_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b0877394b784b38480746072847176407140))).map Grid.toRows)
private def box26356_1_gram12_run0 : Option (Grid 12) := box26356_1_gram12_run0Rows.map Grid.ofRows
private theorem box26356_1_gram12_run0_eq : (box26356_1_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b0877394b784b38480746072847176407140)) = box26356_1_gram12_run0 := by decide +kernel

private theorem box26356_1_gram12_run : box26356_1_gram11_left.bind (run row26356Orientation.signs 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b0877394b784b38480746072847176407140) = box26356_1_gram12_run0 :=
  box26356_1_gram12_run0_eq

def box26356_1_gram12 : Tree 12 := .close 30 0x7062765165bab587b573b64085b99875b3847184b0847364b57385736072854163408430813076206310b0877394b784b38480746072847176407140
private theorem box26356_1_gram12_checked : box26356_1_gram12.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram12_run (by decide +kernel)

private theorem box26356_1_gram13_run : box26356_1_gram11_right.bind (run row26356Orientation.signs 0 0x0) = box26356_1_gram11_right :=
  run_from_zero row26356Orientation.signs 0 box26356_1_gram11_right

private def box26356_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram11_right 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box26356_1_gram13_left : Option (Grid 12) := box26356_1_gram13_leftRows.map Grid.ofRows
private theorem box26356_1_gram13_left_eq : splitChild? row26356Orientation.signs box26356_1_gram11_right 0 0 0 7 (180796002362036) false = box26356_1_gram13_left := by decide +kernel

private def box26356_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram11_right 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box26356_1_gram13_right : Option (Grid 12) := box26356_1_gram13_rightRows.map Grid.ofRows
private theorem box26356_1_gram13_right_eq : splitChild? row26356Orientation.signs box26356_1_gram11_right 0 0 0 7 (180796002362036) true = box26356_1_gram13_right := by decide +kernel

private def box26356_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340))).map Grid.toRows)
private def box26356_1_gram14_run0 : Option (Grid 12) := box26356_1_gram14_run0Rows.map Grid.ofRows
private theorem box26356_1_gram14_run0_eq : (box26356_1_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340)) = box26356_1_gram14_run0 := by decide +kernel

private theorem box26356_1_gram14_run : box26356_1_gram13_left.bind (run row26356Orientation.signs 5 0x92537130527332707340) = box26356_1_gram14_run0 :=
  box26356_1_gram14_run0_eq

private def box26356_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram14_run0 0 0 4 7 (-135135560875758) false).map Grid.toRows)
private def box26356_1_gram14_left : Option (Grid 12) := box26356_1_gram14_leftRows.map Grid.ofRows
private theorem box26356_1_gram14_left_eq : splitChild? row26356Orientation.signs box26356_1_gram14_run0 0 0 4 7 (-135135560875758) false = box26356_1_gram14_left := by decide +kernel

private def box26356_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram14_run0 0 0 4 7 (-135135560875758) true).map Grid.toRows)
private def box26356_1_gram14_right : Option (Grid 12) := box26356_1_gram14_rightRows.map Grid.ofRows
private theorem box26356_1_gram14_right_eq : splitChild? row26356Orientation.signs box26356_1_gram14_run0 0 0 4 7 (-135135560875758) true = box26356_1_gram14_right := by decide +kernel

private def box26356_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram14_left.bind (run row26356Orientation.signs 23 0xb841b195b587b751b18485b9b187b195b573b143b38498328571847182717194913271302130b784927332707340))).map Grid.toRows)
private def box26356_1_gram15_run0 : Option (Grid 12) := box26356_1_gram15_run0Rows.map Grid.ofRows
private theorem box26356_1_gram15_run0_eq : (box26356_1_gram14_left.bind (run row26356Orientation.signs 23 0xb841b195b587b751b18485b9b187b195b573b143b38498328571847182717194913271302130b784927332707340)) = box26356_1_gram15_run0 := by decide +kernel

private theorem box26356_1_gram15_run : box26356_1_gram14_left.bind (run row26356Orientation.signs 23 0xb841b195b587b751b18485b9b187b195b573b143b38498328571847182717194913271302130b784927332707340) = box26356_1_gram15_run0 :=
  box26356_1_gram15_run0_eq

def box26356_1_gram15 : Tree 12 := .close 23 0xb841b195b587b751b18485b9b187b195b573b143b38498328571847182717194913271302130b784927332707340
private theorem box26356_1_gram15_checked : box26356_1_gram15.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram15_run (by decide +kernel)

private def box26356_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140))).map Grid.toRows)
private def box26356_1_gram16_run0 : Option (Grid 12) := box26356_1_gram16_run0Rows.map Grid.ofRows
private theorem box26356_1_gram16_run0_eq : (box26356_1_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140)) = box26356_1_gram16_run0 := by decide +kernel

private theorem box26356_1_gram16_run : box26356_1_gram14_right.bind (run row26356Orientation.signs 8 0x71b8b1957194b574b754915454717140) = box26356_1_gram16_run0 :=
  box26356_1_gram16_run0_eq

def box26356_1_gram16 : Tree 12 := .close 8 0x71b8b1957194b574b754915454717140
private theorem box26356_1_gram16_checked : box26356_1_gram16.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram16_run (by decide +kernel)

def box26356_1_gram14 : Tree 12 := .split 5 0x92537130527332707340 4 7 (-135135560875758) box26356_1_gram15 box26356_1_gram16
private theorem box26356_1_gram14_checked : box26356_1_gram14.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box26356_1_gram14_run box26356_1_gram14_left_eq box26356_1_gram14_right_eq box26356_1_gram15_checked box26356_1_gram16_checked

private def box26356_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram13_right.bind (run row26356Orientation.signs 12 0x92739253607271302130b087807452733270764073407320))).map Grid.toRows)
private def box26356_1_gram17_run0 : Option (Grid 12) := box26356_1_gram17_run0Rows.map Grid.ofRows
private theorem box26356_1_gram17_run0_eq : (box26356_1_gram13_right.bind (run row26356Orientation.signs 12 0x92739253607271302130b087807452733270764073407320)) = box26356_1_gram17_run0 := by decide +kernel

private theorem box26356_1_gram17_run : box26356_1_gram13_right.bind (run row26356Orientation.signs 12 0x92739253607271302130b087807452733270764073407320) = box26356_1_gram17_run0 :=
  box26356_1_gram17_run0_eq

private def box26356_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram17_run0 0 0 4 7 (-135135560875758) false).map Grid.toRows)
private def box26356_1_gram17_left : Option (Grid 12) := box26356_1_gram17_leftRows.map Grid.ofRows
private theorem box26356_1_gram17_left_eq : splitChild? row26356Orientation.signs box26356_1_gram17_run0 0 0 4 7 (-135135560875758) false = box26356_1_gram17_left := by decide +kernel

private def box26356_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram17_run0 0 0 4 7 (-135135560875758) true).map Grid.toRows)
private def box26356_1_gram17_right : Option (Grid 12) := box26356_1_gram17_rightRows.map Grid.ofRows
private theorem box26356_1_gram17_right_eq : splitChild? row26356Orientation.signs box26356_1_gram17_run0 0 0 4 7 (-135135560875758) true = box26356_1_gram17_right := by decide +kernel

private def box26356_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram17_left.bind (run row26356Orientation.signs 32 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b1406140762065ba85b9b187b195b3847184b084b573b14360729832913286718271b640843021307620b784b3847184b0848074547392736072847132707640734071407620))).map Grid.toRows)
private def box26356_1_gram18_run0 : Option (Grid 12) := box26356_1_gram18_run0Rows.map Grid.ofRows
private theorem box26356_1_gram18_run0_eq : (box26356_1_gram17_left.bind (run row26356Orientation.signs 32 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b1406140762065ba85b9b187b195b3847184b084b573b14360729832913286718271b640843021307620b784b3847184b0848074547392736072847132707640734071407620)) = box26356_1_gram18_run0 := by decide +kernel

private def box26356_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram18_run0.bind (run row26356Orientation.signs 21 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b14061407620))).map Grid.toRows)
private def box26356_1_gram18_run32 : Option (Grid 12) := box26356_1_gram18_run32Rows.map Grid.ofRows
private theorem box26356_1_gram18_run32_eq : (box26356_1_gram18_run0.bind (run row26356Orientation.signs 21 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b14061407620)) = box26356_1_gram18_run32 := by decide +kernel

private theorem box26356_1_gram18_run : box26356_1_gram17_left.bind (run row26356Orientation.signs 53 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b1406140762065ba85b9b187b195b3847184b084b573b14360729832913286718271b640843021307620b784b3847184b0848074547392736072847132707640734071407620) = box26356_1_gram18_run32 :=
  run_from_eq row26356Orientation.signs 32 21 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b1406140762065ba85b9b187b195b3847184b084b573b14360729832913286718271b640843021307620b784b3847184b0848074547392736072847132707640734071407620 box26356_1_gram18_run0_eq (box26356_1_gram18_run32_eq)

def box26356_1_gram18 : Tree 12 := .close 53 0x76516140762065ba75b971b8b587b6a5b195b7836072b68185716571b541b341b6408640b1406140762065ba85b9b187b195b3847184b084b573b14360729832913286718271b640843021307620b784b3847184b0848074547392736072847132707640734071407620
private theorem box26356_1_gram18_checked : box26356_1_gram18.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram18_run (by decide +kernel)

private theorem box26356_1_gram19_run : box26356_1_gram17_right.bind (run row26356Orientation.signs 0 0x0) = box26356_1_gram17_right :=
  run_from_zero row26356Orientation.signs 0 box26356_1_gram17_right

private def box26356_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram17_right 0 0 0 7 (192661378657207) false).map Grid.toRows)
private def box26356_1_gram19_left : Option (Grid 12) := box26356_1_gram19_leftRows.map Grid.ofRows
private theorem box26356_1_gram19_left_eq : splitChild? row26356Orientation.signs box26356_1_gram17_right 0 0 0 7 (192661378657207) false = box26356_1_gram19_left := by decide +kernel

private def box26356_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram17_right 0 0 0 7 (192661378657207) true).map Grid.toRows)
private def box26356_1_gram19_right : Option (Grid 12) := box26356_1_gram19_rightRows.map Grid.ofRows
private theorem box26356_1_gram19_right_eq : splitChild? row26356Orientation.signs box26356_1_gram17_right 0 0 0 7 (192661378657207) true = box26356_1_gram19_right := by decide +kernel

private def box26356_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140))).map Grid.toRows)
private def box26356_1_gram20_run0 : Option (Grid 12) := box26356_1_gram20_run0Rows.map Grid.ofRows
private theorem box26356_1_gram20_run0_eq : (box26356_1_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140)) = box26356_1_gram20_run0 := by decide +kernel

private theorem box26356_1_gram20_run : box26356_1_gram19_left.bind (run row26356Orientation.signs 8 0x721071b8b195b574b754915454717140) = box26356_1_gram20_run0 :=
  box26356_1_gram20_run0_eq

def box26356_1_gram20 : Tree 12 := .close 8 0x721071b8b195b574b754915454717140
private theorem box26356_1_gram20_checked : box26356_1_gram20.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram20_run (by decide +kernel)

private def box26356_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram19_right.bind (run row26356Orientation.signs 19 0xb754b7815481713085b9b187b195b57491749832913284715471827032707340714071307320))).map Grid.toRows)
private def box26356_1_gram21_run0 : Option (Grid 12) := box26356_1_gram21_run0Rows.map Grid.ofRows
private theorem box26356_1_gram21_run0_eq : (box26356_1_gram19_right.bind (run row26356Orientation.signs 19 0xb754b7815481713085b9b187b195b57491749832913284715471827032707340714071307320)) = box26356_1_gram21_run0 := by decide +kernel

private theorem box26356_1_gram21_run : box26356_1_gram19_right.bind (run row26356Orientation.signs 19 0xb754b7815481713085b9b187b195b57491749832913284715471827032707340714071307320) = box26356_1_gram21_run0 :=
  box26356_1_gram21_run0_eq

def box26356_1_gram21 : Tree 12 := .close 19 0xb754b7815481713085b9b187b195b57491749832913284715471827032707340714071307320
private theorem box26356_1_gram21_checked : box26356_1_gram21.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram19_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram21_run (by decide +kernel)

def box26356_1_gram19 : Tree 12 := .split 0 0x0 0 7 (192661378657207) box26356_1_gram20 box26356_1_gram21
private theorem box26356_1_gram19_checked : box26356_1_gram19.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram19_run box26356_1_gram19_left_eq box26356_1_gram19_right_eq box26356_1_gram20_checked box26356_1_gram21_checked

def box26356_1_gram17 : Tree 12 := .split 12 0x92739253607271302130b087807452733270764073407320 4 7 (-135135560875758) box26356_1_gram18 box26356_1_gram19
private theorem box26356_1_gram17_checked : box26356_1_gram17.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram17_run box26356_1_gram17_left_eq box26356_1_gram17_right_eq box26356_1_gram18_checked box26356_1_gram19_checked

def box26356_1_gram13 : Tree 12 := .split 0 0x0 0 7 (180796002362036) box26356_1_gram14 box26356_1_gram17
private theorem box26356_1_gram13_checked : box26356_1_gram13.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram13_run box26356_1_gram13_left_eq box26356_1_gram13_right_eq box26356_1_gram14_checked box26356_1_gram17_checked

def box26356_1_gram11 : Tree 12 := .split 0 0x0 4 7 (-158265958901298) box26356_1_gram12 box26356_1_gram13
private theorem box26356_1_gram11_checked : box26356_1_gram11.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram11_run box26356_1_gram11_left_eq box26356_1_gram11_right_eq box26356_1_gram12_checked box26356_1_gram13_checked

def box26356_1_gram5 : Tree 12 := .split 1 0xb784 0 7 (157065249771694) box26356_1_gram6 box26356_1_gram11
private theorem box26356_1_gram5_checked : box26356_1_gram5.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box26356_1_gram5_run box26356_1_gram5_left_eq box26356_1_gram5_right_eq box26356_1_gram6_checked box26356_1_gram11_checked

private def box26356_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram4_right.bind (run row26356Orientation.signs 1 0x5497))).map Grid.toRows)
private def box26356_1_gram22_run0 : Option (Grid 12) := box26356_1_gram22_run0Rows.map Grid.ofRows
private theorem box26356_1_gram22_run0_eq : (box26356_1_gram4_right.bind (run row26356Orientation.signs 1 0x5497)) = box26356_1_gram22_run0 := by decide +kernel

private theorem box26356_1_gram22_run : box26356_1_gram4_right.bind (run row26356Orientation.signs 1 0x5497) = box26356_1_gram22_run0 :=
  box26356_1_gram22_run0_eq

private def box26356_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram22_run0 0 0 0 7 (157065249771694) false).map Grid.toRows)
private def box26356_1_gram22_left : Option (Grid 12) := box26356_1_gram22_leftRows.map Grid.ofRows
private theorem box26356_1_gram22_left_eq : splitChild? row26356Orientation.signs box26356_1_gram22_run0 0 0 0 7 (157065249771694) false = box26356_1_gram22_left := by decide +kernel

private def box26356_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram22_run0 0 0 0 7 (157065249771694) true).map Grid.toRows)
private def box26356_1_gram22_right : Option (Grid 12) := box26356_1_gram22_rightRows.map Grid.ofRows
private theorem box26356_1_gram22_right_eq : splitChild? row26356Orientation.signs box26356_1_gram22_run0 0 0 0 7 (157065249771694) true = box26356_1_gram22_right := by decide +kernel

private def box26356_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram22_left.bind (run row26356Orientation.signs 16 0x754171b8b195b574b75491545471714054305074745171405430713050747340))).map Grid.toRows)
private def box26356_1_gram23_run0 : Option (Grid 12) := box26356_1_gram23_run0Rows.map Grid.ofRows
private theorem box26356_1_gram23_run0_eq : (box26356_1_gram22_left.bind (run row26356Orientation.signs 16 0x754171b8b195b574b75491545471714054305074745171405430713050747340)) = box26356_1_gram23_run0 := by decide +kernel

private theorem box26356_1_gram23_run : box26356_1_gram22_left.bind (run row26356Orientation.signs 16 0x754171b8b195b574b75491545471714054305074745171405430713050747340) = box26356_1_gram23_run0 :=
  box26356_1_gram23_run0_eq

def box26356_1_gram23 : Tree 12 := .close 16 0x754171b8b195b574b75491545471714054305074745171405430713050747340
private theorem box26356_1_gram23_checked : box26356_1_gram23.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram22_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram23_run (by decide +kernel)

private def box26356_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram22_right.bind (run row26356Orientation.signs 1 0x7320))).map Grid.toRows)
private def box26356_1_gram24_run0 : Option (Grid 12) := box26356_1_gram24_run0Rows.map Grid.ofRows
private theorem box26356_1_gram24_run0_eq : (box26356_1_gram22_right.bind (run row26356Orientation.signs 1 0x7320)) = box26356_1_gram24_run0 := by decide +kernel

private theorem box26356_1_gram24_run : box26356_1_gram22_right.bind (run row26356Orientation.signs 1 0x7320) = box26356_1_gram24_run0 :=
  box26356_1_gram24_run0_eq

private def box26356_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram24_run0 0 0 4 7 (-65744366799136) false).map Grid.toRows)
private def box26356_1_gram24_left : Option (Grid 12) := box26356_1_gram24_leftRows.map Grid.ofRows
private theorem box26356_1_gram24_left_eq : splitChild? row26356Orientation.signs box26356_1_gram24_run0 0 0 4 7 (-65744366799136) false = box26356_1_gram24_left := by decide +kernel

private def box26356_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram24_run0 0 0 4 7 (-65744366799136) true).map Grid.toRows)
private def box26356_1_gram24_right : Option (Grid 12) := box26356_1_gram24_rightRows.map Grid.ofRows
private theorem box26356_1_gram24_right_eq : splitChild? row26356Orientation.signs box26356_1_gram24_run0 0 0 4 7 (-65744366799136) true = box26356_1_gram24_right := by decide +kernel

private def box26356_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram24_left.bind (run row26356Orientation.signs 1 0x7340))).map Grid.toRows)
private def box26356_1_gram25_run0 : Option (Grid 12) := box26356_1_gram25_run0Rows.map Grid.ofRows
private theorem box26356_1_gram25_run0_eq : (box26356_1_gram24_left.bind (run row26356Orientation.signs 1 0x7340)) = box26356_1_gram25_run0 := by decide +kernel

private theorem box26356_1_gram25_run : box26356_1_gram24_left.bind (run row26356Orientation.signs 1 0x7340) = box26356_1_gram25_run0 :=
  box26356_1_gram25_run0_eq

private def box26356_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram25_run0 0 0 0 7 (180796002362036) false).map Grid.toRows)
private def box26356_1_gram25_left : Option (Grid 12) := box26356_1_gram25_leftRows.map Grid.ofRows
private theorem box26356_1_gram25_left_eq : splitChild? row26356Orientation.signs box26356_1_gram25_run0 0 0 0 7 (180796002362036) false = box26356_1_gram25_left := by decide +kernel

private def box26356_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26356Orientation.signs box26356_1_gram25_run0 0 0 0 7 (180796002362036) true).map Grid.toRows)
private def box26356_1_gram25_right : Option (Grid 12) := box26356_1_gram25_rightRows.map Grid.ofRows
private theorem box26356_1_gram25_right_eq : splitChild? row26356Orientation.signs box26356_1_gram25_run0 0 0 0 7 (180796002362036) true = box26356_1_gram25_right := by decide +kernel

private def box26356_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130))).map Grid.toRows)
private def box26356_1_gram26_run0 : Option (Grid 12) := box26356_1_gram26_run0Rows.map Grid.ofRows
private theorem box26356_1_gram26_run0_eq : (box26356_1_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130)) = box26356_1_gram26_run0 := by decide +kernel

private theorem box26356_1_gram26_run : box26356_1_gram25_left.bind (run row26356Orientation.signs 8 0x71b8b195b574b7549154547171407130) = box26356_1_gram26_run0 :=
  box26356_1_gram26_run0_eq

def box26356_1_gram26 : Tree 12 := .close 8 0x71b8b195b574b7549154547171407130
private theorem box26356_1_gram26_checked : box26356_1_gram26.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box26356_1_gram26_run (by decide +kernel)

private def box26356_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram25_right.bind (run row26356Orientation.signs 11 0x721071b8b195b574b754915454717140713073407320))).map Grid.toRows)
private def box26356_1_gram27_run0 : Option (Grid 12) := box26356_1_gram27_run0Rows.map Grid.ofRows
private theorem box26356_1_gram27_run0_eq : (box26356_1_gram25_right.bind (run row26356Orientation.signs 11 0x721071b8b195b574b754915454717140713073407320)) = box26356_1_gram27_run0 := by decide +kernel

private theorem box26356_1_gram27_run : box26356_1_gram25_right.bind (run row26356Orientation.signs 11 0x721071b8b195b574b754915454717140713073407320) = box26356_1_gram27_run0 :=
  box26356_1_gram27_run0_eq

def box26356_1_gram27 : Tree 12 := .close 11 0x721071b8b195b574b754915454717140713073407320
private theorem box26356_1_gram27_checked : box26356_1_gram27.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram27_run (by decide +kernel)

def box26356_1_gram25 : Tree 12 := .split 1 0x7340 0 7 (180796002362036) box26356_1_gram26 box26356_1_gram27
private theorem box26356_1_gram25_checked : box26356_1_gram25.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram24_left = true :=
  Tree.checkToFrom_split_eq box26356_1_gram25_run box26356_1_gram25_left_eq box26356_1_gram25_right_eq box26356_1_gram26_checked box26356_1_gram27_checked

private def box26356_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26356_1_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574))).map Grid.toRows)
private def box26356_1_gram28_run0 : Option (Grid 12) := box26356_1_gram28_run0Rows.map Grid.ofRows
private theorem box26356_1_gram28_run0_eq : (box26356_1_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574)) = box26356_1_gram28_run0 := by decide +kernel

private theorem box26356_1_gram28_run : box26356_1_gram24_right.bind (run row26356Orientation.signs 8 0x743173407140713073b8b395b794b574) = box26356_1_gram28_run0 :=
  box26356_1_gram28_run0_eq

def box26356_1_gram28 : Tree 12 := .close 8 0x743173407140713073b8b395b794b574
private theorem box26356_1_gram28_checked : box26356_1_gram28.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram24_right = true :=
  Tree.checkToFrom_close_eq box26356_1_gram28_run (by decide +kernel)

def box26356_1_gram24 : Tree 12 := .split 1 0x7320 4 7 (-65744366799136) box26356_1_gram25 box26356_1_gram28
private theorem box26356_1_gram24_checked : box26356_1_gram24.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram22_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram24_run box26356_1_gram24_left_eq box26356_1_gram24_right_eq box26356_1_gram25_checked box26356_1_gram28_checked

def box26356_1_gram22 : Tree 12 := .split 1 0x5497 0 7 (157065249771694) box26356_1_gram23 box26356_1_gram24
private theorem box26356_1_gram22_checked : box26356_1_gram22.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram22_run box26356_1_gram22_left_eq box26356_1_gram22_right_eq box26356_1_gram23_checked box26356_1_gram24_checked

def box26356_1_gram4 : Tree 12 := .split 0 0x0 4 7 (-112005162850217) box26356_1_gram5 box26356_1_gram22
private theorem box26356_1_gram4_checked : box26356_1_gram4.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box26356_1_gram4_run box26356_1_gram4_left_eq box26356_1_gram4_right_eq box26356_1_gram5_checked box26356_1_gram22_checked

def box26356_1_gram0 : Tree 12 := .split 7 0x86b4549350939153904352618531 0 7 (109603744591009) box26356_1_gram1 box26356_1_gram4
private theorem box26356_1_gram0_checked : box26356_1_gram0.checkToFrom row26356Orientation.signs (fun _ => false) box26356_1_start = true :=
  Tree.checkToFrom_split_eq box26356_1_gram0_run box26356_1_gram0_left_eq box26356_1_gram0_right_eq box26356_1_gram1_checked box26356_1_gram4_checked

def box26356_1 : CoherenceTree 12 := .box box26356_1_gram0

theorem box26356_1_checked : box26356_1.withAngles row26356Pattern row26356Orientation.signs row26356Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26356Pattern) (s := row26356Orientation.signs) (cuts := row26356Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box26356_1_gram0)
    box26356_1_start_eq box26356_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
